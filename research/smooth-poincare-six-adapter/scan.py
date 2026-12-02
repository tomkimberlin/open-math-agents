"""Verify the pinned author's import closure and summarize source-level checks."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess

PINS = json.loads((Path(__file__).with_name('pins.json')).read_text())['alexeev']
IMPORT = re.compile(r'^(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([A-Za-z\w.]+)',re.M)
TOKENS = re.compile(r'\b(?:axiom|sorry|admit|native_decide|ofReduceBool|implemented_by|admitAx|sorryAx|skipKernelTC|unsafe|run_tac|run_elab|elab|syntax|macro)\b')

def code_only(text):
    normal=re.compile(r'/-|--|"')
    block=re.compile(r'/-|-/')
    string=re.compile(r'\\.|"')
    i=0
    depth=0
    parts=[]
    while i<len(text):
        if depth:
            m=block.search(text,i)
            if not m:
                raise ValueError('Unterminated block comment')
            depth += 1 if m[0]=='/-' else -1
            i=m.end()
            continue
        m=normal.search(text,i)
        if not m:
            parts.append(text[i:])
            break
        parts.extend([text[i:m.start()],' '])
        i=m.end()
        if m[0]=='/-':
            depth=1
        elif m[0]=='--':
            stop=text.find('\n',i)
            i=stop if stop>=0 else len(text)
        else:
            for match in string.finditer(text,i):
                if match[0]=='"':
                    i=match.end()
                    break
            else:
                raise ValueError('Unterminated string')
    return ''.join(parts)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('checkout',type=Path)
    ap.add_argument('--manifest',type=Path,help='Write the sorted source-path and Git-blob manifest')
    args=ap.parse_args()
    repo=args.checkout.resolve()
    def git(*cmd):
        return subprocess.check_output(['git','-C',str(repo),*cmd])
    if git('rev-parse','HEAD').decode().strip()!=PINS['commit']:
        raise SystemExit('Wrong Alexeev source revision')
    for name,digest in PINS['files'].items():
        if hashlib.sha256(git('show','HEAD:'+name)).hexdigest()!=digest:
            raise SystemExit('Wrong source digest for '+name)
    listed={}
    for line in git('ls-tree','-r','HEAD','src/latest/Wikipedia').decode().splitlines():
        fields,path=line.split('\t',1)
        listed[path]=fields.split()[2]
    pending=[PINS['entry']]
    seen={}
    external=set()
    records={}
    parts=Counter()
    size=0
    while pending:
        name=pending.pop()
        if name in seen:
            continue
        path='src/latest/'+name.replace('.','/')+'.lean'
        data=(repo/path).read_bytes()
        digest=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        if listed[path]!=digest:
            raise SystemExit('Working copy differs from commit for '+path)
        seen[name]=(path,digest)
        parts[name.split('.')[1]]+=1
        size+=len(data)
        code=code_only(data.decode())
        hits=TOKENS.findall(code)
        if hits:
            records[name]=dict(Counter(hits))
        for dep in IMPORT.findall(code):
            if dep.startswith(('Mathlib','Lean.','Init.','Std.','Aesop','Qq')):
                external.add(dep)
            else:
                pending.append(dep)
    manifest=''.join(f'{blob}  {path}\n' for path,blob in sorted(seen.values()))
    digest=hashlib.sha256(manifest.encode()).hexdigest()
    if (len(seen),size,digest)!=(PINS['closure_modules'],PINS['closure_source_bytes'],PINS['git_blob_manifest_sha256']):
        raise SystemExit('Source import closure differs from the pinned manifest')
    if args.manifest:
        args.manifest.write_text(manifest)
    print(json.dumps(dict(entry=PINS['entry'],modules=len(seen),source_bytes=size,external_imports=len(external),
        subtrees=dict(sorted(parts.items())),git_blob_manifest_sha256=digest,flagged_source_tokens=records),indent=2))
    if records:
        raise SystemExit('Source tokens require review')
if __name__=='__main__':
    main()
