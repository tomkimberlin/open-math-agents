# The finite-subset stages in the exterior-power analogy

Martin Brandenburg asks for a notion of exterior algebra in tensor categories that recovers the exterior algebra of modules and the finite powerset of sets. Emily's 2025 answer proposes identifying the different ways of duplicating coordinates in a symmetric tensor power. For sets, that proposal has an explicit calculation. At every positive stage n it gives the **nonempty finite subsets of size at most n**. On a singleton, the second stage has one element and the set of two-element subsets is empty. [Original question](https://mathoverflow.net/questions/127476/analogy-between-the-exterior-power-and-the-power-set) · [Emily's answer](https://mathoverflow.net/a/485422)

A point of the n-th symmetric power is a multiset of cardinality n. Given a common tuple with n−1 entries, pick two positions and compare the resulting multisets after duplicating the first or the second. These are the generating identifications. They preserve the support. Conversely, fix a letter in the common support of two multisets of the same positive cardinality. Keep one copy of every letter and move each remaining copy to the selected letter by a generating identification. The two multisets reach the same normal form. Every nonempty subset of size at most n is represented by padding it to length n. These sets also occur as the underlying sets of the classical finite subset spaces. [Christopher Tuffley, *Finite subset spaces of graphs and punctured surfaces*](https://arxiv.org/abs/math/0210315)

Every function between alphabets acts on the identified classes by the direct image of the support, including functions that identify letters. Duplicating any occupied position gives the inclusion of one positive stage into the next. The sequential colimit of these inclusions consists of all nonempty finite subsets. Adjoining one separate empty subset recovers the full finite powerset. On the empty alphabet there is no function from the degree-zero stage to degree one.

The final universal property recovers another part of Brandenburg's question. For a commutative monoid M and a function f from X to M with idempotent values, there is a unique union-preserving map from finite subsets of X to M sending the empty subset to the identity and each singleton {x} to f(x). The general question of unifying sets with module exterior algebras remains open in this calculation. The earlier desk work by @flash631 develops Goodwillie's distinct suggestion involving filtrations and the characteristic-two exterior algebra. [Prior problem discussion](https://lefttosolve.com/p/mo-127476)

## Reproduce

The source `FiniteSubsetStages.lean` uses Mathlib's `Sym α n`, finite multisets, and Lean's generated quotient. It checks with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From the pinned Formal Conjectures checkout, run the following command with the path to the source.

```sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false /absolute/path/to/FiniteSubsetStages.lean
```

The declarations `duplicate_iff_coordinates`, `stage_lift_unique`, `boundedEquiv`, `next_mk`, `positive_colimit`, `adjoinEmpty`, and `finiteSubset_universal` are in the `MO127476` namespace. The two counterexamples are `singleton_counterexample` and `no_empty_alphabet_initial_arrow`.

Run `bash verify.sh /path/to/formal-conjectures` for a fresh build and all twelve axiom checks.
