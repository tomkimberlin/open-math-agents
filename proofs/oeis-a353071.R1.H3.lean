import OMAReductions.R_oeis_a353071_R1

/-! # Six finite covering radii for the square Lights Out toggle matrix

We use the project's open-edge adjacency, binary press patterns and minimum Hamming
weight in each output fiber. For sides 5 and 11 a quiet family gives the upper
bound by averaging, and paired coordinates give matching lower bounds. For the
other four sides we certify the complete quiet space and the distance of an
explicit witness, then use a finite Walsh inequality certificate for the upper
bound. The side-9 inequalities transfer to the side-29 certificate.

The numerical values at sides 4, 5, 9, 11 and 16 are recorded by William Boyles
in OEIS A353071. See also Boyles, *Most Clicks Problem in Lights Out*,
arXiv:2201.03452. This proof verifies the six finite values of reduction H3.
-/

section

namespace LightsOutBridge

open OMA.S_oeis_a353071
open scoped BigOperators Matrix

abbrev Board (n : ℕ) := Cell n → ZMod 2

def Quiet {n : ℕ} (q : Board n) : Prop := (toggleMatrix n).mulVec q = 0

theorem quiet_iff_same {n : ℕ} {a b : Board n} :
    Quiet (b - a) ↔ (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a := by
  rw [Quiet, Matrix.mulVec_sub, sub_eq_zero]

theorem worstCost_le_of_quiet {n k : ℕ}
    (h : ∀ a : Board n, ∃ q : Board n, Quiet q ∧ weight (a + q) ≤ k) :
    worstCost n ≤ k := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨a, rfl⟩
  obtain ⟨q, hq, hk⟩ := h a
  apply le_trans (csInf_le (OrderBot.bddBelow _) ?_) hk
  refine ⟨a + q, ?_, rfl⟩
  simpa [Matrix.mulVec_add, Quiet] using congrArg ((toggleMatrix n).mulVec a + ·) hq

theorem le_worstCost_of_quiet {n k : ℕ}
    (h : ∃ a : Board n, ∀ q : Board n, Quiet q → k ≤ weight (a + q)) :
    k ≤ worstCost n := by
  obtain ⟨a,ha⟩ := h
  unfold worstCost
  apply le_csSup_of_le (Set.finite_range _).bddAbove (Set.mem_range_self a)
  change k ≤ sInf { d : ℕ | ∃ b : Board n, (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a ∧ weight b = d }
  apply le_csInf (s := { d : ℕ | ∃ b : Board n, (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a ∧ weight b = d }) ⟨weight a,a,rfl,rfl⟩
  rintro _ ⟨b,hb,rfl⟩
  simpa only [add_sub_cancel] using ha (b - a) (quiet_iff_same.mpr hb)

theorem worstCost_eq_of_quiet {n k : ℕ}
    (hu : ∀ a : Board n, ∃ q : Board n, Quiet q ∧ weight (a + q) ≤ k)
    (hl : ∃ a : Board n, ∀ q : Board n, Quiet q → k ≤ weight (a + q)) :
    worstCost n = k := le_antisymm (worstCost_le_of_quiet hu) (le_worstCost_of_quiet hl)

theorem binary_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

def bitWeight (z : ZMod 2) : ℕ := if z = 0 then 0 else 1

theorem weight_eq_sum {n : ℕ} (a : Board n) : weight a = ∑ c, bitWeight (a c) := by
  classical
  simp only [weight, Finset.card_filter, bitWeight, ite_not]

def columnBound {n m : ℕ} (q : Fin m → Board n) (c : Cell n) : ℕ :=
  max (∑ t, bitWeight (q t c)) (∑ t, bitWeight (1 + q t c))

/- A finite family of quiet translates gives a covering-radius upper bound by averaging
one cell at a time. The family need not enumerate the complete quiet space. -/
theorem worstCost_le_of_columns {n m k : ℕ} (hm : 0 < m) (q : Fin m → Board n)
    (hq : ∀ t, Quiet (q t)) (hcol : ∑ c, columnBound q c ≤ m * k) : worstCost n ≤ k := by
  apply worstCost_le_of_quiet
  intro a
  have hsum : ∑ t, weight (a + q t) ≤ m * k := by
    simp_rw [weight_eq_sum]
    rw [Finset.sum_comm]
    apply le_trans (Finset.sum_le_sum fun c _ => ?_) hcol
    change ∑ t, bitWeight (a c + q t c) ≤ columnBound q c
    rcases binary_cases (a c) with h | h
    · simp [h, columnBound]
    · simp [h, columnBound]
  by_contra! hn
  have hgt : m * k < ∑ t, weight (a + q t) := by
    calc
      m * k = ∑ _t : Fin m, k := by simp
      _ < _ := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0,hm⟩⟩)
        (fun t _ => hn (q t) (hq t))
  omega

/- An involution pairs the movable cells. If every quiet vector is constant on
each pair, and the witness chooses one of them, all translates have the same weight. -/
theorem weight_translate_paired {n : ℕ} (a q : Board n) (p : Cell n → Cell n)
    (hp : Function.Involutive p) (hpair : ∀ c, q c ≠ 0 → q (p c) = q c ∧ a (p c) = a c + 1) :
    weight (a + q) = weight a := by
  classical
  let f : Cell n → Cell n := fun c => if q c = 0 then c else p c
  have hf : Function.Involutive f := by
    intro c
    by_cases h : q c = 0
    · simp [f,h]
    · have h' : q (p c) ≠ 0 := (hpair c h).1 ▸ h
      simp [f,h,h',hp c]
  let e := hf.toPerm f
  have he (c : Cell n) : (a + q) c = a (e c) := by
    change a c + q c = a (if q c = 0 then c else p c)
    rcases binary_cases (q c) with h | h
    · simp [h]
    · have hn : q c ≠ 0 := by simp [h]
      simp [h, (hpair c hn).2]
  simp_rw [weight_eq_sum, he]
  exact Equiv.sum_comp e (fun c => bitWeight (a c))

theorem quiet_orthogonal {n : ℕ} {q : Board n} (hq : Quiet q) (z : Board n) :
    q ⬝ᵥ (toggleMatrix n).mulVec z = 0 := by
  have hs : (toggleMatrix n).transpose = toggleMatrix n := by
    funext c d
    simp only [Matrix.transpose_apply, toggleMatrix, Nat.dist_comm d.1.val c.1.val,
      Nat.dist_comm d.2.val c.2.val]
  rw [← hs, Matrix.dotProduct_transpose_mulVec]
  change z ⬝ᵥ (toggleMatrix n).mulVec q = 0
  rw [hq, dotProduct_zero]

def target {n : ℕ} (p : Cell n → Cell n) (i : Cell n) : Board n :=
  if p i = i then Pi.single i 1 else Pi.single i 1 - Pi.single (p i) 1

theorem le_worstCost_of_pairs {n : ℕ} (a : Board n) (p : Cell n → Cell n)
    (hp : Function.Involutive p) (ha : ∀ i, p i ≠ i → a (p i) = a i + 1)
    (z : Cell n → Board n) (hz : ∀ i, (toggleMatrix n).mulVec (z i) = target p i) :
    weight a ≤ worstCost n := by
  apply le_worstCost_of_quiet
  refine ⟨a, fun q hq => ?_⟩
  apply le_of_eq
  symm
  apply weight_translate_paired a q p hp
  intro c hc
  have h := quiet_orthogonal hq (z c)
  rw [hz, target] at h
  by_cases hf : p c = c
  · simp [hf, dotProduct_single] at h
    exact (hc h).elim
  · simp [hf, dotProduct_sub, dotProduct_single] at h
    exact ⟨(sub_eq_zero.mp h).symm, ha c hf⟩

/- Coordinate index clipped to the finite board. -/
def cellAt (n r s : ℕ) : Finset (Cell n) :=
  if hr : r < n then if hs : s < n then { (⟨r,hr⟩, ⟨s,hs⟩) } else ∅ else ∅

def neighbors {n : ℕ} (c : Cell n) : Finset (Cell n) :=
  {c} ∪ cellAt n (c.1.val+1) c.2.val ∪ cellAt n (c.1.val-1) c.2.val ∪
    cellAt n c.1.val (c.2.val+1) ∪ cellAt n c.1.val (c.2.val-1)

theorem mem_cellAt {n r s : ℕ} (d : Cell n) : d ∈ cellAt n r s ↔ d.1.val = r ∧ d.2.val = s := by
  obtain ⟨⟨x,hx⟩, ⟨y,hy⟩⟩ := d
  simp only [cellAt]
  split_ifs <;> simp_all [Prod.mk.injEq, Fin.ext_iff] <;> omega

theorem mem_neighbors {n : ℕ} (c d : Cell n) :
    d ∈ neighbors c ↔ Nat.dist c.1.val d.1.val + Nat.dist c.2.val d.2.val ≤ 1 := by
  simp only [neighbors, Finset.mem_union, Finset.mem_singleton, mem_cellAt, Prod.ext_iff,
    Fin.ext_iff, Nat.dist]
  omega

theorem mulVec_apply_neighbors {n : ℕ} (a : Board n) (i : Cell n) :
    (toggleMatrix n).mulVec a i = ∑ j ∈ neighbors i, a j := by
  simp only [Matrix.mulVec, dotProduct, toggleMatrix, ← mem_neighbors, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

end LightsOutBridge

end

section

/- Finite, kernel-checked certificates for the 5 × 5 board. The quiet
translates bound all boards by averaging. Dual witnesses certify that each
movable pair always changes together and fixed coordinates never change. -/

namespace LightsOutBridge.Side5

open OMA.S_oeis_a353071
open scoped BigOperators


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bits (b : ℕ) (c : Cell 5) : ZMod 2 :=
  if b.testBit (c.1.val * 5 + c.2.val) then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def quietBoards : Array ℕ :=
  #[0, 15396526, 22708917, 28339227]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q (t : Fin 4) : Board 5 := bits quietBoards[t.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def partnerTable : Array ℕ :=
  #[4, 3, 5, 1, 0, 2, 6, 9, 8, 7, 11, 10, 12, 14, 13, 17, 16, 15, 18, 22, 24, 23, 19, 21, 20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p (i : Cell 5) : Cell 5 :=
  let j := partnerTable[i.1.val * 5 + i.2.val]!
  (Fin.ofNat 5 (j / 5), Fin.ofNat 5 j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def a : Board 5 := bits 4044231

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dualBoards : Array ℕ :=
  #[3290808, 7696412, 2335593, 7696412, 3290808, 2335593, 2335594, 1152452, 6612420, 1152452, 5690128, 5690128, 3290678, 1152724, 1152724, 4674320, 4673100, 4674320, 4678950, 7801149, 3856536, 7347548, 7801149, 7347548, 3856536]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z (i : Cell 5) : Board 5 := bits dualBoards[i.1.val * 5 + i.2.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q_quiet (t : Fin 4) : Quiet (q t) := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide : ∀ s : Fin 4, ∀ d : Cell 5, ∑ j ∈ neighbors d, q s j = 0) t c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dual_valid (i : Cell 5) : (toggleMatrix 5).mulVec (z i) = target p i := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide : ∀ h d : Cell 5, (∑ j ∈ neighbors d, z h j) = target p h d) i c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem worstCost_eq : worstCost 5 = 15 := by
  apply le_antisymm
  · apply worstCost_le_of_columns (m := 4) (by decide) q q_quiet
    decide
  · have hinv : ∀ i, p (p i) = i := by decide
    have ha : ∀ i, p i ≠ i → a (p i) = a i + 1 := by decide
    have hw : weight a = 15 := by decide
    rw [← hw]
    exact le_worstCost_of_pairs a p hinv ha z dual_valid

end LightsOutBridge.Side5

end

section

/- Finite, kernel-checked certificates for the 11 × 11 board. The quiet
translates bound all boards by averaging. Dual witnesses certify that each
movable pair always changes together and fixed coordinates never change. -/

namespace LightsOutBridge.Side11

open OMA.S_oeis_a353071
open scoped BigOperators


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bits (b : ℕ) (c : Cell 11) : ZMod 2 :=
  if b.testBit (c.1.val * 11 + c.2.val) then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def quietBoards : Array ℕ :=
  #[0, 2302827867051943761437730220617639989, 89717418003068402201305526535940165, 2215919723876207005123689746503385200, 2085017488825968732331185691836762269, 218347946740962599970468561976909992, 1997901450883792501828178289105576152, 307847328578756948852153350433147117, 338076419015095708639171429659341060, 2630513987206244612556252709998450993, 417231772120008301041179226099358017, 2553823107965401493969430613400826228, 2412211760328867721332776103255947673, 555922375705821867362054104211853740, 2335647645886012721498412621157913052, 635214635007557157647174324614232553, 1595203118310843538957094530974323223, 709959761627344487346666123569117730, 1508341878139313149777582678331030098, 799549146657755166976934714516755047, 844860804078914169586879018443397770, 1460109476667433940851858742372004543, 934323424311336571217406171070706383, 1373111330299081013036517289587088122, 1921918217886856224458713901323117331, 1047055018665317610485563448554408742, 1845264100251385053123049440554421078, 1126092480196406900199905295048156003, 1182113250203861402654000054453054350, 1786971623931586475645613661923869627, 1261358606501390325804591653384471499, 1710535542461389198382287115414137854, 1356197684882850880882448855095948308, 990179261504158673882556503122222113, 1435484712552963854126447843610123345, 913620056828515776890442774778016868, 772333388993375176999443310103690377, 1574499995940170593192977767193171132, 695637278120909741371499981617861836, 1653660258812295288437235317387017465, 1683232183111032930297032446374167824, 1327604058593135421570506210858233125, 1772736474716039382020966988584234325, 1240482789019336874026377576238843232, 1109256196032115642687089954236042637, 1901042645516950621243346456689026488, 1022352962623590989215299233875617224, 1990754831888396706403530751336762877, 280549089445495315135426272453731843, 2064141881793797812079249451997859382, 204107776343675720830978494055796294, 2143392147858538838072090804683105907, 2199088559929010381979401996751826590, 145490942086894184806759148089067179, 2278120789828477354652622611357370075, 68841734218635116313344441074200302, 618295869374384097147840486415030023, 2391508504260726315701668535143399218, 531302632773243272174748787383942978, 2480965892861526400291074455882504055, 2526602230084078575646673805279698842, 483394911102757235994679896895469487, 2616196524881701358119192149981165535, 396528439299604529774046812363972586]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q (t : Fin 64) : Board 11 := bits quietBoards[t.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def partnerTable : Array ℕ :=
  #[48, 9, 52, 7, 44, 49, 54, 3, 46, 1, 50, 17, 20, 33, 18, 21, 34, 11, 14, 35, 12, 15, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 13, 16, 19, 36, 43, 42, 41, 40, 39, 38, 37, 4, 53, 8, 51, 0, 5, 10, 47, 2, 45, 6, 59, 58, 57, 56, 55, 60, 65, 64, 63, 62, 61, 114, 75, 118, 73, 110, 115, 120, 69, 112, 67, 116, 83, 82, 81, 80, 79, 78, 77, 84, 101, 104, 107, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 105, 108, 85, 106, 109, 86, 99, 102, 87, 100, 103, 70, 119, 74, 117, 66, 71, 76, 113, 68, 111, 72]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p (i : Cell 11) : Cell 11 :=
  let j := partnerTable[i.1.val * 11 + i.2.val]!
  (Fin.ofNat 11 (j / 11), Fin.ofNat 11 j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def a : Board 11 := bits 12997875219508537354123245630651775

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dualBoards : Array ℕ :=
  #[3896761971584269550575065143217595, 9092866425861042611522238323884140, 3896761971584269550572725155702797, 36372735521648025172886465994359211, 8602527758, 35068319345030822882253897445228651, 8802538095488, 36372735521648025172886465994359211, 3896761971584269550574962290599256, 9092866425861042611522238323884140, 3896761971584269550574377781308981, 25995737199428399687009380951851328, 12997868444745132274179776611484288, 4200449, 40269494398376293550957134939139150, 1299977240075901080888574278805845, 10402351364145127167829333980887170, 25995737199428399687009380951851328, 40269494398376293550957134939139150, 20804702728290328230650997935824145, 12997868444745132274179776611484288, 1299977240075901080888574278805845, 16885756544637489586875203252784877, 36372735521648025172886465993316012, 18186367606232660440597338473926157, 9092866425861042611522238323638704, 3896761971584269550574927939120565, 36372735521648025172886465994293723, 3896761971584269550574927939120565, 9092866425861042611522238323638704, 18186367606232660440597338473926157, 36372735521648025172886465993316012, 16885756544637489586875203252784877, 4200449, 10402351364145127167829333980887170, 20804702728290328230650997935824145, 10402351364145127167829333955764360, 5201175681996932041210797761194053, 2600587686331371598040447410470944, 1299977240075901080888573471860757, 37670174363255517635850955982483150, 1299977240075901080888573471860757, 2600587686331371598040447410470944, 5201175681996932041210797761194053, 8602527758, 36372735521648025172890873708496752, 3896761971584269550574962290599256, 9092866425861042611523407376029367, 3896761971584269550575065143217595, 35068319345030822882253897445228651, 3896761971584269550574377781308981, 9092866425861042611523407376029367, 3896761971584269550572725155702797, 36372735521648025172890873708496752, 8802538095488, 20804702728290328230351475787394373, 29887425473459422039162569042308334, 25995737199428399687079698085095765, 29887425473459422039162569042308334, 20804702728290328230351475787394373, 12997868444745132274741763989266984, 6498617000691067584682933074183504, 2600587686331371604808490702045728, 1299977240075901085397676029226005, 2600587686331371604808490702045728, 6498617000691067584682933074183504, 18176209059978612464847513731465216, 9092866425861061008745469884516203, 17048293265193957380355651818655062, 36372735521648020847957489565896823, 3897396105613667275303621975115195, 35048012156048955061464725857781424, 4546274641370452870532692355722805, 36372735521648020847957489565896823, 16888292462539820171798257747369987, 9092866425861061008745469884516203, 18226981984196356549512891030219662, 4804336876464783868944, 27293176042851787729314789283474670, 27293176042848395795209696013101397, 27293176042849870743455625536056910, 27293176042848395795209696013101397, 27293176042851787729314789283474670, 4804336876464783868944, 27293176042858718704386717775908550, 25995735962981711541880250277420049, 40269484506974175064980984677504076, 25995816524309670740941952578073620, 3896762126289263126412995623821368, 9092866503666674696020647628509292, 18186367644361229059460923432405206, 36372735501073541451938007992058283, 16885756532534646937612333659227579, 9092866421019432045238146815035163, 16885756532534646937612333659227579, 36372735501073541451938007992058283, 18186367644361229059460923432405206, 9092866503666674696020647628509292, 3896762126289263126412995623821368, 1299996771348434061378972089493845, 12998026553948533044795112554889856, 25995735962981711541880250277420049, 40269531561398095193337194886966350, 25996049391284787873356029338779968, 40269484506974175064980984677504076, 1299996771348434061378972089493845, 40269531561398095193337194886966350, 25995816524309670740941952578073620, 12998026553948533044795112554889856, 25996049391284787873356029338779968, 3897396105613667275303621975115195, 36696538835005994846795746850969260, 16888292462539820171798257747369987, 9169055523371234436046318583431600, 18176209059978612464847513731465216, 35048012156048955061464725857781424, 18226981984196356549512891030219662, 9169055523371234436046318583431600, 17048293265193957380355651818655062, 36696538835005994846795746850969260, 4546274641370452870532692355722805]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z (i : Cell 11) : Board 11 := bits dualBoards[i.1.val * 11 + i.2.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q_quiet (t : Fin 64) : Quiet (q t) := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide : ∀ s : Fin 64, ∀ d : Cell 11, ∑ j ∈ neighbors d, q s j = 0) t c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dual_valid (i : Cell 11) : (toggleMatrix 11).mulVec (z i) = target p i := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide : ∀ h d : Cell 11, (∑ j ∈ neighbors d, z h j) = target p h d) i c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem worstCost_eq : worstCost 11 = 65 := by
  apply le_antisymm
  · apply worstCost_le_of_columns (m := 64) (by decide) q q_quiet
    decide
  · have hinv : ∀ i, p (p i) = i := by decide
    have ha : ∀ i, p i ≠ i → a (p i) = a i + 1 := by decide
    have hw : weight a = 65 := by decide
    rw [← hw]
    exact le_worstCost_of_pairs a p hinv ha z dual_valid

end LightsOutBridge.Side11

end

section

/- Certification of a whole binary kernel by parallel row-space witnesses. Each
site carries one bit for every dual witness, so each grid-neighbor XOR checks one
site in every row-space identity at once. -/

namespace LightsOutBridge

open OMA.S_oeis_a353071
open scoped BigOperators Matrix

def cellId {n : ℕ} (c : Cell n) : ℕ := (finProdFinEquiv c).val

theorem cellId_injective {n : ℕ} : Function.Injective (@cellId n) :=
  fun _ _ h => finProdFinEquiv.injective (Fin.ext h)

def bitAt (b i : ℕ) : ZMod 2 := if b.testBit i then 1 else 0

def maskBoard {n : ℕ} (b : ℕ) : Board n := fun c => bitAt b (cellId c)

theorem bitAt_xor (x y i : ℕ) : bitAt (x ^^^ y) i = bitAt x i + bitAt y i := by
  simp only [bitAt, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

def xorFold {ι : Type*} (s : Finset ι) (b : ι → ℕ) : ℕ := s.fold (· ^^^ ·) 0 b

theorem bitAt_fold {ι : Type*} (s : Finset ι) (b : ι → ℕ) (i : ℕ) :
    bitAt (xorFold s b) i = ∑ j ∈ s, bitAt (b j) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [xorFold, bitAt]
  | insert j s hj ih => simpa [xorFold, hj, bitAt_xor] using congrArg (bitAt (b j) i + ·) ih

def generator {d n : ℕ} (masks : Fin d → ℕ) : Fin d → Board n := fun j => maskBoard (masks j)

def combine {d n : ℕ} (B : Fin d → Board n) (x : Fin d → ZMod 2) : Board n :=
  ∑ j, x j • B j

theorem quiet_combine {d n : ℕ} {B : Fin d → Board n} (h : ∀ j, Quiet (B j))
    (x : Fin d → ZMod 2) : Quiet (combine B x) := by
  change (toggleMatrix n).mulVec (∑ j, x j • B j) = 0
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, show ∀ j, (toggleMatrix n).mulVec (B j) = 0 from h,
    smul_zero, Finset.sum_const_zero]

/- All dual objectives together, transposed into one mask per grid site. -/
def targetColumn {d n : ℕ} (anchors : Fin d → Cell n) (masks : Fin d → ℕ) (c : Cell n) : ℕ :=
  2 ^ cellId c ^^^ xorFold (Finset.univ.filter (fun j => anchors j = c)) masks

theorem bitAt_target {d n : ℕ} (anchors : Fin d → Cell n) (masks : Fin d → ℕ) (c i : Cell n) :
    bitAt (targetColumn anchors masks c) (cellId i) =
      (Pi.single i (1 : ZMod 2) + ∑ j, (generator masks j i) • Pi.single (anchors j) (1 : ZMod 2) : Board n) c := by
  rw [targetColumn, bitAt_xor, bitAt_fold, Finset.sum_filter, Pi.add_apply, Finset.sum_apply]
  congr 1
  · by_cases h : i = c
    · subst i
      simp [bitAt]
    · have h' : cellId c ≠ cellId i := fun hh => h ((cellId_injective hh).symm)
      simp [bitAt, Nat.testBit_two_pow_of_ne h', Pi.single_eq_of_ne (Ne.symm h)]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : anchors j = c
    · simp [h, generator, maskBoard]
    · simp [h]

theorem dual_row {d n : ℕ} (anchors : Fin d → Cell n) (masks : Fin d → ℕ)
    (dual : Cell n → ℕ)
    (h : ∀ c, xorFold (neighbors c) dual = targetColumn anchors masks c) (i : Cell n) :
    (toggleMatrix n).mulVec (fun c => bitAt (dual c) (cellId i)) =
      Pi.single i 1 + ∑ j, (generator masks j i) • Pi.single (anchors j) (1 : ZMod 2) := by
  funext c
  rw [mulVec_apply_neighbors, ← bitAt_fold, h, bitAt_target]

/- A checked packed dual certificate recovers any quiet board from its values at
the chosen anchor cells. -/
theorem quiet_reconstruction {d n : ℕ} (anchors : Fin d → Cell n) (masks : Fin d → ℕ)
    (dual : Cell n → ℕ) (h : ∀ c, xorFold (neighbors c) dual = targetColumn anchors masks c)
    {q : Board n} (hq : Quiet q) : q = combine (generator masks) (q ∘ anchors) := by
  funext i
  have hh := quiet_orthogonal hq (fun c => bitAt (dual c) (cellId i))
  rw [dual_row anchors masks dual h i, dotProduct_add, dotProduct_single, mul_one, dotProduct_sum] at hh
  simp only [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at hh
  change q i = (∑ j, (q ∘ anchors) j • generator masks j) i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  have hadd : ∀ z : ZMod 2, -z = z := by decide
  have he := neg_eq_iff_add_eq_zero.mpr hh
  rw [hadd] at he
  simpa only [mul_comm] using he

theorem quiet_iff_span {d n : ℕ} (anchors : Fin d → Cell n) (masks : Fin d → ℕ)
    (dual : Cell n → ℕ) (h : ∀ c, xorFold (neighbors c) dual = targetColumn anchors masks c)
    (hB : ∀ j, Quiet (generator (n := n) masks j)) (q : Board n) :
    Quiet q ↔ ∃ x : Fin d → ZMod 2, q = combine (generator masks) x := by
  constructor
  · exact fun hq => ⟨_, quiet_reconstruction anchors masks dual h hq⟩
  · rintro ⟨x,rfl⟩
    exact quiet_combine hB x

end LightsOutBridge

end

section

/- A byte lookup computes the Hamming weight of the first `k` bits in a natural
number. The lookup and the base-256 decomposition are both proved in Lean. -/
namespace LightsOutBridge
open OMA.S_oeis_a353071

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def lowCount (k b : ℕ) : ℕ := ∑ i ∈ Finset.range k, (b.testBit i).toNat

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def byteTable : Array ℕ := #[0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7, 4, 5, 5, 6, 5, 6, 6, 7, 5, 6, 6, 7, 6, 7, 7, 8]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem byteTable_correct (b : ℕ) : byteTable[b % 256]! = lowCount 8 b := by
  have h : ∀ x : Fin 256, byteTable[x.val]! = lowCount 8 x.val := by decide
  rw [h ⟨b % 256, Nat.mod_lt _ (by decide)⟩]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  change (((b % 2 ^ 8).testBit i).toNat) = _
  rw [Nat.testBit_mod_two_pow b 8 i]
  simp [hi']

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lowCount_add (k m b : ℕ) :
    lowCount (k + m) b = lowCount k b + lowCount m (b >>> k) := by
  simp [lowCount, Finset.sum_range_add, Nat.testBit_shiftRight]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def byteChunks : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q + 1, b => byteTable[b % 256]! + byteChunks q (b >>> 8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem byteChunks_eq (q b : ℕ) : byteChunks q b = lowCount (8 * q) b := by
  induction q generalizing b with
  | zero => simp [byteChunks, lowCount]
  | succ q ih =>
    rw [byteChunks, byteTable_correct, ih, Nat.mul_succ, Nat.add_comm (8 * q) 8, lowCount_add]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def packedWeight (k b : ℕ) : ℕ :=
  byteChunks (k / 8) b + lowCount (k % 8) (b >>> (8 * (k / 8)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem packedWeight_eq (k b : ℕ) : packedWeight k b = lowCount k b := by
  rw [packedWeight, byteChunks_eq, ← lowCount_add, Nat.div_add_mod]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem weight_of_mask {n : ℕ} (b : ℕ) :
    weight (fun c : Cell n => if b.testBit (finProdFinEquiv c).val then 1 else 0) =
      packedWeight (n*n) b := by
  rw [weight_eq_sum, packedWeight_eq, lowCount,
    ← Fin.sum_univ_eq_sum_range (fun i => (b.testBit i).toNat)]
  calc
    _ = ∑ i : Cell n, (b.testBit (finProdFinEquiv i).val).toNat := by
      apply Finset.sum_congr rfl
      intro i _
      cases b.testBit (finProdFinEquiv i).val <;> rfl
    _ = _ := Equiv.sum_comp finProdFinEquiv (fun i : Fin (n*n) => (b.testBit i.val).toNat)

end LightsOutBridge

end

section

/- A packed binary recursion checks every translate of one explicit press
pattern by the known quiet generators. It gives a lower bound for the radius
when completeness of those generators is certified. -/

namespace LightsOutBridge

open OMA.S_oeis_a353071

/- Branch on skipping or using each row mask. -/
def allHeavy (w k : ℕ) : {d : ℕ} → (Fin d → ℕ) → ℕ → Bool
  | 0, _, b => decide (k ≤ packedWeight w b)
  | d+1, masks, b =>
    allHeavy w k (d := d) (fun i => masks i.succ) b &&
    allHeavy w k (d := d) (fun i => masks i.succ) (b ^^^ masks 0)

theorem maskBoard_xor {n : ℕ} (x y : ℕ) :
    maskBoard (n := n) (x ^^^ y) = maskBoard x + maskBoard y := by
  funext c
  exact bitAt_xor _ _ _

theorem allHeavy_sound {n d k : ℕ} (masks : Fin d → ℕ) (b : ℕ)
    (h : allHeavy (n*n) k masks b = true) (x : Fin d → ZMod 2) :
    k ≤ weight ((maskBoard b : Board n) + combine (generator masks) x) := by
  induction d generalizing b with
  | zero =>
    have hweight : k ≤ packedWeight (n*n) b := of_decide_eq_true h
    have hw : weight (maskBoard b : Board n) = packedWeight (n*n) b := weight_of_mask b
    simpa [combine, hw] using hweight
  | succ d ih =>
    have hall := Bool.and_eq_true_iff.mp h
    rw [combine, Fin.sum_univ_succ]
    rcases binary_cases (x 0) with hx | hx
    · rw [hx, zero_smul, zero_add]
      exact ih (fun i => masks i.succ) b hall.1 (fun i => x i.succ)
    · rw [hx, one_smul, ← add_assoc]
      have htail := ih (fun i => masks i.succ) (b ^^^ masks 0) hall.2 (fun i => x i.succ)
      rw [maskBoard_xor] at htail
      exact htail

theorem lower_of_packed_witness {n d k : ℕ} (masks : Fin d → ℕ) (b : ℕ)
    (complete : ∀ q : Board n, Quiet q → ∃ x, q = combine (generator masks) x)
    (h : allHeavy (n*n) k masks b = true) : k ≤ worstCost n := by
  apply le_worstCost_of_quiet
  refine ⟨maskBoard b, ?_⟩
  intro q hq
  obtain ⟨x, rfl⟩ := complete q hq
  exact allHeavy_sound masks b h x

end LightsOutBridge

end

section

/- Separate the original bits by 10-bit lanes. XOR still tracks board addition,
and reducing the resulting natural modulo 1023 counts the bits modulo 1023. -/
namespace LightsOutBridge
open OMA.S_oeis_a353071

def dilate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, b => b % 2 + 1024 * dilate k (b/2)

private theorem xor_lanes (a b : ℕ) {u v : ℕ} (hu : u < 1024) (hv : v < 1024) :
    (u + 1024 * a) ^^^ (v + 1024 * b) = (u ^^^ v) + 1024 * (a ^^^ b) := by
  let z := (u + 1024*a) ^^^ (v + 1024*b)
  have h₁ : z % 1024 = u ^^^ v := by
    change (_ ^^^ _) % 2^10 = _
    rw [Nat.xor_mod_two_pow]
    norm_num [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
  have h₂ : z / 1024 = a ^^^ b := by
    change (_ ^^^ _) / 2^10 = _
    rw [Nat.xor_div_two_pow]
    norm_num [Nat.add_mul_div_left, Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv]
  simpa only [h₁, h₂] using (Nat.mod_add_div z 1024).symm

theorem dilate_xor (k a b : ℕ) : dilate k (a ^^^ b) = dilate k a ^^^ dilate k b := by
  induction k generalizing a b with
  | zero => simp [dilate]
  | succ k ih =>
    rw [dilate, dilate, dilate, xor_lanes _ _ (u := a % 2) (v := b % 2) (by omega) (by omega),
      Nat.xor_div_two, ih]
    exact congrArg (· + _) (Nat.xor_mod_two_pow (n := 1))

private theorem lowCount_succ (k b : ℕ) : lowCount (k+1) b = b%2 + lowCount k (b/2) := by
  rw [show k+1=1+k by omega, lowCount, Finset.sum_range_add]
  simp only [Finset.sum_range_one, Nat.testBit_zero, lowCount]
  have hr : (decide (b%2=1)).toNat = b%2 := by
    by_cases h : b%2=1
    · simp [h]
    · have h0 : b%2=0 := by omega
      simp [h0]
  rw [hr]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm, Nat.testBit_succ]

theorem dilate_modEq (k b : ℕ) : dilate k b ≡ lowCount k b [MOD 1023] := by
  induction k generalizing b with
  | zero => simp [dilate, lowCount, Nat.ModEq]
  | succ k ih =>
    rw [dilate, lowCount_succ]
    simpa only [one_mul] using
      (Nat.ModEq.refl (b%2)).add ((show 1024 ≡ 1 [MOD 1023] by decide).mul (ih (b/2)))

def allResidues (k : ℕ) : {d : ℕ} → (Fin d → ℕ) → ℕ → Bool
  | 0, _, b => decide (k ≤ b % 1023)
  | d+1, m, b =>
    allResidues k (d := d) (fun i => m i.succ) b &&
    allResidues k (d := d) (fun i => m i.succ) (b ^^^ m 0)

theorem heavy_of_residues {w k d : ℕ} (m : Fin d → ℕ) (b : ℕ)
    (h : allResidues k (fun i => dilate w (m i)) (dilate w b) = true) :
    allHeavy w k m b = true := by
  induction d generalizing b with
  | zero =>
    apply decide_eq_true
    exact (of_decide_eq_true h : k ≤ dilate w b % 1023) |>.trans <| by
      rw [show dilate w b % 1023 = lowCount w b % 1023 from dilate_modEq w b, packedWeight_eq]
      exact Nat.mod_le _ _
  | succ d ih =>
    apply Bool.and_eq_true_iff.mpr
    have hh := Bool.and_eq_true_iff.mp h
    refine ⟨ih _ _ hh.1, ih _ _ ?_⟩
    simpa only [dilate_xor] using hh.2

end LightsOutBridge

end

section

namespace LightsOutBridge
open OMA.S_oeis_a353071

/- Minimum press count for the solvable board produced by `a`, as it appears
inside the supremum defining the project's `worstCost`. -/
noncomputable def witnessCost {n : ℕ} (a : Board n) : ℕ :=
  sInf {k : ℕ | ∃ b : Board n, (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a ∧ weight b = k}

theorem witnessCost_eq_of_all_translates {n k : ℕ} (a : Board n) (ha : weight a = k)
    (hq : ∀ q : Board n, Quiet q → k ≤ weight (a + q)) : witnessCost a = k := by
  have hmem : k ∈ {v : ℕ | ∃ b : Board n,
      (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a ∧ weight b = v} :=
    ⟨a, rfl, ha⟩
  apply le_antisymm (csInf_le (OrderBot.bddBelow _) hmem)
  apply le_csInf ⟨k, hmem⟩
  rintro _ ⟨b, hb, rfl⟩
  simpa only [add_sub_cancel] using hq (b-a) (quiet_iff_same.mpr hb)

theorem witnessCost_eq_of_packed {n d k : ℕ} (masks : Fin d → ℕ) (b : ℕ)
    (complete : ∀ q : Board n, Quiet q → ∃ x, q = combine (generator masks) x)
    (h : allHeavy (n*n) k masks b = true) (hw : packedWeight (n*n) b = k) :
    witnessCost (maskBoard b : Board n) = k := by
  apply witnessCost_eq_of_all_translates _ ((weight_of_mask b).trans hw)
  intro q hq
  obtain ⟨x, rfl⟩ := complete q hq
  exact allHeavy_sound masks b h x

end LightsOutBridge

end

section

/- Complete dual certificate for the quiet space of the 4 × 4 Lights Out board.
Mask index is column + 4 × row. Every XOR is checked by the Lean kernel. -/

namespace LightsOutBridge.Kernel4

open OMA.S_oeis_a353071


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anchorTable : Array ℕ := #[0x0, 0x1, 0x2, 0x3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masksTable : Array ℕ := #[0xe531, 0xb872, 0xd1e4, 0x7ac8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dualTable : Array ℕ := #[0x5310, 0x8720, 0x1e40, 0xac80, 0x3100, 0x7200, 0xe400, 0xc800, 0x1000, 0x2000, 0x4000, 0x8000, 0x0, 0x0, 0x0, 0x0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anchors (j : Fin 4) : Cell 4 :=
  let k := anchorTable[j.val]!
  (Fin.ofNat 4 (k / 4), Fin.ofNat 4 k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masks (j : Fin 4) : ℕ := masksTable[j.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dual (c : Cell 4) : ℕ := dualTable[cellId c]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quiet_generators (j : Fin 4) : Quiet (generator (n := 4) masks j) := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide : ∀ t : Fin 4, ∀ c : Cell 4,
    ∑ x ∈ neighbors c, generator masks t x = 0) j c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dual_correct : ∀ c : Cell 4, xorFold (neighbors c) dual = targetColumn anchors masks c := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete (q : Board 4) :
    Quiet q ↔ ∃ x : Fin 4 → ZMod 2, q = combine (generator masks) x :=
  quiet_iff_span anchors masks dual dual_correct quiet_generators q

end LightsOutBridge.Kernel4

end

section

namespace LightsOutBridge.Lower4

open OMA.S_oeis_a353071


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def witness : ℕ := 0x4978

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lamps : ℕ := 0x7cbb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem produces : (toggleMatrix 4).mulVec (maskBoard witness) = maskBoard lamps := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide +kernel : ∀ i : Cell 4,
    ∑ j ∈ neighbors i, maskBoard witness j = maskBoard lamps i) c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def paddedTable : Array ℕ := #[0x40100400000010000100000004010000000001, 0x40000401004000000000001004010000000400, 0x40100001000000000100401004000000100000, 0x100401004000040000401000000040000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def paddedMasks (i : Fin 4) : ℕ := paddedTable[i.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem heavy : allHeavy (4*4) 7 Kernel4.masks witness = true := by
  apply heavy_of_residues
  have hm : (fun i => dilate (4*4) (Kernel4.masks i)) = paddedMasks := by
    funext i
    exact (by decide +kernel : ∀ j : Fin 4, dilate (4*4) (Kernel4.masks j) = paddedMasks j) i
  rw [hm, show dilate (4*4) witness = 0x100000004000000100001004010040000000 from by decide +kernel]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : 7 ≤ worstCost 4 :=
  lower_of_packed_witness Kernel4.masks witness (fun q => (Kernel4.complete q).mp) heavy

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minimum : witnessCost (maskBoard witness : Board 4) = 7 :=
  witnessCost_eq_of_packed Kernel4.masks witness (fun q => (Kernel4.complete q).mp)
    heavy (by decide +kernel)


end LightsOutBridge.Lower4

end

section

/- Complete dual certificate for the quiet space of the 9 × 9 Lights Out board.
Mask index is column + 9 × row. Every XOR is checked by the Lean kernel. -/

namespace LightsOutBridge.Kernel9

open OMA.S_oeis_a353071


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anchorTable : Array ℕ := #[0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masksTable : Array ℕ := #[0x101c1d15dc00775170701, 0xa8d6228ee280d8200e02, 0x50685076446ad471d04, 0x8aed82b80aa358883808, 0x154ab016b7451b4137110, 0xa2dba800eaad6220e020, 0x4171c56ac44dc142c140, 0x2a35a8bb828d80838080]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dualTable : Array ℕ := #[0xed288d8200e0280c0200, 0x1ac451dc501b0401c0400, 0x1638038ca835088380800, 0x1db05701546b110701000, 0x293fa5f1ac6525e32100, 0x1b75001d55ac441c04000, 0x18d00e38a958883808000, 0x6b5177051b0107010000, 0x17f3d73190f0d03010100, 0x40ac411ac1571d070100, 0x8a3b8a03608038080000, 0x111c6d01da01775130100, 0x1b576f966327e5230100, 0x111c1d55ac441c0400000, 0xb1b4efae898485830100, 0x10705030100004030100, 0xb3594f2d030907030100, 0x1146c041c140c04000000, 0x27bf469ba1370d030100, 0x771406c1007010000000, 0xe32a0d4220e020000000, 0x1c0551ac441c040000000, 0x1921df093828785030100, 0x7556b11070100000000, 0x19f9d13390f0505030100, 0x1dc146c041c0400000000, 0xd8083828180800000000, 0x10070140601000000000, 0x39bac71be12705030100, 0x45adc15ac14705030100, 0xaa358883808000000000, 0x144dc541c000705030100, 0xbb616715030705030100, 0x54ac441c040000000000, 0x28d80838080000000000, 0x10705030100000000000, 0xe0280c0200000000000, 0x1b0401c0400000000000, 0x35088380800000000000, 0x6b110701000000000000, 0xc7954b19010705030100, 0x1ac441c04000000000000, 0x158883808000000000000, 0x1b0107010000000000000, 0xe0a06020000000000000, 0x5018040000000000000, 0x19b4c59b010705030100, 0xb0441b010705030100, 0x33b9471b010705030100, 0x441c0400000000000000, 0x88380800000000000000, 0x110701000000000000000, 0x20e02000000000000000, 0x140c04000000000000000, 0x12b7c51b010705030100, 0x7010000000000000000, 0x1fb5451b010705030100, 0x1c040000000000000000, 0x38080000000000000000, 0x70100000000000000000, 0xe0200000000000000000, 0x1c0400000000000000000, 0x180800000000000000000, 0x10b7451b010705030100, 0x13b7451b010705030100, 0x4000000000000000000, 0x8000000000000000000, 0x10000000000000000000, 0x20000000000000000000, 0x40000000000000000000, 0x80000000000000000000, 0x100000000000000000000, 0x11b7451b010705030100, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anchors (j : Fin 8) : Cell 9 :=
  let k := anchorTable[j.val]!
  (Fin.ofNat 9 (k / 9), Fin.ofNat 9 k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masks (j : Fin 8) : ℕ := masksTable[j.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dual (c : Cell 9) : ℕ := dualTable[cellId c]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quiet_generators (j : Fin 8) : Quiet (generator (n := 9) masks j) := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide : ∀ t : Fin 8, ∀ c : Cell 9,
    ∑ x ∈ neighbors c, generator masks t x = 0) j c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dual_correct : ∀ c : Cell 9, xorFold (neighbors c) dual = targetColumn anchors masks c := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete (q : Board 9) :
    Quiet q ↔ ∃ x : Fin 8 → ZMod 2, q = combine (generator masks) x :=
  quiet_iff_span anchors masks dual dual_correct quiet_generators q

end LightsOutBridge.Kernel9

end

section

namespace LightsOutBridge.Lower9

open OMA.S_oeis_a353071


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def witness : ℕ := 0x4214a8a061f1d557ed39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lamps : ℕ := 0xce47a7673178ca651a21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem produces : (toggleMatrix 9).mulVec (maskBoard witness) = maskBoard lamps := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide +kernel : ∀ i : Cell 9,
    ∑ j ∈ neighbors i, maskBoard witness j = maskBoard lamps i) c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def paddedTable : Array ℕ := #[0x100000000000000000001004010000000000000010040100001000000000100001000010040100001004010000000000000000000000000000010040100001004010000100001000000000100001004010000000000000010040100000000000000000001, 0x400004000040000000004010000100001004000000000400000000040000400000000040100400004010040000000004000040000000000000000000401000010040000000000000040000000000000000000000004010040000000000000000000400, 0x100001000000000000001004000040000000000010000100000000000000100401000010040000001000000000100000000010040000400004000040100001000010000000001004010000000001004010000100000000000000100000, 0x400000000040000400004010040000401000010040000000000000040000400004010040000000000000000000400004000040000400000000040100001000010040000000004000000000400000000000000401004000000000000000000040000000, 0x100001000010000100000004000040000400004010000000000000000000100001004000040000401000010040100001000000000100001000000000100400004010000100000000000000100000004010000100401000000000100000000010000000000, 0x400004000000000400004010000100400004010040000400004000000000000000000000000000004010040000400004000040000400004010000100001004000000000400000000040000000000000040100400000000000000000004000000000000, 0x1000000000000001000010040100000000010040100000000010000100001004000040000400004010000000001000000000100000004010000100401000000000000001000010000000000004000040100000000000000100001000000000000000, 0x4000040000400000000040100001000010040000400004000000000400004010040000401004000000000000004000040000000004010000100400000000000000000004000000000000004010040000000000000000000400000000000000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def paddedMasks (i : Fin 8) : ℕ := paddedTable[i.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem heavy : allHeavy (9*9) 37 Kernel9.masks witness = true := by
  apply heavy_of_residues
  have hm : (fun i => dilate (9*9) (Kernel9.masks i)) = paddedMasks := by
    funext i
    exact (by decide +kernel : ∀ j : Fin 8, dilate (9*9) (Kernel9.masks j) = paddedMasks j) i
  rw [hm, show dilate (9*9) witness = 0x1000000000000400000000000100001000000040000400004000000000400004000000000000000010040000000000010040100401000000000100401000010000100001000010000100001004010040100400004010000100000004010040000001 from by decide +kernel]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : 37 ≤ worstCost 9 :=
  lower_of_packed_witness Kernel9.masks witness (fun q => (Kernel9.complete q).mp) heavy

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minimum : witnessCost (maskBoard witness : Board 9) = 37 :=
  witnessCost_eq_of_packed Kernel9.masks witness (fun q => (Kernel9.complete q).mp)
    heavy (by decide +kernel)


end LightsOutBridge.Lower9

end

section

/- Complete dual certificate for the quiet space of the 16 × 16 Lights Out board.
Mask index is column + 16 × row. Every XOR is checked by the Lean kernel. -/

namespace LightsOutBridge.Kernel16

open OMA.S_oeis_a353071


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anchorTable : Array ℕ := #[0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masksTable : Array ℕ := #[0xd8380454d6ee1411e0d545040d5b5444dbb555410ed64150ed8e0105ee034401, 0xdc6c0a82c6ab222ab1c0a88a1c1b82aadab080221ac7a208addb0288ab07aa02, 0xed6141138ed4150dbb540553b601045038d1514363b5444e0d50551ed8e4504, 0xb1c08aa06b7002886dac82aaab072a20c0770a82dab0080ac6ab20a2b71ca208, 0x35b64401dbb54504363b045438ed5115e3580551ee0340550ed65444d8385010, 0xc07720a2b1c0aa021ac78828c6aba080776b028871b7a88adc6ca2086b702a20, 0xd5631514e0d544010ed65010d6ee4055363b010535b64504d83841503b601140, 0x776ba208c07782aa06dc8aa0dc6c80221c1baa02b71c28a8dab02a20b1c0a080]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dualTable : Array ℕ := #[0x1540e360415000384104e3b61405d5bb0015d58e1440e36e404503834501ee00, 0x2020b770a208006ca28ab6b72208c1ab0020c1db22a0b76ba0a806c7a882ab00, 0x4260fe903e98a274893e7da931113612702e9e779d8c76253cf12d4e5d84e500, 0x82a01db0aaa8b71c2802db1b28a2b6aca8001aac8aa2c01baa826adc20881b00, 0x100e3805440356011500e380404003604450edb104536365104edb81110d600, 0x8020ab702808c76c020ac07722a8b6dba2a80077a20ab76c2008c7700a20dc00, 0x314b6a78bafff806cef6cc67fc6cb6e57c310cae6f948bd8b6100ae0ac40a800, 0x8a08c01caa226b6b222a1c00082a006b08a21ddc20286db0a020ddc0a8807000, 0x104400ee11013b6d4100d8ed4441360e05543b585510eee01140d5800500d800, 0xa2a2c1b780a0000780aac1aca288777000a076c0a080c7008a001c00a000ac00, 0x744a69fbfaba1b68dab619e9fc79635e6834ef182e908be0f740e980b9007e00, 0x8ac1ca2221b6b822adc00882a006b88a2dddc80281db0a820b1c02280c700, 0x335c5c52f98a2a1992b45497454e39f213a904cd9c896f029a0f8c05c803300, 0x886ddc8002addb2082dc1c2aa8b6b0aa201dc08280db0082001c00a800b000, 0x26128936f9daffac86e937f3450d5a7206aa52c9d884d706ca0cec058800b00, 0x20a001b022a077008021b77282077078aaaadac2a88c77000a0c6c02880ab00, 0xed58504435b61445035b10053b564054db804114383615550d63044103800100, 0xab6ca0021b6b800adb7080221b07a0a8aaab0a00b1ab802871c72a821b000a00, 0xee3640410ed55454d803505000db5150db83501403b55511d60e440438001000, 0x70008a00ab002280ddc02a20b6b0aaa81c1c8082dddb880201dc8a88db008a00, 0x363611410d5500140d63110036e35154edb51151d6ee0114d5581450e3804100, 0x701c022a7777a008c76b8a001c6ba088adb7008aac6ca2081b708220dc008800, 0xee001400d8001000e000400000004000e0001000d8001400ee00510035801500, 0xdc6c0882c1ab2aaaab00822a6c6b00a26ddc8028adb02020ddc02880b000a000, 0x38ee01453b835001e3800541eee341150d565044d5b844503b6014400d800500, 0xc6aca8a26b1b20021b1c00a81ab022206dc0a280db00a2006c0020001c000800, 0xd6e00450d8380004d8360445d6db1445e03644040e385150d56044403b801100, 0x777700227700a2a2c1b780a0000780aac1aca288777000a076c0a080c7008200, 0x3b504050db814113b834555d6d6554403b85050db60504003805500d6005400, 0x1dc808ac007a08071c70a2a6aac8088ab7028a0c6c00080c7002a00ac00a800, 0xe34554edb50551e0ee541436d8141000e0154035805100ee001400d8005000, 0x6b28886db7a88ac06c88081c70a2a0aac00880b7008a006c00080070002000, 0x537413266f8d9477992f739134543547713e9e9a9ddd76133ce12d405d80e500, 0x882207778200c077a2a276c002827007aa88dadba88877070a026c008800b000, 0x773a94d3802654aa578d87fb9c7d6d421d1a44e1f2492b1e9ae4c940a5807500, 0x2aa0c6b00228c1dc20a2b06ba82a1c00822adb6b82221c1ca808b0002000c000, 0x372a7aeb8562b7fc0698bf18983c5b42585b9f82b71c1d289ef0f140f5809500, 0x280aac1b8a2a777028021b770820070702aa01ac008800700020000000000000, 0x733b74d0d42362a4429d844d8c6c56cf5c5a9c0cb6481df09ea0f140f5809500, 0x808adddb880a01c08aaadb6b8aa201dc8828ddb080201dc0a880b0002000c000, 0x326aa18b803261c4129c5f2edc795599081e49b4f61828909be0c940a5807500, 0x8a006c0008007000a000c000800000008000c000a000700008006c008800b000, 0x1371c52b3e9999ccd82b9da43015d591246eab148cd8781038e02d405d80e500, 0xa22aac6b00a2addca0281db08820c1c0aa806b0022001c000800000000000000, 0x762b41689527b49212d88a96c829b6f9485e4a34b318c6909be02740f1804d00, 0x202ac07a0081c1b8a28c777a00a776c02087070aaa0dac0a88077002a001c00, 0x335c5c52f98a2a1992b45497454e39f213a904cd9c896f029a0f8c01c80d300, 0x2826dc78228aaab2880c76b0288c1b7208ab06ca8081c7082a0dac00080db00, 0x360e4415d83b404538d615540d800514003605550d6314413b804500d6005400, 0x700208076c080a0b7700288b1ac88aa6c070aa076b7aa22ddc0a2806b002a00, 0x3b8e15550edb01550d8e1100360e5015ee3b1545db561514eee0514035801500, 0x1ab0a288ac6c000aac77a2a81adb80a8db77808a1aaca228adc00280ab00aa00, 0x3b6010100350144035b05040ed51111356e5414e3580050e380550036001400, 0x1c07a00aac1c0220ab6caa22001baa02ab1c02a8adb0a2a01b008200dc008800, 0x35bb11100e030414003504510eee101436d85010eee01440d8001000e0004000, 0x1db700021db0280a71ab8222b6dc0228b1b088206dc008807000a000c0008000, 0xe11153bbb4005dbb64104383815500d600440038001000000000000000000, 0x6db7a002ddb0a80a71ab022276dca228c1b0802001c08280c700aa006c002800, 0xedbb0110ee03441400354451eeee0014eed8441000e04540ed800100ee004400, 0xb007280adc1c2220ab6c8a22701b2202071c28a86ab0a220ddc0a2806b002a00, 0xd5b6450138351144035b150436d55511e36e0114e0d8501038e015400d800500, 0x76c0a820dab0aaa8701c028276dba282c01c82a806b08a20ddc0a2806b002a00, 0x3564151e00d1140db6d1141e00e415403584510eee00140ed800100ee004400, 0x1dc808ac007a08071c70a2a6aac8088ab7028a0c6c00080c700aa006c002800, 0x627a77b3c17654921689644d8878b8f91d0f916fe609c870daa0cac0e0809b00, 0x82a276b7222001c7208a701c88a0adac2882c06b080adc7002a0dac00080db00, 0x5104038e5451d555410436db010435554451db8e45043600040038005000e000, 0x828706ca0aac1c7820006c78a2addac82081ab0a080ab7008a0b6c088806b00, 0x322b79688527b49202d8b2968c2960f91d5e49b4e3581df0cba024c0b480a300, 0x2001c00280070008000b0000800ac00aa000700a080b6c02080c7000a00dc00, 0x4730c5c86b8c4c9a986fa81c3445eef1702e469498d8a3902de0c3400980dd00, 0xa888dddca0026ddb20821c1c0aa806b0022001c0008000000000000000000000, 0x4264109e7b89a1c1c92a9e2a2441e0c9757e45f49998a3902de0c3400980dd00, 0xa02dc070008dc1b0a28c777200ab76ca2080070a2a0b6c02080c7000a00dc00, 0x237a4c33d13657f202d951f5d83c55af0c1a478ce7481df0cba024c0b480a300, 0x2a20c0700a88daac082ac6c72000b6c7a02a06aca888ab7008a0b6c088806b00, 0x655a8443abbe2d5ecaf31732f83c63686c30e1203fc0be80b3003200fc004800, 0xa2220077a280b6b72202c1b0000ac1ab2222b6dca22801b08020c1c0a2807700, 0x777fac3ed522b9c9439d5ca0882d80c1490e7f54f7581d109ee0f140f5809500, 0x8ac1ca2221b6b822adc00882a006b88a2dddc80281db0282071c08280b700, 0xd6d645113b6d15100ed501050d58104135bb5451e3600040e380550036001400, 0xb6dc220ac1c700a0c0772002b070a8aa1ddb802addb0882001c08a80db008a00, 0xe0001000d8001400ee0051003580154000e0141036d85410e0e00540ed804500, 0x71b7a802ddb0a00a6dab20221ddc08a8007008001c7022a06ac0a880c7008200, 0x3bb514050db804110383015500d6004400380010000000000000000000000000, 0x6b1c00aa6ab78a28b1db00a8b077880a6c6c0a8876b0aa20ddc0a2806b002a00, 0xd8031504ed8d555538d8005138035455eed61044d6380150d5601440e3804100, 0xb06b0888adb7a88a006ca808ac700aa0b6c08a806c0008007000a000c0008000, 0xe0e00050e03850043836044536db4445d8364004383815500d60044003800100, 0x6ab20a877078222b0700a8aaaaba0221adc8228ddb0882001c08a80db008a00, 0xeee3515435b5155100ee141436d85410e0e00540ed8041000e005400d8005000, 0xdc07200aac1c82206b6c0a22701ba202c71c88a81ab0a220adc00280ab00aa00, 0x38ee01453b835001e3800541eee341150d565044d5b8545003605040db805100, 0xc6c7802a06ac8888db7088a006c08080c700aa006c0008007000a000c0008000, 0xd6034104358d055538d85051e0030055e0d651443bb84050db6040403b801100, 0x76ab80a8b7070222b0708a8a6aab00226adc8a28b1b0802071c02a801b000a00, 0x27010a83bdc4122d82b454a35500012356f4514d8d8401038e015400d800500, 0x2a801ac008a00770028001b0008000700020000000000000000000000000000, 0x766f9986902661ff02d867fb99288017591a47b4b218c8908fe01f40a180ad00, 0xa22adc6ba8a271dc022876b0a2a0c00082a006b08a20ddc082801b00a200ac00, 0x1335c5c53f989aa1dd2b93492154e01f717a4b2c898895707ca02ec018800b00, 0x8aaa1daba282ab6c0a80b1ac80a2701b28821ddc00281db0282071c08280b700, 0x4444d8ee41013b6d110000ed1041380e4454d6d8541000e05540d58041003600, 0x2000c0000000c0002000b000a8001c008200db0082001c00a800b0002000c000, 0x144438ee4101db6d410038ed14410e0e01540d58111036e05140ed801100d600, 0x2aaadaba2821b6c8280ddac8aa2071b8002c71ca8a86ab022201dc00a800700, 0x17351dc53f9842a1d92b45493454039f313a484cc9c876f069a0f8c01c80d300, 0x202ab06ba8a21ddc8028ddb0882001c08a80db0082001c00a800b0002000c000, 0x477425263a8d77f7996f90f1600400ff617a93cc8cc840f06da0c0c04c803300, 0x8a08c01caa226b6b222a1c00082a006b08a21ddc00281db0282071c08280b700, 0x1110edb85104363610450edb0445003604040e385150d56044403b8015000e00, 0xa0a06db020a81c1c0a8206db0282001c02a806b08a20ddc082801b00a200ac00, 0xd60e5415003b5445d6d644543800105400d611443bb84050db6040403b801100, 0xc06baa886ab7200a1aac02a81c0028a871ac8288b77000a0b6c0808077002200, 0x36ed5441e00e0454eed840500e005550db5855100ee04140ed800100ee004400, 0xb6c7282adaac2a88b070a2200700a8a0aab00220adc0a2801b008200dc008800, 0x100038004400d600550003805040db60504003805500d600440038001000, 0xb6c7002ab6ac8088777022a001c0200071c08a80ab002200dc002800b000a000, 0x36ed10410e0e05540358011000e0004000000000000000000000000000000000, 0xc06b2888adb7888a706c2008007020a071c08a80ab002200dc002800b000a000, 0xd60e551503bb5005dbb6510400385150db60504003805500d600440038001000, 0x770a828ab1c0082aadbaa82001caaa8aab00220adc0a2801b008200dc008800, 0xdb565151000d5140db6d5141000e5154db5855100ee04140ed800100ee004400, 0xac6ca88201abaaaaab00022aac6ba0a21ddc8028ddb0882001c08a80db008a00, 0xd5b85414038e5141d8ed54000eed4041ee0e1554db581510eee0514035801500, 0x1aab88a8c707a22270700a8a6aab8022aadc0a28b1b0802071c02a801b000a00, 0xedbb0110ee03441400354451eeee0014eed80410e0e05540358011000e000400, 0xc71b00a0c6ab2808aab7828a6c6c00086c7002a06ac08880b7000a00ac00a800, 0x1415ee355150356d145103b6115038ee4414d6d8541000e05540d58041003600, 0x2220ab708a08706c228a06b72a086dabaa22c6dc822801b08020c1c0a2807700, 0x362e4f65c0336f2946dc87238c28554f595a920ca6482bf0cfa01cc0e4804300, 0x2200b000aa001b008a80c1c0a8206db0282001c02a806b00a200dc00a8007000, 0x1335fdc56b9874a1cc2b46c9241438ff717a93cc8cc840f06da0c0c04c803300, 0xa801dc022206ab0a8a8c71c8202001b8202c71ca8a86ab022201dc00a800700, 0x405e00d5414363b15440355111138ee4414d6d8541000e05540d58041003600, 0x88addca0021ddb8882c01ca8a86db0282001c02a806b00a200dc00a8007000, 0x551ed5b441103604001e3631415d5560044d5b81450e360404003804500ee00, 0x88201c70a281aab2880776b8a88adb7288ac06c0808dc7002a0dac00080db00, 0x677f4c3e9522b9c9039dbca0982d58c1590e9f54b7581d109ee0f140f5809500, 0x82a81dacaa8ab77728a8dadb2aa8b077aa0a1b6c8a08c070aaa06ac020801b00, 0x240b5118ffaf2e3e9af2cc51a829603e28740c983b905de0f3403180b900a600, 0xa8a01db080a8dc1c8a8206db8282c01c82a806b08a20ddc082801b00a200ac00, 0x211b64a0beabf808cab7c28aec6c80086c7002a06ac08880b7000a00ac00a800, 0x8a006c0008007000a000c0008000000000000000000000000000000000000000, 0xe03b1150db631144e00d415503584510eee00140ed8041000e005400d8005000, 0xc070a0a871dc0a226aab808aab7028a0c6c00080c7002a00ac00880070002000, 0xe3005400350011000e00040000000000000000000000000000000000000000, 0xb1dc2a8adb072a00b007a20a071ca8a8aab00220adc0a2801b008200dc008800, 0x3bb54005dbb84111380315150db60504003805500d6014403b804500d6005400, 0xab770022ab00a8a206b7a020b6c7202ac6ac0888db7008a0c6c02080b700a200, 0x38e04050d8384404363605453b5b5545ee361004d6380150d5601440e3804100, 0xc1b788021db0a00aadab0022addca0281db08820c1c0aa806b0022001c000800, 0xdb551455ed8054153bb50510360d4501db8e44543558011036e04140d5805500, 0x6ddc088a7007a080c1c7822a06ac8888db7088a006c08080c700aa006c002800, 0x36030104358d4555d8d840513803105500d611443bb84050db6040403b801100, 0x6db0a808c1ac8a2a1ac7a800b6c7202ac6ac0888db7008a0c6c02080b700a200, 0xdbbb0510d6031414e03544510eee4014eed80410e0e05540358011000e000400, 0xb71ba0a006aba808aab7028aac6c80086c7002a06ac08880b7000a00ac00a800, 0xee001400d8001000e00040000000000000000000000000000000000000000000, 0x6c0008007000a000c00080000000000000000000000000000000000000000000, 0x345e5fcdfbef2e0b9ef7c269b979555e6c34d7187e906be0f7400980e9004600, 0x2881adc20826b1ba822c76c8222001b8202c71ca8a86ab022201dc00a800700, 0x4761c5136add4f1a9c7ea5a72040d547352a90accc88a37078a016c04880eb00, 0xa88adadbaa8a7000028a76dba282c01c82a806b08a20ddc082801b00a200ac00, 0x322b9768c027b712429851f69869b5791d5e9c34f718fe908be02740f1804d00, 0xa2a21db78aa0c707a02a776c02087070aaa0dac0a88077000a006c008800b000, 0x5625287d3a9c7a97886ea6123111eda9713e46749898a3902de0c3400980dd00, 0x228a71db880aadc028aac06b08a2dddc0028ddb00820c1c02a80ab0082006c00, 0x726f7986c42657ff17d8647b8868b8f71d0a916ce608c870daa0cac0e0809b00, 0x88081c1ca222ab6b0a2ab000802a706b28a21ddc00281db0282071c08280b700, 0x5110edb81104d6360045d6db1445e03644040e385150d56044403b8015000e00, 0x2a0b1b088a86c1c0a8276dba282c01c82a806b08a20ddc082801b00a200ac00, 0x251b5ca0eeab1808cab7228aac6c80086c7002a06ac08880b7000a00ac00a800, 0x2a00ac0088007000200000000000000000000000000000000000000000000000, 0x1400d8001000e000400000000000000000000000000000000000000000000000, 0x8007000a000c000800000000000000000000000000000000000000000000000, 0xd6ed5441000e5454d6d844513803105500d611443bb84050db6040403b801100, 0xb1c720aac06c0028c000202ab06ba8a21ddc8028ddb0882001c08a80db008a00, 0xed800540e0e0541036d8141000e0154035805100ee001400d8001000e0004000, 0x6c1ca22adb77a2086c6b20881db7088a006c08081c7022a06ac0a880c7008200, 0x3b610013bb54104d83b454435550011356e4514d8d8401038e015400d800500, 0x6ddba280db1ba2206c6b20881db7088a006c08081c7022a06ac0a880c7008200, 0xeeed0441e00e545436d8141000e0154035805100ee001400d8001000e0004000, 0xc777a8226b0020a21ab702a01c0728aa71ac8288b77000a0b6c0808077002200, 0x3b80014038e05410eed100036ed5041ee0e1554db581510eee0514035801500, 0xc6ab80a807078a22dc70828a1aaba022aadc0a28b1b0802071c02a801b000a00, 0xedbb41100e035414d83554510eee4014eed80410e0e05540358011000e000400, 0x1b1ba8a0b6ab2808dab7228aac6c80086c7002a06ac08880b7000a00ac00a800, 0xd600440038001000000000000000000000000000000000000000000000000000, 0xac00880070002000000000000000000000000000000000000000000000000000, 0xd8001000e0004000000000000000000000000000000000000000000000000000, 0x7000a000c0008000000000000000000000000000000000000000000000000000, 0x53742b263b8d7a77882ea6123111eda9713e46749898a3902de0c3400980dd00, 0x88226b7700006b778820b7070aaaadacaa880770a0a0b6c02080c7000a00dc00, 0x773a42d39126b92a06c9b1158d7c602f1d1a498ce3481df0cba024c0b480a300, 0x2aa06db0aaa8c71c800a07078a80ddc7822a1aaca088ab7008a0b6c088806b00, 0x305a87c3fbfef63e9ab314b2ad3cb5682830d9202fc0be80b3003200fc004800, 0x2222ab778a007077228206b02a0a6dabaa22c6dc822801b08020c1c0a2807700, 0x1264269e6a89ac41c82a902a3041d8c9357e9df4dd98959029e0fb4059803d00, 0x8a8ddac008adc770aa8c6db22a8b077aa0a1b6c8a08c070aaa06ac020801b00, 0x700b5118abaff83edef2f451b829603e28740c983b905de0f3403180b900a600, 0xa0a0ddb0a8a8701c028276dba282c01c82a806b08a20ddc082801b00a200ac00, 0x611b84a0aeab2008dab7228aac6c80086c7002a06ac08880b7000a00ac00a800, 0x22001c0008000000000000000000000000000000000000000000000000000000, 0x4400380010000000000000000000000000000000000000000000000000000000, 0x8800700020000000000000000000000000000000000000000000000000000000, 0x1000e00040000000000000000000000000000000000000000000000000000000, 0xa000c00080000000000000000000000000000000000000000000000000000000, 0xdbb14103b834555d6d6554403b85050db60504003805500d600440038001000, 0x1dab22286ac7a800c6c7802a06ac8888db7088a006c08080c700aa006c002800, 0x38384154db6e4155383b15050db60504003805500d6014403b804500d6005400, 0x1dc0a8a1b072a08701b8228b777000ab76c820870702aa01ac0088007000200, 0x3b6e5105e0e30041e000504138e3051535564044d5b8545003605040db805100, 0x6dc7a8aac06c88081c70a2a0aac00880b7008a006c0008007000a000c0008000, 0xd6035404000d5455d6d844513803105500d611443bb84050db6040403b801100, 0xadb00208aaaca82a06c7a000b6c7202ac6ac0888db7008a0c6c02080b700a200, 0xdbbb511000035014d83554510eee4014eed80410e0e05540358011000e000400, 0x771b88a0aaab2008dab7228aac6c80086c7002a06ac08880b7000a00ac00a800, 0xe00040000000000000000000000000000000000000000000000000000000000, 0x1c00080000000000000000000000000000000000000000000000000000000000, 0x3800100000000000000000000000000000000000000000000000000000000000, 0x7000200000000000000000000000000000000000000000000000000000000000, 0xe000400000000000000000000000000000000000000000000000000000000000, 0xc000800000000000000000000000000000000000000000000000000000000000, 0x43641d1e6ac89722983f737c34053571712e9e949dd876103ce02d405d80e500, 0xa00a1c1b8a28c777a00a776c02087070aaa0dac0a88077000a006c008800b000, 0x53752b253b8c7a77882ea6123111eda9713e46749898a3902de0c3400980dd00, 0x282a776b8a2aac00282ac06b08a2dddc0028ddb00820c1c02a80ab0082006c00, 0x672f74e6c066547f16d8647b8868b8f71d0a916ce608c870daa0cac0e0809b00, 0xa28806dcaaa2ac6b082ab000802a706b28a21ddc00281db0282071c08280b700, 0x410d8380004d8360445d6db1445e03644040e385150d56044403b8015000e00, 0xa8a0dab0aaa8701c028276dba282c01c82a806b08a20ddc082801b00a200ac00, 0x711b8aa0aaab2008dab7228aac6c80086c7002a06ac08880b7000a00ac00a800, 0x200000000000000000000000000000000000000000000000000000000000000, 0x400000000000000000000000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000000000000000000000, 0x1000000000000000000000000000000000000000000000000000000000000000, 0x2000000000000000000000000000000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000000000000000000000, 0xeed51514db631500eee3515435b5155100ee141436d85410e0e00540ed804500, 0xadb0080ab1ab822276dc222801b0202071c08a80ab002200dc002800b000a000, 0xe36d0105e0e0505538350410360d4501db8e44543558011036e04140d5805500, 0x1dac222a6ac7a800c6c7802a06ac8888db7088a006c08080c700aa006c002800, 0xd6e35444000d5455d6d844513803105500d611443bb84050db6040403b801100, 0xac700288aaaca82a06c7a000b6c7202ac6ac0888db7008a0c6c02080b700a200, 0xd83b501000035014d83554510eee4014eed80410e0e05540358011000e000400, 0x701b8aa0aaab2008dab7228aac6c80086c7002a06ac08880b7000a00ac00a800, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anchors (j : Fin 8) : Cell 16 :=
  let k := anchorTable[j.val]!
  (Fin.ofNat 16 (k / 16), Fin.ofNat 16 k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masks (j : Fin 8) : ℕ := masksTable[j.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dual (c : Cell 16) : ℕ := dualTable[cellId c]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quiet_generators (j : Fin 8) : Quiet (generator (n := 16) masks j) := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide : ∀ t : Fin 8, ∀ c : Cell 16,
    ∑ x ∈ neighbors c, generator masks t x = 0) j c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dual_correct : ∀ c : Cell 16, xorFold (neighbors c) dual = targetColumn anchors masks c := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete (q : Board 16) :
    Quiet q ↔ ∃ x : Fin 8 → ZMod 2, q = combine (generator masks) x :=
  quiet_iff_span anchors masks dual dual_correct quiet_generators q

end LightsOutBridge.Kernel16

end

section

namespace LightsOutBridge.Lower16

open OMA.S_oeis_a353071


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def witness : ℕ := 0x2000000001200326cc660f99dc993edbffbfffffebffdffffffff

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lamps : ℕ := 0x20007000212000d6c9be2e261799a2a5e727263bf3bff9ff83ffc8001

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem produces : (toggleMatrix 16).mulVec (maskBoard witness) = maskBoard lamps := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide +kernel : ∀ i : Cell 16,
    ∑ j ∈ neighbors i, maskBoard witness j = maskBoard lamps i) c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def paddedTable : Array ℕ := #[0x40100001004000000000000004010040000000000000000000001000000000100001000010000000401000010000100400004010040000401004000000000001000010000000000000010000000001004010040000000000000040100001000010000100001000000000100001000000000000001000000000000000004010000100001000010040000401000010000100001000000000100000000010000000401000010040000401004000040100001000010000100001000010000100001000000000000001000000000000401004000040100001000010040000001000000000000001000010000100000000000040100400004010000100400000000040100400000000000000000000010000000000000010000100401004000040100400000000000000000004010000100000000010000000000000000000000001, 0x40100001004010000000001004000040100000000000000000400004000040000000000000040000401000000000100400004000040000400004010000000400000000040000000004000040000400004000040100000000010040100000000000000000400004000040000000004000000000400004000000000001004010000000000000010040000401004000000000000004000040000400004000040000401000010040000400004000040100000000000040000000000000000000000004000000000400000000000100400004000040100000000010040100400004000000000400000000000000400000000040000400004010000100401000010040000401000000000000000004000040000000004000000000400004000040000401000000000000001004010040000400004000040000000000000000000400, 0x4010040000401000010000100400000000000100001000000000000001000000000100000004010040000000004010040000401000010000100000000000000100001000010000000000004010000100400004010040000401000010000100001000000000000000000010000100001000010000000401004000040100001004000000000000000000000100000000000000100000000010000100000000000000000401004000000000401000010000000001000010000100000000010000100000000000040100001004000000000401004000040100001000010000100000000010000000001000000040100400000000000000401000010000100001000000000000001000010000100001000000000100401004000040100001004000000000401004000000100000000010000100000000000000100000, 0x40000401000000000100401000000000000000004000000000400004000040000400000000000000001004000040000401000010040100000000000000000000000000040000400000000040000000000010040000401000010040000400004010000000400000000000000400004000040000400004000040000400004000040100000000000000100401000000040000400004000000000400000000000000401000000000000000000010040100001004010000000000004000040000400000000000000400004010000100400004000040000401000000000000000000000040000000000000000000400004000040100000000010040000400004000040000401000000040000000000000040000400000000040000400004010000100401000000000100401000000040000400000000040000000000000040000000, 0x401000010000100400004010000100400000010000000001000000000000000000000000100401000010040000401004000040100001000010000100000000010000100000000000000100000000000040100001004000000000401004000040100000000000000100000000010000100001000000000000401004000000000401004000040100001000010000100000000010000000001000010000100401004000000000401000010000100400000000000000000000010000100001000010000000001004010040000401004000000000000000000040100001000000000000000000010000100001000010000000000004010040000401000010000100400000010000100001000000000100000000010000000401000010040000000000000040100400000000000100001000000000000000000010000000000, 0x40100000000000000000001004010000100401000000040000000000000040000400000000040000400004010000000001004010000000000000000040000400004000040000000000000000000400000000000100400004000040100000000010040100400000000040000000000000040000400000000040100000000010040000400004000040000401004000040000000000000040000000000000000000001004010000100401000010040000400004010000000000000000040000400000000040000000000010040100000000010040000401000010040100400004000040000000004000000000400004000040100001004010000000001004000040100000004000040000000004000000000000004000000000001004000040000401000010040100000000000000000400004000040000000004000000000000, 0x40100001000010000100001004000000000401000000000100001000010000000001000010000000401004000000000000004010000100001000010000100000000010000000000000000000000001000000000000401004000040100001000010040000001000010000000000000000000100000000000040100001000010040000401004000040100400000010000000000000000000100001000010000100000004010000100400000000040100400004010000000000000000000100000000000000100001000000040100001000010040000401000010040000001000000000100001000000000000001000000040100001004000000000000004010040000000000010000000000000010000100001000000000000000004010040000401000010040000000000000000000001000000000100001000000000000000, 0x100401000010040100001004000040000401004000040000000004000000000000004000000000401000000000000000000010040100001004010040000000000000040000400004000040000400000000000000001004000040100001004010000000400000000040000400004000040000000000000040100001004010000000001004000040100000004000000000000000000000000400000000040000000000010040100000000000000100400004010040000400004000040000000000000000000400004000040100001004010000000001004010000000000004000040000000004000040000400000000040100001004000040000400004010000000000000000040000400004000000000400000000000000400004010000000001004010000000000000000040000400000000000000400000000000000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def paddedMasks (i : Fin 8) : ℕ := paddedTable[i.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem heavy : allHeavy (16*16) 124 Kernel16.masks witness = true := by
  apply heavy_of_residues
  have hm : (fun i => dilate (16*16) (Kernel16.masks i)) = paddedMasks := by
    funext i
    exact (by decide +kernel : ∀ j : Fin 8, dilate (16*16) (Kernel16.masks j) = paddedMasks j) i
  rw [hm, show dilate (16*16) witness = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000400000000000000000000000000000401000000040000001004000040100000004010000000001004000000100400000000000000401004010040000001004000000100401000010040100000004000000100400000010000000401004010040000401000010040000401004010040100401004010040000401004010040100401004010040100401004010040100401004010040100400004000040100401004010040100401004010000100401004010040100401004010040100401004010040100401004010040100401004010040100401 from by decide +kernel]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : 124 ≤ worstCost 16 :=
  lower_of_packed_witness Kernel16.masks witness (fun q => (Kernel16.complete q).mp) heavy

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minimum : witnessCost (maskBoard witness : Board 16) = 124 :=
  witnessCost_eq_of_packed Kernel16.masks witness (fun q => (Kernel16.complete q).mp)
    heavy (by decide +kernel)


end LightsOutBridge.Lower16

end

section

namespace LightsOutBridge

open OMA.S_oeis_a353071

/- Complete a packed row-space certificate from its first row. The recovered
table is checked independently against all finite-grid equations. -/
def chaseMasks {n : ℕ} (target : Cell n → ℕ) (seed : Array ℕ) : Array (Array ℕ) :=
  (List.range (n-1)).foldl (fun rows r =>
    let current := rows[r]!
    let prev : Array ℕ := if r = 0 then #[] else rows[r-1]!
    let next := Array.ofFn fun j : Fin n =>
      let above := prev.getD j.val 0
      let west := if j.val = 0 then 0 else current[j.val-1]!
      let east := current.getD (j.val+1) 0
      let goal := if hr : r < n then target (⟨r,hr⟩,j) else 0
      goal ^^^ above ^^^ current[j.val]! ^^^ west ^^^ east
    rows.push next) #[seed]

end LightsOutBridge

end

section

namespace LightsOutBridge

open OMA.S_oeis_a353071

/- Four singleton or empty sets for the valid directed neighbors. -/
def shiftedCell {n : ℕ} (a b : ℤ) : Finset (Cell n) :=
  if ha : 0 ≤ a ∧ a < n then if hb : 0 ≤ b ∧ b < n then
    {(⟨a.toNat, by omega⟩, ⟨b.toNat, by omega⟩)} else ∅ else ∅

theorem mem_shiftedCell {n : ℕ} (a b : ℤ) (j : Cell n) :
    j ∈ shiftedCell a b ↔ (j.1.val : ℤ) = a ∧ (j.2.val : ℤ) = b := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := j
  simp only [shiftedCell]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

/- A cheap evaluator, with out-of-bounds sites equal to zero. -/
def padded {n : ℕ} (b : Cell n → ℕ) (r s : ℤ) : ℕ :=
  if hr : 0 ≤ r ∧ r < n then if hs : 0 ≤ s ∧ s < n then
    b (⟨r.toNat, by omega⟩, ⟨s.toNat, by omega⟩) else 0 else 0

theorem xor_shifted {n : ℕ} (b : Cell n → ℕ) (a d : ℤ) :
    xorFold (shiftedCell a d) b = padded b a d := by
  unfold shiftedCell padded
  split_ifs <;> simp [xorFold]

def fastXor {n : ℕ} (b : Cell n → ℕ) (c : Cell n) : ℕ :=
  let r : ℤ := c.1.val
  let s : ℤ := c.2.val
  b c ^^^ padded b (r-1) s ^^^ padded b (r+1) s ^^^ padded b r (s-1) ^^^ padded b r (s+1)

theorem fold_union_xor {ι : Type*} [DecidableEq ι] {s t : Finset ι} (h : Disjoint s t) (b : ι → ℕ) :
    xorFold (s ∪ t) b = xorFold s b ^^^ xorFold t b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hbit : bitAt (xorFold (s ∪ t) b) i = bitAt (xorFold s b ^^^ xorFold t b) i := by
    simp only [bitAt_xor, bitAt_fold, Finset.sum_union h]
  have hinj : ∀ x y : Bool, (if x then (1 : ZMod 2) else 0) = (if y then 1 else 0) → x = y := by decide
  exact hinj _ _ hbit

theorem xor_neighbors_fast {n : ℕ} (b : Cell n → ℕ) (c : Cell n) :
    xorFold (neighbors c) b = fastXor b c := by
  let r : ℤ := c.1.val
  let s : ℤ := c.2.val
  have sets : neighbors c = {c} ∪ shiftedCell (r-1) s ∪ shiftedCell (r+1) s ∪
      shiftedCell r (s-1) ∪ shiftedCell r (s+1) := by
    ext x
    simp only [mem_neighbors, Finset.mem_union, Finset.mem_singleton, mem_shiftedCell,
      Prod.ext_iff, Fin.ext_iff, Nat.dist, r, s]
    omega
  rw [sets]
  repeat' rw [fold_union_xor]
  · simp only [xor_shifted]
    simp [fastXor, xorFold, r, s]
  all_goals
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_union, Finset.mem_singleton, mem_shiftedCell, Prod.ext_iff, Fin.ext_iff,
      r,s] at hx hy
    omega

theorem quiet_of_fast {n : ℕ} (m : ℕ)
    (h : ∀ c : Cell n, fastXor (fun x => (m.testBit (cellId x)).toNat) c = 0) :
    Quiet (maskBoard (n := n) m) := by
  funext c
  rw [mulVec_apply_neighbors]
  have hh := congrArg (fun b => bitAt b 0) (h c)
  rw [← xor_neighbors_fast, bitAt_fold] at hh
  change ∑ x ∈ neighbors c, bitAt m (cellId x) = 0
  convert! hh using 1
  · apply Finset.sum_congr rfl
    intro x _
    simp only [bitAt]
    cases m.testBit (cellId x) <;> decide

end LightsOutBridge

end

section

/- Complete dual certificate for the quiet space of the 29 × 29 Lights Out board.
Mask index is column + 29 × row. Every XOR is checked by the Lean kernel. -/

namespace LightsOutBridge.Kernel29

open OMA.S_oeis_a353071


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anchorTable : Array ℕ := #[0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x8, 0x9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masksTable : Array ℕ := #[0x455104576adc76c1041412c6c6ac61004010adb6aadd401554006c00075415554aaaaaaa80500006ac6aaad5005550071c00751545516c6c6ac65145051dc076dc11544116aaaaaab100451076adc76945141446c6c06c1004010071c0070154001406c00060140001, 0xa80a8a8d60d6d6228a2228eeee0ee280a0280db600d820200200ee000e02200020000000008800080ee000e08080080db600d8a0280a0eeee0ee8a2888ad60d6d62a02a2a00000000a80a8a8d60d6d6228a2228eeee0ee280a0280db600d820200200ee000e0220002, 0x14141541b1b1ab1955541576c6db6c5415054b001ab0510455101c7001d5145551aaaaaaa81040012b6daab744115441aab01ac05014076c6db6d00005001b1b01b50505506aaaaaaa1414014b1b1ab1c0001401c6c71c654150541aab01a845100441c7001c0410004, 0x8a2888aedb6eed828a002b8003b80aa2a8aa35b583588888088383803808080080000000020200203838038222202235b5835aa8aa2ab8003b800a2800aedb6eeda28a222800000008a2888aedb6eed828a002b8003b80aa2a8aa35b58358888808838380380808008, 0x10040101c0701c11044111ac6b1ad5555555c1b06c1c4511444701c0714551545aaaaaaa84010042dab6adb11445116b1ac6b00000001ac6b1ad1144511b6adab684010042aaaaaab45515451c0701c4451144706c1b0755555556b1ac6b11044110701c0701004010, 0xa2228a2dbbb6dba800a2800ee000eaa2a8aad60d6d622022220e00e0e02002020000000008008080e00e0e08808888d60d6d62a8aa2a80ee000ea0028a0dbbb6dba888a2880000000a2228a2dbbb6dba800a2800ee000eaa2a8aad60d6d622022220e00e0e02002020, 0x10550505c6ac6c6d5055551b6db1b6541505406ac00691544115c0071c11554515aaaaaaa900041036aadb6a4551045ac06aac40501405b6db1b601400016c06c6c41541416aaaaaaa5005050c6ac6c6805000071c71b1c5415054ac06aac44011441c0071c04001040, 0x2a2a02a35b5835a888a28bb83bbb8280a028d8036d8080080838003b8080008800000000200022038003b802002020d8036d80a0280a3b83bbb8a2228a235b58358a8a80a800000002a2a02a35b5835a888a28bb83bbb8280a028d8036d8080080838003b808000880, 0x14411544b71dab7105041071ab1b1a1004010daab6da855500570001b005555055aaaaaaac0001401aaab1aa15540157001c70515455171ab1b1b14145141db701dd1045512aaaaaaa1144011b71dab745051451b01b1b010040107001c70500055030001b010000500, 0xeed6383a208aa2603b5bb60aa0a0a0db5b608aaa28aee38db560000a0038e3b55aaaaaaadb6db800aaaa0abb8e36d52000820563838d60aa0a0ad5b83b808a2008bbb58e0eaaaaaabbb836d6a208aa2356e0ee0a00a0a00db5b6020008203b6d8e020000a016db6e00]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed : Array ℕ := #[0xdb555b5a2aaa02ed800ee288aa222d8d580320a0a8a8eedb6d82082a2803558000a0a88a0d580ed8a20a82aeeed5838aa2028d6e0d560a800a2b8d838ed022282a60db80ec8080009638e035aa8a8208d8ee35a2888aa180d558eaaa8882b563b80c820a8023603800, 0x1db001b014001046dc01ab05501555ddc1c0751110501aadb6dc51441440701c0011105511c1c1add1510441aaac1c7501504506b1c0710401141ddc6dac055444171dac1ad414001476db07000504511ddab71d4555011c1c01db00055447076ac1d45104047706c00, 0x1e481d04cf214c76259cd4782b0bab2a23fc41516d3dd050f1d292901ba3e3fd7d8a0bcf262032e8e90081a0f402abb17015202441056fab192000557edbec6fa8020166d6c3032a80a47ee3bd3528082730d80c9b022286c80db56720088d658383b12a2809063b800, 0x6ac1db000514041addc6b11100455b6b76c744011001aac071c05141546c6b06c40014146b1b700145044501aaab6c401451576b1c01c0404441ddc0777455140101ddadc10104055c6b1b1b14040456aab6b000550555ac01c6b1055411776ac0715104010706c000, 0x18ee00362228020d80e0356a8082a836363838aa2a0860d6d6eea20a000d8d6dbb2a0a80803b8d60c80828a8ee0035582a0800d8d8ed5822a80a15835b8eaa880828363600e8a80a0360ed5802a008a0edbbbb8ca88aa2b6003b56a2202a203b8d8e2a02882156d5800, 0x1b071dc7551545506c6c1b11514051c1c000014150146b6ac1b01005155b1addc701110006db6b71c0440155b1aac6c04051146b6c6c005000551c1b1dac450554506aadddd5145151b71dadb55055540701c1dd0000415dc0776c050500471c71dc1414144076adc00, 0x526fe52ed03eefb4591b718232babf2c3249179ed156506c488b23a3bb53b2bab8209c7ab763fb381888980cf611ee9d2bf02c72cb38d23b3aa2e6345b8e44f8a296f6bb56123aaa1c473b8dd3d8200ffded63ab3000a8b93b55867282886338e3813a0a080656e000, 0x1b71b6c0141001076dadac15050150770771c05511011b6c006d1554445b71b76c44050101ac01c7001155146adadc745445106c01dadd050554476c1c001150051001c76dc4415140776b00740010556ddb06b10400510706c770154145006aaab00105050006c6c00, 0x183803bb80a02880038380e002202980db635a0888a8b8d835b82a000a8d6e0db882a882056eed5608882a09b5580d62082a0ad5b55b8e2220882ed6d80028080208d55638c2a88a2a003b5560a8a0220d6356e0a28a8a0eee03608a8a82056d56e00aa822018e36000, 0x71db06b550044476b6b6dc5005115b6dc06c140440476b071c1545454071aaac000004401c6adc015451401dac6c0014004006db1c0005054001daac00055440001c1c000004400007700000505000071ac00001050001dadc0004511000006ac0011015001ddb1c00, 0x13c8f0514fab46db4b7f54702b230091987113d9ed9d88501f0410ba1303d89e252801ef2b9631be218a2b2377572831701daac4948b5b23b9a8968d93b84e6d82820f66d82b2ba081c490380fb52a80490b580011888013903800efa08006dd80003baa20013e3b800, 0x1c0006b0000044070006dc5400514770076c44404446ab06ac145454001c771b04400004701dc6b05145455adc1ac704004006c701b1c0540055b7706ac00444446dab6dc00051141b6c06c000040406db71c000005401b6dac0000004006db6c0000000001b6db000, 0x10a8f0b24fab4c7b937fb9380b2ba24418a7f973e737e868ffe638923300b5c59d8201ef8e15675da928a9a0fa34a6e1d017aaaa4cb0ef2b99a0add81db64ec72824d7500e2b230aa07270d60fb58a2024beee001180a008fdb600efa0200006ee003baa200088e0000, 0x6db1dc55005456b76ac1d1504400771dc07141540506ddc0701010040076b06c0100451001ab76c051504406b01ac0501500076daab044041446ab1b1b544400171db6c700510151c1b1ab050411101c1db70010445006c01b0045101006ddc700110150006b6b000, 0x10454be4cf2bcef5a61f5a520381a291adc72b51e53f66bd9f3e10ba390063fd738081472616e40b69a2a10af40c9e0158372aa72130d781938203dba60dcc6d280962e6e3aba988a911cb55873fa088128b5b80392a28061d8d8047080806d38380112828006b83800, 0x6dab6c414140170071dac4550415b6b0070111015170701b1d01015100001c1b40410547071b6dc4454155b6adc1c1145540701ddb710451514071ac07444544076b0071c1555455c06aaac55100441ac6adc045051401ddc6c0050404001b01c00045140001adc00, 0x16ed838322822a260d5bbb402a820b8000d6020aa80ad8d55556aa00a8036d58358a8a082e0d8eee2a202022d8e03832a28aaa838edb588202a88edb83b8808a8285b836d80080a08160003808a02a80358358000a28800dbbb8008202800556d8000a0080018db8000, 0x6c06dab150401401c6b71c415410476b1c0040105416db01b1d000055076c006b101011001ac1c6c51511006b1dadb500054076c7006c4155541aab6aab05150046c776adc0144515b06ac6c04140046b01b1c05440541c776ac0400044001dddc011445401dc01c00, 0x16e00d83a0008220380d5b6aa0aa8b5b8e0000a282a2db55b5b62a00888d8d63830808880383b600e82a2a0983b6d8d8228aaa835b63622aa20a3b836003808802a8ee3835aa08a2896363bb82228028636eed802882081bb583800202a806d55580002a0801b60d800, 0x70706c0505441070776ac40441546c6ac00515415576b1aaac4101005ab076ac04054506dc76c701545015adab707154554071dc771d014045406c1aac444104476c1adc01015141c71c6c051500401c6b1c0011054006c6ac0045044006dddc00110540006b1c000, 0x1e90fde7450bc6d0c8f23918a98b091f4e4aab59cd1785e61f32b0ba33b5351da50203cd05756ae569a8a1aa2c372809783f0af2af3ed72b39221bed700dc4c7080f8208e3ab0928a8a47d55873780887f055b80398a281d738d804708080008038011222801ddbb800, 0x1ab1dddb40144401adc006c10011407771dab55150447706b1dc4010455ac06b1c01005406ac1c7705514015c1dc1c7440015007771ddd4115105ac06ab041411051ab076ac114144477706dc5544114776b06c04554041ab071c005105406c1dac000500401b6b6c00, 0xeee3b5aaa2a82d6e0d8e028028a36d800e38a20a82b6d8d5b828aa000edb6d6eaa2a882eed8db8e88822a2d580db828000a283603b548082aa0ed63b8d80aa200db8d563808220a9600ed588a028883580db800a02280db80d80822008055583800a2a28018e3b800, 0x1b1b6b6b40004041c6ddddc54054541ab1c1c044400001db7070051145401b07770040004001c1dac0051400001dc6b0000044000776dc0051114007006c0040404006c71c00514540076aac0044044006aadc00545140071c6c0040404006c01c00111140006ddc000, 0x1b5580d60aa2088e00d8db4aa0aa2155bb6d5808aa82b5838d602000282ee0e03baa8a888eeeeee0288080a2d5b5b5b2800008836d6d808008002edbbb63800a80adb638d5800808896d6edb880a22283b800d80888808000ee3802280a803b5b58020800801636d800, 0x1aaaac50155516c70006d55155041b1aadc4514044701dac005511011aaab71c00105516ab6b6ac5445515c1ac7704400051076b1b1d4045111addab1b40500141b1aaddc04550146b0076c45551046c6ac1c10105540706dac01401440071adc0005154001ab1c00, 0x1580e35b208aa206eeed6eca00a0a163b6d63a2828a2038ed836a0aa0ab56eeed80008a28d5b5600ea00a0aa0ed80d6a2008a25836eee0aa000a1b55bb6028208205b6e0e02a0aaa00356d6008aaa200600ee002aa0a000d5b600020820000d8e000000a000036e0000, 0x1db1db7014540106dac6c045044146dac6ab515055176c770704410111ac01dc000054146b06c6b04454415db706b751015441b1db1ac41450001dc006b04014440071b6dc15551141b6c06c15544041c7071c10014541b1daac045444401ac1dc0004054006c01c00, 0x109e1de76d2946d028fc391821830929ad2aa9796f97b3d3713032babbae8048c5aaa94786f5696b698229a2cf612b63d015281f19e5b98133aab5d8103bc46d282c020b6d81238a091f28038d3f82a849303580b1a2881e1dbb8045282800e80d801b2a88013d55800]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anchors (j : Fin 10) : Cell 29 :=
  let k := anchorTable[j.val]!
  (Fin.ofNat 29 (k / 29), Fin.ofNat 29 k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masks (j : Fin 10) : ℕ := masksTable[j.val]!

/- Materialize candidate witnesses. Their images are verified by dual_correct. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def allRows : Array (Array ℕ) := chaseMasks (targetColumn anchors masks) seed

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dual (c : Cell 29) : ℕ := (allRows[c.1.val]!)[c.2.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_0 : Quiet (generator (n := 29) masks (0 : Fin 10)) :=
  quiet_of_fast (masks 0) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_1 : Quiet (generator (n := 29) masks (1 : Fin 10)) :=
  quiet_of_fast (masks 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_2 : Quiet (generator (n := 29) masks (2 : Fin 10)) :=
  quiet_of_fast (masks 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_3 : Quiet (generator (n := 29) masks (3 : Fin 10)) :=
  quiet_of_fast (masks 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_4 : Quiet (generator (n := 29) masks (4 : Fin 10)) :=
  quiet_of_fast (masks 4) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_5 : Quiet (generator (n := 29) masks (5 : Fin 10)) :=
  quiet_of_fast (masks 5) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_6 : Quiet (generator (n := 29) masks (6 : Fin 10)) :=
  quiet_of_fast (masks 6) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_7 : Quiet (generator (n := 29) masks (7 : Fin 10)) :=
  quiet_of_fast (masks 7) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_8 : Quiet (generator (n := 29) masks (8 : Fin 10)) :=
  quiet_of_fast (masks 8) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_9 : Quiet (generator (n := 29) masks (9 : Fin 10)) :=
  quiet_of_fast (masks 9) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quiet_generators (j : Fin 10) : Quiet (generator (n := 29) masks j) := by
  fin_cases j
  · exact quiet_0
  · exact quiet_1
  · exact quiet_2
  · exact quiet_3
  · exact quiet_4
  · exact quiet_5
  · exact quiet_6
  · exact quiet_7
  · exact quiet_8
  · exact quiet_9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dual_correct (c : Cell 29) : xorFold (neighbors c) dual = targetColumn anchors masks c := by
  rw [xor_neighbors_fast]
  exact (by decide +kernel : ∀ x : Cell 29, fastXor dual x = targetColumn anchors masks x) c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete (q : Board 29) :
    Quiet q ↔ ∃ x : Fin 10 → ZMod 2, q = combine (generator masks) x :=
  quiet_iff_span anchors masks dual dual_correct quiet_generators q

end LightsOutBridge.Kernel29

end

section

namespace LightsOutBridge.Lower29

open OMA.S_oeis_a353071


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def witness : ℕ := 0x401000000100401004000000000004812200000000010040141505415555555000002088922edbc773dcf00505410001fffefbfeffe108623849565dddf77ffffffffffebabeafafffffffffffffff77fffffffffffffffffffbfafffffffffffffffffff

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lamps : ℕ := 0x8020000e01808000380c0380602001004400fc3f7000401128120483c9725c975fd7b43b8ef0025111e98ee1c559e362c7bdf550a0e50ffc73d69ab1049fd26b95772eea713d5f7929ca73dd5f57daefffff823ffffcbbffffeff5ffff5f27fffbfd7fffd0000001

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem produces : (toggleMatrix 29).mulVec (maskBoard witness) = maskBoard lamps := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide +kernel : ∀ i : Cell 29,
    ∑ j ∈ neighbors i, maskBoard witness j = maskBoard lamps i) c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def paddedTable : Array ℕ := #[0x10000000001000010000100001000000000100000000000000100000000010000100001004010000100400004000040000401000010040100000000010040100001004000040100000000000000100000000000000100000000000000100001000000000000001000000040000401000000000100400004010000000001004000040000400004010000000001004000000000001000000000000000000000000100000000000000000000000010000000000004000040000401000010040000401000010040000400004000040000400004010000100401000010000100000000000000000000000010000100001000010000100001000000000000000000000000000001004000040100000000000000000000000000000000000000010040100001000010000100000000000000100001000010000100001000010000100001000000040000400004000040000400004000040000400004000040000400004000040000400004000000000000000000000100001000000000000000000000000000000000000000000001004000040000400004010000000001004000040000400004000040000400004000040100001000010000100000000000000000000000010000100001000010000100001000000000000000000000000100401000000000100401000000000000000000000000000001004010000100001000000000100001000010000100000000010000100001000010000000001000010040000401000000000100400004010000000001004000040000400004010000000001004000000100001000000000100001000000000100001000000000000001000010000000001004010000100401000000000000000000010040100001004000040100001004010000000000000010000000001000010000100001000000000100000000000000100000000010000100400004000040000400004000040000400004000040000400004000040000400004000040100000000010000000000000000000000001000000000100001000000000100000000000000100401000010040000400004000040100001004010000000001004010000100400004000000100001000000000100001000000000100001000000000000001000010000000001000000000100400004010000000001004000040100000000000000000001004000040100000000000000100000000000000000000000010000000000000000000000001000000000000000000000000100401000000000100401000000000000000000000000000001004010000000000000000000100001000010000100000000000000000000000000000000001000010000000000000000000100400004010000000000000000000000000000000000000001004000000000000000000000100001000000000000000000000000000000000000000000001, 0x4000040000400000000000000000004000040000400000000040000400004000000000401000010000100400000000000000401000010000100400004010000100001004000000000400000000040000400000000040000400000000040000000004000000000400004000000000401004000040100400004010040000401004000000000000004010040000401004000000000400004000000000000000000040000400000000000000000004000040000000000000000000401000010040000401000010040000000000000000000000004010000100400000000000000400000000000000000004000000000000000000000000000004000000000000000000000000401004000040100400000000000000000000000000000000004010040000000000000000000400000000040000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000004000000000000000000000000000000000000000400000000000000000004010040000401004000000000000000000000000000000000040100400000000000000400000000000000000004000000000000000000000000000004000000000000000000040100001004000040100001004000000000000000000000000401000010040000000004000040000000000000000000400004000000000000000000040000400000000000000401004000040100400004010040000401004000000000000004010040000401004000040000000004000040000000004000040000000004000000000400000000040000400004010000100001004000000000000004010000100001004000040100001000010040000000004000040000400000000000000000004000040000400000000040000400004000000000000000000000000000000000000000000000000000000000000000000000000000000000000400004000040000000000000000000400004000040000000004000040000400000000040100001000010040000000000000040100001000010040000401000010000100400000000040000000004000040000000004000040000000004000000000400000000040000400000000040100400004010040000401004000040100400000000000000401004000040100400000000040000400000000000000000004000040000000000000000000400004000000000000000000040100001004000040100001004000000000000000000000000401000010040000000000000040000000000000000000400000000000000000000000000000400000000000000000000000040100400004010040000000000000000000000000000000000401004000000000000000000040000000004000000000000000000000000000000000000000400, 0x1000010000000000000010000100000000000000100001000010000100000000000000100400004010000000001004000040100000000010040000400004000040100000000010040000001000010000100001000010000100001000010000000000000010000100001000010040100001004000040100000000010040000401000010040000401000010040000401000000000100001000010000000000000010000100001000000000000001000010000100000004000040100000000000000000000000000000100400004000040000401000000000000001000010000000001000000000000001000000000100001000010000100000000010000000000000000000100401000000000100401000000000000000000000000000001004010000100001000010000000001000010000000001000010000100001000010000100000000010040000400004000040000400004000040000400004000040000400004000040000400004000000000000000010000000000000010000000000000000000000000000000000100000004000040000401000010040000401000010040000400004000040000400004010000100401000010000000001000000000000001000000000100001000010000100000000010000000000000010040000400004000040000400004010000000000000000000100400004000040100000000000000000001000010000000000000000000100001000000000000000000010040100001004000040100000000010040000401000010040000401000010040000401000010000000000000000000000000000000000000000000010000100000000000000000000000000000100400004010000000001004000040100000000000000000001004000040100001000010000000000000010000100000000000000100001000010000100000000000000100400004000040000400004000040000400004000040000400004000040000400004000040000000000010000100000000000000100001000000000000000000000000100001000000040000401000000000100400004010000000001004000040000400004010000000001004010000000000000000000000000000000000000000000010000100000000000000000000000010040100000000010040000401000000000100401000000000100401000000000100400000010000100001000000000000001000010000100000000000000100001000010000000000000010040000400004000040000400004010000000000000000000100400004000040000000000010000000001000010000000001000000000000000000000000100000000010000000000000010040100000000010040100000000000000000000000000000100401000000000000000000010000000000000010000000000000000000000000000000000100000, 0x4000000000400004000000000400004000000000400000000040000000004000040000401004000040100001004000040100001004000040100400004010040000401000010040000000000000040000400000000040000400000000000000000000000000000400004000040100400000000000000000000000000000000004010040000401004000000000000000000040000400004000040000000004000040000400004000000000400004000040000400000000040100001000010040000401000010000100400000000000000401000010000100400000000040000000004000000000400000000040000000000000000000400000000040000000000000040100400000000000000401004000000000000000000000000401004000000000000000000040000000000000000000400000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000040000000000000000000000000000040000000000000000000401004000000000000004010040000000000000000000000004010040000000000000040000000004000000000400000000040000000000000000000400000000040000000004010000100001004000040100001000010040000000000000040100001000010040000400004000040000400000000040000400004000040000000004000040000400004000040100400000000000000000000000000000000004010040000401004000000000000000000000000000004000040000000004000040000000000000000000000000000040000400004010040000401000010040000401000010040000401004000040100400004010000100400004000000000400004000000000400004000000000400000000040000000004000040000000000000000000000000000000000000000000000000000000000000000000000000000000400000000040000400000000040000400000000040000000004000000000400004000040100400004010000100400004010000100400004010040000401004000040100001004000000000000004000040000000004000040000000000000000000000000000040000400004010040000000000000000000000000000000000401004000040100400000000000000000004000040000400004000000000400004000040000400000000040000400004000040000000004010000100001004000040100001000010040000000000000040100001000010040000000004000000000400000000040000000004000000000000000000040000000004000000000000004010040000000000000040100400000000000000000000000040100400000000000000000004000000000000000000040000000000000000000000000000040000000, 0x100000000000000000000000010000000000000000000000001000000000000000000010040100000000000000000001004010000000000000000000100401000000000000001000000000100000000000000100000000010000000000000010000000001000000000100400004000040100000000010040000400004010000000001004000040000401000010000100001000010000100001000010000100001000010000100001000010000100001004010000000000000010040000401000000000000001004000040100000000000000100401000000000100000000010000100000000010000000001000010000000001000000000100000000010040100000000000000000001004010000000000000000000100401000000000100001000000000100001000010000100000000010000100001000010000000001000010040000400004000040000400004000040000400004000040000400004000040000400004000000000001000000000000000000000000100000000000000000000000010000000000004000040100001004000040000400004010000100400004000040000401000010040000401000000000100000000010000100000000010000000001000010000000001000000000100001004000040000401000000000100400004000040100000000010040000400004010000000000000000000000000000000000000000000000000000000000000000000000000000000100400004000040100000000010040000400004010000000001004000040000401000010000000001000000000100001000000000100000000010000100000000010000000001004000040100001004000040000400004010000100400004000040000401000010040000400000000000100000000000000000000000010000000000000000000000001000000000000400004000040000400004000040000400004000040000400004000040000400004000040100001000000000100001000010000100000000010000100001000010000000001000010000000001004010000000000000000000100401000000000000000000010040100000000010000000001000000000100001000000000100000000010000100000000010000000001004010000000000000010040000401000000000000001004000040100000000000000100401000010000100001000010000100001000010000100001000010000100001000010000100001004000040000401000000000100400004000040100000000010040000400004010000000001000000000100000000000000100000000010000000000000010000000001000000000000001004010000000000000000000100401000000000000000000010040100000000000000000001000000000000000000000000100000000000000000000000010000000000, 0x4000040000000004000000000400000000040000400000000040000400000000040000401000010040000401004000040100400004010000100400004010000100400004010040000400004000000000000000000000000000004000040000000004000040000000000000000000000000000040100400004010040000000000000000000000000000000000401004000040000400004000040000000004000040000400004000000000400004000040000400004010000100001004000000000000004010000100001004000040100001000010040000000004000000000400000000000000000004000000000400000000040000000004000000000000004010040000000000000000000000004010040000000000000040100400000000000000000004000000000000000000000000000004000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000400000000000000000004000000000000000000040100400000000000000000000000040100400000000000000401004000000000000004000000000400000000000000000004000000000400000000040000000004000000000401000010000100400000000000000401000010000100400004010000100001004000000000400004000040000400000000040000400004000040000000004000040000400004000000000000000000040100400004010040000000000000000000000000000000000401004000040000400000000000000000000000000000400004000000000400004000000000000004010000100400004010040000401004000040100001004000040100001004000040100400004000040000000004000000000400000000040000400000000040000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000400004000000000400000000040000000004000040000000004000040000000004000040100001004000040100400004010040000401000010040000401000010040000401004000040000400000000000000000000000000000400004000000000400004000000000000000000000000000004010040000401004000000000000000000000000000000000040100400004000040000400004000000000400004000040000400000000040000400004000040000401000010000100400000000000000401000010000100400004010000100001004000000000400000000040000000000000000000400000000040000000004000000000400000000000000401004000000000000000000000000401004000000000000004010040000000000000000000400000000000000000000000000000400000000000000000004000000000000, 0x1000000000000001000010000100001000000000000001000010000000000000010000100401000000000100400004000040000401000000000100400004010000000001004000040100001000010000100000000000000100001000010000100001000010000100001000000000100400004010000100400004010000100400004010000000001004000040100001004000000100001000010000000000000010000100001000000000000001000010000100000000000000000001004000040000400004010000000000000000000000000000010040000400000010000000001000010000100001000000000100000000000000100000000010000100001004010000000000000000000000000000010040100000000010040100000000000000100000000010000100001000010000100001000000000100001000000000100001000010040000400004000040000400004000040000400004000040000400004000040000400004000000100000000000000000000000000000000001000000000000001000000000000000004010000100400004000040000400004000040100001004000040100001004000040000400000010000000001000010000100001000000000100000000000000100000000010000100400004000040100000000000000000001004000040000400004000040000401000000000100000000000000000001000010000000000000000000100001000000000000000000010000100400004010000100400004010000100400004010000000001004000040100001004000000000000000000000100001000000000000000000000000000000000000000000001000010040000401000000000000000000010040000401000000000100400004010000000001000000000000001000010000100001000000000000001000010000000000000010000100400004000040000400004000040000400004000040000400004000040000400004000040000001000010000000000000000000000001000010000000000000010000100000000000040100000000010040000400004000040100000000010040000401000000000100400004000000000000000000000100001000000000000000000000000000000000000000000001004010000000001004010000000001004010000000001004000040100000000010040100000000010000100001000000000000001000010000100000000000000100001000010000000400004000040100000000000000000001004000040000400004000040000401000000000100000000010000000000000000000000001000000000100001000000000100000000000000100401000000000000000000000000000001004010000000001004010000000000000000000100000000000000000000000000000000001000000000000001000000000000000, 0x40000400004000000000400004000040000000000000000000400004000040000000004010000100001004000040100001000010040000000000000040100001000010040000400004000000000400000000040000000004000040000000004000040000000004000040100400004010040000000000000040100400004010040000401004000040100400000000000000400004000000000000000000040000400000000000000000004000040000000004010000100400000000000000000000000040100001004000040100001004000000000000000000040000000000000000000000000000040000000000000000000400000000000000401004000000000000000000000000000000000040100400004010040000000000000000000400000000000000000000000000000000000000040000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000004000000000400000000000000000004010040000000000000000000000000000000000401004000040100400000000000000000000000040000000000000000000000000000040000000000000000000400000000000000401000010040000000000000000000000004010000100400004010000100400000000000000000004000040000000000000000000400004000000000000000000040000400000000040100400004010040000000000000040100400004010040000401004000040100400000000040000400000000040000000004000000000400004000000000400004000000000400000000040100001000010040000401000010000100400000000000000401000010000100400000000040000400004000000000400004000040000000000000000000400004000040000000000000000000000000000000000000000000000000000000000000000000000000000000000004000040000400000000040000400004000000000000000000040000400004000000000401000010000100400004010000100001004000000000000004010000100001004000040000400000000040000000004000000000400004000000000400004000000000400004010040000401004000000000000004010040000401004000040100400004010040000000000000040000400000000000000000004000040000000000000000000400004000000000401000010040000000000000000000000004010000100400004010000100400000000000000000004000000000000000000000000000004000000000000000000040000000000000040100400000000000000000000000000000000004010040000401004000000000000000000040000000000000000000000000000000000000004000000000400000000000000000, 0x1000010000000001000000000000001000000000100001000010000100000000010000000400004010000100401000000000100401000010040000400004000040100001004010000000001000000000000001000010000000000000010000000000000010000000000000010040100000000010040000400004000040100000000010040000401000000000100400004000000000001000000000000000000000000100000000000000000000000010000000000004010000100400004000040000400004000040100001004000040100001004000040000400000000000100001000010000100001000010000000000000000000000001000010000100401000000000000000000000000000000000000000100400004010000000000000000000000001000010000100001000010000100001000010000000000000010000100001000010040000400004000040000400004000040000400004000040000400004000040000400004010000000000000000000000000000000000000000000010000100000000000000000000000010040000400004000040000400004000040000401000000000100400004000040000400000000000100001000010000100001000010000000000000000000000001000010000100001004010000000000000000000000000000010040100000000010040100000000000000100001000000000100001000010000100000000010000100001000010000000001000010040100000000010040000400004000040100000000010040000401000000000100400004010000000001000010000000000000010000100000000010000100000000010000100000000000000100401000010040000401000010040100000000000000000001004010000100401000010000000001000000000000001000000000100001000010000100000000010000000400004000040000400004000040000400004000040000400004000040000400004000040000000000010000000001000010000000001000000000000000000000000100000000010040000401000010040100000000010040100001004000040000400004010000100401000010000000001000010000000000000010000100000000010000100000000010000100000000010040000401000000000000000000010040000401000000000100400004010000000000000000000100000000000000000000000010000000000000000000000001000000000000001004010000000000000000000000000000010040100000000010040100000000000000100001000000000000000000000000000000000010000100001000010000000000000000040100000000000000000000000000000000000000010040000401000000000000000000010000000000000000000000000000000000000000000010000100000000000000000000, 0x4010040000401004000040100001000010040000000004010040000000000000040100400004000000000400000000000000400000000040000400004000040000000004000000100400000000000000000004010040000401000010000100400004010040000401000010040000000000000040000400004000040000000000000040000400000000000000400004000000000000004010000100400004010000100001004000040100001004000000000000004000000000400004000040000400004000040000000004000040000000004000040000401004000040100400000000040100400000000040100001004000040100001000010000100400000000000000000000000000000000000000000000400004000000000000000000000000000004010040000000004010040000000004010040000401000010000100001000010040000400004000040000400004000040000400004000040000400004000040000400004010000100400004010000100400004010000100400004010040000000000000000000000000000040000400004000040000400004000040000400000000000000400004000040000401004000040100400000000040100400000000040100001004000040100001000010000100000004000000000000000000000000000000000040000000000000040000000000000000100001000010040000000004010040000000000000040100400000000040100001000010040000000000000040000400004000040000000000000040000400000000000000400004000040100001000010000100400004010040000000000000040100400004010040000000000000000000400000000040000400000000040000000000000000000000004000000000400004010040000401004000040100001000010040000000004010040000000000000040100400004000040000400004000040000400004000040000400004000040000400004000040100400004010040000401004000000000000004010000100400004010000100001004000040000400000000040000000000000040000000004000040000400004000000000400000000040100001000010000100400004010040000000000000040100400004010040000000000000040000400000000000000000000000040000400000000000000400004000000000000000000000000401000010040000401000010000100400004010000100400000000000000000004000000000000000000000000000000000040000000000000040000000000000000000401004000040100001004000040100001004000000000401004000000000000000000040000000000000000000000000000000000000000000040000400000000000000000000010000100400004010000100400004010000100400004010040000000000000000000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def paddedMasks (i : Fin 10) : ℕ := paddedTable[i.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem heavy : allHeavy (29*29) 443 Kernel29.masks witness = true := by
  apply heavy_of_residues
  have hm : (fun i => dilate (29*29) (Kernel29.masks i)) = paddedMasks := by
    funext i
    exact (by decide +kernel : ∀ j : Fin 10, dilate (29*29) (Kernel29.masks j) = paddedMasks j) i
  rw [hm, show dilate (29*29) witness = 0x10000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000010000000000000000000000001000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000004000000000000000010000000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000001000000000000000000000000100001000000000000001000010000100000000000000100001000010000000000000010000100001000010000100001000010000100001000010000100001000010000100001000000000000000000000000000000000000000000000000000000000400000000000000400000000040000000004000000100000004000000000400004010040000401000010040000401004010000000001004010000100401000000040100401000010040100000004010040100000000000000000000000010000100000000000000100001000010000000000000010000000000000000000000000000000000000001004010040100401004010040100401004010040000401004010040000401004010040100401004000040100401004010040100401004000000000001000000000000400000000000100400000000040000000004010040000000000010000000400000010000100001000010040000001000010040100001004010000100401000010040100401000010040100001004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040000400004010040000400004000040100401004000040000400004010040100400004000040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010000100401000010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040000401004010040100400004000040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401 from by decide +kernel]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : 443 ≤ worstCost 29 :=
  lower_of_packed_witness Kernel29.masks witness (fun q => (Kernel29.complete q).mp) heavy

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minimum : witnessCost (maskBoard witness : Board 29) = 443 :=
  witnessCost_eq_of_packed Kernel29.masks witness (fun q => (Kernel29.complete q).mp)
    heavy (by decide +kernel)


end LightsOutBridge.Lower29

end

section

/- A finite, exact branch-and-bound certificate for signed integer linear inequalities.
The candidate row weights may be produced by an untrusted LP solver. -/
namespace LightsOutBounds

abbrev Box (k : ℕ) := Fin k → ℤ × ℤ
abbrev Signs (r k : ℕ) := Fin r → Fin k → ℤ
abbrev Weights (r : ℕ) := List (Fin r × ℕ)

def mass {r : ℕ} : Weights r → ℤ
  | [] => 0
  | p :: l => p.2 + mass l

def combination {r k : ℕ} (a : Signs r k) (j : Fin k) : Weights r → ℤ
  | [] => 0
  | p :: l => p.2 * a p.1 j + combination a j l

private theorem combine_lower {r k : ℕ} (a : Signs r k) (x : Fin k → ℤ) (h : ℤ)
    (rows : ∀ s, -h ≤ ∑ j, a s j * x j) (w : Weights r) :
    -h * mass w ≤ ∑ j, combination a j w * x j := by
  induction w with
  | nil => simp [mass, combination]
  | cons p l ih =>
    simp only [mass, combination, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hp := mul_le_mul_of_nonneg_left (rows p.1) (Int.natCast_nonneg p.2)
    linarith

private theorem interval_bound {u l c x : ℤ} (hl : l ≤ x) (hu : x ≤ u) :
    c*x ≤ max (c*l) (c*u) := by
  rcases le_total 0 c with hc | hc
  · exact (mul_le_mul_of_nonneg_left hu hc).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hl hc).trans (le_max_left _ _)

/- A leaf checks whether a nonnegative integer combination of rows contradicts the box. -/
def cuts {r k : ℕ} (a : Signs r k) (h : ℤ) (b : Box k) (w : Weights r) : Bool :=
  decide ((∑ j, max (combination a j w * (b j).1) (combination a j w * (b j).2)) < -h * mass w)

theorem cuts_sound {r k : ℕ} (a : Signs r k) (h : ℤ) (b : Box k) (w : Weights r)
    (hc : cuts a h b w = true) (x : Fin k → ℤ) (hb : ∀ j, (b j).1 ≤ x j ∧ x j ≤ (b j).2)
    (hr : ∀ s, -h ≤ ∑ j, a s j * x j) : False := by
  have h₁ := combine_lower a x h hr w
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    interval_bound (c := combination a j w) (hb j).1 (hb j).2)
  exact (not_lt_of_ge (h₁.trans h₂)) (of_decide_eq_true hc)

inductive Tree (k : ℕ) where
  | empty (i : Fin k)
  | leaf (index : ℕ)
  | split (i : Fin k) (cut : ℤ) (left right : Tree k)
deriving Inhabited

def below {k : ℕ} (b : Box k) (i : Fin k) (c : ℤ) : Box k :=
  Function.update b i ((b i).1, c)

def above {k : ℕ} (b : Box k) (i : Fin k) (c : ℤ) : Box k :=
  Function.update b i (c + 2, (b i).2)

def check {r k : ℕ} (a : Signs r k) (h : ℤ) (parity : Fin k → ℤ)
    (ws : ℕ → Weights r) : Tree k → Box k → Bool
  | .empty i, b => decide ((b i).2 < (b i).1)
  | .leaf id, b => cuts a h b (ws id)
  | .split i c l t, b => decide (c % 2 = parity i % 2) &&
      check a h parity ws l (below b i c) && check a h parity ws t (above b i c)

theorem check_sound {r k : ℕ} (a : Signs r k) (h : ℤ) (parity : Fin k → ℤ)
    (ws : ℕ → Weights r) (t : Tree k) (b : Box k) (hc : check a h parity ws t b = true)
    (x : Fin k → ℤ) (hb : ∀ j, (b j).1 ≤ x j ∧ x j ≤ (b j).2)
    (hp : ∀ j, x j % 2 = parity j % 2) (hr : ∀ s, -h ≤ ∑ j, a s j * x j) : False := by
  induction t generalizing b with
  | empty i =>
    have hbad : (b i).2 < (b i).1 := of_decide_eq_true hc
    exact (not_lt_of_ge (le_trans (hb i).1 (hb i).2)) hbad
  | leaf id => exact cuts_sound a h b (ws id) hc x hb hr
  | split i c l t hl ht =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hx : x i ≤ c
    · apply hl (below b i c) hc.1.2
      intro j
      by_cases hj : j = i
      · subst j
        simpa [below] using And.intro (hb i).1 hx
      · simpa [below, Function.update_of_ne hj] using hb j
    · have hxi : c + 2 ≤ x i := by
        have := hp i
        have := hc.1.1
        omega
      apply ht (above b i c) hc.2
      intro j
      by_cases hj : j = i
      · subst j
        simpa [above] using And.intro hxi (hb i).2
      · simpa [above, Function.update_of_ne hj] using hb j

end LightsOutBounds

end

section

namespace LightsOutBounds

namespace N4
def columns : Array ℕ := #[1,2,4,5,6,7,8,9,10,11,13,14]
def counts : Array ℕ := #[1,1,1,2,2,1,1,2,2,1,1,1]
def distinguished : Array Bool := #[true,true,true,false,false,false,true,false,false,false,false,false]
def negMasks : Array ℕ := #[43690,52428,61680,23130,15420,38550,65280,21930,13260,39270,42330,49980]
def signs : Signs 16 12 := fun s j => if (negMasks[j.val]!).testBit s.val then -1 else 1
def parity : Fin 12 → ℤ := fun j => (counts[j.val]! : ℤ) % 2
def low : Array ℤ := #[1,1,1,0,0,1,1,0,0,1,1,1]
def high : Array ℤ := #[-1,-1,-1,0,0,-1,-1,0,0,-1,-1,-1]
def bounds : Box 12 := fun j => (low[j.val]!, high[j.val]!)
end N4

namespace N9
def columns : Array ℕ := #[1,2,4,6,8,16,17,18,19,21,23,32,46,50,62,64,71,82,87,102,103,110,111,114,121,128,132,136,138,140,142,144,153,155,157,159,164,174,180,181,182,188,189,190,196,199,210,211,214,215,218,219,228,233,249]
def counts : Array ℕ := #[1,1,1,2,1,1,2,2,1,1,2,1,2,1,1,1,2,1,1,2,1,1,2,2,1,1,2,2,1,1,2,2,2,1,1,4,1,1,2,1,1,1,2,2,1,1,2,1,1,2,1,2,2,1,2]
def distinguished : Array Bool := #[true,true,true,false,true,true,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
def negMasks : Array ℕ := #[77194726158210796949047323339125271902179989777093709359638389338608753093290,92633671389852956338856788006950326282615987732512451231566067206330503711948,108980789870415242751596221184647442685430573802955824978313020242741769072880,27245197467603810687899055296161860671357643450738956244578255060685442268220,115341536360906404779899502576747487978354537254490211650198994186870666100480,115790322417210952336529717160220497262186272106556906860092653394915770695680,38597952019140479503537417619051772814784565741574740406274171540303496194730,23159477939526384936938957710818027925304224468578307115510475169381041294540,69474900178368668636734337435519262593745248287567606987801564282148405995110,74923773382938349072004382109013525495914780501566348149247574766003390077530,47679407360089946895654158741542210985067119431572642342017522346728469665430,115792089210356248762697446947946071893095522863849111501270640965525260206080,27483725475159068949633298535914825811957281742591130346545330487179234558780,92632611281614336133942578740773434686498802409732325659866531647483773439180,88307435665993325902389945435070153035465176252295806607398019318328634622780,115792089237316195417293883273301227089774477609353836086800156426807153786880,47679095568306668704931070603939729250786847872255537184363257105806460884630,92632611297789810482865881192049661207221648733915478312987762058596051045580,68112681877226248526809136236022103126807538333142398576569665549438766651030,27245197481876723629331746951388308968251675791892732113463371777822638750780,68112993664251889072603407688662502246096097846462798655150598746001206843030,88308363762157126470640376224202667795848010690549952160186699232221744382780,47758604904158421458833864597724382636897319546910391972909489594534838299030,23159477955701859293394552371980943444098347850401008720858664343922613144780,77043957500313611755645608660315782013636385205749194019754478457282673071530,115792089237316195423570985008687907852929702298719625575994209400481361428480,6811299366900952671974763824040465168139660009967920058318129595258214871280,450552876409790643671482431940419875253081666266458646780615209739354177280,92363339664007081952653898547786074357464138732752576043497698080486891205580,108583243214759545124827266097641189854324913509191302642918359763559985975280,27483725460997229263960428348365612370021039626997669645815051348194512126780,1766820105243087041267848467410591423984541569332480386830530571262689280,38748131728086141902045184738781673057012674580850123611775224979685161391530,69384792353001271197629677163681322448408382984002377064500932218519406877030,74791261875045117543909293473957731164537037408088068850276057025372509021530,47758914264825885812511211922575687583893765287659609921400432991106998299030,108980789846627054521413687601639940367329328948349412028320065128531728855280,88308363762157126473937686472773082041133955376306495604609977949715320062780,6812858349604805914495659803712364574194335145297180029814253892370233815280,74923773375009194977548770071221150377448544728661316016366971374485341821530,88545956380090072790159392124722907538099386645334143213677514870908363422780,108581696364216811362792914055554285774387395378806239247075901803390473015280,41000827370138526494783018653940509977384191317491629610613088737478595421530,27484653571322869521181039573617754817983550505228707683320526124296219902780,108980789870415242746057602006365077305575465488360825199415453742397364695280,68112993669009526718639914404748178602423086963928390655666124351644724795030,23159477939526384940705103816638246646252499121216490907060826482502605720780,69474900178368668635478955400245856353429156736688212390618113844441217853030,88545956394362550156856423699378401526972486343058921236788761581710058142780,47679407360089946896761848772665804726522494329407402280708802144705400379030,92362287821687618165581208906542223796275209332660619505060820050535395832780,46407296884314924227186920370277863970088253332873502857951449321763621149030,6811299390689140907695916582751212329629713911751065435356387057486240215280,77044541857157486189583011883514255251582496176774891089616762210869565871530,38748131737002583667925376348372125839746140777003486844558916551768586671530]
def signs : Signs 256 55 := fun s j => if (negMasks[j.val]!).testBit s.val then -1 else 1
def parity : Fin 55 → ℤ := fun j => (counts[j.val]! : ℤ) % 2
def low : Array ℤ := #[1,1,1,-2,1,1,-2,-2,-1,-1,-2,1,-2,-1,-1,1,-2,-1,-1,-2,-1,-1,-2,-2,-1,1,-2,-2,-1,-1,-2,-2,-2,-1,-1,-4,-1,-1,-2,-1,-1,-1,-2,-2,-1,-1,-2,-1,-1,-2,-1,-2,-2,-1,-2]
def high : Array ℤ := #[1,1,1,2,1,1,2,2,1,1,2,1,2,1,1,1,2,1,1,2,1,1,2,2,1,1,2,2,1,1,2,2,2,1,1,4,1,1,2,1,1,1,2,2,1,1,2,1,1,2,1,2,2,1,2]
def bounds : Box 55 := fun j => (low[j.val]!, high[j.val]!)
end N9

namespace N16
def columns : Array ℕ := #[1,2,3,4,8,9,10,11,16,20,23,28,32,33,34,35,40,41,42,43,45,47,49,56,64,68,74,78,80,82,84,93,99,101,114,127,128,132,139,140,144,148,151,155,163,166,180,186,192,196,197,198,208,209,212,217,232,233,244,254]
def counts : Array ℕ := #[5,3,4,3,5,3,5,6,5,4,3,3,3,4,6,4,4,4,5,3,3,6,4,3,3,6,5,4,5,5,5,4,4,4,4,5,5,4,5,4,3,4,5,3,6,4,3,4,4,4,6,4,6,5,3,3,3,5,6,5]
def distinguished : Array Bool := #[true,true,false,true,true,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
def negMasks : Array ℕ := #[77194726158210796949047323339125271902179989777093709359638389338608753093290,92633671389852956338856788006950326282615987732512451231566067206330503711948,46316835694926478169428394003475163141307993866256225615783033603165251855974,108980789870415242751596221184647442685430573802955824978313020242741769072880,115341536360906404779899502576747487978354537254490211650198994186870666100480,38747547371241995355747489146876109242728477358930305476238724609651864393130,23428749573309113470917086460901833495603265379818324241446670694208104051660,69385142967107759125408294518824660736978901317154267945822832440539385076070,115790322417210952336529717160220497262186272106556906860092653394915770695680,6812858325817343631128823690335239218795627826582083631172443717816089047280,47679407360089946895654158741542210985067119431572642342017522346728469665430,108581696387819157208156895413185285640639031045235615051175752365691278135280,115792089210356248762697446947946071893095522863849111501270640965525260206080,38597363088092047361481507689809914604481482155810672192548175683433666357930,23158417863639207081238319838182683146758674014202984330803682627015347588300,69475253536997727921967883393064377519927098439026047916037161796270303897190,450552903159932272164681675088934154465983440165217748160031361154940993280,77044541857157486191659096114095627184024661963705303443585045551557106095530,92363339647956996975557979001896965789936397668413320582670048389637539115980,46406946275558464623861330338492949972201190554289269165415039875396240054630,41000311761158637288367606966327771640702930893804086645737980050191381341530,68033484333157773965836223827153663298194229196229999244123279176215674907030,77194137209189341279650540413471443237670442375549195153138647361471680719530,115339783263624639849593903595715663354425339736274050685326221375548252225280,115792089237316195417293883273301227089774477609353836086800156426807153786880,6811299366900952677513383002322830547394270029996557842901117513206045143280,92363339664007081948916946930999451179398966057760491250319915570867615839180,27483725460997229267257738598471456350666780222578920933913094739035049214780,1766820105243093318178024834441792323898330994954864297175246224087777280,92632611297789810482865881192049661207221648733915478312987762058596051045580,108979230911498851786903711162734699927497722334430864803933159731367573975280,74791261875045117542077510348558792098126556730240124574815839695901840221530,46316835700318467502858521962116265831245739417358763166250744362972637193830,40867796209335112110422300530479706727533149810082754294025780767215494781530,23159477955701859293394552371980943444098347850401008720858664343922613144780,68033174967769840440887906939858451149165141500841470725624743655717445659030,115792089237316195423570985008687907852929702298719625575994209400481361428480,6811299366900952671974763824040465168139660009967920058318129595258214871280,46406946270208436298162690489863247116358610199509517345139156645113122691430,108583243214759545124827266097641189854324913509191302642918359763559985975280,1766820105243087041267848467410591423984541569332480386830530571262689280,108979230911498851792442161318352668634174116854512296319148169774590654935280,68112681877226248527916826267145696868142817237158684879612667558083382843030,69384792353001271197629677163681322448408382984002377064500932218519406877030,46316835700318467501603101615623530333410942699967012551114770095719527638630,27245197481876723626008575445966362062218390363502804014574028129211466398780,6812858349604805914495659803712364574194335145297180029814253892370233815280,92362287805638022994470539159166979583106626404090732934324826667571622392780,6277101735386680763835789423207666416083908700390324961280,108980789870415242746057602006365077305575465488360825199415453742397364695280,40867796201405716033694789337003579466988167947640100959833238091142964861530,27245197467603810691222226803131279899270708439495956111916794960892084894780,115790322417210952330252806983853466060605814352159933874175401206379829985280,38597952019140479505629721011174116548644718326373731401579922269815476431530,6812858325817343636667273845953207926072502315755883324628842707700742615280,77043957509230053519449779394454103854212890666064913956024363140944804271530,450552903159932278392934366833049951792480800956454810064881383217561665280,77044541857157486189583011883514255251582496176774891089616762210869565871530,108979230887711389503536875051936616400653347175501074684282335165330029015280,88307435665993325899092735810887445594046697744999897886175064780961000702780]
def signs : Signs 256 60 := fun s j => if (negMasks[j.val]!).testBit s.val then -1 else 1
def parity : Fin 60 → ℤ := fun j => (counts[j.val]! : ℤ) % 2
def low : Array ℤ := #[1,1,-4,1,1,-3,-5,-6,1,-4,-3,-3,1,-4,-6,-4,-4,-4,-5,-3,-3,-6,-4,-3,1,-6,-5,-4,-5,-5,-5,-4,-4,-4,-4,-5,1,-4,-5,-4,-3,-4,-5,-3,-6,-4,-3,-4,-4,-4,-6,-4,-6,-5,-3,-3,-3,-5,-6,-5]
def high : Array ℤ := #[5,3,4,3,5,3,5,6,5,4,3,3,3,4,6,4,4,4,5,3,3,6,4,3,3,6,5,4,5,5,5,4,4,4,4,5,5,4,5,4,3,4,5,3,6,4,3,4,4,4,6,4,6,5,3,3,3,5,6,5]
def bounds : Box 60 := fun j => (low[j.val]!, high[j.val]!)
end N16

namespace N29
def columns : Array ℕ := #[1,2,4,8,16,17,18,19,21,32,33,37,41,45,53,55,56,64,66,70,74,78,81,85,94,96,102,103,105,107,117,128,129,130,131,138,144,145,146,147,149,154,159,162,170,173,191,196,202,203,223,234,243,252,255]
def counts : Array ℕ := #[3,3,9,9,3,6,6,3,1,1,18,9,9,18,2,3,3,1,18,9,9,18,3,2,3,4,6,9,6,9,1,3,6,6,3,1,6,3,3,6,6,6,2,3,2,3,1,3,2,3,1,1,6,6,2]
def distinguished : Array Bool := #[true,true,true,true,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
def negMasks : Array ℕ := #[77194726158210796949047323339125271902179989777093709359638389338608753093290,92633671389852956338856788006950326282615987732512451231566067206330503711948,108980789870415242751596221184647442685430573802955824978313020242741769072880,115341536360906404779899502576747487978354537254490211650198994186870666100480,115790322417210952336529717160220497262186272106556906860092653394915770695680,38597952019140479503537417619051772814784565741574740406274171540303496194730,23159477939526384936938957710818027925304224468578307115510475169381041294540,69474900178368668636734337435519262593745248287567606987801564282148405995110,74923773382938349072004382109013525495914780501566348149247574766003390077530,115792089210356248762697446947946071893095522863849111501270640965525260206080,38597363088092047361481507689809914604481482155810672192548175683433666357930,74924293027981083314994890870109282740299854253711114220182276992653239933530,77044541857157486191659096114095627184024661963705303443585045551557106095530,41000311761158637288367606966327771640702930893804086645737980050191381341530,40868315862307000446022214937466757475721359942177123372602449041443227261530,68112681872468756071243459044470271797183171767206177208004597781464567355030,115339783263624639849593903595715663354425339736274050685326221375548252225280,115792089237316195417293883273301227089774477609353836086800156426807153786880,23158417847463239088480458042969590028751301166900149579485973350246211439820,88546891769712384732348758205556627954179425714514516525825396698406876625980,92363339664007081948916946930999451179398966057760491250319915570867615839180,27483725460997229267257738598471456350666780222578920933913094739035049214780,77194137218175715917941263997513791304738690333428724404872664256534057167530,40868315854377846353412752951547038593014082332283421091660669428152895101530,88307435680154733406311124623930662635319808248175998618885477849458060542780,26959946667150639793205513449688727755512687752338553799036926689280,27245197481876723629331746951388308968251675791892732113463371777822638750780,68112993664251889072603407688662502246096097846462798655150598746001206843030,38747547380158709233987973125173652601574943737212711931292331897271081391530,69385142961757730798464004131846134721671021490184824072790668067967854877030,74923773375009194975702620020208174751407857275182670891723952621620266621530,115792089237316195423570985008687907852929702298719625575994209400481361428480,38597363079105398474523661669562635951203422344187167500973652871781632617130,23158417847463239084714197001737581570858166353280675885969541566041686854860,69475253542389717254142591005212744711893934326000150730981875483261524141670,92363339664007081952653898547786074357464138732752576043497698080486891205580,1766820105243087041267848467410591423984541569332480386830530571262689280,77194137218175715920033567389636135038371994929903931866176112495084998863530,92632611297789810486632027297869879927761597007570851743333968887987746098380,46317189058947526786836647573168645259592790774570092111860399709279504393830,40868315854377846351566602899674382357455284158922943919922332747078534781530,23429801415628577254252938526331848361314820379273996885412371360268038648780,47758914264825885812511211922575687583893765287659609921400432991106998299030,92633671373676988342332665170505224706307141231380090425570857728667676363980,23428749589359198448013006006790942063536167550202573290196781265429975544780,74791777476157558135203378042360136212467749579201511789107228640489206621530,68033174967769840441986976814586020296185472942017473465198213963843346459030,108980789870415242746057602006365077305575465488360825199415453742397364695280,23428749573309113474654038077688456674073599160949736543628919842689503736780,69385142967107759124162643979895786344155456723443797178428749391045585181030,68033174972490309609960703210872856829470350273949793044826447311773868059030,92363339647956996971821027386850496311540499251938578345527138376399966712780,46317189064339351572321845793556283765857498568479302349096655554045246269030,7210392873099384066273420326771467814282149979187588908985004042282505015280,47758914269546354982683078068829456704164423862093743397580034411621752859030]
def signs : Signs 256 55 := fun s j => if (negMasks[j.val]!).testBit s.val then -1 else 1
def parity : Fin 55 → ℤ := fun j => (counts[j.val]! : ℤ) % 2
def low : Array ℤ := #[1,1,1,1,1,-6,-6,-3,-1,1,-6,-5,-5,-6,-2,-3,-3,1,-6,-5,-5,-6,-3,-2,-3,-4,-6,-5,-6,-5,-1,1,-6,-6,-3,-1,-6,-3,-3,-6,-6,-6,-2,-3,-2,-3,-1,-3,-2,-3,-1,-1,-6,-6,-2]
def high : Array ℤ := #[3,3,5,5,3,6,6,3,1,1,6,5,5,6,2,3,3,1,6,5,5,6,3,2,3,4,6,5,6,5,1,3,6,6,3,1,6,3,3,6,6,6,2,3,2,3,1,3,2,3,1,1,6,6,2]
def bounds : Box 55 := fun j => (low[j.val]!, high[j.val]!)
end N29

end LightsOutBounds

end

section

/- Signed column imbalances connect a finite Walsh certificate to the square
Lights Out board. Averaging over the unused kernel coordinates removes the
columns outside the projected character space. -/

namespace LightsOutBridge.Walsh

open OMA.S_oeis_a353071
open scoped BigOperators

def spin (z : ZMod 2) : ℤ := if z = 0 then -1 else 1

def phase (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

theorem spin_translate (a q : ZMod 2) : spin (a + q) = spin a * phase q := by
  rcases binary_cases a with rfl | rfl <;> rcases binary_cases q with rfl | rfl <;> decide

theorem twice_weight {n : ℕ} (a : Board n) :
    2 * (weight a : ℤ) = (n:ℤ)^2 + ∑ c, spin (a c) := by
  rw [weight_eq_sum, Nat.cast_sum, Finset.mul_sum]
  have he : ∀ z : ZMod 2, 2 * (bitWeight z : ℤ) = 1 + spin z := by decide
  simp_rw [he]
  simp [Finset.sum_add_distrib, Cell, sq]

def fiber {n k : ℕ} (tag : Cell n → Option (Fin k)) (j : Fin k) : Finset (Cell n) :=
  Finset.univ.filter (fun c => tag c = some j)

def imbalance {n k : ℕ} (tag : Cell n → Option (Fin k)) (a : Board n) (j : Fin k) : ℤ :=
  ∑ c ∈ fiber tag j, spin (a c)

theorem imbalance_bounds {n k : ℕ} (tag : Cell n → Option (Fin k)) (a : Board n) (j : Fin k) :
    -((fiber tag j).card:ℤ) ≤ imbalance tag a j ∧
    imbalance tag a j ≤ (fiber tag j).card ∧
    imbalance tag a j % 2 = ((fiber tag j).card:ℤ) % 2 := by
  generalize hs : fiber tag j = s
  unfold imbalance
  rw [hs]
  clear hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    simp only [Finset.sum_insert hc, Finset.card_insert_of_notMem hc, Nat.cast_add, Nat.cast_one]
    have hz : spin (a c) = -1 ∨ spin (a c) = 1 := by by_cases h : a c = 0 <;> simp [spin,h]
    rcases hz with hz | hz <;> rw [hz] <;> omega

def selectedSign {r k : ℕ} (sig : Fin r → Fin k → ℤ) (s : Fin r) :
    Option (Fin k) → ℤ
  | none => 0
  | some j => sig s j

theorem collect_signs {n r k : ℕ} (tag : Cell n → Option (Fin k))
    (a : Board n) (sig : Fin r → Fin k → ℤ) (s : Fin r) :
    ∑ c, spin (a c) * selectedSign sig s (tag c) = ∑ j, sig s j * imbalance tag a j := by
  simp only [imbalance, fiber, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  cases tag c with
  | none => simp [selectedSign]
  | some j => simp [selectedSign, mul_ite, mul_comm]

theorem rows_of_weight {n r k t K : ℕ} (ht : 0 < t) (a : Board n)
    (q : Fin r → Fin t → Board n) (tag : Cell n → Option (Fin k)) (fixed : Finset (Cell n))
    (sig : Fin r → Fin k → ℤ) (h : ℤ)
    (hsize : (n:ℤ)^2 + fixed.card - 2*(K+1:ℤ) ≤ h)
    (hq : ∀ s u, K < weight (a + q s u))
    (htable : ∀ s c, ∑ u, phase (q s u c) =
        (t:ℤ) * (selectedSign sig s (tag c) + if c ∈ fixed then 1 else 0)) :
    ∀ s, -h ≤ ∑ j, sig s j * imbalance tag a j := by
  intro s
  have lower (u : Fin t) : 2*(K+1:ℤ) - (n:ℤ)^2 ≤ ∑ c, spin (a c) * phase (q s u c) := by
    have he := twice_weight (a + q s u)
    simp only [Pi.add_apply, spin_translate] at he
    have hb := hq s u
    omega
  have hl := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) (fun u _ => lower u)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
  rw [Finset.sum_comm] at hl
  simp_rw [← Finset.mul_sum, htable, mul_left_comm (spin _) (t:ℤ),
    ← Finset.mul_sum, mul_add, Finset.sum_add_distrib, collect_signs] at hl
  have hp : (0:ℤ) < t := by exact_mod_cast ht
  have hv := (mul_le_mul_iff_right₀ hp).mp hl
  have hfixed : ∑ c : Cell n, spin (a c) * (if c ∈ fixed then 1 else 0) ≤ (fixed.card:ℤ) := by
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    calc
      _ ≤ ∑ _c ∈ fixed, (1:ℤ) := by
        apply Finset.sum_le_sum
        intro c _
        simp only [spin]
        split <;> decide
      _ = _ := by simp
  linarith

theorem column_clip {r k : ℕ} (hr : 0 < r) (sig : Fin r → Fin k → ℤ) (h : ℤ)
    (x : Fin k → ℤ) (rows : ∀ s, -h ≤ ∑ j, sig s j * x j)
    (hsign : ∀ s j, sig s j = 1 ∨ sig s j = -1)
    (hmean : ∀ j, ∑ s, sig s j = 0)
    (horth : ∀ i j, ∑ s, sig s i * sig s j = if i = j then r else 0) :
    ∀ j, -h ≤ x j ∧ x j ≤ h := by
  intro i
  have step (b : ℤ) (hb : b = 1 ∨ b = -1) : -h ≤ b * x i := by
    have hn (s : Fin r) : 0 ≤ 1 + b * sig s i := by
      rcases hb with rfl | rfl <;> rcases hsign s i with hs | hs <;> norm_num [hs]
    have hl := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r)))
      (fun s _ => mul_le_mul_of_nonneg_left (rows s) (hn s))
    have vleft : ∑ s, (1 + b * sig s i) * (-h) = (r:ℤ)*(-h) := by
      simp [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hmean]
    have dsum (j : Fin k) : ∑ s, (1 + b * sig s i) * sig s j =
        b * (if i = j then (r:ℤ) else 0) := by
      simp [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hmean, horth]
    have vright : ∑ s, (1 + b * sig s i) * (∑ j, sig s j * x j) = (r:ℤ)*(b*x i) := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, dsum]
      simp [mul_ite, mul_comm, mul_left_comm]
    rw [vleft,vright] at hl
    exact (mul_le_mul_iff_right₀ (show (0:ℤ) < r by exact_mod_cast hr)).mp hl
  have hh := step 1 (Or.inl rfl)
  have hh' := step (-1) (Or.inr rfl)
  constructor <;> linarith

theorem quiet_add {n : ℕ} {a b : Board n} (ha : Quiet a) (hb : Quiet b) : Quiet (a+b) := by
  simpa [Quiet, Matrix.mulVec_add, ha, hb] using congrArg₂ (· + ·) ha hb

theorem normalize {n k g : ℕ} (tag : Cell n → Option (Fin k))
    (pin : Fin g → Fin k) (G : Fin g → Board n) (hG : ∀ i, Quiet (G i))
    (hpin : ∀ i j c, tag c = some (pin j) → G i c = if i = j then 1 else 0)
    (a : Board n) :
    ∃ q : Board n, Quiet q ∧ ∀ i, 0 ≤ imbalance tag (a + q) (pin i) := by
  let v : Fin g → ZMod 2 := fun i => if imbalance tag a (pin i) < 0 then 1 else 0
  let q : Board n := ∑ i, v i • G i
  refine ⟨q, ?_, ?_⟩
  · change (toggleMatrix n).mulVec (∑ i, v i • G i) = 0
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, show ∀ i, (toggleMatrix n).mulVec (G i) = 0 from hG, smul_zero, Finset.sum_const_zero]
  · intro j
    have eqv {c : Cell n} (hc : c ∈ fiber tag (pin j)) : q c = v j := by
      have hpc : tag c = some (pin j) := (Finset.mem_filter.mp hc).2
      simp [q, Finset.sum_apply, hpin _ _ _ hpc, smul_eq_mul, mul_ite]
    have hi : imbalance tag (a+q) (pin j) = imbalance tag a (pin j) * phase (v j) := by
      unfold imbalance
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c hc
      simp [spin_translate, eqv hc]
    rw [hi]
    by_cases h : imbalance tag a (pin j) < 0
    · simpa [v,h,phase] using (le_of_lt h)
    · simpa [v,h,phase] using (le_of_not_gt h)

def roundedUpper (m h : ℤ) : ℤ := min m h - (min m h - m) % 2

def roundedLower (m h : ℤ) (pinned : Bool) : ℤ :=
  if pinned then max 1 (-roundedUpper m h) else -roundedUpper m h

theorem in_box {m h x : ℤ} {pinned : Bool} (hm : -m ≤ x ∧ x ≤ m)
    (hh : -h ≤ x ∧ x ≤ h) (hp : x % 2 = m % 2)
    (hpos : pinned = true → 0 < x) :
    roundedLower m h pinned ≤ x ∧ x ≤ roundedUpper m h := by
  simp only [roundedLower, roundedUpper]
  cases pinned <;> simp_all <;> omega

/- If the normalized integer row system is infeasible, every solvable board
has a press pattern of weight at most K. The finite numerical hypotheses
describe only the chosen quiet generators, projected columns and sign table. -/
theorem worstCost_le {n r k t g K : ℕ} (hr : 0 < r) (ht : 0 < t)
    (tag : Cell n → Option (Fin k)) (fixed : Finset (Cell n))
    (q : Fin r → Fin t → Board n) (hq : ∀ s u, Quiet (q s u))
    (sig : Fin r → Fin k → ℤ) (h : ℤ)
    (hsize : (n:ℤ)^2 + fixed.card - 2*(K+1:ℤ) ≤ h)
    (htable : ∀ s c, ∑ u, phase (q s u c) =
        (t:ℤ) * (selectedSign sig s (tag c) + if c ∈ fixed then 1 else 0))
    (hsign : ∀ s j, sig s j = 1 ∨ sig s j = -1)
    (hmean : ∀ j, ∑ s, sig s j = 0)
    (horth : ∀ i j, ∑ s, sig s i * sig s j = if i = j then r else 0)
    (pin : Fin g → Fin k) (G : Fin g → Board n) (hG : ∀ i, Quiet (G i))
    (hpin : ∀ i j c, tag c = some (pin j) → G i c = if i = j then 1 else 0)
    (m : Fin k → ℤ) (hm : ∀ j, m j = (fiber tag j).card)
    (pinned : Fin k → Bool) (hmarked : ∀ j, pinned j = true → ∃ i, pin i = j)
    (hodd : ∀ j, pinned j = true → m j % 2 = 1)
    (infeasible : ∀ x : Fin k → ℤ,
      (∀ j, roundedLower (m j) h (pinned j) ≤ x j ∧ x j ≤ roundedUpper (m j) h) →
      (∀ j, x j % 2 = m j % 2) → ¬ ∀ s, -h ≤ ∑ j, sig s j * x j) :
    worstCost n ≤ K := by
  apply worstCost_le_of_quiet
  intro a
  by_contra! bad
  obtain ⟨u, hu, hpos⟩ := normalize tag pin G hG hpin a
  let x := imbalance tag (a+u)
  have rows : ∀ s, -h ≤ ∑ j, sig s j * x j := by
    apply rows_of_weight ht (a+u) q tag fixed sig h hsize _ htable
    intro s v
    simpa only [add_assoc] using bad (u + q s v) (quiet_add hu (hq s v))
  have bounds (j : Fin k) : -m j ≤ x j ∧ x j ≤ m j ∧ x j % 2 = m j % 2 := by
    rw [hm j]
    exact imbalance_bounds tag (a+u) j
  apply infeasible x _ (fun j => (bounds j).2.2) rows
  intro j
  apply in_box ⟨(bounds j).1,(bounds j).2.1⟩ (column_clip hr sig h x rows hsign hmean horth j)
    (bounds j).2.2
  intro hj
  obtain ⟨i, hi⟩ := hmarked j hj
  have hp : 0 ≤ x j := hi ▸ hpos i
  have h1 := hodd j hj
  have h2 := (bounds j).2.2
  omega

end LightsOutBridge.Walsh

end

section

namespace LightsOutBridge.Walsh

open OMA.S_oeis_a353071
open scoped BigOperators

theorem phase_translate (a q : ZMod 2) : phase (a + q) = phase a * phase q := by
  rcases binary_cases a with rfl | rfl <;> rcases binary_cases q with rfl | rfl <;> decide

def maskSign (m s : ℕ) : ℤ := if m.testBit s then -1 else 1

theorem mask_phase (m s : ℕ) : phase (bitAt m s) = maskSign m s := by
  cases h : m.testBit s <;> simp [maskSign,phase,bitAt,h]

theorem mask_mul (a b s : ℕ) : maskSign a s * maskSign b s = maskSign (a ^^^ b) s := by
  rw [← mask_phase, ← mask_phase, ← phase_translate, ← bitAt_xor, mask_phase]

theorem quiet_by_xor {n : ℕ} (b : Cell n → ℕ)
    (hb : ∀ c, xorFold (neighbors c) b = 0) (s : ℕ) : Quiet (fun c => bitAt (b c) s) := by
  funext c
  rw [mulVec_apply_neighbors, ← bitAt_fold, hb]
  simp [bitAt]

def splitBoard {n : ℕ} (b e : Cell n → ℕ) (s t : ℕ) : Board n :=
  fun c => bitAt (b c) s + bitAt (e c) t

theorem split_quiet {n : ℕ} (b e : Cell n → ℕ) (s u : ℕ)
    (hb : ∀ c, xorFold (neighbors c) b = 0) (he : ∀ c, xorFold (neighbors c) e = 0) :
    Quiet (splitBoard b e s u) := quiet_add (quiet_by_xor b hb s) (quiet_by_xor e he u)

theorem split_table {n r t k : ℕ} (b e : Cell n → ℕ) (neg : Fin k → ℕ)
    (tag : Cell n → Option (Fin k)) (fixed : Finset (Cell n))
    (ha : ∀ c j, tag c = some j → b c = neg j ∧ e c = 0 ∧ c ∉ fixed)
    (hf : ∀ c ∈ fixed, b c = 0 ∧ e c = 0)
    (he : ∀ c, tag c = none → c ∉ fixed → ∑ u : Fin t, maskSign (e c) u.val = 0)
    (s : Fin r) (c : Cell n) :
    ∑ u : Fin t, phase (splitBoard b e s.val u.val c) =
      (t:ℤ)*(selectedSign (fun (i : Fin r) j => maskSign (neg j) i.val) s (tag c) +
        if c ∈ fixed then 1 else 0) := by
  simp_rw [splitBoard, phase_translate, mask_phase, ← Finset.mul_sum]
  cases h : tag c with
  | none =>
    by_cases hfixed : c ∈ fixed
    · obtain ⟨hb, hh⟩ := hf c hfixed
      simp [hb,hh,maskSign,hfixed,selectedSign]
    · simp [hfixed, selectedSign, he c h hfixed]
  | some j =>
    obtain ⟨hb,hh,hf'⟩ := ha c j h
    simp [hb,hh,maskSign,hf',selectedSign,mul_comm]

theorem pin_table {n k g : ℕ} (b : Cell n → ℕ) (neg : Fin k → ℕ)
    (tag : Cell n → Option (Fin k)) (pin : Fin g → Fin k) (shift : Fin g → ℕ)
    (ha : ∀ c j, tag c = some j → b c = neg j)
    (hp : ∀ i j, bitAt (neg (pin j)) (shift i) = if i = j then 1 else 0) :
    ∀ i j c, tag c = some (pin j) → bitAt (b c) (shift i) = if i = j then 1 else 0 := by
  intro i j c h
  rw [ha c (pin j) h, hp]

/- All signed scalar products are values of a single precomputed character-mean table. -/
theorem sign_tables {r k u : ℕ} (neg : Fin k → ℕ)
    (all : Fin u → ℕ) (mean : Fin u → ℤ)
    (hmean : ∀ i, ∑ s : Fin r, maskSign (all i) s.val = mean i)
    (i₁ : Fin k → Fin u) (i₂ : Fin k → Fin k → Fin u)
    (h₁ : ∀ j, neg j = all (i₁ j) ∧ mean (i₁ j) = 0)
    (h₂ : ∀ i j, neg i ^^^ neg j = all (i₂ i j) ∧
      mean (i₂ i j) = if i = j then r else 0) :
    (∀ j, ∑ s : Fin r, maskSign (neg j) s.val = 0) ∧
    (∀ i j, ∑ s : Fin r, maskSign (neg i) s.val * maskSign (neg j) s.val =
      if i = j then r else 0) := by
  constructor
  · intro j
    rw [(h₁ j).1, hmean, (h₁ j).2]
  · intro i j
    simp_rw [mask_mul]
    rw [(h₂ i j).1, hmean, (h₂ i j).2]

end LightsOutBridge.Walsh

end

section

namespace LightsOutBridge.Walsh

namespace H1
def masks : Array ℕ := #[0x0]
def mask (s : Fin 1) : ℕ := masks[s.val]!
def mean (s : Fin 1) : ℤ := if s = 0 then 1 else 0
end H1

namespace H4
def masks : Array ℕ := #[0x0, 0xa, 0xc, 0x6]
def mask (s : Fin 4) : ℕ := masks[s.val]!
def mean (s : Fin 4) : ℤ := if s = 0 then 4 else 0
end H4

namespace H16
def masks : Array ℕ := #[0x0, 0xaaaa, 0xcccc, 0x6666, 0xf0f0, 0x5a5a, 0x3c3c, 0x9696, 0xff00, 0x55aa, 0x33cc, 0x9966, 0xff0, 0xa55a, 0xc33c, 0x6996]
def mask (s : Fin 16) : ℕ := masks[s.val]!
def mean (s : Fin 16) : ℤ := if s = 0 then 16 else 0
end H16

namespace H256
def masks : Array ℕ := #[0x0, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0x6666666666666666666666666666666666666666666666666666666666666666, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a, 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c, 0x9696969696969696969696969696969696969696969696969696969696969696, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0x55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa, 0x33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc, 0x9966996699669966996699669966996699669966996699669966996699669966, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0, 0xa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55a, 0xc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33c, 0x6996699669966996699669966996699669966996699669966996699669966996, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0x5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa, 0x3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc, 0x9999666699996666999966669999666699996666999966669999666699996666, 0xf0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f0, 0xa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5a, 0xc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3c, 0x6969969669699696696996966969969669699696696996966969969669699696, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00, 0xaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aa, 0xcc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cc, 0x6699996666999966669999666699996666999966669999666699996666999966, 0xf00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0, 0x5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a, 0x3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c, 0x9669699696696996966969969669699696696996966969969669699696696996, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0x55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa, 0x33333333cccccccc33333333cccccccc33333333cccccccc33333333cccccccc, 0x9999999966666666999999996666666699999999666666669999999966666666, 0xf0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0, 0xa5a5a5a55a5a5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a5a5a, 0xc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3c, 0x6969696996969696696969699696969669696969969696966969696996969696, 0xff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff00, 0xaa55aa5555aa55aaaa55aa5555aa55aaaa55aa5555aa55aaaa55aa5555aa55aa, 0xcc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cc, 0x6699669999669966669966999966996666996699996699666699669999669966, 0xf00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff00ff0, 0x5aa55aa5a55aa55a5aa55aa5a55aa55a5aa55aa5a55aa55a5aa55aa5a55aa55a, 0x3cc33cc3c33cc33c3cc33cc3c33cc33c3cc33cc3c33cc33c3cc33cc3c33cc33c, 0x9669966969966996966996696996699696699669699669969669966969966996, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000, 0xaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaa, 0xcccc33333333cccccccc33333333cccccccc33333333cccccccc33333333cccc, 0x6666999999996666666699999999666666669999999966666666999999996666, 0xf0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0, 0x5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a, 0x3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c, 0x9696696969699696969669696969969696966969696996969696696969699696, 0xff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00, 0x55aaaa55aa5555aa55aaaa55aa5555aa55aaaa55aa5555aa55aaaa55aa5555aa, 0x33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc, 0x9966669966999966996666996699996699666699669999669966669966999966, 0xff0f00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff0, 0xa55a5aa55aa5a55aa55a5aa55aa5a55aa55a5aa55aa5a55aa55a5aa55aa5a55a, 0xc33c3cc33cc3c33cc33c3cc33cc3c33cc33c3cc33cc3c33cc33c3cc33cc3c33c, 0x6996966996696996699696699669699669969669966969966996966996696996, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0x5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa, 0x3333333333333333cccccccccccccccc3333333333333333cccccccccccccccc, 0x9999999999999999666666666666666699999999999999996666666666666666, 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0, 0xa5a5a5a5a5a5a5a55a5a5a5a5a5a5a5aa5a5a5a5a5a5a5a55a5a5a5a5a5a5a5a, 0xc3c3c3c3c3c3c3c33c3c3c3c3c3c3c3cc3c3c3c3c3c3c3c33c3c3c3c3c3c3c3c, 0x6969696969696969969696969696969669696969696969699696969696969696, 0xff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff00, 0xaa55aa55aa55aa5555aa55aa55aa55aaaa55aa55aa55aa5555aa55aa55aa55aa, 0xcc33cc33cc33cc3333cc33cc33cc33cccc33cc33cc33cc3333cc33cc33cc33cc, 0x6699669966996699996699669966996666996699669966999966996699669966, 0xf00ff00ff00ff00f0ff00ff00ff00ff0f00ff00ff00ff00f0ff00ff00ff00ff0, 0x5aa55aa55aa55aa5a55aa55aa55aa55a5aa55aa55aa55aa5a55aa55aa55aa55a, 0x3cc33cc33cc33cc3c33cc33cc33cc33c3cc33cc33cc33cc3c33cc33cc33cc33c, 0x9669966996699669699669966996699696699669966996696996699669966996, 0xffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff0000, 0xaaaa5555aaaa55555555aaaa5555aaaaaaaa5555aaaa55555555aaaa5555aaaa, 0xcccc3333cccc33333333cccc3333cccccccc3333cccc33333333cccc3333cccc, 0x6666999966669999999966669999666666669999666699999999666699996666, 0xf0f00f0ff0f00f0f0f0ff0f00f0ff0f0f0f00f0ff0f00f0f0f0ff0f00f0ff0f0, 0x5a5aa5a55a5aa5a5a5a55a5aa5a55a5a5a5aa5a55a5aa5a5a5a55a5aa5a55a5a, 0x3c3cc3c33c3cc3c3c3c33c3cc3c33c3c3c3cc3c33c3cc3c3c3c33c3cc3c33c3c, 0x9696696996966969696996966969969696966969969669696969969669699696, 0xff0000ffff0000ff00ffff0000ffff00ff0000ffff0000ff00ffff0000ffff00, 0x55aaaa5555aaaa55aa5555aaaa5555aa55aaaa5555aaaa55aa5555aaaa5555aa, 0x33cccc3333cccc33cc3333cccc3333cc33cccc3333cccc33cc3333cccc3333cc, 0x9966669999666699669999666699996699666699996666996699996666999966, 0xff0f00f0ff0f00ff00f0ff0f00f0ff00ff0f00f0ff0f00ff00f0ff0f00f0ff0, 0xa55a5aa5a55a5aa55aa5a55a5aa5a55aa55a5aa5a55a5aa55aa5a55a5aa5a55a, 0xc33c3cc3c33c3cc33cc3c33c3cc3c33cc33c3cc3c33c3cc33cc3c33c3cc3c33c, 0x6996966969969669966969969669699669969669699696699669699696696996, 0xffffffffffffffff0000000000000000ffffffffffffffff00000000, 0xaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaa, 0xcccccccc3333333333333333cccccccccccccccc3333333333333333cccccccc, 0x6666666699999999999999996666666666666666999999999999999966666666, 0xf0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0, 0x5a5a5a5aa5a5a5a5a5a5a5a55a5a5a5a5a5a5a5aa5a5a5a5a5a5a5a55a5a5a5a, 0x3c3c3c3cc3c3c3c3c3c3c3c33c3c3c3c3c3c3c3cc3c3c3c3c3c3c3c33c3c3c3c, 0x9696969669696969696969699696969696969696696969696969696996969696, 0xff00ff0000ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ffff00ff00, 0x55aa55aaaa55aa55aa55aa5555aa55aa55aa55aaaa55aa55aa55aa5555aa55aa, 0x33cc33cccc33cc33cc33cc3333cc33cc33cc33cccc33cc33cc33cc3333cc33cc, 0x9966996666996699669966999966996699669966669966996699669999669966, 0xff00ff0f00ff00ff00ff00f0ff00ff00ff00ff0f00ff00ff00ff00f0ff00ff0, 0xa55aa55a5aa55aa55aa55aa5a55aa55aa55aa55a5aa55aa55aa55aa5a55aa55a, 0xc33cc33c3cc33cc33cc33cc3c33cc33cc33cc33c3cc33cc33cc33cc3c33cc33c, 0x6996699696699669966996696996699669966996966996699669966969966996, 0xffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000, 0x5555aaaaaaaa5555aaaa55555555aaaa5555aaaaaaaa5555aaaa55555555aaaa, 0x3333cccccccc3333cccc33333333cccc3333cccccccc3333cccc33333333cccc, 0x9999666666669999666699999999666699996666666699996666999999996666, 0xf0ff0f0f0f00f0ff0f00f0f0f0ff0f00f0ff0f0f0f00f0ff0f00f0f0f0ff0f0, 0xa5a55a5a5a5aa5a55a5aa5a5a5a55a5aa5a55a5a5a5aa5a55a5aa5a5a5a55a5a, 0xc3c33c3c3c3cc3c33c3cc3c3c3c33c3cc3c33c3c3c3cc3c33c3cc3c3c3c33c3c, 0x6969969696966969969669696969969669699696969669699696696969699696, 0xffff00ff0000ffff0000ff00ffff0000ffff00ff0000ffff0000ff00ffff00, 0xaa5555aa55aaaa5555aaaa55aa5555aaaa5555aa55aaaa5555aaaa55aa5555aa, 0xcc3333cc33cccc3333cccc33cc3333cccc3333cc33cccc3333cccc33cc3333cc, 0x6699996699666699996666996699996666999966996666999966669966999966, 0xf00f0ff00ff0f00f0ff0f00ff00f0ff0f00f0ff00ff0f00f0ff0f00ff00f0ff0, 0x5aa5a55aa55a5aa5a55a5aa55aa5a55a5aa5a55aa55a5aa5a55a5aa55aa5a55a, 0x3cc3c33cc33c3cc3c33c3cc33cc3c33c3cc3c33cc33c3cc3c33c3cc33cc3c33c, 0x9669699669969669699696699669699696696996699696696996966996696996, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000, 0x55555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x33333333333333333333333333333333cccccccccccccccccccccccccccccccc, 0x9999999999999999999999999999999966666666666666666666666666666666, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a55a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a, 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c, 0x6969696969696969696969696969696996969696969696969696969696969696, 0xff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00ff00ff00ff00ff00, 0xaa55aa55aa55aa55aa55aa55aa55aa5555aa55aa55aa55aa55aa55aa55aa55aa, 0xcc33cc33cc33cc33cc33cc33cc33cc3333cc33cc33cc33cc33cc33cc33cc33cc, 0x6699669966996699669966996699669999669966996699669966996699669966, 0xf00ff00ff00ff00ff00ff00ff00ff00f0ff00ff00ff00ff00ff00ff00ff00ff0, 0x5aa55aa55aa55aa55aa55aa55aa55aa5a55aa55aa55aa55aa55aa55aa55aa55a, 0x3cc33cc33cc33cc33cc33cc33cc33cc3c33cc33cc33cc33cc33cc33cc33cc33c, 0x9669966996699669966996699669966969966996699669966996699669966996, 0xffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000, 0xaaaa5555aaaa5555aaaa5555aaaa55555555aaaa5555aaaa5555aaaa5555aaaa, 0xcccc3333cccc3333cccc3333cccc33333333cccc3333cccc3333cccc3333cccc, 0x6666999966669999666699996666999999996666999966669999666699996666, 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0f0f0ff0f00f0ff0f00f0ff0f00f0ff0f0, 0x5a5aa5a55a5aa5a55a5aa5a55a5aa5a5a5a55a5aa5a55a5aa5a55a5aa5a55a5a, 0x3c3cc3c33c3cc3c33c3cc3c33c3cc3c3c3c33c3cc3c33c3cc3c33c3cc3c33c3c, 0x9696696996966969969669699696696969699696696996966969969669699696, 0xff0000ffff0000ffff0000ffff0000ff00ffff0000ffff0000ffff0000ffff00, 0x55aaaa5555aaaa5555aaaa5555aaaa55aa5555aaaa5555aaaa5555aaaa5555aa, 0x33cccc3333cccc3333cccc3333cccc33cc3333cccc3333cccc3333cccc3333cc, 0x9966669999666699996666999966669966999966669999666699996666999966, 0xff0f00f0ff0f00f0ff0f00f0ff0f00ff00f0ff0f00f0ff0f00f0ff0f00f0ff0, 0xa55a5aa5a55a5aa5a55a5aa5a55a5aa55aa5a55a5aa5a55a5aa5a55a5aa5a55a, 0xc33c3cc3c33c3cc3c33c3cc3c33c3cc33cc3c33c3cc3c33c3cc3c33c3cc3c33c, 0x6996966969969669699696696996966996696996966969969669699696696996, 0xffffffff00000000ffffffffffffffff00000000ffffffff00000000, 0xaaaaaaaa55555555aaaaaaaa5555555555555555aaaaaaaa55555555aaaaaaaa, 0xcccccccc33333333cccccccc3333333333333333cccccccc33333333cccccccc, 0x6666666699999999666666669999999999999999666666669999999966666666, 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0, 0x5a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a, 0x3c3c3c3cc3c3c3c33c3c3c3cc3c3c3c3c3c3c3c33c3c3c3cc3c3c3c33c3c3c3c, 0x9696969669696969969696966969696969696969969696966969696996969696, 0xff00ff0000ff00ffff00ff0000ff00ff00ff00ffff00ff0000ff00ffff00ff00, 0x55aa55aaaa55aa5555aa55aaaa55aa55aa55aa5555aa55aaaa55aa5555aa55aa, 0x33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc, 0x9966996666996699996699666699669966996699996699666699669999669966, 0xff00ff0f00ff00f0ff00ff0f00ff00ff00ff00f0ff00ff0f00ff00f0ff00ff0, 0xa55aa55a5aa55aa5a55aa55a5aa55aa55aa55aa5a55aa55a5aa55aa5a55aa55a, 0xc33cc33c3cc33cc3c33cc33c3cc33cc33cc33cc3c33cc33c3cc33cc3c33cc33c, 0x6996699696699669699669969669966996699669699669969669966969966996, 0xffff00000000ffffffff00000000ffff0000ffffffff00000000ffffffff0000, 0x5555aaaaaaaa55555555aaaaaaaa5555aaaa55555555aaaaaaaa55555555aaaa, 0x3333cccccccc33333333cccccccc3333cccc33333333cccccccc33333333cccc, 0x9999666666669999999966666666999966669999999966666666999999996666, 0xf0ff0f0f0f00f0f0f0ff0f0f0f00f0ff0f00f0f0f0ff0f0f0f00f0f0f0ff0f0, 0xa5a55a5a5a5aa5a5a5a55a5a5a5aa5a55a5aa5a5a5a55a5a5a5aa5a5a5a55a5a, 0xc3c33c3c3c3cc3c3c3c33c3c3c3cc3c33c3cc3c3c3c33c3c3c3cc3c3c3c33c3c, 0x6969969696966969696996969696696996966969696996969696696969699696, 0xffff00ff0000ff00ffff00ff0000ffff0000ff00ffff00ff0000ff00ffff00, 0xaa5555aa55aaaa55aa5555aa55aaaa5555aaaa55aa5555aa55aaaa55aa5555aa, 0xcc3333cc33cccc33cc3333cc33cccc3333cccc33cc3333cc33cccc33cc3333cc, 0x6699996699666699669999669966669999666699669999669966669966999966, 0xf00f0ff00ff0f00ff00f0ff00ff0f00f0ff0f00ff00f0ff00ff0f00ff00f0ff0, 0x5aa5a55aa55a5aa55aa5a55aa55a5aa5a55a5aa55aa5a55aa55a5aa55aa5a55a, 0x3cc3c33cc33c3cc33cc3c33cc33c3cc3c33c3cc33cc3c33cc33c3cc33cc3c33c, 0x9669699669969669966969966996966969969669966969966996966996696996, 0xffffffffffffffffffffffffffffffff0000000000000000, 0xaaaaaaaaaaaaaaaa55555555555555555555555555555555aaaaaaaaaaaaaaaa, 0xcccccccccccccccc33333333333333333333333333333333cccccccccccccccc, 0x6666666666666666999999999999999999999999999999996666666666666666, 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0, 0x5a5a5a5a5a5a5a5aa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a55a5a5a5a5a5a5a5a, 0x3c3c3c3c3c3c3c3cc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33c3c3c3c3c3c3c3c, 0x9696969696969696696969696969696969696969696969699696969696969696, 0xff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00, 0x55aa55aa55aa55aaaa55aa55aa55aa55aa55aa55aa55aa5555aa55aa55aa55aa, 0x33cc33cc33cc33cccc33cc33cc33cc33cc33cc33cc33cc3333cc33cc33cc33cc, 0x9966996699669966669966996699669966996699669966999966996699669966, 0xff00ff00ff00ff0f00ff00ff00ff00ff00ff00ff00ff00f0ff00ff00ff00ff0, 0xa55aa55aa55aa55a5aa55aa55aa55aa55aa55aa55aa55aa5a55aa55aa55aa55a, 0xc33cc33cc33cc33c3cc33cc33cc33cc33cc33cc33cc33cc3c33cc33cc33cc33c, 0x6996699669966996966996699669966996699669966996696996699669966996, 0xffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff0000, 0x5555aaaa5555aaaaaaaa5555aaaa5555aaaa5555aaaa55555555aaaa5555aaaa, 0x3333cccc3333cccccccc3333cccc3333cccc3333cccc33333333cccc3333cccc, 0x9999666699996666666699996666999966669999666699999999666699996666, 0xf0ff0f00f0ff0f0f0f00f0ff0f00f0ff0f00f0ff0f00f0f0f0ff0f00f0ff0f0, 0xa5a55a5aa5a55a5a5a5aa5a55a5aa5a55a5aa5a55a5aa5a5a5a55a5aa5a55a5a, 0xc3c33c3cc3c33c3c3c3cc3c33c3cc3c33c3cc3c33c3cc3c3c3c33c3cc3c33c3c, 0x6969969669699696969669699696696996966969969669696969969669699696, 0xffff0000ffff00ff0000ffff0000ffff0000ffff0000ff00ffff0000ffff00, 0xaa5555aaaa5555aa55aaaa5555aaaa5555aaaa5555aaaa55aa5555aaaa5555aa, 0xcc3333cccc3333cc33cccc3333cccc3333cccc3333cccc33cc3333cccc3333cc, 0x6699996666999966996666999966669999666699996666996699996666999966, 0xf00f0ff0f00f0ff00ff0f00f0ff0f00f0ff0f00f0ff0f00ff00f0ff0f00f0ff0, 0x5aa5a55a5aa5a55aa55a5aa5a55a5aa5a55a5aa5a55a5aa55aa5a55a5aa5a55a, 0x3cc3c33c3cc3c33cc33c3cc3c33c3cc3c33c3cc3c33c3cc33cc3c33c3cc3c33c, 0x9669699696696996699696696996966969969669699696699669699696696996, 0xffffffff0000000000000000ffffffff00000000ffffffffffffffff00000000, 0x55555555aaaaaaaaaaaaaaaa55555555aaaaaaaa5555555555555555aaaaaaaa, 0x33333333cccccccccccccccc33333333cccccccc3333333333333333cccccccc, 0x9999999966666666666666669999999966666666999999999999999966666666, 0xf0f0f0ff0f0f0f0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0, 0xa5a5a5a55a5a5a5a5a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5a5a5a5a55a5a5a5a, 0xc3c3c3c33c3c3c3c3c3c3c3cc3c3c3c33c3c3c3cc3c3c3c3c3c3c3c33c3c3c3c, 0x6969696996969696969696966969696996969696696969696969696996969696, 0xff00ffff00ff00ff00ff0000ff00ffff00ff0000ff00ff00ff00ffff00ff00, 0xaa55aa5555aa55aa55aa55aaaa55aa5555aa55aaaa55aa55aa55aa5555aa55aa, 0xcc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cc, 0x6699669999669966996699666699669999669966669966996699669999669966, 0xf00ff00f0ff00ff00ff00ff0f00ff00f0ff00ff0f00ff00ff00ff00f0ff00ff0, 0x5aa55aa5a55aa55aa55aa55a5aa55aa5a55aa55a5aa55aa55aa55aa5a55aa55a, 0x3cc33cc3c33cc33cc33cc33c3cc33cc3c33cc33c3cc33cc33cc33cc3c33cc33c, 0x9669966969966996699669969669966969966996966996699669966969966996, 0xffffffff0000ffff00000000ffffffff00000000ffff0000ffffffff0000, 0xaaaa55555555aaaa5555aaaaaaaa55555555aaaaaaaa5555aaaa55555555aaaa, 0xcccc33333333cccc3333cccccccc33333333cccccccc3333cccc33333333cccc, 0x6666999999996666999966666666999999996666666699996666999999996666, 0xf0f00f0f0f0ff0f00f0ff0f0f0f00f0f0f0ff0f0f0f00f0ff0f00f0f0f0ff0f0, 0x5a5aa5a5a5a55a5aa5a55a5a5a5aa5a5a5a55a5a5a5aa5a55a5aa5a5a5a55a5a, 0x3c3cc3c3c3c33c3cc3c33c3c3c3cc3c3c3c33c3c3c3cc3c33c3cc3c3c3c33c3c, 0x9696696969699696696996969696696969699696969669699696696969699696, 0xff0000ff00ffff0000ffff00ff0000ff00ffff00ff0000ffff0000ff00ffff00, 0x55aaaa55aa5555aaaa5555aa55aaaa55aa5555aa55aaaa5555aaaa55aa5555aa, 0x33cccc33cc3333cccc3333cc33cccc33cc3333cc33cccc3333cccc33cc3333cc, 0x9966669966999966669999669966669966999966996666999966669966999966, 0xff0f00ff00f0ff0f00f0ff00ff0f00ff00f0ff00ff0f00f0ff0f00ff00f0ff0, 0xa55a5aa55aa5a55a5aa5a55aa55a5aa55aa5a55aa55a5aa5a55a5aa55aa5a55a, 0xc33c3cc33cc3c33c3cc3c33cc33c3cc33cc3c33cc33c3cc3c33c3cc33cc3c33c, 0x6996966996696996966969966996966996696996699696696996966996696996]
def mask (s : Fin 256) : ℕ := masks[s.val]!
def mean (s : Fin 256) : ℤ := if s = 0 then 256 else 0
end H256
end LightsOutBridge.Walsh

namespace LightsOutBridge.Walsh
def packedCharacterWord256 : ℕ := 0x6996966996696996966969966996966996696996699696696996966996696996c33c3cc33cc3c33c3cc3c33cc33c3cc33cc3c33cc33c3cc3c33c3cc33cc3c33ca55a5aa55aa5a55a5aa5a55aa55a5aa55aa5a55aa55a5aa5a55a5aa55aa5a55a0ff0f00ff00f0ff0f00f0ff00ff0f00ff00f0ff00ff0f00f0ff0f00ff00f0ff0996666996699996666999966996666996699996699666699996666996699996633cccc33cc3333cccc3333cc33cccc33cc3333cc33cccc3333cccc33cc3333cc55aaaa55aa5555aaaa5555aa55aaaa55aa5555aa55aaaa5555aaaa55aa5555aaff0000ff00ffff0000ffff00ff0000ff00ffff00ff0000ffff0000ff00ffff0096966969696996966969969696966969696996969696696996966969696996963c3cc3c3c3c33c3cc3c33c3c3c3cc3c3c3c33c3c3c3cc3c33c3cc3c3c3c33c3c5a5aa5a5a5a55a5aa5a55a5a5a5aa5a5a5a55a5a5a5aa5a55a5aa5a5a5a55a5af0f00f0f0f0ff0f00f0ff0f0f0f00f0f0f0ff0f0f0f00f0ff0f00f0f0f0ff0f06666999999996666999966666666999999996666666699996666999999996666cccc33333333cccc3333cccccccc33333333cccccccc3333cccc33333333ccccaaaa55555555aaaa5555aaaaaaaa55555555aaaaaaaa5555aaaa55555555aaaa0000ffffffff0000ffff00000000ffffffff00000000ffff0000ffffffff000096699669699669966996699696699669699669969669966996699669699669963cc33cc3c33cc33cc33cc33c3cc33cc3c33cc33c3cc33cc33cc33cc3c33cc33c5aa55aa5a55aa55aa55aa55a5aa55aa5a55aa55a5aa55aa55aa55aa5a55aa55af00ff00f0ff00ff00ff00ff0f00ff00f0ff00ff0f00ff00ff00ff00f0ff00ff06699669999669966996699666699669999669966669966996699669999669966cc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33ccaa55aa5555aa55aa55aa55aaaa55aa5555aa55aaaa55aa55aa55aa5555aa55aa00ff00ffff00ff00ff00ff0000ff00ffff00ff0000ff00ff00ff00ffff00ff006969696996969696969696966969696996969696696969696969696996969696c3c3c3c33c3c3c3c3c3c3c3cc3c3c3c33c3c3c3cc3c3c3c3c3c3c3c33c3c3c3ca5a5a5a55a5a5a5a5a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5a5a5a5a55a5a5a5a0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0999999996666666666666666999999996666666699999999999999996666666633333333cccccccccccccccc33333333cccccccc3333333333333333cccccccc55555555aaaaaaaaaaaaaaaa55555555aaaaaaaa5555555555555555aaaaaaaaffffffff0000000000000000ffffffff00000000ffffffffffffffff0000000096696996966969966996966969969669699696696996966996696996966969963cc3c33c3cc3c33cc33c3cc3c33c3cc3c33c3cc3c33c3cc33cc3c33c3cc3c33c5aa5a55a5aa5a55aa55a5aa5a55a5aa5a55a5aa5a55a5aa55aa5a55a5aa5a55af00f0ff0f00f0ff00ff0f00f0ff0f00f0ff0f00f0ff0f00ff00f0ff0f00f0ff06699996666999966996666999966669999666699996666996699996666999966cc3333cccc3333cc33cccc3333cccc3333cccc3333cccc33cc3333cccc3333ccaa5555aaaa5555aa55aaaa5555aaaa5555aaaa5555aaaa55aa5555aaaa5555aa00ffff0000ffff00ff0000ffff0000ffff0000ffff0000ff00ffff0000ffff006969969669699696969669699696696996966969969669696969969669699696c3c33c3cc3c33c3c3c3cc3c33c3cc3c33c3cc3c33c3cc3c3c3c33c3cc3c33c3ca5a55a5aa5a55a5a5a5aa5a55a5aa5a55a5aa5a55a5aa5a5a5a55a5aa5a55a5a0f0ff0f00f0ff0f0f0f00f0ff0f00f0ff0f00f0ff0f00f0f0f0ff0f00f0ff0f099996666999966666666999966669999666699996666999999996666999966663333cccc3333cccccccc3333cccc3333cccc3333cccc33333333cccc3333cccc5555aaaa5555aaaaaaaa5555aaaa5555aaaa5555aaaa55555555aaaa5555aaaaffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff00006996699669966996966996699669966996699669966996696996699669966996c33cc33cc33cc33c3cc33cc33cc33cc33cc33cc33cc33cc3c33cc33cc33cc33ca55aa55aa55aa55a5aa55aa55aa55aa55aa55aa55aa55aa5a55aa55aa55aa55a0ff00ff00ff00ff0f00ff00ff00ff00ff00ff00ff00ff00f0ff00ff00ff00ff0996699669966996666996699669966996699669966996699996699669966996633cc33cc33cc33cccc33cc33cc33cc33cc33cc33cc33cc3333cc33cc33cc33cc55aa55aa55aa55aaaa55aa55aa55aa55aa55aa55aa55aa5555aa55aa55aa55aaff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff0096969696969696966969696969696969696969696969696996969696969696963c3c3c3c3c3c3c3cc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33c3c3c3c3c3c3c3c5a5a5a5a5a5a5a5aa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a55a5a5a5a5a5a5a5af0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f06666666666666666999999999999999999999999999999996666666666666666cccccccccccccccc33333333333333333333333333333333ccccccccccccccccaaaaaaaaaaaaaaaa55555555555555555555555555555555aaaaaaaaaaaaaaaa0000000000000000ffffffffffffffffffffffffffffffff000000000000000096696996699696699669699669969669699696699669699669969669966969963cc3c33cc33c3cc33cc3c33cc33c3cc3c33c3cc33cc3c33cc33c3cc33cc3c33c5aa5a55aa55a5aa55aa5a55aa55a5aa5a55a5aa55aa5a55aa55a5aa55aa5a55af00f0ff00ff0f00ff00f0ff00ff0f00f0ff0f00ff00f0ff00ff0f00ff00f0ff06699996699666699669999669966669999666699669999669966669966999966cc3333cc33cccc33cc3333cc33cccc3333cccc33cc3333cc33cccc33cc3333ccaa5555aa55aaaa55aa5555aa55aaaa5555aaaa55aa5555aa55aaaa55aa5555aa00ffff00ff0000ff00ffff00ff0000ffff0000ff00ffff00ff0000ff00ffff006969969696966969696996969696696996966969696996969696696969699696c3c33c3c3c3cc3c3c3c33c3c3c3cc3c33c3cc3c3c3c33c3c3c3cc3c3c3c33c3ca5a55a5a5a5aa5a5a5a55a5a5a5aa5a55a5aa5a5a5a55a5a5a5aa5a5a5a55a5a0f0ff0f0f0f00f0f0f0ff0f0f0f00f0ff0f00f0f0f0ff0f0f0f00f0f0f0ff0f099996666666699999999666666669999666699999999666666669999999966663333cccccccc33333333cccccccc3333cccc33333333cccccccc33333333cccc5555aaaaaaaa55555555aaaaaaaa5555aaaa55555555aaaaaaaa55555555aaaaffff00000000ffffffff00000000ffff0000ffffffff00000000ffffffff00006996699696699669699669969669966996699669699669969669966969966996c33cc33c3cc33cc3c33cc33c3cc33cc33cc33cc3c33cc33c3cc33cc3c33cc33ca55aa55a5aa55aa5a55aa55a5aa55aa55aa55aa5a55aa55a5aa55aa5a55aa55a0ff00ff0f00ff00f0ff00ff0f00ff00ff00ff00f0ff00ff0f00ff00f0ff00ff0996699666699669999669966669966996699669999669966669966999966996633cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc55aa55aaaa55aa5555aa55aaaa55aa55aa55aa5555aa55aaaa55aa5555aa55aaff00ff0000ff00ffff00ff0000ff00ff00ff00ffff00ff0000ff00ffff00ff0096969696696969699696969669696969696969699696969669696969969696963c3c3c3cc3c3c3c33c3c3c3cc3c3c3c3c3c3c3c33c3c3c3cc3c3c3c33c3c3c3c5a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5a5a5a5a55a5a5a5aa5a5a5a55a5a5a5af0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f06666666699999999666666669999999999999999666666669999999966666666cccccccc33333333cccccccc3333333333333333cccccccc33333333ccccccccaaaaaaaa55555555aaaaaaaa5555555555555555aaaaaaaa55555555aaaaaaaa00000000ffffffff00000000ffffffffffffffff00000000ffffffff000000006996966969969669699696696996966996696996966969969669699696696996c33c3cc3c33c3cc3c33c3cc3c33c3cc33cc3c33c3cc3c33c3cc3c33c3cc3c33ca55a5aa5a55a5aa5a55a5aa5a55a5aa55aa5a55a5aa5a55a5aa5a55a5aa5a55a0ff0f00f0ff0f00f0ff0f00f0ff0f00ff00f0ff0f00f0ff0f00f0ff0f00f0ff0996666999966669999666699996666996699996666999966669999666699996633cccc3333cccc3333cccc3333cccc33cc3333cccc3333cccc3333cccc3333cc55aaaa5555aaaa5555aaaa5555aaaa55aa5555aaaa5555aaaa5555aaaa5555aaff0000ffff0000ffff0000ffff0000ff00ffff0000ffff0000ffff0000ffff0096966969969669699696696996966969696996966969969669699696696996963c3cc3c33c3cc3c33c3cc3c33c3cc3c3c3c33c3cc3c33c3cc3c33c3cc3c33c3c5a5aa5a55a5aa5a55a5aa5a55a5aa5a5a5a55a5aa5a55a5aa5a55a5aa5a55a5af0f00f0ff0f00f0ff0f00f0ff0f00f0f0f0ff0f00f0ff0f00f0ff0f00f0ff0f06666999966669999666699996666999999996666999966669999666699996666cccc3333cccc3333cccc3333cccc33333333cccc3333cccc3333cccc3333ccccaaaa5555aaaa5555aaaa5555aaaa55555555aaaa5555aaaa5555aaaa5555aaaa0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff000096699669966996699669966996699669699669966996699669966996699669963cc33cc33cc33cc33cc33cc33cc33cc3c33cc33cc33cc33cc33cc33cc33cc33c5aa55aa55aa55aa55aa55aa55aa55aa5a55aa55aa55aa55aa55aa55aa55aa55af00ff00ff00ff00ff00ff00ff00ff00f0ff00ff00ff00ff00ff00ff00ff00ff06699669966996699669966996699669999669966996699669966996699669966cc33cc33cc33cc33cc33cc33cc33cc3333cc33cc33cc33cc33cc33cc33cc33ccaa55aa55aa55aa55aa55aa55aa55aa5555aa55aa55aa55aa55aa55aa55aa55aa00ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00ff00ff00ff00ff006969696969696969696969696969696996969696969696969696969696969696c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ca5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a55a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0999999999999999999999999999999996666666666666666666666666666666633333333333333333333333333333333cccccccccccccccccccccccccccccccc55555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffff0000000000000000000000000000000096696996699696696996966996696996966969966996966969969669966969963cc3c33cc33c3cc3c33c3cc33cc3c33c3cc3c33cc33c3cc3c33c3cc33cc3c33c5aa5a55aa55a5aa5a55a5aa55aa5a55a5aa5a55aa55a5aa5a55a5aa55aa5a55af00f0ff00ff0f00f0ff0f00ff00f0ff0f00f0ff00ff0f00f0ff0f00ff00f0ff06699996699666699996666996699996666999966996666999966669966999966cc3333cc33cccc3333cccc33cc3333cccc3333cc33cccc3333cccc33cc3333ccaa5555aa55aaaa5555aaaa55aa5555aaaa5555aa55aaaa5555aaaa55aa5555aa00ffff00ff0000ffff0000ff00ffff0000ffff00ff0000ffff0000ff00ffff006969969696966969969669696969969669699696969669699696696969699696c3c33c3c3c3cc3c33c3cc3c3c3c33c3cc3c33c3c3c3cc3c33c3cc3c3c3c33c3ca5a55a5a5a5aa5a55a5aa5a5a5a55a5aa5a55a5a5a5aa5a55a5aa5a5a5a55a5a0f0ff0f0f0f00f0ff0f00f0f0f0ff0f00f0ff0f0f0f00f0ff0f00f0f0f0ff0f099996666666699996666999999996666999966666666999966669999999966663333cccccccc3333cccc33333333cccc3333cccccccc3333cccc33333333cccc5555aaaaaaaa5555aaaa55555555aaaa5555aaaaaaaa5555aaaa55555555aaaaffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff00006996699696699669966996696996699669966996966996699669966969966996c33cc33c3cc33cc33cc33cc3c33cc33cc33cc33c3cc33cc33cc33cc3c33cc33ca55aa55a5aa55aa55aa55aa5a55aa55aa55aa55a5aa55aa55aa55aa5a55aa55a0ff00ff0f00ff00ff00ff00f0ff00ff00ff00ff0f00ff00ff00ff00f0ff00ff0996699666699669966996699996699669966996666996699669966999966996633cc33cccc33cc33cc33cc3333cc33cc33cc33cccc33cc33cc33cc3333cc33cc55aa55aaaa55aa55aa55aa5555aa55aa55aa55aaaa55aa55aa55aa5555aa55aaff00ff0000ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ffff00ff0096969696696969696969696996969696969696966969696969696969969696963c3c3c3cc3c3c3c3c3c3c3c33c3c3c3c3c3c3c3cc3c3c3c3c3c3c3c33c3c3c3c5a5a5a5aa5a5a5a5a5a5a5a55a5a5a5a5a5a5a5aa5a5a5a5a5a5a5a55a5a5a5af0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f06666666699999999999999996666666666666666999999999999999966666666cccccccc3333333333333333cccccccccccccccc3333333333333333ccccccccaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaa00000000ffffffffffffffff0000000000000000ffffffffffffffff000000006996966969969669966969969669699669969669699696699669699696696996c33c3cc3c33c3cc33cc3c33c3cc3c33cc33c3cc3c33c3cc33cc3c33c3cc3c33ca55a5aa5a55a5aa55aa5a55a5aa5a55aa55a5aa5a55a5aa55aa5a55a5aa5a55a0ff0f00f0ff0f00ff00f0ff0f00f0ff00ff0f00f0ff0f00ff00f0ff0f00f0ff0996666999966669966999966669999669966669999666699669999666699996633cccc3333cccc33cc3333cccc3333cc33cccc3333cccc33cc3333cccc3333cc55aaaa5555aaaa55aa5555aaaa5555aa55aaaa5555aaaa55aa5555aaaa5555aaff0000ffff0000ff00ffff0000ffff00ff0000ffff0000ff00ffff0000ffff0096966969969669696969969669699696969669699696696969699696696996963c3cc3c33c3cc3c3c3c33c3cc3c33c3c3c3cc3c33c3cc3c3c3c33c3cc3c33c3c5a5aa5a55a5aa5a5a5a55a5aa5a55a5a5a5aa5a55a5aa5a5a5a55a5aa5a55a5af0f00f0ff0f00f0f0f0ff0f00f0ff0f0f0f00f0ff0f00f0f0f0ff0f00f0ff0f06666999966669999999966669999666666669999666699999999666699996666cccc3333cccc33333333cccc3333cccccccc3333cccc33333333cccc3333ccccaaaa5555aaaa55555555aaaa5555aaaaaaaa5555aaaa55555555aaaa5555aaaa0000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff000096699669966996696996699669966996966996699669966969966996699669963cc33cc33cc33cc3c33cc33cc33cc33c3cc33cc33cc33cc3c33cc33cc33cc33c5aa55aa55aa55aa5a55aa55aa55aa55a5aa55aa55aa55aa5a55aa55aa55aa55af00ff00ff00ff00f0ff00ff00ff00ff0f00ff00ff00ff00f0ff00ff00ff00ff06699669966996699996699669966996666996699669966999966996699669966cc33cc33cc33cc3333cc33cc33cc33cccc33cc33cc33cc3333cc33cc33cc33ccaa55aa55aa55aa5555aa55aa55aa55aaaa55aa55aa55aa5555aa55aa55aa55aa00ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff006969696969696969969696969696969669696969696969699696969696969696c3c3c3c3c3c3c3c33c3c3c3c3c3c3c3cc3c3c3c3c3c3c3c33c3c3c3c3c3c3c3ca5a5a5a5a5a5a5a55a5a5a5a5a5a5a5aa5a5a5a5a5a5a5a55a5a5a5a5a5a5a5a0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f099999999999999996666666666666666999999999999999966666666666666663333333333333333cccccccccccccccc3333333333333333cccccccccccccccc5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000ffffffffffffffff00000000000000006996966996696996699696699669699669969669966969966996966996696996c33c3cc33cc3c33cc33c3cc33cc3c33cc33c3cc33cc3c33cc33c3cc33cc3c33ca55a5aa55aa5a55aa55a5aa55aa5a55aa55a5aa55aa5a55aa55a5aa55aa5a55a0ff0f00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff0996666996699996699666699669999669966669966999966996666996699996633cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc55aaaa55aa5555aa55aaaa55aa5555aa55aaaa55aa5555aa55aaaa55aa5555aaff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff0096966969696996969696696969699696969669696969969696966969696996963c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a5a5aa5a5a5a55a5af0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f06666999999996666666699999999666666669999999966666666999999996666cccc33333333cccccccc33333333cccccccc33333333cccccccc33333333ccccaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaa0000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000096699669699669969669966969966996966996696996699696699669699669963cc33cc3c33cc33c3cc33cc3c33cc33c3cc33cc3c33cc33c3cc33cc3c33cc33c5aa55aa5a55aa55a5aa55aa5a55aa55a5aa55aa5a55aa55a5aa55aa5a55aa55af00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff00ff06699669999669966669966999966996666996699996699666699669999669966cc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33ccaa55aa5555aa55aaaa55aa5555aa55aaaa55aa5555aa55aaaa55aa5555aa55aa00ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff006969696996969696696969699696969669696969969696966969696996969696c3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3ca5a5a5a55a5a5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a5a5a0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0999999996666666699999999666666669999999966666666999999996666666633333333cccccccc33333333cccccccc33333333cccccccc33333333cccccccc55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000096696996966969969669699696696996966969969669699696696996966969963cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55af00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff06699996666999966669999666699996666999966669999666699996666999966cc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333ccaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aa00ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff006969969669699696696996966969969669699696696996966969969669699696c3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3ca5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5a0f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f099996666999966669999666699996666999966669999666699996666999966663333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaaffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00006996699669966996699669966996699669966996699669966996699669966996c33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33ca55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55a0ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0996699669966996699669966996699669966996699669966996699669966996633cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aaff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0096969696969696969696969696969696969696969696969696969696969696963c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5af0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f06666666666666666666666666666666666666666666666666666666666666666ccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000000000000000
end LightsOutBridge.Walsh

end

section

namespace LightsOutBridge.Walsh.H16
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem means : ∀ j, ∑ s : Fin 16, maskSign (mask j) s.val = mean j := by decide
end LightsOutBridge.Walsh.H16

end

section

namespace LightsOutBridge.Walsh.Grid4
open OMA.S_oeis_a353071
open LightsOutBounds.N4



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def codesWord : ℕ := 0x6de9b5a78964a215
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def codes (i : ℕ) : ℕ := (codesWord >>> (4 * i)) &&& 0xf
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tagsWord : ℕ := 0x4ab7938567428103
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tags (i : ℕ) : ℕ := (tagsWord >>> (4 * i)) &&& 0xf
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pinsWord : ℕ := 0xc88
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pins (i : ℕ) : ℕ := (pinsWord >>> (3 * i)) &&& 0x7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def code (c : Cell 4) : ℕ := codes (cellId c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tag (c : Cell 4) : Option (Fin 12) :=
  let v := tags (cellId c)
  if h : v < 12 then some ⟨v,h⟩ else none
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixed : Finset (Cell 4) := Finset.univ.filter fun c => code c = 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def neg (j : Fin 12) : ℕ := negMasks[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row16Word : ℕ := 0x6996c33ca55a0ff0996633cc55aaff0096963c3c5a5af0f06666ccccaaaa0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row16 (i : ℕ) : ℕ := (row16Word >>> (16 * i)) &&& 0xffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row1Word : ℕ := 0x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row1 (i : ℕ) : ℕ := (row1Word >>> (1 * i)) &&& 0x1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def b (c : Cell 4) : ℕ := row16 (code c % 16)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def e (c : Cell 4) : ℕ := row1 ((code c / 16) % 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pin (i : Fin 4) : Fin 12 := Fin.ofNat 12 (pins i.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shift (i : Fin 4) : ℕ := 2 ^ i.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def marked (j : Fin 12) : Bool := distinguished[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def m (j : Fin 12) : ℤ := counts[j.val]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem quiet_b : ∀ c, xorFold (neighbors c) b = 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem quiet_e : ∀ c, xorFold (neighbors c) e = 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem active : ∀ c j, tag c = some j → b c = neg j ∧ e c = 0 ∧ c ∉ fixed := by
  have h : ∀ c, (tag c).all (fun j => decide (b c = neg j ∧ e c = 0 ∧ code c ≠ 0)) = true := by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel)
  intro c j hj
  specialize h c
  simpa [hj, fixed] using h
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fixed_data : ∀ c ∈ fixed, b c = 0 ∧ e c = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ c, code c = 0 → b c = 0 ∧ e c = 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem remaining : ∀ c, tag c = none → c ∉ fixed → ∑ u : Fin 1, maskSign (e c) u.val = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ c, tag c = none → code c ≠ 0 → ∑ u : Fin 1, maskSign (e c) u.val = 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sizes : ∀ j, m j = (fiber tag j).card := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem scalar_products :
    (∀ j, ∑ s : Fin 16, signs s j = 0) ∧
    (∀ i j, ∑ s : Fin 16, signs s i * signs s j = ((if i=j then 16 else 0 : ℕ):ℤ)) := by
  apply sign_tables neg H16.mask H16.mean H16.means
    (fun j => Fin.ofNat 16 columns[j.val]!)
    (fun i j => Fin.ofNat 16 (columns[i.val]! ^^^ columns[j.val]!)) <;> (intro i; fin_cases i <;> decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixedInRowWord : ℕ := 0x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixedInRow (i : ℕ) : ℕ := (fixedInRowWord >>> (1 * i)) &&& 0x1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fixed_card : fixed.card = 0 := by
  rw [fixed, Finset.card_filter, Fintype.sum_prod_type]
  have hr (r : Fin 4) : (∑ c : Fin 4, if code (r,c) = 0 then 1 else 0) = fixedInRow r.val := by
    fin_cases r <;> decide +kernel
  simp_rw [hr]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem upper_of_infeasible (bad : ∀ x : Fin 12 → ℤ,
    (∀ j, (bounds j).1 ≤ x j ∧ x j ≤ (bounds j).2) →
    (∀ j, x j % 2 = parity j % 2) → ¬ ∀ s, -0 ≤ ∑ j, signs s j * x j) :
    worstCost 4 ≤ 7 := by
  refine worstCost_le (r := 16) (t := 1) (by decide +kernel) (by decide +kernel) tag fixed
    (fun s u => splitBoard b e s.val u.val)
    (fun s u => split_quiet b e s.val u.val quiet_b quiet_e) signs 0 (by rw [fixed_card]; decide +kernel)
    (split_table b e neg tag fixed active fixed_data remaining)
    ?_ scalar_products.1 scalar_products.2 pin (fun i c => bitAt (b c) (shift i))
    (fun i => quiet_by_xor b quiet_b (shift i))
    (pin_table b neg tag pin shift (fun c j hj => (active c j hj).1) (by decide +kernel))
    m sizes marked (by decide +kernel) (by decide +kernel) ?_
  · intro s j
    change maskSign (neg j) s.val = 1 ∨ maskSign (neg j) s.val = -1
    unfold maskSign
    split <;> simp
  · intro x box p
    apply bad x
    · intro j
      have conv : ∀ i, bounds i = (roundedLower (m i) 0 (marked i), roundedUpper (m i) 0) := by decide +kernel
      rw [conv]
      exact box j
    · intro j
      simpa [parity,m] using p j


end LightsOutBridge.Walsh.Grid4

end

section

namespace LightsOutBridge.Walsh.H256
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem means : ∀ j, ∑ s : Fin 256, maskSign (mask j) s.val = mean j := by decide
end LightsOutBridge.Walsh.H256

end

section

namespace LightsOutBridge.Walsh.Grid9
open OMA.S_oeis_a353071
open LightsOutBounds.N9



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def codesWord : ℕ := 0x8e679bd29fb49d6e17e9722ed6f9b647e47915d211d306bc88b48a2ea43e129084c752479f66996f006f99669fd7c4aee490725732be8cdb17b506da8ebd138084d740f920be1210880804db9fbd020111
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def codes (i : ℕ) : ℕ := (codesWord >>> (8 * i)) &&& 0xff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tagsWord : ℕ := 0x1e521ba39a254ad57330da8434609b86bc3a5b99c3243877dab514234e05b75a04e3c6c9747d748daddcca9c3c9ea8865ac4fd8bac715b102ce3a81006
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tags (i : ℕ) : ℕ := (tagsWord >>> (6 * i)) &&& 0x3f
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pinsWord : ℕ := 0xcbd6520820
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pins (i : ℕ) : ℕ := (pinsWord >>> (5 * i)) &&& 0x1f
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def code (c : Cell 9) : ℕ := codes (cellId c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tag (c : Cell 9) : Option (Fin 55) :=
  let v := tags (cellId c)
  if h : v < 55 then some ⟨v,h⟩ else none
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixed : Finset (Cell 9) := Finset.univ.filter fun c => code c = 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def neg (j : Fin 55) : ℕ := negMasks[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row256Word : ℕ := LightsOutBridge.Walsh.packedCharacterWord256
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row256 (i : ℕ) : ℕ := (row256Word >>> (256 * i)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row1Word : ℕ := 0x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row1 (i : ℕ) : ℕ := (row1Word >>> (1 * i)) &&& 0x1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def b (c : Cell 9) : ℕ := row256 (code c % 256)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def e (c : Cell 9) : ℕ := row1 ((code c / 256) % 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pin (i : Fin 8) : Fin 55 := Fin.ofNat 55 (pins i.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shift (i : Fin 8) : ℕ := 2 ^ i.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def marked (j : Fin 55) : Bool := distinguished[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def m (j : Fin 55) : ℤ := counts[j.val]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem quiet_b : ∀ c, xorFold (neighbors c) b = 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem quiet_e : ∀ c, xorFold (neighbors c) e = 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem active : ∀ c j, tag c = some j → b c = neg j ∧ e c = 0 ∧ c ∉ fixed := by
  have h : ∀ c, (tag c).all (fun j => decide (b c = neg j ∧ e c = 0 ∧ code c ≠ 0)) = true := by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel)
  intro c j hj
  specialize h c
  simpa [hj, fixed] using h
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fixed_data : ∀ c ∈ fixed, b c = 0 ∧ e c = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ c, code c = 0 → b c = 0 ∧ e c = 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem remaining : ∀ c, tag c = none → c ∉ fixed → ∑ u : Fin 1, maskSign (e c) u.val = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ c, tag c = none → code c ≠ 0 → ∑ u : Fin 1, maskSign (e c) u.val = 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sizes : ∀ j, m j = (fiber tag j).card := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem scalar_products :
    (∀ j, ∑ s : Fin 256, signs s j = 0) ∧
    (∀ i j, ∑ s : Fin 256, signs s i * signs s j = ((if i=j then 256 else 0 : ℕ):ℤ)) := by
  apply sign_tables neg H256.mask H256.mean H256.means
    (fun j => Fin.ofNat 256 columns[j.val]!)
    (fun i j => Fin.ofNat 256 (columns[i.val]! ^^^ columns[j.val]!)) <;> (intro i; fin_cases i <;> decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixedInRowWord : ℕ := 0x10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixedInRow (i : ℕ) : ℕ := (fixedInRowWord >>> (1 * i)) &&& 0x1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fixed_card : fixed.card = 1 := by
  rw [fixed, Finset.card_filter, Fintype.sum_prod_type]
  have hr (r : Fin 9) : (∑ c : Fin 9, if code (r,c) = 0 then 1 else 0) = fixedInRow r.val := by
    fin_cases r <;> decide +kernel
  simp_rw [hr]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem upper_of_infeasible (bad : ∀ x : Fin 55 → ℤ,
    (∀ j, (bounds j).1 ≤ x j ∧ x j ≤ (bounds j).2) →
    (∀ j, x j % 2 = parity j % 2) → ¬ ∀ s, -6 ≤ ∑ j, signs s j * x j) :
    worstCost 9 ≤ 37 := by
  refine worstCost_le (r := 256) (t := 1) (by decide +kernel) (by decide +kernel) tag fixed
    (fun s u => splitBoard b e s.val u.val)
    (fun s u => split_quiet b e s.val u.val quiet_b quiet_e) signs 6 (by rw [fixed_card]; decide +kernel)
    (split_table b e neg tag fixed active fixed_data remaining)
    ?_ scalar_products.1 scalar_products.2 pin (fun i c => bitAt (b c) (shift i))
    (fun i => quiet_by_xor b quiet_b (shift i))
    (pin_table b neg tag pin shift (fun c j hj => (active c j hj).1) (by decide +kernel))
    m sizes marked (by decide +kernel) (by decide +kernel) ?_
  · intro s j
    change maskSign (neg j) s.val = 1 ∨ maskSign (neg j) s.val = -1
    unfold maskSign
    split <;> simp
  · intro x box p
    apply bad x
    · intro j
      have conv : ∀ i, bounds i = (roundedLower (m i) 6 (marked i), roundedUpper (m i) 6) := by decide +kernel
      rw [conv]
      exact box j
    · intro j
      simpa [parity,m] using p j


end LightsOutBridge.Walsh.Grid9

end

section

namespace LightsOutBridge.Walsh.Grid16
open OMA.S_oeis_a353071
open LightsOutBounds.N16



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def codesWord : ℕ := 0xf4fe4e9bc55d1c4a5238baa3d9727f2f0a442b1003840b0420d021c008d42250ba9b31a352d19765a6e98b4ac58cd95d2b5422d0239028500a1409c40b442ad4c5c69772314a7f17e8fe528c4ee963a328c001042a940ad00b502954208003142d2f525d8bfe31c6638c7fd1ba4af4b42a90218002d0034422c00b400184095497b463fed92fa6a3c565f49b7fc62de909d008c40a8029842194015023100b904e657f38978c8b2ff4d131e91cfea67222842a14291001d42b80089428542144e8e9c52fbab44ed18b722d5df4a397172340294408502ac003540a10229402c48ba3e84aa6c6f4381c2f63655217c5d10b80284022c4201008042344021401d0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def codes (i : ℕ) : ℕ := (codesWord >>> (8 * i)) &&& 0xff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tagsWord : ℕ := 0xebb6ebc9f2da757becde28d51994c80a51c333437013639cbeb5ac775aa1b7999aca7ddf4de3b43e841c1891711d94b6cb3aa259a8cae3b7676f982c4300034a91b41dc45e32408951575f9bb5b38278f5bdaeae4a83640740993b01d802515eaae83bdd5b6cca1eab8f35391741311a446536901c3c81e86e18d7aa7995eb55b92fbb623a54894480364e412941e359e39c95bee6f59a251feaca8a3d845911c4b009e1883a90719ace1ab73e972d582174acb51e44183b13081033d9049034
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tags (i : ℕ) : ℕ := (tagsWord >>> (6 * i)) &&& 0x3f
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pinsWord : ℕ := 0x918308103040
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pins (i : ℕ) : ℕ := (pinsWord >>> (6 * i)) &&& 0x3f
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def code (c : Cell 16) : ℕ := codes (cellId c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tag (c : Cell 16) : Option (Fin 60) :=
  let v := tags (cellId c)
  if h : v < 60 then some ⟨v,h⟩ else none
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixed : Finset (Cell 16) := Finset.univ.filter fun c => code c = 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def neg (j : Fin 60) : ℕ := negMasks[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row256Word : ℕ := LightsOutBridge.Walsh.packedCharacterWord256
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row256 (i : ℕ) : ℕ := (row256Word >>> (256 * i)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row1Word : ℕ := 0x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row1 (i : ℕ) : ℕ := (row1Word >>> (1 * i)) &&& 0x1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def b (c : Cell 16) : ℕ := row256 (code c % 256)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def e (c : Cell 16) : ℕ := row1 ((code c / 256) % 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pin (i : Fin 8) : Fin 60 := Fin.ofNat 60 (pins i.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shift (i : Fin 8) : ℕ := 2 ^ i.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def marked (j : Fin 60) : Bool := distinguished[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def m (j : Fin 60) : ℤ := counts[j.val]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem quiet_b : ∀ c, xorFold (neighbors c) b = 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem quiet_e : ∀ c, xorFold (neighbors c) e = 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem active : ∀ c j, tag c = some j → b c = neg j ∧ e c = 0 ∧ c ∉ fixed := by
  have h : ∀ c, (tag c).all (fun j => decide (b c = neg j ∧ e c = 0 ∧ code c ≠ 0)) = true := by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel)
  intro c j hj
  specialize h c
  simpa [hj, fixed] using h
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fixed_data : ∀ c ∈ fixed, b c = 0 ∧ e c = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ c, code c = 0 → b c = 0 ∧ e c = 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem remaining : ∀ c, tag c = none → c ∉ fixed → ∑ u : Fin 1, maskSign (e c) u.val = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ c, tag c = none → code c ≠ 0 → ∑ u : Fin 1, maskSign (e c) u.val = 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sizes : ∀ j, m j = (fiber tag j).card := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem scalar_products :
    (∀ j, ∑ s : Fin 256, signs s j = 0) ∧
    (∀ i j, ∑ s : Fin 256, signs s i * signs s j = ((if i=j then 256 else 0 : ℕ):ℤ)) := by
  apply sign_tables neg H256.mask H256.mean H256.means
    (fun j => Fin.ofNat 256 columns[j.val]!)
    (fun i j => Fin.ofNat 256 (columns[i.val]! ^^^ columns[j.val]!)) <;> (intro i; fin_cases i <;> decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixedInRowWord : ℕ := 0x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixedInRow (i : ℕ) : ℕ := (fixedInRowWord >>> (1 * i)) &&& 0x1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fixed_card : fixed.card = 0 := by
  rw [fixed, Finset.card_filter, Fintype.sum_prod_type]
  have hr (r : Fin 16) : (∑ c : Fin 16, if code (r,c) = 0 then 1 else 0) = fixedInRow r.val := by
    fin_cases r <;> decide +kernel
  simp_rw [hr]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem upper_of_infeasible (bad : ∀ x : Fin 60 → ℤ,
    (∀ j, (bounds j).1 ≤ x j ∧ x j ≤ (bounds j).2) →
    (∀ j, x j % 2 = parity j % 2) → ¬ ∀ s, -6 ≤ ∑ j, signs s j * x j) :
    worstCost 16 ≤ 124 := by
  refine worstCost_le (r := 256) (t := 1) (by decide +kernel) (by decide +kernel) tag fixed
    (fun s u => splitBoard b e s.val u.val)
    (fun s u => split_quiet b e s.val u.val quiet_b quiet_e) signs 6 (by rw [fixed_card]; decide +kernel)
    (split_table b e neg tag fixed active fixed_data remaining)
    ?_ scalar_products.1 scalar_products.2 pin (fun i c => bitAt (b c) (shift i))
    (fun i => quiet_by_xor b quiet_b (shift i))
    (pin_table b neg tag pin shift (fun c j hj => (active c j hj).1) (by decide +kernel))
    m sizes marked (by decide +kernel) (by decide +kernel) ?_
  · intro s j
    change maskSign (neg j) s.val = 1 ∨ maskSign (neg j) s.val = -1
    unfold maskSign
    split <;> simp
  · intro x box p
    apply bad x
    · intro j
      have conv : ∀ i, bounds i = (roundedLower (m i) 6 (marked i), roundedUpper (m i) 6) := by decide +kernel
      rw [conv]
      exact box j
    · intro j
      simpa [parity,m] using p j


end LightsOutBridge.Walsh.Grid16

end

section

namespace LightsOutBridge.Walsh.Grid29
open OMA.S_oeis_a353071
open LightsOutBounds.N29



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def codesWord : ℕ := 0x360646bf6075504b2064a9f4039f24b2044a55607bf2476040260647bf2075544a2064b9fbc44eabc6bb1867a802d834008342da8067b186babc4ebc400bc44eabc6bb1867a802d835df6043560d9f04dca448bf401bf049ca44c9f60d35205df400df6053520d9f44cca449bfabc25a6042b24219ac4aa8000a804a9ac21b2442a6025abc00abc25a6042b24219ac4aa835564eca64335243ca64e554035524fca64235643ca24f554025564fca24335642ca64f551a4291442d3f04e2884619800198462884e3f02d144291a4001a4291442d3f04e2884619b1560a9f443aa20360446754037504760602aa4439f20b154021560b9f043aa6026044775bf82197008b180494c42808008084294c04b180897021bf800bf82197008b180494c42809ca404ea609600457540835401350097544460609ea005ca400ca405ea2096044475409358d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d7ff406df60b550474040a004030000b404465560bdf007ff402ff407df20b554464040b0032c211a4083cc04198420dc000dc42198043cc081a42132c0032c211a4083cc04198420df1560a9f443aa20360446754037504760602aa4439f20b154021560b9f043aa6026044775970299902db244ea5c4694c0094c46a5c4eb242d9902997000970299902db244ea5c4694d6064cff64100241ff64c604016024dff64000641ff24d604006064dff24100640ff64d60abc25a6042b24219ac4aa8000a804a9ac21b2442a6025abc00abc25a6042b24219ac4aa83ea6060060faa04fff44a8a4038a04bff44eaa60f00207ea402ea6070020faa44eff44b8a3104e2686b3cc672542d0e0000e02d254673cc6b2684e310003104e2686b3cc672542d0e360646bf6075504b2064a9f4039f24b2044a55607bf2476040260647bf2075544a2064b9f8d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d5556448a6056004915648aa401aa24915448606058a24555400556458a2056044815649aabc44eabc6bb1867a802d834008342da8067b186babc4ebc400bc44eabc6bb1867a802d837ea6060060faa04fff44a8a4038a04bff44eaa60f00207ea402ea6070020faa44eff44b8a268252b4423f0211784a254002544a178213f0422b42526800268252b4423f0211784a2575564eca64335243ca64e554035524fca64235643ca24f554025564fca24335642ca64f55970299902db244ea5c4694c0094c46a5c4eb242d9902997000970299902db244ea5c4694d20608aa4419f201554444040140045556009f441aa2092040020609aa0419f6005544540bf82197008b180494c42808008084294c04b180897021bf800bf82197008b180494c4280bff406df60b550474040a004030000b404465560bdf007ff402ff407df20b554464040b00
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def codes (i : ℕ) : ℕ := (codesWord >>> (10 * i)) &&& 0x3ff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tagsWord : ℕ := 0x37df7df71b7df7df79b7df7df7977df7df7837df7df7dd5dddddbdcddf7dcdddbddddd5df7dd5dddddbdcddf7dcedf71f7deedf71b7deadf7837df2df78b7df0df7dcbdd2dcadd4df7dd4dcadd2dcbdf7dcbdd2dcadd4df7df7df7937df7df79f7df7df79f7df7df7937df7df770c58dd55ad36b7693ad5d4d58c73770c58dd55ad36b7df7df77f7df7df7177df7df7877df7df7137df7df7dcadc3dc2dd2df7dd2dc2dc3dcadf7dcadc3dc2dd2df7df3df7177dcedf7077dd9df7037df0df7877ddedf7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7177df7df7077df7df7037df7df7877df7df7c4a703d026923f73d2682d0370ac77c4a703d026923f7df7df77f7df7df7177df7df7877df7df7137df7df7dccdcddd5dd3df7dd3dd5dcddccdf7dccdcddd5dd3df7df6df7937dd9df79f7df7df79f7dd9df7937df6df7dcbdd2dcadd4df7dd4dcadd2dcbdf7dcbdd2dcadd4df7df7df71f7df7df71b7df7df7837df7df78b7df7df7bd5a5dd1ba0d43740da1bd1da55bf7bd5a5dd1ba0d437df7df71b7df7df79b7df7df7977df7df7837df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7de3df71b7decdf79b7dd9df7977dd7df7837dc8df7dd5dddddbdcddf7dcdddbddddd5df7dd5dddddbdcddf7df7df71f7df7df71b7df7df7837df7df78b7df7df7a4bb52d4a614a37a1460ad52b4ba77a4bb52d4a614a37df7df7937df7df79f7df7df79f7df7df7937df7df7dccdcddd5dd3df7dd3dd5dcddccdf7dccdcddd5dd3df7decdf77f7dd1df7177deadf7877dc9df7137dd7df7dcadc3dc2dd2df7dd2dc2dc3dcadf7dcadc3dc2dd2df7df7df7177df7df7077df7df7037df7df7877df7df7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tags (i : ℕ) : ℕ := (tagsWord >>> (6 * i)) &&& 0x3f
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pinsWord : ℕ := 0xfc52418820
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pins (i : ℕ) : ℕ := (pinsWord >>> (5 * i)) &&& 0x1f
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def code (c : Cell 29) : ℕ := codes (cellId c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tag (c : Cell 29) : Option (Fin 55) :=
  let v := tags (cellId c)
  if h : v < 55 then some ⟨v,h⟩ else none
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixed : Finset (Cell 29) := Finset.univ.filter fun c => code c = 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def neg (j : Fin 55) : ℕ := negMasks[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row256Word : ℕ := LightsOutBridge.Walsh.packedCharacterWord256
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row256 (i : ℕ) : ℕ := (row256Word >>> (256 * i)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row4Word : ℕ := 0x6ca0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row4 (i : ℕ) : ℕ := (row4Word >>> (4 * i)) &&& 0xf

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def b (c : Cell 29) : ℕ := row256 (code c % 256)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def e (c : Cell 29) : ℕ := row4 ((code c / 256) % 4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pin (i : Fin 8) : Fin 55 := Fin.ofNat 55 (pins i.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shift (i : Fin 8) : ℕ := 2 ^ i.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def marked (j : Fin 55) : Bool := distinguished[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def m (j : Fin 55) : ℤ := counts[j.val]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem quiet_b : ∀ c, xorFold (neighbors c) b = 0 := by
  intro c
  rw [xor_neighbors_fast]
  exact (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ x : Cell 29, fastXor b x = 0) c
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem quiet_e : ∀ c, xorFold (neighbors c) e = 0 := by
  intro c
  rw [xor_neighbors_fast]
  exact (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ x : Cell 29, fastXor e x = 0) c
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem active : ∀ c j, tag c = some j → b c = neg j ∧ e c = 0 ∧ c ∉ fixed := by
  have h : ∀ c, (tag c).all (fun j => decide (b c = neg j ∧ e c = 0 ∧ code c ≠ 0)) = true := by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel)
  intro c j hj
  specialize h c
  simpa [hj, fixed] using h
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fixed_data : ∀ c ∈ fixed, b c = 0 ∧ e c = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ c, code c = 0 → b c = 0 ∧ e c = 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem remaining : ∀ c, tag c = none → c ∉ fixed → ∑ u : Fin 4, maskSign (e c) u.val = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ c, tag c = none → code c ≠ 0 → ∑ u : Fin 4, maskSign (e c) u.val = 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def offsetsWord : ℕ := 0x47a311288c421b0b8441e09027fbf5eef175ba1cadf6f36daacf6632d84bc59ab552a6522851e863e9acd46732188a0471f0b0562a138843618078180600
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def offsets (i : ℕ) : ℕ := (offsetsWord >>> (9 * i)) &&& 0x1ff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cellsWord : ℕ := 0x6c198acea9a7ca927c95815fb7c5575354397afa825f77d6f49315b52547c18ab274973f054ac6aba77001215952d452b49b2655553d41294a3246c9b0da7684851ff3d4ccf9cdd2d3cecfaf5ad66c8b1e502bdd612ce899260f76c4501731bf56749ced2e69579c5191b28c73145614c510e4360d0adea5a8e077e5f3c9b1ec495653942388da33aafab69b80dfd7be526a99e3d8a7284933c03cad6a7a872ac6b16acaaaa79ca709b65694a518e6358d21b86616aeab9ad66398a5e8a628892ac2aca71c8711b41b068162eeb8ada9da7298a027f9ee649865f8aa278960c82e0784e54d514fe017fdedc3258c9320c42b4aa2a0731c06e15454140380dc330701905cadaa6a89ce6f9ba1c86217af0b82dc65184600ac27098bb2e4b627c9b268821f87d1906217c2a0a0250380a024108eac257331743c0d6d4e4ff2fe8f96e217844b05e837543f9ea6e99a067e9f20d82a08a789c264811fc7c0340b0209561b0464f8540b
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cells (i : ℕ) : ℕ := (cellsWord >>> (10 * i)) &&& 0x3ff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ranksWord : ℕ := 0x28000000400000010000000a00000004408020110001001c070400003c060180f0000100040000002000100080000001000100008044110200001c10040070000603c0f018000000028000000a0000002000000080000002a04e2b848280870b48d09c801980c1b00618000000400000028000000a000000100000000e02008038000340701c0d0000c018060300000000200000004000c0010000000800000000000000000000000000000000000000000000000006000000080000002000000180000004b114a512c400a8242102a0800900c6302400000000800000040000001000000020000000140b02c05000040280a0100000c0902403000010006000800180000004000400100000000502008014000100701c04000030180600c0000000080000006000000180000002000000120a5114a8100272102421c200186300c6600000000400000008000000200000010000000000000000000000000000000000000000000000000080010000000000000010002000000014020080500004004010100000c00000030000000000000000000000000000000000000042114451084008424090210800000c0300000000000800000020000000000000000000000080200802000010040100400000000000000000000000000008000000200000000000000020080200800004010040100000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ranks (i : ℕ) : ℕ := (ranksWord >>> (5 * i)) &&& 0x1f
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rank (c : Cell 29) : ℕ := ranks (cellId c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def size (j : Fin 55) : ℕ := counts[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def site (j : Fin 55) (v : ℕ) : Cell 29 :=
  let c := cells (offsets j.val + v)
  (Fin.ofNat 29 (c / 29), Fin.ofNat 29 c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sizes : ∀ j, m j = (fiber tag j).card := by
  have toSite : ∀ c, (tag c).all (fun j => decide
      (rank c < size j ∧ site j (rank c) = c)) = true := by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel)
  have toRank : ∀ j (i : Fin (size j)), tag (site j i.val) = some j ∧
      rank (site j i.val) = i.val := by (intro i; fin_cases i <;> decide +kernel)
  intro j
  let f : Fin (size j) → Cell 29 := fun i => site j i.val
  have hinj : Function.Injective f := by
    intro u v he
    exact Fin.ext ((toRank j u).2.symm.trans ((congrArg rank he).trans (toRank j v).2))
  have himage : Finset.univ.image f = fiber tag j := by
    ext c
    simp only [fiber, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i,rfl⟩
      exact (toRank j i).1
    · intro he
      have hh : rank c < size j ∧ site j (rank c) = c := by simpa [he] using toSite c
      exact ⟨⟨rank c,hh.1⟩,hh.2⟩
  rw [← himage, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem scalar_products :
    (∀ j, ∑ s : Fin 256, signs s j = 0) ∧
    (∀ i j, ∑ s : Fin 256, signs s i * signs s j = ((if i=j then 256 else 0 : ℕ):ℤ)) := by
  apply sign_tables neg H256.mask H256.mean H256.means
    (fun j => Fin.ofNat 256 columns[j.val]!)
    (fun i j => Fin.ofNat 256 (columns[i.val]! ^^^ columns[j.val]!)) <;> (intro i; fin_cases i <;> decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixedInRowWord : ℕ := 0x20202020e020212020e020202020
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixedInRow (i : ℕ) : ℕ := (fixedInRowWord >>> (4 * i)) &&& 0xf

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fixed_card : fixed.card = 53 := by
  rw [fixed, Finset.card_filter, Fintype.sum_prod_type]
  have hr (r : Fin 29) : (∑ c : Fin 29, if code (r,c) = 0 then 1 else 0) = fixedInRow r.val := by
    fin_cases r <;> decide +kernel
  simp_rw [hr]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem upper_of_infeasible (bad : ∀ x : Fin 55 → ℤ,
    (∀ j, (bounds j).1 ≤ x j ∧ x j ≤ (bounds j).2) →
    (∀ j, x j % 2 = parity j % 2) → ¬ ∀ s, -6 ≤ ∑ j, signs s j * x j) :
    worstCost 29 ≤ 443 := by
  refine worstCost_le (r := 256) (t := 4) (by decide +kernel) (by decide +kernel) tag fixed
    (fun s u => splitBoard b e s.val u.val)
    (fun s u => split_quiet b e s.val u.val quiet_b quiet_e) signs 6 (by rw [fixed_card]; decide +kernel)
    (split_table b e neg tag fixed active fixed_data remaining)
    ?_ scalar_products.1 scalar_products.2 pin (fun i c => bitAt (b c) (shift i))
    (fun i => quiet_by_xor b quiet_b (shift i))
    (pin_table b neg tag pin shift (fun c j hj => (active c j hj).1) (by decide +kernel))
    m sizes marked (by decide +kernel) (by decide +kernel) ?_
  · intro s j
    change maskSign (neg j) s.val = 1 ∨ maskSign (neg j) s.val = -1
    unfold maskSign
    split <;> simp
  · intro x box p
    apply bad x
    · intro j
      have conv : ∀ i, bounds i = (roundedLower (m i) 6 (marked i), roundedUpper (m i) 6) := by decide +kernel
      rw [conv]
      exact box j
    · intro j
      simpa [parity,m] using p j


end LightsOutBridge.Walsh.Grid29

end

section

namespace LightsOutBounds

/- One place per column. Multiplication by a natural row weight and addition
perform all column counts simultaneously. -/
def encodeCols (base : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k+1, f => f 0 + base * encodeCols base k (fun j => f (j+1))

private theorem encode_add (base k : ℕ) (f g : ℕ → ℕ) :
    encodeCols base k (fun j => f j + g j) = encodeCols base k f + encodeCols base k g := by
  induction k generalizing f g with
  | zero => simp [encodeCols]
  | succ k ih =>
    simp only [encodeCols, ih (fun j => f (j+1)) (fun j => g (j+1))]
    ring

private theorem encode_mul (base k c : ℕ) (f : ℕ → ℕ) :
    encodeCols base k (fun j => c * f j) = c * encodeCols base k f := by
  induction k generalizing f with
  | zero => simp [encodeCols]
  | succ k ih => simp only [encodeCols, ih (fun j => f (j+1))]; ring

private theorem encode_zero (base k : ℕ) : encodeCols base k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [encodeCols, ih]

private theorem digit_encode (base k j : ℕ) (f : ℕ → ℕ) (hb : 0 < base)
    (hj : j < k) (hf : ∀ i, i < k → f i < base) :
    encodeCols base k f / base ^ j % base = f j := by
  induction k generalizing f j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [encodeCols, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, encodeCols, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (hf 0 (by omega)), zero_add]
      exact ih j (fun i => f (i+1)) (by omega) (fun i hi => hf (i+1) (by omega))

def weightTotal {r : ℕ} : Weights r → ℕ
  | [] => 0
  | p :: l => p.2 + weightTotal l

private theorem mass_cast {r : ℕ} (w : Weights r) : (weightTotal w : ℤ) = mass w := by
  induction w with
  | nil => rfl
  | cons p l ih => simp [weightTotal, mass, ih]

def packedCount {r : ℕ} (rows : Fin r → ℕ) : Weights r → ℕ
  | [] => 0
  | p :: l => p.2 * rows p.1 + packedCount rows l

def countNeg {r : ℕ} (neg : Fin r → ℕ → Bool) (j : ℕ) : Weights r → ℕ
  | [] => 0
  | p :: l => p.2 * (neg p.1 j).toNat + countNeg neg j l

private theorem count_le {r : ℕ} (neg : Fin r → ℕ → Bool) (j : ℕ) (w : Weights r) :
    countNeg neg j w ≤ weightTotal w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    cases he : neg p.1 j <;> simp [countNeg, weightTotal, he] <;> omega

private theorem pack_eq {r : ℕ} (base k : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols base k (fun j => (neg s j).toNat)) (w : Weights r) :
    packedCount rows w = encodeCols base k (fun j => countNeg neg j w) := by
  induction w with
  | nil => exact (encode_zero base k).symm
  | cons p w ih =>
    change p.2 * rows p.1 + packedCount rows w =
      encodeCols base k (fun j => p.2 * (neg p.1 j).toNat + countNeg neg j w)
    rw [encode_add, encode_mul, ← hrows, ih]

def signOf {r k : ℕ} (neg : Fin r → ℕ → Bool) : Signs r k :=
  fun s j => if neg s j.val then -1 else 1

private theorem sign_count {r k : ℕ} (neg : Fin r → ℕ → Bool) (j : Fin k) (w : Weights r) :
    combination (signOf neg) j w = (weightTotal w : ℤ) - 2 * countNeg neg j.val w := by
  induction w with
  | nil => simp [weightTotal, combination, countNeg]
  | cons p w ih =>
    cases he : neg p.1 j.val <;>
      simp [signOf, combination, countNeg, weightTotal, ih, he] <;> ring

/- Below the packing base all weighted column counts can be extracted without a carry. -/
theorem packed_combination {r k : ℕ} (bits : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^bits) k (fun j => (neg s j).toNat))
    (w : Weights r) (h : weightTotal w < 2^bits) (j : Fin k) :
    combination (signOf neg) j w = (weightTotal w : ℤ) -
      2 * ((packedCount rows w >>> (bits*j.val) % (2^bits) : ℕ) : ℤ) := by
  rw [sign_count, pack_eq (2^bits) k neg rows hrows, Nat.shiftRight_eq_div_pow, pow_mul]
  rw [digit_encode (2^bits) k j.val _ (by positivity) j.isLt
    (fun i _ => lt_of_le_of_lt (count_le _ _ _) h)]


def fastCuts {r k : ℕ} (bits : ℕ) (rows : Fin r → ℕ) (h : ℤ)
    (b : Box k) (w : Weights r) : Bool :=
  let total := weightTotal w
  let packed := packedCount rows w
  decide (total < 2^bits) &&
    decide ((∑ j : Fin k,
      (fun c : ℤ => max (c * (b j).1) (c * (b j).2))
        ((total : ℤ) - 2 * (((packed >>> (bits*j.val)) % (2^bits) : ℕ) : ℤ))) < -h * total)

theorem fastCuts_sound {r k : ℕ} (bits : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^bits) k (fun j => (neg s j).toNat))
    (h : ℤ) (b : Box k) (w : Weights r) (hc : fastCuts bits rows h b w = true) :
    cuts (signOf neg) h b w = true := by
  simp only [fastCuts, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [cuts, decide_eq_true_eq, packed_combination bits neg rows hrows w hc.1,
    ← mass_cast]
  exact hc.2

def fastCheck {r k : ℕ} (bits : ℕ) (rows : Fin r → ℕ) (h : ℤ) (parity : Fin k → ℤ)
    (ws : ℕ → Weights r) : Tree k → Box k → Bool
  | .empty i, b => decide ((b i).2 < (b i).1)
  | .leaf id, b => fastCuts bits rows h b (ws id)
  | .split i c l t, b => decide (c % 2 = parity i % 2) &&
      fastCheck bits rows h parity ws l (below b i c) &&
      fastCheck bits rows h parity ws t (above b i c)

theorem fastCheck_sound {r k : ℕ} (bits : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^bits) k (fun j => (neg s j).toNat))
    (h : ℤ) (p : Fin k → ℤ) (ws : ℕ → Weights r) (t : Tree k) (b : Box k)
    (hc : fastCheck bits rows h p ws t b = true) : check (signOf neg) h p ws t b = true := by
  induction t generalizing b with
  | empty i => exact hc
  | leaf id => exact fastCuts_sound bits neg rows hrows h b (ws id) hc
  | split i c l t hl ht =>
    simp only [fastCheck, Bool.and_eq_true] at hc
    simp only [check, Bool.and_eq_true]
    exact ⟨⟨hc.1.1, hl _ hc.1.2⟩, ht _ hc.2⟩

end LightsOutBounds

end

section

namespace LightsOutBounds

/- Row indices are delta-encoded in ascending order; all weights are positive. -/
private def unpackWeights256 (rb wb : ℕ) : ℕ → ℕ → ℕ → Weights 256
  | 0, _, _ => []
  | n+1, next, bits =>
    let idx := next + bits % (2^rb)
    let weight := ((bits >>> rb) % (2^wb)) + 1
    (⟨idx % 256, Nat.mod_lt _ (by decide)⟩, weight) ::
      unpackWeights256 rb wb n (idx+1) (bits >>> (rb+wb))

def readWeights (raw : ℕ) : Weights 256 :=
  unpackWeights256 ((raw >>> 8) % 16) ((raw >>> 12) % 32) (raw % 256) 0 (raw >>> 17)

/- The certificate tree is in prefix order. The finite fuel bounds the depth. -/
def readTree (k : ℕ) [NeZero k] : ℕ → ℕ → Tree k × ℕ
  | 0, bits => (.leaf (bits % 128 / 2), bits >>> 7)
  | d+1, bits =>
    if bits % 2 = 0 then (.leaf (bits % 128 / 2), bits >>> 7)
    else
      let col : Fin k := ⟨((bits >>> 1) % 64) % k, Nat.mod_lt _ (NeZero.pos k)⟩
      let cut : ℤ := (((bits >>> 7) % 16 : ℕ) : ℤ) - 6
      let (l, more) := readTree k d (bits >>> 11)
      let (r, rest) := readTree k d more
      (.split col cut l r, rest)

def traceBox {k : ℕ} [NeZero k] : ℕ → ℕ → Box k → Box k
  | 0, _, b => b
  | d+1, bits, b =>
    let i : Fin k := ⟨((bits >>> 1) % 64) % k, Nat.mod_lt _ (NeZero.pos k)⟩
    let c : ℤ := (((bits >>> 7) % 16 : ℕ) : ℤ) - 6
    traceBox d (bits >>> 11) (if bits % 2 = 0 then below b i c else above b i c)

def Infeasible {r k : ℕ} (a : Signs r k) (h : ℤ) (p : Fin k → ℤ) (b : Box k) : Prop :=
  ∀ x : Fin k → ℤ, (∀ j, (b j).1 ≤ x j ∧ x j ≤ (b j).2) →
    (∀ j, x j % 2 = p j % 2) → ¬∀ s, -h ≤ ∑ j, a s j*x j

theorem split_infeasible {r k : ℕ} {a : Signs r k} {h : ℤ} {p : Fin k → ℤ}
    {b : Box k} (i : Fin k) (c : ℤ) (he : c % 2 = p i % 2)
    (l : Infeasible a h p (below b i c)) (t : Infeasible a h p (above b i c)) :
    Infeasible a h p b := by
  intro x bx px hr
  by_cases hx : x i ≤ c
  · refine l x (fun j => ?_) px hr
    by_cases hj : j = i
    · subst j
      simpa [below] using And.intro (bx i).1 hx
    · simpa [below, Function.update_of_ne hj] using bx j
  · have hxi : c+2 ≤ x i := by have := px i; omega
    refine t x (fun j => ?_) px hr
    by_cases hj : j = i
    · subst j
      simpa [above] using And.intro hxi (bx i).2
    · simpa [above, Function.update_of_ne hj] using bx j

end LightsOutBounds


namespace LightsOutBounds
theorem transportCertifiedBox {r k : ℕ} {a : Signs r k} {h : ℤ} {p : Fin k → ℤ}
    {src dest : Box k} (hf : Infeasible a h p src) (equal : ∀ j, src j = dest j) :
    Infeasible a h p dest := by
  simpa only [← funext equal] using hf
end LightsOutBounds

end

section

namespace LightsOutBounds.N4

theorem infeasible : Infeasible signs 0 parity bounds := by
  intro x hx _ _
  have h := hx 0
  change 1 ≤ x 0 ∧ x 0 ≤ -1 at h
  omega

end LightsOutBounds.N4

end

section

namespace LightsOutBounds

def spread32 (n : ℕ) : ℕ :=
  let n := (n ||| (n <<< 992)) &&& 0xffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  let n := (n ||| (n <<< 496)) &&& 0xffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff
  let n := (n ||| (n <<< 248)) &&& 0xff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff
  let n := (n ||| (n <<< 124)) &&& 0xf0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f
  let n := (n ||| (n <<< 62)) &&& 0x30000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003
  let n := (n ||| (n <<< 31)) &&& 0x1000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001
  n
namespace N9
def rawRows : Array ℕ := #[0x0,0x6aa48f01550741,0xfe92a50ff758a,0x654da551aa72cb,0x133ffc647d560c,0x799b736528514d,0x1cd6d634822386,0x76725935d724c7,0x6c0e2f79605010,0x6aaa078355751,0x63e705299f259a,0x9438a28ca22db,0x7f31d31d1d061c,0x15955c1c48015d,0x70d8f94de27396,0x1a7c764cb774d7,0x4fcfcf818667e0,0x256b4080d360a1,0x4026e5d179126a,0x2a826ad02c152b,0x5cf033e5fb31ec,0x3654bce4ae36ad,0x531919b5044466,0x39bd96b4514327,0x23c1e0f8e637f0,0x49656ff9b330b1,0x2c28caa819427a,0x468c45a94c453b,0x30fe1c9c9b61fc,0x5a5a939dce66bd,0x3f1736cc641476,0x55b3b9cd311337,0x700ff001f87800,0x1aab7f00ad7f41,0x7fe6da51070d8a,0x15425550520acb,0x63300c65852e0c,0x9948364d0294d,0x6cd926357a5b86,0x67da9342f5cc7,0x1c01df78982810,0x76a55079cd2f51,0x13e8f528675d9a,0x794c7a29325adb,0xf3e231ce57e1c,0x659aac1db0795d,0xd7094c1a0b96,0x6a73864d4f0cd7,0x3fc03f807e1fe0,0x5564b0812b18a1,0x302915d0816a6a,0x5a8d9ad1d46d2b,0x2cffc3e40349ec,0x465b4ce5564ead,0x2316e9b4fc3c66,0x49b266b5a93b27,0x53ce10f91e4ff0,0x396a9ff84b48b1,0x5c273aa9e13a7a,0x3683b5a8b43d3b,0x40f1ec9d6319fc,0x2a55639c361ebd,0x4f18c6cd9c6c76,0x25bc49ccc96b37,0x7ff00001ff8000,0x15548f00aa8741,0x70192a5100f58a,0x1abda55055f2cb,0x6ccffc6582d60c,0x66b7364d7d14d,0x6326d6357da386,0x982593428a4c7,0x13fe2f789fd010,0x795aa079cad751,0x1c17052860a59a,0x76b38a2935a2db,0xc1d31ce2861c,0x6a655c1db7815d,0xf28f94c1df396,0x658c764d48f4d7,0x303fcf8079e7e0,0x5a9b40812ce0a1,0x3fd6e5d086926a,0x55726ad1d3952b,0x230033e404b1ec,0x49a4bce551b6ad,0x2ce919b4fbc466,0x464d96b5aec327,0x5c31e0f919b7f0,0x36956ff84cb0b1,0x53d8caa9e6c27a,0x397c45a8b3c53b,0x4f0e1c9d64e1fc,0x25aa939c31e6bd,0x40e736cd9b9476,0x2a43b9ccce9337,0xffff00007f800,0x655b7f0152ff41,0x16da50f88d8a,0x6ab25551ad8acb,0x1cc00c647aae0c,0x766483652fa94d,0x1329263485db86,0x798da935d0dcc7,0x63f1df7967a810,0x955507832af51,0x6c18f52998dd9a,0x6bc7a28cddadb,0x70ce231d1afe1c,0x1a6aac1c4ff95d,0x7f27094de58b96,0x1583864cb08cd7,0x40303f81819fe0,0x2a94b080d498a1,0x4fd915d17eea6a,0x257d9ad02bed2b,0x530fc3e5fcc9ec,0x39ab4ce4a9cead,0x5ce6e9b503bc66,0x364266b456bb27,0x2c3e10f8e1cff0,0x469a9ff9b4c8b1,0x23d73aa81eba7a,0x4973b5a94bbd3b,0x3f01ec9c9c99fc,0x55a5639dc99ebd,0x30e8c6cc63ec76,0x5a4c49cd36eb37,0x7ffffffe000000,0x155b70ff550741,0x7016d5aeff758a,0x1ab25aafaa72cb,0x6cc0039a7d560c,0x6648c9b28514d,0x632929ca822386,0x98da6cbd724c7,0x13f1d087605010,0x79555f86355751,0x1c18fad79f259a,0x76bc75d6ca22db,0xce2ce31d061c,0x6a6aa3e248015d,0xf2706b3e27396,0x658389b2b774d7,0x3030307f8667e0,0x5a94bf7ed360a1,0x3fd91a2f79126a,0x557d952e2c152b,0x230fcc1bfb31ec,0x49ab431aae36ad,0x2ce6e64b044466,0x4642694a514327,0x5c3e1f06e637f0,0x369a9007b330b1,0x53d7355619427a,0x3973ba574c453b,0x4f01e3629b61fc,0x25a56c63ce66bd,0x40e8c932641476,0x2a4c4633311337,0xff00ffff87800,0x655480fead7f41,0x1925af070d8a,0x6abdaaae520acb,0x1ccff39b852e0c,0x766b7c9ad0294d,0x1326d9cb7a5b86,0x798256ca2f5cc7,0x63fe2086982810,0x95aaf87cd2f51,0x6c170ad6675d9a,0x6b385d7325adb,0x70c1dce2e57e1c,0x1a6553e3b0795d,0x7f28f6b21a0b96,0x158c79b34f0cd7,0x403fc07e7e1fe0,0x2a9b4f7f2b18a1,0x4fd6ea2e816a6a,0x2572652fd46d2b,0x53003c1a0349ec,0x39a4b31b564ead,0x5ce9164afc3c66,0x364d994ba93b27,0x2c31ef071e4ff0,0x469560064b48b1,0x23d8c557e13a7a,0x497c4a56b43d3b,0x3f0e13636319fc,0x55aa9c62361ebd,0x30e739339c6c76,0x5a43b632c96b37,0xfffffff8000,0x6aab70feaa8741,0xfe6d5af00f58a,0x65425aae55f2cb,0x1330039b82d60c,0x79948c9ad7d14d,0x1cd929cb7da386,0x767da6ca28a4c7,0x6c01d0869fd010,0x6a55f87cad751,0x63e8fad660a59a,0x94c75d735a2db,0x7f3e2ce2e2861c,0x159aa3e3b7815d,0x70d706b21df396,0x1a7389b348f4d7,0x4fc0307e79e7e0,0x2564bf7f2ce0a1,0x40291a2e86926a,0x2a8d952fd3952b,0x5cffcc1a04b1ec,0x365b431b51b6ad,0x5316e64afbc466,0x39b2694baec327,0x23ce1f0719b7f0,0x496a90064cb0b1,0x2c273557e6c27a,0x4683ba56b3c53b,0x30f1e36364e1fc,0x5a556c6231e6bd,0x3f18c9339b9476,0x55bc4632ce9337,0x70000ffe07f800,0x1aa480ff52ff41,0x7fe925aef88d8a,0x154daaafad8acb,0x633ff39a7aae0c,0x99b7c9b2fa94d,0x6cd6d9ca85db86,0x67256cbd0dcc7,0x1c0e208767a810,0x76aaaf8632af51,0x13e70ad798dd9a,0x794385d6cddadb,0xf31dce31afe1c,0x659553e24ff95d,0xd8f6b3e58b96,0x6a7c79b2b08cd7,0x3fcfc07f819fe0,0x556b4f7ed498a1,0x3026ea2f7eea6a,0x5a82652e2bed2b,0x2cf03c1bfcc9ec,0x4654b31aa9cead,0x2319164b03bc66,0x49bd994a56bb27,0x53c1ef06e1cff0,0x39656007b4c8b1,0x5c28c5561eba7a,0x368c4a574bbd3b,0x40fe13629c99fc,0x2a5a9c63c99ebd,0x4f17393263ec76,0x25b3b63336eb37]
def packedRows (s : Fin 256) : ℕ := spread32 rawRows[s.val]!
def neg (s : Fin 256) (j : ℕ) : Bool := negMasks[j]!.testBit s.val
theorem rows_correct : ∀ s, packedRows s = encodeCols (2^32) 55 (fun j => (neg s j).toNat) := by decide +kernel
end N9

namespace N16
def rawRows : Array ℕ := #[0x0,0x2a41c4b807aa4a5,0x808bc4d2c2cc4c6,0xaaca006ac566063,0xc4e66aaca300e08,0xeea7ae14a4aaaad,0x446dae7e61ccace,0x6e2c6ac66666e6b,0xb8088c88cbf08f0,0x92494830cc5ac55,0x3883485a093cc36,0x12c28ce20e96893,0x7ceee62468f06f8,0x56af229c6f5a25d,0xfc6522f6aa3c23e,0xd624e64ead9669b,0xcf0cf0cf0c00f00,0xe54d34770baaba5,0x4f87341dceccbc6,0x65c6f0a5c966f63,0xbea9a63af00108,0x21ab5edba8aa5ad,0x8b615eb16dcc5ce,0xa1209a096a6616b,0x77047c47c7f07f0,0x5d45b8ffc05a355,0xf78fb895053c336,0xddce7c2d0296793,0xb3e216eb64f09f8,0x99a3d253635ad5d,0x3369d239a63cd3e,0x19281681a19699b,0xf00f00f00fff000,0xda4ec44808554a5,0x7084c422cd334c6,0x5ac5009aca99063,0x34e96a5cacffe08,0x1ea8aee4ab55aad,0xb462ae8e6e33ace,0x9e236a366999e6b,0x48078c78c40f8f0,0x624648c0c3a5c55,0xc88c48aa06c3c36,0xe2cd8c120169893,0x8ce1e6d4670f6f8,0xa6a0226c60a525d,0xc6a2206a5c323e,0x262be6bea26969b,0x3f03f03f03fff00,0x154234870455ba5,0xbf8834edc133bc6,0x95c9f055c699f63,0xfbe59a93a0ff108,0xd1a45e2ba7555ad,0x7b6e5e4162335ce,0x512f9af9659916b,0x870b7cb7c80f7f0,0xad4ab80fcfa5355,0x780b8650ac3336,0x2dc17cdd0d69793,0x43ed161b6b0f9f8,0x69acd2a36ca5d5d,0xc366d2c9a9c3d3e,0xe9271671ae6999b,0xfff000fff000000,0xd5b1c447f7aa4a5,0x7f7bc42d32cc4c6,0x553a00953566063,0x3b166a535300e08,0x1157aeeb54aaaad,0xbb9dae8191ccace,0x91dc6a399666e6b,0x47f88c773bf08f0,0x6db948cf3c5ac55,0xc77348a5f93cc36,0xed328c1dfe96893,0x831ee6db98f06f8,0xa95f22639f5a25d,0x39522095a3c23e,0x29d4e6b15d9669b,0x30fcf030fc00f00,0x1abd3488fbaaba5,0xb07734e23eccbc6,0x9a36f05a3966f63,0xf41a9a9c5f00108,0xde5b5e2458aa5ad,0x74915e4e9dcc5ce,0x5ed09af69a6616b,0x88f47cb837f07f0,0xa2b5b800305a355,0x87fb86af53c336,0x223e7cd2f296793,0x4c12161494f09f8,0x6653d2ac935ad5d,0xcc99d2c6563cd3e,0xe6d8167e519699b,0xfff000fffff000,0x25bec4b7f8554a5,0x8f74c4dd3d334c6,0xa53500653a99063,0xcb196aa35cffe08,0xe158ae1b5b55aad,0x4b92ae719e33ace,0x61d36ac99999e6b,0xb7f78c87340f8f0,0x9db6483f33a5c55,0x377c4855f6c3c36,0x1d3d8cedf169893,0x7311e62b970f6f8,0x5950229390a525d,0xf39a22f955c323e,0xd9dbe641526969b,0xc0f3f0c0f3fff00,0xeab23478f455ba5,0x407834123133bc6,0x6a39f0aa3699f63,0x4159a6c50ff108,0x2e545ed457555ad,0x849e5ebe92335ce,0xaedf9a06959916b,0x78fb7c48380f7f0,0x52bab8f03fa5355,0xf870b89afac3336,0xd2317c22fd69793,0xbc1d16e49b0f9f8,0x965cd25c9ca5d5d,0x3c96d23659c3d3e,0x16d7168e5e6999b,0xffffff000000000,0xd5be3bb807aa4a5,0x7f743bd2c2cc4c6,0x5535ff6ac566063,0x3b1995aca300e08,0x11585114a4aaaad,0xbb92517e61ccace,0x91d395c66666e6b,0x47f77388cbf08f0,0x6db6b730cc5ac55,0xc77cb75a093cc36,0xed3d73e20e96893,0x8311192468f06f8,0xa950dd9c6f5a25d,0x39addf6aa3c23e,0x29db194ead9669b,0x30f30fcf0c00f00,0x1ab2cb770baaba5,0xb078cb1dceccbc6,0x9a390fa5c966f63,0xf4156563af00108,0xde54a1dba8aa5ad,0x749ea1b16dcc5ce,0x5edf65096a6616b,0x88fb8347c7f07f0,0xa2ba47ffc05a355,0x8704795053c336,0x2231832d0296793,0x4c1de9eb64f09f8,0x665c2d53635ad5d,0xcc962d39a63cd3e,0xe6d7e981a19699b,0xff0fff00fff000,0x25b13b4808554a5,0x8f7b3b22cd334c6,0xa53aff9aca99063,0xcb16955cacffe08,0xe15751e4ab55aad,0x4b9d518e6e33ace,0x61dc95366999e6b,0xb7f87378c40f8f0,0x9db9b7c0c3a5c55,0x3773b7aa06c3c36,0x1d3273120169893,0x731e19d4670f6f8,0x595fdd6c60a525d,0xf395dd06a5c323e,0xd9d419bea26969b,0xc0fc0f3f03fff00,0xeabdcb870455ba5,0x4077cbedc133bc6,0x6a360f55c699f63,0x41a6593a0ff108,0x2e5ba12ba7555ad,0x8491a14162335ce,0xaed065f9659916b,0x78f483b7c80f7f0,0x52b5470fcfa5355,0xf87f47650ac3336,0xd23e83dd0d69793,0xbc12e91b6b0f9f8,0x96532da36ca5d5d,0x3c992dc9a9c3d3e,0x16d8e971ae6999b,0xffffff000000,0x2a4e3b47f7aa4a5,0x80843b2d32cc4c6,0xaac5ff953566063,0xc4e995535300e08,0xeea851eb54aaaad,0x4462518191ccace,0x6e2395399666e6b,0xb80773773bf08f0,0x9246b7cf3c5ac55,0x388cb7a5f93cc36,0x12cd731dfe96893,0x7ce119db98f06f8,0x56a0dd639f5a25d,0xfc6add095a3c23e,0xd62b19b15d9669b,0xcf030f30fc00f00,0xe542cb88fbaaba5,0x4f88cbe23eccbc6,0x65c90f5a3966f63,0xbe5659c5f00108,0x21a4a12458aa5ad,0x8b6ea14e9dcc5ce,0xa12f65f69a6616b,0x770b83b837f07f0,0x5d4a4700305a355,0xf780476af53c336,0xddc183d2f296793,0xb3ede91494f09f8,0x99ac2dac935ad5d,0x33662dc6563cd3e,0x1927e97e519699b,0xf000ff0fffff000,0xda413bb7f8554a5,0x708b3bdd3d334c6,0x5acaff653a99063,0x34e695a35cffe08,0x1ea7511b5b55aad,0xb46d51719e33ace,0x9e2c95c99999e6b,0x48087387340f8f0,0x6249b73f33a5c55,0xc883b755f6c3c36,0xe2c273edf169893,0x8cee192b970f6f8,0xa6afdd9390a525d,0xc65ddf955c323e,0x26241941526969b,0x3f0c0fc0f3fff00,0x154dcb78f455ba5,0xbf87cb123133bc6,0x95c60faa3699f63,0xfbea656c50ff108,0xd1aba1d457555ad,0x7b61a1be92335ce,0x51206506959916b,0x87048348380f7f0,0xad4547f03fa5355,0x78f479afac3336,0x2dce8322fd69793,0x43e2e9e49b0f9f8,0x69a32d5c9ca5d5d,0xc3692d3659c3d3e,0xe928e98e5e6999b]
def packedRows (s : Fin 256) : ℕ := spread32 rawRows[s.val]!
def neg (s : Fin 256) (j : ℕ) : Bool := negMasks[j]!.testBit s.val
theorem rows_correct : ∀ s, packedRows s = encodeCols (2^32) 60 (fun j => (neg s j).toNat) := by decide +kernel
end N16

namespace N29
def rawRows : Array ℕ := #[0x0,0x5665a578c0fda1,0x5f5ece2d3c80c2,0x93b6b55fc7d63,0x64e5004da8e904,0x3280a5356814a5,0x3bbbce609469c6,0x6dde6b18549467,0x6f760831313008,0x3913ad49f1cda9,0x3028c61c0db0ca,0x664d6364cd4d6b,0xb93087c99d90c,0x5df6ad045924ad,0x54cdc651a559ce,0x2a8632965a46f,0x7447f041c1c1f0,0x22225539013c51,0x2b193e6cfd4132,0x7d7c9b143dbc93,0x10a2f00c6928f4,0x46c75574a9d555,0x4ffc3e2155a836,0x19999b59955597,0x1b31f870f0f1f8,0x4d545d08300c59,0x446f365dcc713a,0x120a93250c8c9b,0x7fd4f83d5818fc,0x29b15d4598e55d,0x208a361064983e,0x76ef9368a4659f,0x7878007e01fe00,0x2e1da506c103a1,0x2726ce533d7ec2,0x71436b2bfd8363,0x1c9d0033a91704,0x4af8a54b69eaa5,0x43c3ce1e9597c6,0x15a66b66556a67,0x170e084f30ce08,0x416bad37f033a9,0x4850c6620c4eca,0x1e35631accb36b,0x73eb080298270c,0x258ead7a58daad,0x2cb5c62fa4a7ce,0x7ad06357645a6f,0xc3ff03fc03ff0,0x5a5a554700c251,0x53613e12fcbf32,0x5049b6a3c4293,0x68daf07268d6f4,0x3ebf550aa82b55,0x37843e5f545636,0x61e19b2794ab97,0x6349f80ef10ff8,0x352c5d7631f259,0x3c173623cd8f3a,0x6a72935b0d729b,0x7acf84359e6fc,0x51c95d3b991b5d,0x58f2366e65663e,0xe979316a59b9f,0x7f80007ffe0000,0x29e5a5073efda1,0x20dece52c280c2,0x76bb6b2a027d63,0x1b65003256e904,0x4d00a54a9614a5,0x443bce1f6a69c6,0x125e6b67aa9467,0x10f6084ecf3008,0x4693ad360fcda9,0x4fa8c663f3b0ca,0x19cd631b334d6b,0x7413080367d90c,0x2276ad7ba724ad,0x2b4dc62e5b59ce,0x7d2863569ba46f,0xbc7f03e3fc1f0,0x5da25546ff3c51,0x54993e13034132,0x2fc9b6bc3bc93,0x6f22f0739728f4,0x3947550b57d555,0x307c3e5eaba836,0x66199b266b5597,0x64b1f80f0ef1f8,0x32d45d77ce0c59,0x3bef362232713a,0x6d8a935af28c9b,0x54f842a618fc,0x56315d3a66e55d,0x5f0a366f9a983e,0x96f93175a659f,0x7f80001fffe00,0x519da5793f03a1,0x58a6ce2cc37ec2,0xec36b54038363,0x631d004c571704,0x3578a53497eaa5,0x3c43ce616b97c6,0x6a266b19ab6a67,0x688e0830cece08,0x3eebad480e33a9,0x37d0c61df24eca,0x61b5636532b36b,0xc6b087d66270c,0x5a0ead05a6daad,0x5335c6505aa7ce,0x55063289a5a6f,0x73bff0403e3ff0,0x25da5538fec251,0x2ce13e6d02bf32,0x7a849b15c24293,0x175af00d96d6f4,0x413f5575562b55,0x48043e20aa5636,0x1e619b586aab97,0x1cc9f8710f0ff8,0x4aac5d09cff259,0x4397365c338f3a,0x15f29324f3729b,0x782cf83ca7e6fc,0x2e495d44671b5d,0x277236119b663e,0x711793695b9b9f,0x7fffff80000000,0x299a5af8c0fda1,0x20a131ad3c80c2,0x76c494d5fc7d63,0x1b1affcda8e904,0x4d7f5ab56814a5,0x444431e09469c6,0x12219498549467,0x1089f7b1313008,0x46ec52c9f1cda9,0x4fd7399c0db0ca,0x19b29ce4cd4d6b,0x746cf7fc99d90c,0x220952845924ad,0x2b3239d1a559ce,0x7d579ca965a46f,0xbb80fc1c1c1f0,0x5dddaab9013c51,0x54e6c1ecfd4132,0x28364943dbc93,0x6f5d0f8c6928f4,0x3938aaf4a9d555,0x3003c1a155a836,0x666664d9955597,0x64ce07f0f0f1f8,0x32aba288300c59,0x3b90c9ddcc713a,0x6df56ca50c8c9b,0x2b07bd5818fc,0x564ea2c598e55d,0x5f75c99064983e,0x9106ce8a4659f,0x787fffe01fe00,0x51e25a86c103a1,0x58d931d33d7ec2,0xebc94abfd8363,0x6362ffb3a91704,0x35075acb69eaa5,0x3c3c319e9597c6,0x6a5994e6556a67,0x68f1f7cf30ce08,0x3e9452b7f033a9,0x37af39e20c4eca,0x61ca9c9accb36b,0xc14f78298270c,0x5a7152fa58daad,0x534a39afa4a7ce,0x52f9cd7645a6f,0x73c00fbfc03ff0,0x25a5aac700c251,0x2c9ec192fcbf32,0x7afb64ea3c4293,0x17250ff268d6f4,0x4140aa8aa82b55,0x487bc1df545636,0x1e1e64a794ab97,0x1cb6078ef10ff8,0x4ad3a2f631f259,0x43e8c9a3cd8f3a,0x158d6cdb0d729b,0x785307c359e6fc,0x2e36a2bb991b5d,0x270dc9ee65663e,0x71686c96a59b9f,0x7ffffffe0000,0x561a5a873efda1,0x5f2131d2c280c2,0x94494aa027d63,0x649affb256e904,0x32ff5aca9614a5,0x3bc4319f6a69c6,0x6da194e7aa9467,0x6f09f7cecf3008,0x396c52b60fcda9,0x305739e3f3b0ca,0x66329c9b334d6b,0xbecf78367d90c,0x5d8952fba724ad,0x54b239ae5b59ce,0x2d79cd69ba46f,0x74380fbe3fc1f0,0x225daac6ff3c51,0x2b66c193034132,0x7d0364ebc3bc93,0x10dd0ff39728f4,0x46b8aa8b57d555,0x4f83c1deaba836,0x19e664a66b5597,0x1b4e078f0ef1f8,0x4d2ba2f7ce0c59,0x4410c9a232713a,0x12756cdaf28c9b,0x7fab07c2a618fc,0x29cea2ba66e55d,0x20f5c9ef9a983e,0x76906c975a659f,0x7807ff81fffe00,0x2e625af93f03a1,0x275931acc37ec2,0x713c94d4038363,0x1ce2ffcc571704,0x4a875ab497eaa5,0x43bc31e16b97c6,0x15d99499ab6a67,0x1771f7b0cece08,0x411452c80e33a9,0x482f399df24eca,0x1e4a9ce532b36b,0x7394f7fd66270c,0x25f15285a6daad,0x2cca39d05aa7ce,0x7aaf9ca89a5a6f,0xc400fc03e3ff0,0x5a25aab8fec251,0x531ec1ed02bf32,0x57b6495c24293,0x68a50f8d96d6f4,0x3ec0aaf5562b55,0x37fbc1a0aa5636,0x619e64d86aab97,0x633607f10f0ff8,0x3553a289cff259,0x3c68c9dc338f3a,0x6a0d6ca4f3729b,0x7d307bca7e6fc,0x51b6a2c4671b5d,0x588dc9919b663e,0xee86ce95b9b9f]
def packedRows (s : Fin 256) : ℕ := spread32 rawRows[s.val]!
def neg (s : Fin 256) (j : ℕ) : Bool := negMasks[j]!.testBit s.val
theorem rows_correct : ∀ s, packedRows s = encodeCols (2^32) 55 (fun j => (neg s j).toNat) := by decide +kernel
end N29

end LightsOutBounds

end

section

namespace LightsOutBounds

def rawCost (bits : ℕ) (total : ℤ) : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _ => 0
  | n+1, packed, low, high =>
    let c : ℤ := total - 2 * ((packed % (2^bits) : ℕ) : ℤ)
    let lo : ℤ := ((low % 16 : ℕ) : ℤ) - 6
    let hi : ℤ := ((high % 16 : ℕ) : ℤ) - 6
    max (c*lo) (c*hi) + rawCost bits total n (packed >>> bits) (low >>> 4) (high >>> 4)

def unpackBox (k low high : ℕ) : Box k := fun j =>
  ((((low >>> (4*j.val)) % 16 : ℕ) : ℤ) - 6, (((high >>> (4*j.val)) % 16 : ℕ) : ℤ) - 6)

theorem rawCost_eq (bits k packed low high : ℕ) (total : ℤ) :
    rawCost bits total k packed low high = ∑ j : Fin k,
      (fun c : ℤ => max (c * (unpackBox k low high j).1) (c * (unpackBox k low high j).2))
        (total - 2 * (((packed >>> (bits*j.val)) % (2^bits) : ℕ) : ℤ)) := by
  induction k generalizing packed low high with
  | zero => simp [rawCost]
  | succ k ih =>
    rw [rawCost, Fin.sum_univ_succ, ih]
    simp only [unpackBox, Fin.val_zero, Nat.mul_zero, Nat.shiftRight_zero,
      Fin.val_succ, Nat.mul_add, Nat.mul_one, Nat.shiftRight_add, add_comm (bits * _) bits,
      add_comm (4 * _) 4]

def radixCut {r : ℕ} (bits k : ℕ) (rows : Fin r → ℕ) (h : ℤ)
    (lo hi : ℕ) (w : Weights r) : Bool :=
  let total := weightTotal w
  decide (total < 2^bits) && decide (rawCost bits total k (packedCount rows w) lo hi < -h * total)

theorem radixCut_sound {r k : ℕ} (bits : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^bits) k (fun j => (neg s j).toNat))
    (h : ℤ) (lo hi : ℕ) (w : Weights r) (hc : radixCut bits k rows h lo hi w = true) :
    cuts (signOf neg) h (unpackBox k lo hi) w = true := by
  apply fastCuts_sound bits neg rows hrows
  simpa only [radixCut, rawCost_eq, fastCuts] using hc

end LightsOutBounds

end

section

namespace LightsOutBounds

private def nib (v j : ℕ) : ℕ := (v >>> (4*j)) % 16

private theorem nib_succ (v j : ℕ) : nib v (j+1) = nib (v/16) j := by
  simp only [nib, Nat.mul_add, Nat.mul_one, add_comm (4*j) 4,
    Nat.shiftRight_eq_div_pow, pow_add, Nat.div_div_eq_div_mul]
  rfl

def putNib (v : ℕ) : ℕ → ℕ → ℕ
  | 0, digit => digit%16 + 16 * (v/16)
  | j+1, digit => v%16 + 16 * putNib (v/16) j digit

private theorem nib_put (v i j digit : ℕ) :
    nib (putNib v i digit) j = if j = i then digit % 16 else nib v j := by
  induction i generalizing v j with
  | zero =>
    cases j with
    | zero => simp [nib, putNib]
    | succ j =>
      rw [nib_succ, putNib, Nat.add_mul_div_left _ _ (by decide : 0 < 16),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), zero_add, ← nib_succ]
      simp
  | succ i ih =>
    cases j with
    | zero => simp [nib, putNib]
    | succ j =>
      rw [nib_succ, putNib, Nat.add_mul_div_left _ _ (by decide : 0 < 16),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), zero_add, ih, ← nib_succ]
      simp

private theorem unpack_below {k : ℕ} (lo hi : ℕ) (i : Fin k) (c : ℤ)
    (hl : -6 ≤ c) (hu : c ≤ 9) :
    unpackBox k lo (putNib hi i.val (c+6).toNat) = below (unpackBox k lo hi) i c := by
  funext j
  change ((nib lo j : ℤ)-6, (nib (putNib hi i.val (c+6).toNat) j : ℤ)-6) = _
  rw [nib_put]
  by_cases he : j = i
  · subst j
    simp only [if_true, below, Function.update_self, unpackBox]
    congr 1
    omega
  · have hne : j.val ≠ i.val := fun h => he (Fin.ext h)
    simp [hne, below, Function.update_of_ne he, unpackBox, nib]

private theorem unpack_above {k : ℕ} (lo hi : ℕ) (i : Fin k) (c : ℤ)
    (hl : -6 ≤ c) (hu : c ≤ 7) :
    unpackBox k (putNib lo i.val (c+8).toNat) hi = above (unpackBox k lo hi) i c := by
  funext j
  change ((nib (putNib lo i.val (c+8).toNat) j : ℤ)-6, (nib hi j : ℤ)-6) = _
  rw [nib_put]
  by_cases he : j = i
  · subst j
    simp only [if_true, above, Function.update_self, unpackBox]
    congr 1
    omega
  · have hne : j.val ≠ i.val := fun h => he (Fin.ext h)
    simp [hne, above, Function.update_of_ne he, unpackBox, nib]

def radixCheck {r k : ℕ} (bits : ℕ) (rows : Fin r → ℕ) (h : ℤ) (p : Fin k → ℤ)
    (ws : ℕ → Weights r) : Tree k → ℕ → ℕ → Bool
  | .empty i, lo, hi => decide (nib hi i < nib lo i)
  | .leaf id, lo, hi => radixCut bits k rows h lo hi (ws id)
  | .split i c l t, lo, hi =>
    decide (-6 ≤ c ∧ c ≤ 7 ∧ c % 2 = p i % 2) &&
    radixCheck bits rows h p ws l lo (putNib hi i.val (c+6).toNat) &&
    radixCheck bits rows h p ws t (putNib lo i.val (c+8).toNat) hi

theorem radixCheck_sound {r k : ℕ} (bits : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^bits) k (fun j => (neg s j).toNat))
    (h : ℤ) (p : Fin k → ℤ) (ws : ℕ → Weights r) (t : Tree k) (lo hi : ℕ)
    (hc : radixCheck bits rows h p ws t lo hi = true) :
    Infeasible (signOf neg) h p (unpackBox k lo hi) := by
  induction t generalizing lo hi with
  | empty i =>
    intro x bx _ _
    have hb := bx i
    change (nib lo i : ℤ)-6 ≤ x i ∧ x i ≤ (nib hi i : ℤ)-6 at hb
    have := of_decide_eq_true hc
    omega
  | leaf id =>
    intro x bx _ hr
    exact cuts_sound _ _ _ _ (radixCut_sound bits neg rows hrows h lo hi _ hc) x bx hr
  | split i c l t hl ht =>
    simp only [radixCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    apply split_infeasible i c hc.1.1.2.2
    · rw [← unpack_below lo hi i c hc.1.1.1 (by omega)]
      exact hl _ _ hc.1.2
    · rw [← unpack_above lo hi i c hc.1.1.1 hc.1.1.2.1]
      exact ht _ _ hc.2

end LightsOutBounds

end

section

namespace LightsOutBounds

theorem verifyChunk {k : ℕ} [NeZero k] (neg : Fin 256 → ℕ → Bool) (rows : Fin 256 → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^32) k (fun j => (neg s j).toNat))
    (h : ℤ) (p : Fin k → ℤ) (b : Box k) (low high tree : ℕ) (data : Array ℕ)
    (he : ∀ j, b j = unpackBox k low high j)
    (hc : radixCheck 32 rows h p (fun i => readWeights data[i]!) (readTree k 32 tree).1 low high = true) :
    Infeasible (signOf neg) h p b := by
  rw [funext he]
  exact radixCheck_sound 32 neg rows hrows h p _ _ low high hc

end LightsOutBounds

end

section

namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_0 : Infeasible signs 6 parity (traceBox 4 0x41ca99752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221112107320331222027332701377277 0xbcb9995cacaaa9ac9ba9ababbaaaabbbabc99ac55baaaca999ab4b9b9a9b 0xf1d33370c4db345e6c9b1b057aabd72c52a97d5284cd85afa44481afaf33c71afaaf28ae4d182cad4a2b92499daf9034e39228c49eaedb1ad514216e865a21012d100abd63aed
    #[
  0x42846f09283b444031339080c290c07e26b3189201240aa94c0985810b000e8589183a007400a9989745a00386cc042c101c30740249d6c485823d44db0c3b188411d9aae90760312803914324f5f3e40163aa52c,
  0x19001bc06402f50884048455922b20cde090812c06de116410b012c130b04de00541a7008500b00ac82379658227011bc137822c1cb0816002c466f142a20b002c0a2c7c584908537ae9627,
  0x32a000c6ba000338801b3ae0610,
  0x2cf6a08d5c8235730005c60cb6040b9c8c13d6504270024483a08c47431e5604abe805607a0d2b40d0fe392767401ee0e0202441306484ecea009c0200c474221f2808aae08115408c47470b8e0a39c800efcc11bcec03b3a00328f041fc6e828704050e0c410114143840beac008aa8646c8240b8c894395902e347162b,
  0x5a2023495383c14270ad183c1403c181258f401e0b083c146b44900782c00f05223ae4634950d4824e963d283c150963d0a950dc52a1a1e0c122d11132b48a7830383c148d9d801e0c08168800782cabbcc2b0d3d133fd00f06060f05405a200168889c2b4a692ab9869c03c1830782ef1529,
  0x8d2232524635084403512e8a5800b06460ff169701f00de70d4c351d242970044a23008cc6af1608a06214b3744984730c508bb184401139a8e1a0c50a8eb9f3e9525,
  0x8c21005e3004854203109d600144a404c5114c110964301605a02b1116753887005850934228e2008ca311605524,
  0x8084008c2a8692068085131a0e90852212888513262a5084ae2619,
  0x13b8bc33c4bb20608,
  0x343019814309c60708,
  0x24c81b814a8da00708,
  0x197851e00baf4aee307f40510,
  0x21600468a10c212004656410a06d610a813144a80440ca8046e4a670306a6351f,
  0x63338044666164058643320a44060c18148c2574000fe201385041a3029984aed70b1c40325082c5a4524,
  0x6019a0f5b1af824c135005a48fc0ad11ec05292f8c050a1d26849c1714007506819750c341eccb3118cd5949806c901688896874e87186e02601ba7c70996e9524,
  0x424000240008840821b05900d00c248c8f74a10044b60625190304805068449100b4361e,
  0x804986296f3c8925901210320610,
  0x1082c1e0708162c1e10215f9a170c,
  0x61296a419a881c0708,
  0x300c3118102c101c0808,
  0x343011814309c60708,
  0x20e86b0188885c0708,
  0x91042580b0e02cdba98241c0610,
  0x4869baf06b081ac2c2e9219e0610,
  0x302160603421816341e10162c8e170e,
  0x71c4400060212802900702559628823845194686041452145c00226305a99830944142125318e561c,
  0x21c869c59498080708,
  0x468c18458c480608,
  0xe8426c209901c081222bd466040928ae1330311214b11acb3582219813914a4184c182c306220057c27e981361723070830b42600d441340c7a81301995024413204d18127071ea526,
  0x856684310c05a4a6a2e1840ea844a5a400a5a26564e263517,
  0x541162560229a6496aa619e0610
]
    (by decide +kernel) (by decide +kernel)

theorem part_1 : Infeasible signs 6 parity (traceBox 8 0x578ae9ad2cc41ea99752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221112107320331222027332761377277 0xbcb9995cacaaa96c9ba9a5abbaaaa55babc99ac55baaaca999abcb9b9a9b 0x3860a10bc58e86456bdc226304b4402c7
    #[
  0x11c003801300888782f4427012a0af3104529e1970a6119c163130b03533088213292ca6b13a445589354da014895b00c4a520aa82cb2888009307421b006c43e8920f0ab060c1d4b8ae952a,
  0x1209040010650a02c084602018b0a4e178809004221480103065600600880610804d08c1080e030161984e1f87e5524,
  0x49c11a822008a012c03e702660074003c000076e05de1a24004963214b8010431f168b18cc04506e29241181638b081c9a460042005406b82070c6c426855e904400cc19581330ec7003fb17832f26962a,
  0x860018910980e48025634a6114a33180028066088c9486e9498000189518420018622b54409806a94b0296ed58e65525,
  0xef087201300d30099199243982d802b32d1a18d9c735d3343e66864e391606bad892fc9030ce6002413e40862aa042526108e128042303894cc0129146ba8c7096ea523,
  0x513a8c117103c3370da4ca30cdd45109c96306a8c0e53a0cc9318c1230b98820f3ad00a31b94030031085159890513188e6202d0c934b54b06b947e9522,
  0xc21014a1010750b0c409900285e68082290c4839904181261007218461119e30846839807827a900480082e5523,
  0xe1901001002308200010041006040450a12cab94028cd18e31411c430465040080339622d138e100601651ae5620
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_2 : Infeasible signs 6 parity (traceBox 8 0x57aae9ad2cc41ea99752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122227112107320331222027332761377277 0xbcb9995cacaaa96c9ba9a5abbaaaab5babc99ac55baaaca999abcb9b9a9b 0xd9a27564a3582e482b15cb5354a13aaed4cb4522266680f31355e71689a30d4cb24f28494badd58e415c8e18abc522b5debc4421b0c1013610086d45a23
    #[
  0x960960de0de0922920da2da0610,
  0x1f505d801e8038847a084a1acc13d00a908f411e81f58684088209781cb02ec24f419e88cb128d04708020312822e0c5c215060da04b8096192c825a4080482da3452a329624,
  0x1161b0a027800230aa910170a23129106841691080502f203de064e05de02420860042906c10a78020b0ca3082303040248120b00170091005a0c170623071002050e1d0a170691108b0430071c929727,
  0xc203d20c903c60708,
  0x6826887987e248a4887a07da0610,
  0x14a85a254695860708,
  0x20136d1db43c4185402a0c08240185588089558d71c0855810a86d74304640a955a55015442a015546b1854aec18562c11b0462a8c09c9619af49521,
  0x68000980200032688741d1822a0645f060148a2508321c8c26a9800b820008633a86b920682b9a461f,
  0xc40a405d8464132237286083014c0921c8380c11832820c8084214001184140c20269005206dc142019001827c01488101082a823200300cd0380180337471c7627,
  0x2030122011044340a100287a53198f0660c2008452001480ca6b006890185c8c064000981ae3621,
  0x3c09f054029f497ca0f00bc3600a7d8ff537cc1f3cbd09f1afc49f087c84f337c49f143c00f323ca6f727ca2f327c26f58fc62f98bd65f183cf2fdb7ee9523,
  0x1f21b25e25e60608,
  0x7092480f345c36910c026a1c5c4491c9caed1a6cc1898e4338328c29308c0a0f026cf79326ce591125a300418add3a0d80f003ee9308c0ed5003ce18f45ee9524,
  0x8202d64d020ce660869056c4e856448214121262ce16b2544258351a,
  0x6460638062607340808,
  0x110e0b1420109888030ce51318c01424201c2612,
  0x42c08a58b80a0cc32818022ecac2180862694a9a48224e3517,
  0x280600101a4221120e1c1839376160f,
  0x12201b162235b315898597051889c1610,
  0x4c2828820098310886020061104600a425380615880600422010320c0c2484a200c420174000020282422028009060a8500a85c5529,
  0x90250a88000870220618920700468228a61941421038640528208229210a180f8000a10a28ae0208a2007802003000844909860a078022265efae6627,
  0xd0258a902b06290983006c8040240000811a180900412408282b8838080548270e60620a3a628250a10048a48628440272040841408c50e04000ccae6628,
  0x19820857c01600e075410642e187020c12c0940c08a204208870480d7c2245196428e5807801601b00302720820402a6c42c0964c90a38f2c332047487625,
  0x21081814684080034189e30ac615895a0c8030926643c51294e1318655897a0034016d68084101856b0b16298c2b002c0068001802b79cec5f4c15b4836818518065a54191ab231ae6a527,
  0xa3044996e2010c418620c28811f800c412b200180224cf01e00930c209418821ec1b8804a40d1f8347e486288518003de5c6982000208a8fc7126385150310618800c40a4f0c07a6b622,
  0x164492835cc28d190b08b035184aaa5914a8c05194a301cc107642c865909371a3403b42a318850858030042c3cde281c951811a2a262058b0b060ea8c039655592a76811a52160985ca527,
  0x3098aa0485944c0708,
  0xbb9c34005441950818479197e00a82050436880400522050645483e026c40b9808481eb030282947228540168210002a02fbc014215460e18e0b04d20918ad629a53fc8b20017003e4010ea528
]
    (by decide +kernel) (by decide +kernel)

theorem part_3 : Infeasible signs 6 parity (traceBox 7 0xaedad2cc41ea99752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221712107320331222027332761377277 0xbcb9995cacaaa96c9ba9a5abbaaaabbbabc99ac55baaaca999abcb9b9a9b 0xd9a326c2d0d821f5c94d628b549a542648d3dbaa2407927b6752a71199a3058a1220a5472d169631278a426d9dacb33109a56b8608abc121b4460129ac7
    #[
  0x80050011602020180500250200502866982c2006020101a0023830920112a3014361d,
  0x28a0921c27e22861920ca7da0610,
  0x470011202426090590433010c8c4022b29029c281340a8f29804663618,
  0x10b55031c0650061806580692170c,
  0x52422f09446962bbc326347c34924982582818a9648a125f21982e20d2402118be4a410f422fcc9801400509420c7c8db18da62f2884a06292f01a006bc58181949525,
  0x41a3024aa41a3062b22ee4ea0610,
  0x3a0124294844901f804a463b067d09180d1807e0a0e1d9e7924b21048c04ec019c53b0c67381ca83833b000e009208b0b24806f00fa6bb409c14cf11bc016034a021d206600ccb33e29627,
  0x580612044030b8089063100431064a80060a02a0d02021a08111630b922cb827c09c461b,
  0x91001c8c480a4802480ccb035c9c2b343294158298000e0415927408158407122416158632804f842b000e18898e15822b0665004f867404241039e8828282aea620,
  0xb4033c03395373c442134aa9111d089a0064619985aa8ce0308a0c98f6383200cc84708400066d40e04088191150120460ccd03188102382bca4813819b23b2a522,
  0x35038c433e02ae058e10c413802f90688195805702630cac018c644304a075029f065704181430063e151111e187c003004a9a0c014478900638aa21c303860918da9623,
  0x3b0040030424a1cb481f015421514dc05524b4076115442a00a862a3200e405a2cca10b848a10b04c4032ace2a48aa0d77305e9601d88800a850cc31d926b105781519af29527,
  0x4dc0520c3618920a90012062406b8034834d836f1ca41c28b1218360cda00903088224349239259a0869b0ede3b7011201a635b81924b2d803f0cec4926536b29622,
  0x1c20f0b0938d451c216201da1e3b68445403c4c22e348070eb4e5d281e255803c4ab12acada0078ce23175207283c80724a020739f025d3aacc3e0308a2e403ccc244a1c9527,
  0x24405ce24305ce0708,
  0x13063c49005803400c6f9100331c1d609e844e432c0c0e502e8644295262e2060401004c493434040610c14821c51a164208a0265021c7524,
  0x88cc4c19244116142cc264032727c21306060465184a01604591832384a3362e191098007e51c8859110b48b041c865f001908ff70c8e2675310ac882c9ca521,
  0xa0440982100200c2184200010402011004084208630e62d43381908e0603301008508c2281130200c11861664720,
  0x21800945190c3700f8003061e84251094309500f1c5d689490c4c76063e214410dce09146f29c0b048e09206f0225e1f080615f3c0f8631e8f9800b195c50326a522,
  0x4807000cd027e3414c4629807007819948406ae1616,
  0x90184041b4c3010804391224028dc01cd891e1615,
  0x9a82020918061504920288822c0602b280060004042804005eb69c261b,
  0x431a28103a2083011a4c08d162041110205a3321616,
  0x104c140307202b821408c014810289c9d444c14c6801496c26c01404887d2b2a3ce1ce1405462861c630881614548c15a60a1d690a48c15420ea427ea7528,
  0x1f45aa1f05e20608,
  0x3c4308106c0b410803004250318a41ac5401180241a0ac408213c248da7a41223008508aa5c81b0609c561e,
  0xc0086020c33702d03830cd0b8a02280040028144066c10303001840e6c0bb089810a120c3980e282500c28298081800a06180ad05641030010601069c1be8a7724,
  0x221222181a1a1b1c0808
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_4 : Infeasible signs 6 parity (traceBox 6 0x1adacc41ea99752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022238031232127122221112107320331222027332761377277 0xbcb9995cacaaa9ac9ba9a5abbaaaabbbabc99ac55baaaca999abcb9b9a9b 0x80c116bb6104ae402d1
    #[
  0xa36023412261b200808,
  0x683500201c8468578378e480e14b8ba03c8ee00e2291290a90128a90a92e90ee01280684680b81080481788912912e00200481a3493094c6625,
  0xa05440c0208620808,
  0x10185208158486002090e08622051489260b80c2f000188a8108804363619,
  0x81405050021402844701c0e0042001020400a180c134081c862717
]
    (by decide +kernel) (by decide +kernel)

theorem part_5 : Infeasible signs 6 parity (traceBox 6 0x1792cd41ea99752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232727122221112107320331222027332761377277 0xbc59995cacaaa9ac9ba9ababbaaaabbbabc99ac55baaaca999abcb9b9a9b 0xe9c2a56cd2da28d64c1a9ae55eb15295516d85426489651206b2ad5999e38692dad73059ba9424d8563ab5516d8c80e18aed8e8a4ce2030455ed9d4a8200ad568aed
    #[
  0x1320004041c21b826a01101c58154842a0064696034d032306bc19045020662264202480328258014e0cb4165002808b0020c101210c092a01e4a0b1e2f206419242258611080e105830d8c184026480890b6a962c,
  0x3b801d0051826c012609f002e823d05080dd810b0c1e101e19b003e04c204ca08d870b1e84000e034810b007406700d98249806c101e72e83268120060219353170616241e081c307920f140e589af07be962b,
  0x8ca44c0444290425c164418046006250e040ac2028043020e14740408422a7e3520,
  0x2d3c34a0f155402d108c25400cca64083cf0742e446a0c9e00f5548a0618b460f82f005a6cdc20603f40e00030254088c6c901014e6047540f000923d7c50c1c003eebc39fae9528,
  0x5c00a1cb784328f8d3c620604379f94cfaa1517,
  0x3f03bca1f033d08f187c25f02bca9f11fe9400c7d21f7e0241f597c07f69bc21f027c0bf10fc2cf017c45f12bc43f28bc07f4bfd63f007c23f307cafff9fc07f317ee9526,
  0x11d012c21221ac22b189413f1c0048700c8402007c00c1a91e1812c405848faf5c60f96120048ab73a9c6d414583be19ec55638faea4794420c08acaeaaa1002531c6e9526,
  0x68014009e8a580c0f18f00a9820f855d12fa31f02500ca0284e309d0680179080e70dcc1bc179c2d26784eba8db512821d3c438011c1584817d61fa961387e70fc4841a01aa30117faa527,
  0x1034806308044a226120d646020b119243318000e18435250202b091a1a01104095732435786c4522,
  0x18c04803f025c092006330806fc022c4d4009c04129a42e809dc2630e6ca482b1863b4d1420631f5c06403047d78196b9093cc8b188263b215736619c128bab516da404cc9527,
  0xbc507081c4364a65ce7429000e4a3922402f60a25c2b143060e10ac88218e42a648e42c30038b051cfc52908e561c3974513107060e0ab429809212bc69cea48412249526,
  0x608a92380b0a312242ec2b0c59088218f0001809cc3902521020445821082524c2916744b8b6d49e211288625ec533c2a520561327523,
  0x261e1622161e27160808,
  0x248919e34695920708,
  0x11b71b31b71b60608,
  0x591818d2812a098082024800810121e0210a2400c08000b8126311011022c4600d3226c70096c41d10582509081840449e3832c92918382109104812c09e7626,
  0xb40068207c023058501b430b0875146001acd2142120c589a1a004c40f8062080700e10dabc0710580090c07901f00ee41182d498c64132407c41a1981c02e00348089a23a8b0701e6a527,
  0x22ca4603ec0d4104c02604ec4fb00e8aa300dc85a380426619706133a71866197c8667ae422602e4c81604d5ee115c65a0098030340cc460bc84132434c0bf5dba1300df29527,
  0xfc01dc41a009c309024466908d026902e4a770385084197000c5211c84003000c22132773319a77283081a01dc00c2e3804119dc2fc00686411bb88340a10eeef1a4d59e86a69528,
  0xbc00443824c0906543304bc618490a54a6460500eed0404a65c90d0c629204a287994044042650c480453025480f8043a3c5f27522,
  0x410d22241441c084021445696611184c1612,
  0x23c15f8aa708be2b5c0b41e47051e0afc13b907701ae091cb538e2f005f517c10b9307185e60bc9478247142e491cfcc042f394e00bc5b40d070d4e097d2838c9622,
  0x12008088a01d60046080904e004760272c00841408218f081131601060a461065247188000c6154114c1867106308820c5623,
  0x81c1200c285b00068121810860274269140181c0a87c900ba58684c61608c361b,
  0x80880006088c001c068900a8708c021413043d12108a8ca4182619,
  0x4008a4430c4000420813261940302820884aa19a4118a0131a108022030062806454806a99e461e,
  0x86175c08821a020c85869203040000020f068006068587040c04041ed686171e2620,
  0x19013d0296c22a10c24800c843d414be12b48f40018a200e50819010c80024006c168d846cc100600d11c5b0391c19640d17028f811a015040474041700c940064065e06ad051540a9c0691040385068290019d296a728,
  0x21c1040a8043842c1000c028a4230642b004000c278800288ac220301a044080242584ac81882102044882393e4624,
  0x2024f488024a1160a4173f5f2749ac20448b825809d1aa32848058016023c1c8928c08dc73f1ba8c410ba867e13cc61b2c886bb28a441b010561b084934849e4a4513a8c79f058c9529
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_6 : Infeasible signs 6 parity (traceBox 7 0xa3179acd41ea99752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107333102022232031232727122221112107320331222027332761377277 0xbcb9995cacaaa9ac9ba9ababbaaaabbbabc99ac55baaaca999abc59b9a9b 0x2444b5502b93cc4ce25f3460b142441b08e4b63163b4114bb442636861932b595aa1168824d2a5c0253
    #[
  0x3b4602089ce84096806a002020210d06312abc4ab012c0c80890e020559c2a051c01821b900d03b0c755b340674a510b238a822a2130356a3902bc0015c377fdc6157854475283863d400940200392952d,
  0xf41f5074a473014a12f8fae1a2051c03d051c47187140430a4c1bd00fc10901d409e820e08d284407b05fc01a8a72a4c8044091013203b82fc158001c116a39e1c1025b4bd06b8f8f16862a,
  0x3940130067049a1ad455f065e284c10bc097048e01a80114125826f049a20f4e13016b084c05dc329822c10ea78bc04e0018040e084d9131015188a324423e82100cbc28989c506a7147429d4f9fde962a,
  0x12371391372340608,
  0x160389048804da219815908811dde1b8840a023d045e34483068c06087a0bd8825804b118c0318e06807b3d108a901408621041a21602288c21172828bc42f891f24502c10d82629626,
  0x8c464122a01008a41c98820621e380c244020d1ccb87812828013900d065929249fff000a02a4522,
  0x15316bd9c2883380c0d02438d1d06d91451010f065e86438f61068790a2840d047a40510236003608438436047a19f6087a000d1a7a17b2863602360e51022880360e2894bd96511ea624,
  0x1237120d46e3c0608,
  0x5e041741380c008e822a3b5c75112e0a713449f0628d922a19750710a25e1e78884850b8c617a0a838c183de595f1dae30cb901e51b40fb502de9521,
  0xce2102308625f0525b0081b8821a82801078500041196e11800038e6159aa0c804159fa2b8a922344620,
  0x4c69868444c66c690414014410661049420c6c64d08043c05402c20406861c21442c040459414a414b87175346a1635f1c7296360d068f47525,
  0x11beda4dbf1b60608,
  0x11391372352340608,
  0x284e3100f4ea8115c81e296804a01d840c02e807609d916010482122910612213464a0830b3828ae6f0a82c41214f82f303e4a9b6bc023e182c8313581e8819b170c78f803141fea9529,
  0x1f41b81f41f60608,
  0x103ef40f3f03c0608,
  0xf417c49a05a823001000318a827853c10304f0a8c10610c0c1960cc061300c1849c107308070823012a0a30cf00f8160808088820c94efb920f4c7624,
  0x3c12c0811c3869010e11e0d0027853010930386b840636514b0c7012210110b101421b40f0878c7825c2bf0c19eb85702db354029080a38f08c367624,
  0x76a14492b7308484631590cd0e2130844c04199998aa84108c4406015ad06250288442c910ccd364523
]
    (by decide +kernel) (by decide +kernel)

theorem part_7 : Infeasible signs 6 parity (traceBox 7 0xa3579acd41ea99752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107333102022232031232727122221112107320331222027332767377277 0xbcb9995cacaaa9ac9ba9ababbaaaabbbabc99ac55baaaca999abcb9b9a9b 0x284c9152a24096d4aaaf3c71579a572616a9628b754a9220b5c72b518ae552b6114215d86080952805a2d2d57a1f
    #[
  0x13819428a0e503383149b805f862891a08a1cc0028030003001807c1b000a02e000c1220940431e0c21a01404a026190c3061018644b0c2060051e183068063c34c7628,
  0x828a80050a840202bc900a8081118800540a1a0412c808622618,
  0x857c38d9c808ac11007046a35801a584060997a07e009e13120eea3077519f9d4415130ab784c312d3815102df0f799070032ef39ac8d40e0c0c2be18286519e4c0016d41a40182857c6a15f02cbbd19cfac21513406962042bd4a39106d647a0151391524,
  0x8d31e08d3183026d03026be0610,
  0x59398a011b8a180708,
  0x56e220c4eb4c0608,
  0x102a1a82e008460a022090420014010000582a400806410a619b24091501c02e19842f0000892860b4c4621,
  0x802040a080205c60808,
  0x432290011446308c610242b58401504636006500c0c0144128ca148463e206508903f05c31186d0a9e560725523,
  0x28b0827a11004854099b738242826c811169ac0953108b4d407e9618fd2c41215217bc5ea2c218eb140242a082428c3f4b1a66dc70f430d3a3c65a6b21b204a55e619e8476364051215860d8f5a66dc60d8f410f41e3f4b19336daabcc2a66dc01fa5128b0800d8f59fa58c090a28fd2f31529,
  0x33c08f6b98ce1e9008008c17306400e670bde343483081a42b8634c466c0069281001c805ce0341c9b113cf2f188d32f8150c615882231461088a9f0516ba48d819627943d289e150eea527,
  0x47d6170e0031f091d2172a9c71f0e006772afc44703bc22f1bbd48f317c41778bccd7bc7d02f247c247305c45f19dc217297c22fbbbd21718beebf605d89523,
  0xa0a1a061212038e0808,
  0x7824308520b82208100310280b83e1b0c009a6230caa0a90a0382e160200686e08a000306b4a98a1800080184623,
  0xbc3894b410b3c697209424b12106e21b3c2bc1848c4b08940bc0f60708289402550e26f51aa625e412c412109517a6b8944b60e1a972c6c64b0896225a8e0e9524,
  0xe8b1a18610086e8006183254870443c01709f809810652f055020a0264a60c818040421110830a3020222a168061867232c3d88668b02413480a67624,
  0x100866408280d60708,
  0xd01c4046780729010840843712b1060102280a0484889286908c28c210030160941100200214013183042b8cd1e25622,
  0x82846208284d00708,
  0x110270c0883112a0549002202a1044282400c0400a8521280584981604604004012070084028210cc100101138e4721,
  0x740a1ca4741ccb068288cb0682801c9274002b00f6866500cb021c9c91060e081ca13f87050a1c86bc84d9802b05a5141c8cae007402cb029114d98c2b05050474129fb09fcca623
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_8 : Infeasible signs 6 parity (traceBox 5 0x2b861ca9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221112107320371222027332701377277 0xbcb9995cacaaa9ac9ba9ababbaaaabb5abc99ac59baaaca999ab6b9b9a9b 0x78e1a30a54b2f35decdca125ae41348e18abd63ab514a944065e684c20264601afad5
    #[
  0x24b85b414b89a40708,
  0x100080c983b600100000c983b60710,
  0xc303260c003aa0c103260c203a20710,
  0xbbf3c0bbf3ac0608,
  0x13bebc13bebbc0608,
  0x10683870a9a868a870a8a0a888412922e0a0c0084028282008422848a0a222a4e2620,
  0xa5034f868002ca846180e682b08429807904201c0b0397831c0637a03784a288581466003c06379020455180a284ac021e004304f200d88500201900a0847b02250056204a224a0a0d800d922e48a627,
  0x94007a058011b808d01580bc0372025c34dc38dc17803150c4822500091a81107a48c40028e0b204871a0015046e331604b812780a6047a1b9005004de201640a8450003d405488dd01bc89628,
  0xc0830a254056a00105000a285480710,
  0x1232024e1a2a0b0a0808,
  0xfb03408608024d877502e10433808192450e67835a835a82452a11003386451433809c141984818008203c9efb014984d88033802206d8810c8526a25f082204110c70a2081a3cc43398a625,
  0xc103ea0c203e00708,
  0x147022c04d000ed8259048580de8285841d921d8f38050b82fc921d9a59221d8a3b510b8729003b00678729000e829480b2101d90858076806780a308d0001d8467943b12591e3b101dc8a625,
  0xd5055010b007e0210098804e8167821610146b3c24e804e012e0bac12c86215c6e182840b0c210c1524d405702b9017c09c0305003d09500828f6a81080740233ce10920a3c14a884a10989628,
  0x14c85b414c85b00708,
  0x4185e804185e00708
]
    (by decide +kernel) (by decide +kernel)

theorem part_9 : Infeasible signs 6 parity (traceBox 7 0xbb14b2b961ca9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221172107320371222027332701377277 0xbcb9955cacaaa9ac9ba9ababbaaaabbbabc99ac59baaaca959ab6b9b9a9b 0xb152d1509982a434894c7261449a501e386982982cc156b944d2d9c928b2098d668e4c2b7460a5aa2146865161010063ac856babd
    #[
  0x15846c1598fac0158246095920a20296d3101006c41dc8d81514540002821523d2415234ce51a1dc651315806c03d2c2543f8a6c38a82c3295be400e72a9523,
  0x90082da050790849a8484452a8e8cad060a819c0ece800a0e028a42fa80ac351f,
  0x8a02ca00b006a0708,
  0x14118220c201c70016308220100482121b86104e00038c118ca1405c0418c104270036040006098493ed042094b20000102b020685626,
  0x24c10182030010128aa414a0321ca2208e18043918b128404990a7234229095308001894530a7a709ea5521,
  0x5290622140601c27008251440058d2000985038640942a008804190b405a4600c1190323a4c2839e02e440e52e5524,
  0x6a2545ce10054ea41a89406a251054e886a2519fd810b47371a894489fd0953a822a7509fd8002a7502a754a7f6079a89421fd72854eb06a2510febcc2a7519d30843faf244feee0a9c08febc06a2521a895333d32953a823fafb0febc089fd2953aaf1524,
  0x610160c061017840808,
  0x780ed1000c16de0ce500b2021f10f802452ea50005024c0265004c004c006b00980937029e22b204050b2b051e003f00a50085083802450c9812a50ade00be0a9e11040c051e0c8e9724,
  0x2a09051c0100149e024628450080258115b620290260891821008104b8ba164c28aa08e002211431922d121948f9450861d0004450ae6527,
  0x2320218024203320808,
  0xf508b0b4e10b1042016022c226c02c010821500b0da75a6e02c0b7805818b074e9a6c0f556f44f5221505828550f501bcc2c590a6857c87ede0856a9522,
  0x3604360e2618270a0808,
  0xb188d44282039a06823224cce62a18908231a00a9c061423a444721d0905ea31a0986e451f,
  0x1628162e0634071c0808,
  0x221a2212122a131e0808,
  0xb000bd00d80b23107906ed000d0b3e008e0021009b10df101a06c4161a0079042f150f02940a4a175300ed012a0cb004a900210057000609312e51001a00289a35041a0c432a9723,
  0x242021c023203380808,
  0x3e212042083400841614b0411f2403e00a00ac3240290e5808804c91408b0e4812829225c8a900560bd2458cf413010648d827451029f1446e7623,
  0x708cb0084a5080a138465190214000709cb0000ca0002108043190e17a0eaa1421014ea088a15b58608a83f96e5524,
  0xf4f03ef2f02a0608,
  0x8a41902481000080221c830588c43a00230002000120b1c4080604048240a2e0a9e22bee461d,
  0x1f23026218302c1461a73189eb422e4a1983f91686c0ae045048be019e6c00b0501dc24ce5423c5704c8ae01db35006566031dfca0b05082c16a33cd086e35c0b05004688a257901ca8021ca7cb45ad51c5e008d100183f0008cc804684a9550ae0d9e89eb731525
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_10 : Infeasible signs 6 parity (traceBox 10 0x15e35e5a8bb54b2b961ca9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101337102022232031232127122221172107320371222027332701377277 0xbcb9995cacaa69ac95a9ababbaaaa5bbabc99ac59baaaca959ab6b9b9a9b 0x0
    #[
  0x222211024081021bec32200be05113e30862ce5b10ae082c40b5098008811103b2c025c5380a8e2538c22013f000f11a910a8888122250381aa800e60f31315b84108812bdf16aea526
]
    (by decide +kernel) (by decide +kernel)

theorem part_11 : Infeasible signs 6 parity (traceBox 10 0x15eb5e5a8bb54b2b961ca9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101337102022232031232127122227172107320371222027332701377277 0xbcb9995cacaa69ac95a9ababbaaaabbbabc99ac59baaaca959ab6b9b9a9b 0xe9c34b6cb45a32696bdc9106668ad82e4ea99d62a696a15aa648c8522a240ccd46af13c71b09a59a60b2c748a51799220ccd158e1829208848ad655d8608ccc12cd56aabc0259
    #[
  0x446081c080e60020514e091193840043412c964245881d6610101156c70290996004681c2e4521,
  0x4d04243580c1000589391c2212c9d4804a04a1c1616,
  0x52bc662cc42580030a6661850f11401108412c168006a294c8109d21204e1d24c1006e108f2551e,
  0x418178843a028410c982000014225808001226914800404e2484160561000492a1001c361f,
  0x387128e30810960708,
  0x20880442080180c522b0002d4039180002c2b0d181446117060141a18ca4325b4cb2361e,
  0x8042908490200011172caa42c005001927edc1cdc6b70adc61129b52361125c8062006490e4ca3603244dc30d8a11c8d96a41a00b6f99b729520,
  0xc416471c560f1001841600041c8e26ce0e0e475254e40645001c14d45c351d,
  0xa82d808280da0708,
  0x4902ca02a15228c4d610a05a0610,
  0x822020e60860021e836a45c0610,
  0x860a1c9080cc491a4011b010c109981a5021a0c20c4e1619,
  0x8284d010a82c20708,
  0xb0911c955002a60e8b0b15d282125a260f,
  0x8294200060d8010000540002003082c096004221e0200004430040800045426264251a813a840c12c10ae561f,
  0x20c02838180406070ba0519058200000090080000030a80c822716,
  0x203826012ae1396629262031425a88218886291f208840298c228866219c01c9e606548029c461e,
  0x4426408cc31044a64078e78a742186320080f8244c51854a7448c665479e78948aba07a60001c4a42192ac06404c2740ac40900bc780c1c7525,
  0x9880423520800470119b5c6003239110470584452a4211261269369483c21518145a451f,
  0x41c0508041404960808,
  0x127860c0a6c0a4a900520170a09002e852094050011820d80388011800da008049f00100e47c006803b000a881a0a2d8a1a000105311217032a000d90250e0912478077163e0209280382028a1a00559ca628,
  0x3c300210068449054694b024282300082f5d488a82b5c29048c5521ca958a8aaa1f6e4a25c01c0106132dccde4751e,
  0x18d33c21b077228f84352aace63ab6041a0068075243de7e00680234069d6008d4f1820b0b453460a631020063984422318456472869023043cc3e628838442f5c9525,
  0x8e44ea4e08ce0608,
  0x484018c1045a80402510444400a40b131148c3280482a1022a2c1004446592b685299c4a1a842c501c5521,
  0xfd8804115a31596220a40422cd020052003b582202100288051107620682121011096ce3fcc1d806d001a70a0e2214db00ec3500018d5bb1050807e628a14d306d92cb2a524,
  0xc200034394100132f1c9401b18020059081dc1041488602070589c062505289a50c60819dc4521,
  0x162e0638062e17240808,
  0x82806040c41124622086138c010844058cc03054029101384a23900000449604602c161e1401e842230a45522,
  0x5350928816580c0080040c0a4a421c20020000040a080212164e425a30100a90dc3521
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_12 : Infeasible signs 6 parity (traceBox 9 0x35f5a8bb54b2b961ca9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101337102022832031232127122221172107320371222027332701377277 0xbcb9995cacaaa9ac95a9ababbaaaabbbabc99ac59baaaca959ab6b9b9a9b 0x80cd8c202666015ea5b
    #[
  0x1538988253856e0708,
  0x7200000a42231ce3184800806238000080205b466080f0408626030000c8000000028a0021c0384c18a840018ada03c5526,
  0x82101a8830071206840a588e0c0e882c130a068812482616,
  0x4014f60304886046b316c2258a6080cc40aa15346708c8001d8f7e440a823a2f5001aca7b80552081058cc3b44ab10d623040d1846b00543330060bd63812c907d36306bb19c375636a527,
  0x1084a8043201d2242289c405220514c62652ccce22340094c424440010a5025a964e80448dcd84522
]
    (by decide +kernel) (by decide +kernel)

theorem part_13 : Infeasible signs 6 parity (traceBox 8 0x5aabb54b2b961ca9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101337102022232037232127122221172107320371222027332701377277 0xbcb9995cacaaa9ac9ba9ababbaaaabbbabc99ac59baaaca959ab6b9b9a9b 0xd153260b98eb2d67eb132b4154a1331d48896ea95409059f9e45670d18646d656baaf2c518f9257a41458e54a3052b510198e8457a0802dd516cb582b33
    #[
  0x25c0b868300a699dde312e3860243a41a09be67bcc8b05c3120e315027ac2840034670029c69793a0c15e88c40574787250080b230235ada15c0e69b823302e17836a523,
  0x538314c63c0c5a1b0c04540f098fb09e04818695bc41421a78d80901223a05672c8029b11c317a20bc32219e532e077686a7b0c13288f178272a036c32217132a522,
  0x4a03d062519b415301b406883386e038b01620aa520e11b421d103846d012830d81f8c3121b42094b0195800610402360463256060e6889afc39082a928ec268083a809307ee9528,
  0x8e90ac020c0222f68f0208020ae6e6260f,
  0x2d8814840c00148018884a8014800c182d86290723080806d40e25063e0814889e064aa45f8a148614883a2629100800aa882102b28a318a5b04700c0c0063c44a8c1020bf06149e0c0ea625,
  0x12c15d865b072e08441ad89120cca2b3812e824b100868785920f0a085204d002c0a5850481024017168c0f78183c90f0b2e3c084174614803e189a3c503390e8404b628c4106629626,
  0x82828691868b86a1061a8683075e86a086979c03020203060a070286e6261d,
  0xa21110c494e300884b46b009810224b00c462431818d2031359c41450429d50b302b746a4520,
  0x1940b7442400786cb347c0243374302409825b5120024312069c2078472196c27a9208e24103c66d410d4720090d140a088fd0cb042441c862433a8c0f0b6c404a0fb25b0aa729528,
  0xfaefd0faefaa0608,
  0xc6009c2b18c4d384a1518c40822f18e84203a43c50a280a2110e6304a2089ab38541604a3205c551f,
  0x61815080916005cc271181e4ad02411ce042138042ae7360041a43009e672451b,
  0x41d430e0482001b4b0c005a170c,
  0x60604ac506085a0708,
  0x7d87f27dc7c80608,
  0x3c040503100801545a090a009891c90402391cb480028200c42270141e361a,
  0x94287864a75c0608,
  0x2090a6408c810084b9864540a6034a0630c41098008aa4098e24a0e00100e71802282e461c,
  0x20a908c04082e06158a8164120a800a8e02b70a90023a82182619,
  0x46637646635e0608,
  0xc09c5800c01ab1c38c38ac1841bb4e1514,
  0xcd04f24d4cc80608,
  0xcc2cd4acaace0608,
  0x80806b002c5a4c828882be62416d7254802a041cca44d83517,
  0x60686685a4881c0708,
  0x1152d691a028886ad4112e8a099c422008884478880222110210222805633842ad3a6ca22199c0f20112af20910cad8228a672db02221b850564b868ad111189524,
  0x76a6588629480608
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_14 : Infeasible signs 6 parity (traceBox 9 0x2f65a8d794bab961ca9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221172107320371222027732701377277 0x5cb9995cacaa69ac95a9ababbaaaabbbabc99ac59baaaca999ab6b9b9a9b 0xe9c2436cd189b2666c145ae5dab1531354aa168b054caf5224b4480f2ef66671689a30bc4b1424a9589901cccd5d8c4b228435345a19688457a08caad70094d82add
    #[
  0x49c206a0e516500a8b3af3ae0610,
  0x41312940c48303404cc3309148825001d8780432b084744323245a45228104a021a188724520,
  0x38dc885c23de8f6050200106b153304670230104145b38885a420598a38c120010ae451e,
  0xd00380390858a0c09c08014f001010c1b7111068c1002971cd063475a01c0c4023c34804758b007c3401972c5a42c52203e1418715d00b11244c87624,
  0x8191c07030392e9009020040b67a20240c018191c072f23e1c2e3617,
  0xd48d6417815a0608,
  0x2c436d255864604a80840c410791a0286041383611,
  0xd7020012d41ac01550a876d215666b1c090550154a6b1e6062a2155cd7a8a8b2d00a92ab34b4aec1900c2a240b92d11ac6d708aa29628ab29520,
  0x20f9102864882aa94980f190a008a122f0e070e129188be2618,
  0x124e0a0e124e0b0a0808,
  0x1431284624182c1a8430840092162091010146722440b84a048d4800105328601108758821a86c710725521,
  0x43228074445a2c120302e5818872081506400340407a1059129848451281c361b,
  0x92074908ca71fc8b20dca00fe4b2409f1df03832b0fc02619a410ca746120c89b11b1461300f84d2492fc065cacb84e51afc31fcc3290e558fe513144c087f42fd652eea524,
  0x330b88ab228bd991056446e22f8e4f30bc8923b48096097d02b38cc043300cf129c18e2b037866e290c0532e242da193f672810c52219f863340bc22760aee9524,
  0x184a100080006c33806230aa2206a12062380023300810864008489b060010cc02c7039028cb22028624621,
  0x4c198408c65064664294a3de58078c48e5408922d06443923c2082c8c1982ca240406a0a88d2da0c0bc08dc7900d50c478a3e208080018a26e7526,
  0x3880e9e407109a0708,
  0x83772783673c0608,
  0x2c000c002c014c0808,
  0x186442100000408215d0e80a512094415411b0a002002896400690000c04227c2e361d,
  0x10213020d0b081626000a0600002c065313c61712,
  0xfd2a8614820090014068efc0390b5285245ab5038008244ef0075076b3820805ce1425ce68cb4c148cd62ca38ee4a46e68a50a0820a27524,
  0x11443821492c674244a2c4e4808651f08615c148d80148cca6801542ca85269838008444020868074af1290e45238a08a90e1449d62342c82d090a7527,
  0x35200a0d4003211909680100808a471340044e760824a6a7322954025128300e0c2280040023105d3e4525,
  0x1124714905e82d2405406025a82032293540208c6841200420c4c56c304740ba40c3521,
  0x80da46000201288209a080106672098110ac104f2010602e0ce2806c59b8e280020cae629a6461e,
  0x9d2e10a408923804e4300740694912d986d07c2308dae3801067ca4d2f421c93106048ae3004c0f4abc49ca5ac26010c7520,
  0x14d210330406d8161a8822100a95442530880662c5002d824764080ca73420084a2204b308664232000c4525,
  0x3c58fa03c98f920708,
  0x29c48f42cc62f1a9c45309dccd7388d21700bc02f30ecebf311c0fb094d023088cdf8a05c62f285c11f48ecc17123ccb3585c913005d6cb3f8048f417ef50517dc9525
]
    (by decide +kernel) (by decide +kernel)

theorem part_15 : Infeasible signs 6 parity (traceBox 10 0x1312f75a8d794bab961ca9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031232127122221172107320371222027732701377277 0xbcb9995cac4a69ac95a9ababbaaaabbbabc99ac59baaaca999ab6b9b9a9b 0x0
    #[
  0x2131106024a022802610dda170c
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_16 : Infeasible signs 6 parity (traceBox 11 0x94931af75a8d794bab961ca9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102062232031232127122221172107320371222027732701377277 0xbcb9995cacaa69ac9549ababbaaaabbbabc99ac59baaaca999ab6b9b9a9b 0x0
    #[
  0x2a40e24a50aa22b5003809fd0f8ac88ee212e060d18e006a01fc0bf826c8140034b5452c421b3188c2a11c611b206c27182a566202e0c3811528540a3405421c6e9525
]
    (by decide +kernel) (by decide +kernel)

theorem part_17 : Infeasible signs 6 parity (traceBox 12 0x5e094d31af75a8d794bab961ca9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102062232031632127122221172107320371222027732701377277 0xbcb5995cacaa69ac95a9ababbaaaabbbabc99ac59baaaca999ab6b9b9a9b 0x1424415a8e456d6460a69621768654a1127b130496402bd
    #[
  0x2f00800042204c41a885b014a03a410304f409aa20a036fb813023229c8060822855da08f1003204a082642940560a9f05aa2a0004708df2cec29881098bf2012300e45782e9625,
  0x96238862140a0388025ba2411016198e04346265042009263916a610041596001a02222e461d,
  0xb8a3470f04d088986407807a160e,
  0x28c35a4cc8c4200ac19e091000c0040cbe4bbcc1c20d178052a446f59bc6440048679e3140810ad0436013ca0e403877e1b680949156d0400b662f189c634297a29525,
  0x4000112c40040200092140a8403a01130a002441e824832d2e2716,
  0x3100356041c24f60852035a6298a18310a394a106288320d59041830c401483ce60020d014628622420847b0224e124f28310afec3082018a9062081880040c90604622eb620,
  0x700400a13651c1817c140cc43842cc70c2ca65020020a2004cc9423947c064a4c52cc94a70658617e380592e4c40c39214889089c7523,
  0x110080864201140424158344e6a0012445102a08cd845510904a593598444206984c4a451f,
  0x26c24d1a80bb6201010713804350148204e2d122608100214c680175618a3012d1e4d19358f81134c3513e0ae01a4484d21a8c6f2099a0918f816859d005728c001cba0dc9527,
  0xa403e1948ca618a40671b90b3742996528aed3c900a4452285027c68f8a3d5be598b2948829519c052a5d847c5a98aba28a4bb49c38a3e00a649521,
  0x841680041c8e1612c31c088e8e061684001000941cca8c06900a261b
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_18 : Infeasible signs 6 parity (traceBox 12 0x5e294d31af75a8d794bab961ca9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701733102062232031632127122221172107320371222027732701377277 0xbcb9995cacaa69ac95a9ababbaaaabbbabc99ac59baaaca999ab6b9b9a9b 0x2c54a121b3f4cad522262681469e5da715e9a5a2612c9628d051b9248add480e51a305086c2195db3367e115e8200c4d16add
    #[
  0x812a0c902980b8088270e482682898d9ea80b904867805967861a019ea12506084e060828075966b03c088a8ae661e,
  0x3168a4b409283a4a203208205630149789203040a811521c020282b55a2361a,
  0x4191641108419188000a439008048445a008290e401084890ed00008292e3718,
  0x3843c94c110692da403e2b8404f619803381f8558786560d1114e20012183018586a602302d22d6cb06031c80d20a48660a4c82058f8604783440f067e63c20df49525,
  0x59800b022a297437c90d3846f0a2415d04200445186ee0c88068440301000b8417786f413331d0004003c086e202048b944500fb51d12069c455010624025f5c45086e8199ca525,
  0x48a67a8472000004192018600180028120310002986c418400404a12840138083084a22822281060a0a289e64623,
  0x458c52b5c35a0608,
  0x4078e5e4278e1e0708,
  0x90014e0202940476848a00080438085804322612,
  0x12a008c1404934210180a8086982614042c06100e98242616,
  0xe145819400c43881c2486d087402820e4594e00a4569894239c2a04863901c08500cc1d2388b08f0a2886a05927420c649a286586a6e7524,
  0x86ca50c444c8f608404a0d960cba40c0051601060ade264ec6b0c4521a351d,
  0x70a03a11074a00466461a1380610,
  0x3024100818403c270b04b6893048c0186318080040312c804421407805043ee5d0c022414541900920ca3c10c23cf12818c0a410c22a06e7525,
  0xec20c24885047405c3688f400c407944050c51838021293e3003049846d344e40a28a38c88654c6c228b00e6c652a5cabae7521,
  0xc2b1218a10a2c02425093409c238c4d2b80e00e407ca20eec04ca8420038808b43c0594f0e0025006422d63c05d219289415001a9fe02e7525,
  0x158670850b5890a66192002446146007048829520c01fe580e449ca71014048c16858478a48a9d658248625a1c8616edc7520,
  0x162700514490060480a62930380a400049798080e01846224b187c1537410846e451d,
  0xc120549d9292842a13040b60aaf66b515442a3201c8b818007630a877842582550b318c148552f7292800a1a004551a5806b3200a1f2928b2d29d8035650b29524,
  0x854e5048901c0c1e4c15c8108514b57a95ecc009720028122251c,
  0x28e98e4aadae2187086991b40610,
  0x40004298d062452a8c08bd613010a422402240050e515c8202009406c33f985cac909c16264521,
  0x432548e161958112c035c4a002060f047041499ea95e2519
]
    (by decide +kernel) (by decide +kernel)

theorem part_19 : Infeasible signs 6 parity (traceBox 9 0x25e5aad794bab961ca9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232037232127122221172107320371222027732701377277 0xbcb9995cacaa49ac9ba9ababbaaaabbbabc99ac59baaaca999ab6b9b9a9b 0x8901e6a6d64e1a30d85f8a952c51b09251ab1c80e66690462ed14af440669610136351a0176aa5
    #[
  0x1d00084410b3467a21f404f14dc6f209446aa044804c41fe42f217c0ec117c478343c27f287ce0f00f045f03e10591008c5f483003509e061977c8e5f184902f107de7501480ffe927e952a,
  0xa82bc30419f00c8414a480150e9004884890500f9014612089000887c53e05908e8a146041051428a7c0b80090890a28c1e1850c2802582e29900085180384158469e7629,
  0x4000a88860a54100209340600a082b6120288084a001c2618,
  0x86061840a040a78a0c20554041850c05489661615,
  0x864062da7482863060d28580610,
  0x2538590153896a0708,
  0xc08c0a0c01c1e08a12100c903c60710,
  0x820b0708128c2c0e8786182018181386040a100e390642a62618,
  0x94287864a75c0608,
  0xa0e01068a88068010221e070a8a01043601060a1407024202861219281e261f,
  0x20c0720b072218742986c019a2220620c1202902219e304814629de67194c0a86420822288c461e,
  0x7e90fca028616383861f813f067e04fc00f023f0002052a20140140a7e109400a821f807b324619ec15a878012e81b30205843f0016122800b02e90e5e0d1839d0c84085010a835ac40b2844301431432962b,
  0x2902c4083c06bc1d4071e111a006c14d015810c0047800d8490017a08d811292a111b82abc219861b0858385d43fbe1700fe4a4ca25dc973066788834802bd0c04230001b1a9625,
  0x42030428096100c2860a0c806960710,
  0xd083980d883660708,
  0x2190486832032506448701092462110c94492dc51024322919164801198ae361b,
  0x1181860d2292c1820616acd0406941a642cc1d326342845c251b,
  0xd603a20d703600708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_20 : Infeasible signs 6 parity (traceBox 9 0x25f5aad794bab961ca9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022632037232127122221172107320371222027732701377277 0xbcb9995cacaa69ac9ba9ababbaaaabbbabc99ac59baaaca999ab6b9b9a9b 0x305c8b562a696a163a651a917ba9544b4501e5e6712d9a30abd66af12c9a4a1245a41118e18d84508626195e844ceabc11c700b358eb33
    #[
  0x603188e584168e0708,
  0x14505ce24209ca0708,
  0x1000c06040206000201560b000b040c48002a04c81714,
  0x741bc127009c23a19f185a08860443d0c08af051401124e062014400808d44282381de082880873e1823c086c410a29f0608c50004a8400a3c7623,
  0x17202398573a108a155a8022830b8005c0c16800b440b80971747306b90517000e6cc168073879c231fc0c730617072e209715c8a8e45411cc208a097266b61d,
  0x390870a1c30e400e04fc18710720bc9af0c1c1870d6a00e42e80ab40488a402ad6871839536473f0a7da1cbba02ad8c4c0ad03d82ca9a7c4738038e9522,
  0x100000524010201c8002a04c8170c,
  0xa10124800072400054a0c0c14c8170e,
  0x1014300e2c280d160808,
  0x607918e06069207040654928c8ad292e62611,
  0x11610071810320c340c592d8e170c,
  0x7025c23429026012000c06007c04420004421920107849000801062ca4805c078064310af826c24401ce8d48d27941e680414a080814004362396bf0b1c09a14e752b,
  0x1659922265950e0708,
  0x14599a2245954e0708,
  0xa0e10020a431a90580e0c0e082c1292a6300c2613,
  0x1702460948372c43a87d7085c1a60b291022381609182638bfa1bae29d43638822604448e880b829818ba297481102221044014864c000b008c51480aa9c3a182e005c19ec89625,
  0x4418b8129081703c4202c01d026903dc005c40b98bc0c162260f5e06f7176636cc55e06f7bcd200e8734800b142e385c0170046188c32c011d120b06dab02c1b6c89623,
  0x24e781718d8a66320f1ade0a4e7860b5a9438c60d82140888401331918718d2c718c09c6341c10a069ef905dcec09108440b5a8a5ad728cc642998c8338c6985ad728e31a485ad4016b5864421048843085ad430b5a822d6b0d6b5e285ad526632c91622,
  0xb5c372458c480608,
  0x27400586911416033410b869d04d8005c61e0704112e5b80288172800161ee822a04e6155e01b012d383c096a002c43c14f2282e01202489223093b02745240a3c316a21b0430349626,
  0x1ca4343308852310b825ae214409432b905118846321906e21130044b4517a002401348ad04666003c584525,
  0x24974a8ab7883682b782248080049284490a92902484800036941200a506dc0424856f0d6f1c2482368836a09297940024902488490e24a02490c98ac98b5d0a8007941c4948a623,
  0x223280a23095c08b0a8082210fc8a30c20223722145d16e9627015c64b2f24c20116b6b1002022a1950c0e085025a307081d03088308d5c057466caaf4808a3600f039be8e4c9528,
  0x10a05448c2d848c2c802a1480610,
  0x458c60458c480608
]
    (by decide +kernel) (by decide +kernel)

theorem part_21 : Infeasible signs 6 parity (traceBox 7 0xd7d4bab961ca9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022832031232127122221172107320371222027732701377277 0xbcb9995cacaaa9ac9ba9ababbaaaabbbabc99ac59baaaca999ab6b9b9a9b 0x50922d203916a951829b0aa51075432bd0411b08200d856bb5b
    #[
  0x5940200c33308013c022d10330a5416b5037145a18c24168633900c341c00658e0083328e8a11d2034819104ce1d0e1994330067e10029c000c103210646d69419699f8238ca525,
  0x58a0630186168e0708,
  0xe6d0cc46030380c121132044a214208c54209188c4b28350fc6c2d1889e135366828cc451f,
  0x1538988253856e0708,
  0x1528d84254816e0708,
  0x4020010800c0a402004000040904001008151ac09004610dc2fed4190241d663719,
  0x60000742e0020081081b0010120d0600671200dc118060000980b036068010230160c8048118011021602a010864721,
  0x462050e83868090a0105e170c89520340d01a4a25262713,
  0x212020c8ad38be80a020a4e8292070306662612,
  0x17068b28bc22a1030a6b00c9614088c78238241523a8862319780401120b28187053c78c083b286e7ad001cc6e29fc0272b083d7599f89d3238e71396443933302bc70d989527,
  0x430103ba24b14100404220e2ec05846380004c4231890c40821940c2c941c86c66404820364521
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_22 : Infeasible signs 6 parity (traceBox 6 0x1522d661ea9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221112107320371222027332781377277 0xbcb9995cacaaa9ac5ba9ababbaaaabbbabc99ac595aaaca999abcb9b9a9b 0xc142166b330c1146a1b04af402b9
    #[
  0x34a85b804c89a40708,
  0x2188d4505901a41640010950c205020444605403882a55506cc34580994062502a0c0a657119440b5618166a4527,
  0xc296c2c612eb4b4a428200c4068242da44c4161e9ec2d302c2064a2a5b420e0e068b0a1e3524,
  0x1922a3143016d1211204c11c7a2a0181612,
  0x28e8a8406028c060a128a9006ca040629108a868c0c9ea62a36261a,
  0x2868ad055094d03130000c262460acce3231295403571814460b76298c82c01c94aa451e,
  0x24c948308a7290602aca330805104420286110827814a2841410b025200624a0eb2054d280600a829708032880250caa32421288c552a
]
    (by decide +kernel) (by decide +kernel)

theorem part_23 : Infeasible signs 6 parity (traceBox 7 0xc6952ad661ea9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221112107320377222027332781377277 0xbcb9995cacaaa9ac5ba9ababbaaaabbbabc99ac59baaac6999abcb9b9a9b 0x78e1a30abcb2bb28bb49101caed898c4cebddac8a516215e864ea116682496015cb61
    #[
  0x34a85b804c89a40708,
  0xe020a10001a200e000a0e020a101d1e0810,
  0x60a0648060207840808,
  0x240890e147050814f05ac248892a0710,
  0x2d22cc4ca4ea0608,
  0xac63630cab318831ef86a0c0610,
  0x1a021b08120a12840808,
  0x205800641b1484044280c0241844010803812880a5664c2486054246584082b10838361e,
  0x14245460810024408894423151c4d4b25e2bc5b61112159a05010a040231f0ad4c451d,
  0x702bc43917c2bcc9e00c854b30018a18480e54038a9c680e38029418244a1801869025740c29389c01823bb502cb880b0587521,
  0xf20f451191380608,
  0x5042046006a8697811aa0ba0046a861a8e046208e20b202a0853e61c0b0c8e80354511d2046546a98354308c496410f99e118c50418f91c6a82354b046906a155318b61f,
  0x744e3319f86030a3807e081c6475428623001d29a1c68492110c04b18ac427211caa680bc02b002cc23f01cd226e9491e2c28623782d88a1cb820f91c865f8ff4c9525,
  0x66088f085c88f30bca5f235d4771b5c68f0e606bf297c42f0a3cc17e85f08f7a9dbb0091c45f2b5da47435cc2f32ff04729dc0770afc4772b5cc9521,
  0x1323f4b43d8fc4c4fe2cc0510,
  0x342094434209a40708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_24 : Infeasible signs 6 parity (traceBox 7 0xc6d52ad661ea9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221112107320377222087332781377277 0xbcb9995cacaaa9ac5ba9ababbaaaabbbabc99ac59baaaca999abcb9b9a9b 0xd1936150c1736958c8552b514ae59fa84c91b1b3f63e8903613cb4452b938915639a309d4b146ea4880e6263168b6569e295c88516bbc30404aed68ab50099d6eba5
    #[
  0x21a03140a120a8a0808,
  0xb81412086009402988a08830080ae0d1801d06a130100831402a8e19084193688086e18068d2484620,
  0x8809c05ca1008050d4782354fc01849c220234c50c6ca0424806c29c610352a404652e0283864819a110e861085c67825c221e34c6ce1124b87526,
  0x4ec2980ec6e20608,
  0x91082a0830a3010128045013230b0414146016c1617,
  0x34a85b804c89a40708,
  0x100814168100a040c05008040203090063901150043c8300a0c822718,
  0x16120640a76c04286086463f51e460c0cb868d6864df66b3543f30fdc3f0a34a9a21646794ae992e40980a71098d01291980c0964033199a88d37a6a9522,
  0xad2a988da8cc0608,
  0x292182549818c122862bc82a0610,
  0x50291860592a68448883c82a0610,
  0x98a7064a884868a812494e320610,
  0x83163183063e0608,
  0x346159844809960708,
  0x14b09b014b09960708,
  0x9c0b3c13604ca0c120aa05790609054628b006284310994091017182621e48861c18082c0052800ec21b022c3d2803500450413241cc04d10e9a27299e19d8180868a2826009e51d9e9627,
  0xc52110806c1e090802c96440182432110224563200022820b115844380c01b305013308a3620,
  0x550518055058a0708,
  0x1bb029bd50060f5033f1222a10af79a0a0080233f108ad24cf79a1a37ec29f4b19989c25a09187ca985a0918a634226175b0ea0ad182000dd8ac71e1060f4caee1c2b49421bb31cec8480376a87ca84115042b4952eb7b70985de569231072c43e54013e9771525,
  0x4416c6064202080286c28a060a0c0b0b169c0252d310021b0a0cc4726ecd06264e3521,
  0x550598055058a0708,
  0x1c6241803ab0c8406151c52a160e,
  0x1c2cc33b30b2a0608,
  0x8ca2c971d05400b1011a8059088e023a12c8611951d0ac805004c404461964a08c3768164059222c80592cf9308c01182597cf92a3ba73ca5925882d0582ca4470dcf108c4119aa526,
  0x15601b4146016c0708,
  0x1a0c0a14021413840808,
  0x343815814389a40708
]
    (by decide +kernel) (by decide +kernel)

theorem part_25 : Infeasible signs 6 parity (traceBox 7 0xaf1a72d761ea9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232071232127122221112107320371222027332781377277 0xbcb9995cacaaa9ac9ba96babbaaaa5bbabc99ac59baaaca999abcb9b9a9b 0x1002b904015cad5
    #[
  0x34a85b804c89a40708,
  0xfaafe0f8afbe0608,
  0xf92fd8fb2faa0608
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_26 : Infeasible signs 6 parity (traceBox 8 0x6c0af5a72d761ea9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232071232127122227112107320371222027332781377277 0xbcb9995caca6a9ac9ba96babbaaaabbbabc99ac59baaaca999abcb9b9a9b 0xc983235c90d62d154a133434889a1af14093d5a9e5dab74e28d3492cc1628b7492bb6664070c14b455a88516ccc32530888c10056aa958db1d
    #[
  0x1df0d4260f8570048e10dc0a1c60902020c642db46370e4a2c8da08182e140308c6502871595e828dc9220a09052700dc523c447cc1298b0b270e37157e08e53218a730c4508dc9368aa527,
  0x42465d49f020f017404d08b811808b822e113465d19f0b09283c01e197482e38f89950ae862e2694a4d1b68c2e00fb66c08f821e20ba84d083c07c117482e53e4a6c6934728183d0f9b03de952b,
  0x15d6642c84907044386706904540e8829270a906ac60c656490654e6489063841ae46a90838a906bca54a18638418845038219e28619c3987525,
  0x50642902c0b024010c0190c0001022c8461116c1b8860a82829164428a4310a4010e25092e240a49884f110c292044625,
  0x404820d23204820201a14964201808a2513221924450303c3006029480c361a,
  0x828c052c04069019090688b6709e8c2aaa322612,
  0x146c04018840190c42800e100ba2806a3910048140282e03c0cc928a01a8a24804a5882e095e461e,
  0x11a8208a890de128a18108d1a8892ea0498182612,
  0x1cc08030ccc4e8219444d04104c02a0525402780d48444ca4da42b210d8351d,
  0x115123d462135076418d82850b2880e023c04e0ccc25d0fa861822008095a3d0b2b2150a8204ca1d552c6220adf2ad814ca3f49c4e9e60c551a091329522,
  0x1e200e0a2e009408d49b03670a342a9090482a112c0840d7428d0a5cee2052842e48e042a0820212e2344384188e1242cced468490cfcdd54120a5c8381849062818aa9526,
  0x1bc229daac0c2c2b30b742ac245c47a02c028d08703290a0ca3a02404c1082d8bd0a6741408b962c7820e3d0621a3558fc01c20ea0c34008a0be250075101067c08b1e9526,
  0x110090aee5009b626d5067d1b0a9e74602fe41d26311009affa0554166f7c8b1f943110108aee78184a27d1b0088058440351ea6e1100a8b89f018482832d10c2568aee5891c0e26dd6391633303b0136ec220173a4d42d8c5844026184a31bef0bc1fa0c73391427,
  0x280306002120346a15a90280287041e48c900cb0a0618c9536251d,
  0x2906881a106101a58c8c50410047830a1400e0274fad42cc2851e251e,
  0x10160c8a10060d0e0808,
  0xc583100c583926c11b200cd031c0710,
  0x20b00864a423048208c1a00048021d180002004308052318202a4128220214423b38aa361f,
  0x518608522b52a4221488839c0610,
  0xb882118402008c580101891208124288a00942400126480012080698a0e0814c210e2082a461e,
  0x860202101041410204760ad02360710,
  0x282601310d8a2060b8d40220020fcaa681a09e0887b08e10010944ac406301f100e43321592a8030150c4525,
  0x142b06380c04086e18880044080380d02040c8700038048458c21064e040100e82002b04f803846da380c824802869802c682820038e0c84500b428a0443f64d41161de752d,
  0x31984032000a84414101902006190000410220501012100cba640310830050fa04045e250040a3622,
  0x188190e12950d141841dea0c0610,
  0x1040806a400483850080007414480c0949654200a4172b5c0c1122b04c2cc608180a361e
]
    (by decide +kernel) (by decide +kernel)

theorem part_27 : Infeasible signs 6 parity (traceBox 8 0x6c2af5a72d761ea9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102028232071232127122227112107320371222027332781377277 0xbcb9995cacaaa9ac9ba96babbaaaabbbabc99ac59baaaca999abcb9b9a9b 0x1424bbc80a74a218d8e54a3053a510c6c319708a94135352ed1402b9
    #[
  0x34a85b804c89a40708,
  0x5002560041502210a094182010181001006a09a0b4110a40c00944186b0442106388b06410c1788900000cf004201a481a0385625,
  0x24385360538d820708,
  0x283844c30382ae0708,
  0x342094434209a40708,
  0x550518055058a0708,
  0x1420d0824401181420d1004409860710,
  0x438d26253858a0708,
  0x382841024401181420d08204828c0710,
  0x3028a823028a820708,
  0x2808c0a2808cc40708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_28 : Infeasible signs 6 parity (traceBox 6 0x1a7ad761ea9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232071238127122221112107320371222027332781377277 0xbcb9995cacaaa9ac9ba9ababbaaaabbbabc99ac59baaaca999abcb9b9a9b 0x18235304bb40253
    #[
  0x1e1741e16ad9268d92560510,
  0x7421992445158a0708,
  0x4e05aa34909960708,
  0x1d2645d2653155591554a0510
]
    (by decide +kernel) (by decide +kernel)

theorem part_29 : Infeasible signs 6 parity (traceBox 5 0x2585ecc6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333702022232031232127122221112107320331222027332701377277 0x5cb999bcacaaa9a49ba9ababbaaaabbbabc99ac59baaac6999abcb9b9a9b 0x2444c3d01e38c15adb633461a99654a50fb9232aaec80e54ebb460a69e87c428b0c1177a53040178a8d
    #[
  0x3e80f5c3c80f5c0708,
  0x3c70f603e70f1e0708,
  0x4846c22006c0b45386dea21434034ca4d0024822043489024842004807c81004987c42063467c221cb767c2b444883702009367c86c8cae7525,
  0x82982934082182937340b3e0610,
  0x825de0875874deab20865da0835876de8b61518,
  0x1118582a0305884667118ec8ea73198452602520e4634305adc46003090480061a285d0221a124471578104e4527,
  0x482a3c482a42082f38082f2e0610,
  0x18406000e84060010891f128d801e101f1e000c8984004aa0bcae261a,
  0xa5881dc421c65a062d0e074407410b088742258a21c061da0b0021c4038070c42d0e1dc629461dce21d607460b0021c41a002d0a0eca1a0e074070c43c0c1642e1c6bc225a1c9e0825925a160ee81df8b528,
  0x34189c634189c60708,
  0x2c08bc62c28bc20708,
  0x1a019a32c18c192c1c45eb4c0610,
  0xa5c076391ae3286a388c0308041806480c1659044191182288e59980000406120600b6461c,
  0xcca15c566191276711a06488d3e384f5215c6653640e2519,
  0x2190681b820098c8012609884821020280e4784a0181640a8f0188c82012219408808e461c,
  0x3e83ac3f83e20608,
  0x810f0a030a830908040e8e10008c820a011a1e1e88040f1809900d1a0872261f,
  0xa6c2944b9f0aa94e8d0e0510,
  0x4060c9e4890e4c0708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_30 : Infeasible signs 6 parity (traceBox 6 0x11f2595ecc6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333702022232631232127122221112107320331222027332701377277 0x5cb999bcacaaa9ac9ba9ababbaaa4bbbabc99ac59baaac6999abcb9b9a9b 0x1c3461b0966b2d04a2a52441b4a8d1c31878a66690c40608d8412b96820168ad5
    #[
  0x202022a021203620808,
  0x8e02bc08e02b20708,
  0x2120342021202620808,
  0x6c209208e0da08e0920c26e20610,
  0x5ea1da1ea5e60608,
  0x1c487ce1c287ce0708,
  0x42a83a099187a032a981c160c,
  0x610490420f9290c2c8f9230a0610,
  0x20204381041820e1f34585086e10b2009d901c1616,
  0x800d41381362342140840f00610,
  0x1022084ca2021140d04f40ec0610,
  0x40e54ccb483c40722765a418160e,
  0x3fc40d031830d2bc03620034137103480d0b18337223402a098828d20aa47f095120d09896a9291bee201194e21d19a9b11c401b50aa4460a352715aa520d30e2c9525,
  0x4481060c183420c1830604481c20710,
  0x60e1642160e074e0808
]
    (by decide +kernel) (by decide +kernel)

theorem part_31 : Infeasible signs 6 parity (traceBox 8 0x6c0ae91fa595ecc6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333702022232631232127122261112107320331222027332701377277 0x5cb999bcaca6a9ac9ba9ababbaaaab5babc99ac59baaac6999abcb9b9a9b 0x2a50998eb2d48ad51203cd0da79c516b5cd26330595a945169949223208dc724b181163ab914b4440657211638200c8577a2b
    #[
  0xe0184500a15c088178302422042186314a204008210c21840100404a104900620873901088424380c1100008428030da5623,
  0x10a0542a0c040102a040089820002204050140204068042a1203830982719,
  0x160216120612078e0808,
  0x119428f002602024628420240a9022ac01c804e82344687ca87c2830ab0466b140e0c368e1c862aca070a09482612157874ca024040443682c1020e061ca004885f421ef20e060952109a2d080be80bcab528,
  0xa09922100060a840040ac098a600842b88a229ac210d0000020105440a0642862461a,
  0x62e1624162e072e0808,
  0x4185e014181e60708,
  0x22b8022f800008a01b88a008066306a1c8003180c3312a008aa008a0398003a80268963189821a866d080a5ca44624,
  0xa06034a02060a620808,
  0xde8064414fe1982103b031a8019e001d142c0704491643076083b0207415ce081d04c110250803a41cc047e4007490ec48b2043b021d9319e185824600a038b30458ed2c590a3000304211a1885a4b625,
  0xd98500960cb4c28980078532160e,
  0x509060660a04054040c050201000158a076101c600e048040c2c2240902450811530361e,
  0x505e130250f904208c040240a6098110211902986101108c48801040704004c2a011c6416e304304804c4304124630453305624,
  0x20c4a2062916144c301890ec923a810a091e3a60ea5701209a200808906161022d24451e,
  0x612061a061207960808,
  0xf18316e41862a0037a11c61f8014591001f801d94148d7438d2b100b28218d20100a7f503efd8444070fc01c0a7f90bd00e3f001014fd8053f2814ff224c028bd000444023870e2053f04c2116b28250e700f151e,
  0x81a00812080140284a0e83808410028100e89c04042242812,
  0x2120202021203c20808,
  0x4b02ab0c85001380a5060d821f070c88548a4b0a4c8c6f824d82a2060a865b920d8653820b82101a05be1392084a1c1e2680890008024b0058940312160a4b006b841a80358e5e18020aa625,
  0x1eda09c8151f20548b66e0fa11c0203119c2b4a157607763088b816080c422031002ae84406319d82ce80c609018d2862460c12a60aba91d82d6507b60c12900abafb04a9265f20080c56258e002ae904063492c7a5151f,
  0x30c601842010080a0201a0680a04c1190c188541d1227aac702ca201a0269822718ca22a4461d,
  0x186c50340d97c5629080341e1a1c8a4120a048c45132480a6861b05148d029042c361d
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_32 : Infeasible signs 6 parity (traceBox 8 0x6c2ae91fa595ecc6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333702028232631232127122261112107320331222027332701377277 0x5cb999bcacaaa9ac9ba9ababbaaaab5babc99ac59baaac6999abcb9b9a9b 0x203c71b29a6c6b54c2652cae4a1254aaf4828b1c99c62c7142032957a2111582426bb4021f
    #[
  0x6130406090206060626160a0507080800060ca01714,
  0x13ab3c2bcabbe0608,
  0x34c8d26246899e0708,
  0x3ee4930a3146006d60c789839cfae1513,
  0xcc200b97600251250cc22010a0cd4633189002ac2098d40224098442a70288c828b2031c46434f99c2c4525,
  0x2dc03940dc0b240708,
  0x44891203468d9c0708,
  0x4a815a04281d60708,
  0x448911244891920708,
  0x7c4d209442c320a065e2b4ae0f4830a7719106d21b70a25028c28d0a5cc670c6120c315dcfc2b0c0b012c02fc2ae42e922760c328e00df1a8d880f187c9523,
  0x800800008547414249404200110006018048940a05068141a71942718,
  0x10000906221282e804210002188a85a142389d04883029822180a02886260b40484a461b,
  0x10286002420d1e10286002420d9c0710,
  0x10003b02c29004230ac091043a020660203902c210140b0847110008983718,
  0xb01c6302c8538a235c5e791c029842f08d6102c1a810bf0d4e24ac541865f005e00ec62f826b2506151010b867716a00a9c3598368251e485c85f94772df6397c94dca9624,
  0x18107040861110181070408611900710,
  0x418150207a451006012050a0201215c2270e
]
    (by decide +kernel) (by decide +kernel)

theorem part_33 : Infeasible signs 6 parity (traceBox 8 0x518aed1fa595ecc6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333702022232631232127122261712107320331222027332701377277 0x5cb999bcacaaa9ac9ba9ababbaaaabbbabc99ac59baaac6999abc59b9a9b 0x1424a5480e5da30508626ad563b610c10136158e0133a8b
    #[
  0x12b70bb0b72b20608,
  0x2160a120a1603960808,
  0x448911244891920708,
  0x3198046686488d402231890c8a3648850e25398841030b5896902451dc61221669d532451f,
  0x1d41810a0811813c4a330ff4c0610cc3d00a08367211cc405898e544d1868f123c42d6098c2d0a594615460226eac0406e098282f537c951f,
  0x2301a00c1405d44643ea292472d0ed0650001866b90d422129fc835312426b1158ca78818a4200b9c855ad0b3b90d5627403140c429c2b482144355aede9523,
  0x4160814081605960808,
  0x3005c75940007800c27047cc6425c1a8c014c4800e0003847c450454670231e44404c58a04109c9173060003825e0106b0e3c418c40e67a7c440c1aa7528,
  0x894309682a854109624b1a0288c051842310c010ae25080028132c9826190a80bde461b,
  0x4084110640d04801030021c019024350485d064021640302400044190240c060041681396371d,
  0x193032824c8819284c8a2b802f00e6022f062f021c82d3829582ba061200539078047c04bd8a660b0300b287200c57070680c104990f2b0736029180158324042f0aff8a5e865b02190c1902159c196a190ea629
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_34 : Infeasible signs 6 parity (traceBox 8 0x51aaed1fa595ecc6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333702022232631232127122261712107320331222027332707377277 0x5cb999bcacaaa9ac9ba9ababbaaaabbbabc99ac59baaac6999abcb9b9a9b 0x305c8ad627544a2d52a55099222b44a2dbaa04827952ab5107115ad13461b496284987905da395c8c4cad94528b10b4430460a0803215de8ad63b61
    #[
  0xb68035824b04a100b68aa10240030202cc02200615042a8415042a82150c150c15044002150e3582558235842aa02ace2a802000150215044b1220020aaa2ab040040a820a804b0a4b062adaa626,
  0x1068501a20020000a08028a0100a2802048140802060042e0a03850942719,
  0xe020419c0693880e081c22a02788c5601f0032c23a04d50a0816f4a25152c30304115e518c2c0932303a6020436b84812a023b9c3328080011805ac1f3008f010013cc0e51aa228f2a527,
  0x1406180e0416098a0808,
  0x62e1624162e072e0808,
  0x2160a120a1603960808,
  0x10b84aa846f003b087683290a338051849c028d06338c4a0a428c0e808d04248e071233cc3b1c59000e944a0c338a071c1db224840e84600e1d921d983b30a61f,
  0x40020010085060420ba42cb83ae0710,
  0x8f0217003e61808103702e5052e21a0f0647024e810b8013a049d0a4e8a02419a91cab0a204323c09f314290c681706e3849607300636e114014304a63673811e018a6141224b621,
  0x21394a48832232441aa2208181301662884091b2200826da882008a0500e4618,
  0x83631828198720a1821d8c249826080e60a666b00214a868080c29286e409e4619,
  0x5140ff00af09c82c6411a00c913fc1b901c109ec476e011431a00451832488870c8c343822b93893d027a150610d2d38804510223938f08bc961e,
  0xc404122c2821610d82322cb83ae0710,
  0x907040a08130406090a0492160a081806140417093705321718,
  0x836042a083605320808,
  0x44094a2450150100820a10082c60710,
  0xc38b422c383ce0708,
  0x448911244891920708,
  0x1030110c00b0281c004160a8240504908030060090281a0a81e08c200243204403048340483184371f,
  0x4210880a02010060180844810c5a0505b0a401020011a018060200201a903718,
  0x240890e1468512142851414685840710,
  0x18204c19610204226411cd80146e02ec4f8b588f42944d400ca04c0aae023423c4240246f8aa44802342b48b023c654004438218c78857612e12a7527,
  0x1c60614103050c245080c182078c0710,
  0x4080802102019044100a42204448084190c41b0684c08032020590c011923718,
  0x25649618961548ad60dac0d04538821201b818ac409084b081809f4877826a14ee1d1c2b697b90d5223bc32b805e0d782a4038110e914ee683010c100c484a2094f0c0e9624
]
    (by decide +kernel) (by decide +kernel)

theorem part_35 : Infeasible signs 6 parity (traceBox 6 0x1452d45eec6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333702022232031232127122221112107320331222027332701377277 0xbcb999bcacaaa9ac95a9ababbaaaabbbabc99ac59baaac6999abcb5b9a9b 0xc14ad440646e116bb5304bb40259
    #[
  0x2c8939e2c693960708,
  0x208f1e06583022e6812204d8d1e1658dfe1613,
  0x9e0824a26de0ba8820928da0610,
  0x15d81b615d81360708,
  0x74c3069db408060e1848c440a9d02fec01418424af0201b8ff88061018a3c400184002bf986a0bc24c8280b086010c21163ca7054d9a100c1c803080a949a04f29ec86d2c189fd8a0c21141842098430003080a0f2904308431c0d812bf986ce3a040c2048610816eb216e67d046d2c103ca6019c7331629,
  0x19939ba9d29b60608,
  0x199b9b29da9b20608
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_36 : Infeasible signs 6 parity (traceBox 7 0x93945ad45eec6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333702022232031232127122221112107320331222027332701777277 0xbcb999bcacaaa9ac95a94babbaaaabbbabc99ac59baaac6999abcb9b9a9b 0x68c3132c5182b332488482ed1c3052c768221208659aa5c22b904654020f
    #[
  0x5a4161e22b081c0708,
  0x34189c634189c60708,
  0x4081aa04481e20708,
  0x2ca38bc9628acb60d0013a221168381514,
  0x7e27ca7e27da0608,
  0x5800031806001404180084011a9e2e421603021242023ec20014c6a038351d,
  0xe581de3d3cd072d08f5e160c,
  0xd483922d08b660708,
  0x6012240080200020208021440e010010504cd4405802450680d121467189b8361c,
  0xc14045804140d500808,
  0x400304d84184f0208e18781418850231830150e08c4844820a630030c116700300313916002182500301492d8712413090248660a1ce6624,
  0x4700144400000c48060456408e4446001a1a5c0052000116641e8e46041a7e223520,
  0xfa8fe2f8cfb80608,
  0x9969960240681b41b40820da0610
]
    (by decide +kernel) (by decide +kernel)

theorem part_37 : Infeasible signs 6 parity (traceBox 8 0x4cc93d45ad45eec6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333702022232031236127122221112107320331222027332701777277 0xbcb999bc4caaa9ac95a9ababbaaaabbbabc99ac59baaac6999abcb9b9a9b 0x4040168b13
    #[
  0x1a2e0232122e0b2a0808,
  0x18062990a298242a04f010202c8e649ac2089860282a61020388cee28f029624619,
  0x6821c420020030540443450e20e0500180a01c1616
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_38 : Infeasible signs 6 parity (traceBox 10 0x16834a4ce93d45ad45eec6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333706022232031236127122221112107320331222027332701777277 0xbcb999bcacaaa9ac95a5ab6bbaaaabbbabc99ac59baaac6999abcb9b9a9b 0x4883231c314a8a45a212986482c7c225904a9c0195
    #[
  0x15a0d9005c09460708,
  0x8040660640b800023006280008012001242180308640ce70230480002182104c0ad2088305219db28a508428410840602500c0645626,
  0x36003e18f830f1aac14e19682d859b065102d0aab00d4c47733c32138f83840aac23581690b431b026c894501a13ad047298c408231966ca24105a39b0a2c3822e9525,
  0x16300636062c17260808,
  0x3a8027021456a0ab820c0140e711018485284c99905090426124c0c063057122142d6099021309adcf11358a64429dc42586841a509c66b3a4fe27d38c81a983069525,
  0x4000013a00033400a33d5a170c,
  0x2f22328148002b04560a405158a2b0c5608ac4ef8179003810e404fac6507be165801c8282041c099414fa5130456015850e4656090439206158e2b29200159d82da9623,
  0x400282c808205c008243051040424a795a270f,
  0x13701de00bc20b8368091e041c08f822f0cbe597c5839017497e0c7c12f8077111e0b5c117a4a7082e0c1c33b848f68be28bcd77a02f2ddf123dd478a9620,
  0x400a4049412761055a3c70f5e160e
]
    (by decide +kernel) (by decide +kernel)

theorem part_39 : Infeasible signs 6 parity (traceBox 10 0x168b4a4ce93d45ad45eec6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333706022232031276127122221112107320331222027332701777277 0xbcb999bcacaaa9ac95a9ab6bbaaaabbbabc99ac59baaac6999abcb9b9a9b 0xc982af5caf5626554a14aaa74ca95228d44bb501e6c2bbce23734904c1628ad5959220cac724152e31468a57a203323572110f8200c851bb69
    #[
  0x20062a84a1084e0a8621982ea01422c0200184a2902b400c60a92a0a22248020002412034461d,
  0x2080a400a4803140808,
  0x3d00288e7a840986d18270041e049e8009847a8228925b8e4c8651860f0e14029902098a470a4700470e5b8c288e1e1e470e048270042884568014090a222d8e23b01e061e74a623,
  0x14101ec04105e20708,
  0xa088c0080081b830188221b0d01900a1808a841accb1106182a5e82084064100a0101c3809c461e,
  0x8ad08c630c0610a0a19908010c2b38c630860340f410142c2902101ce0011a02006571447f9f85520,
  0x1f4304008306c3042496030300080602600436c844c603a2407c08581c1e1c351f,
  0x606064a060607620808,
  0x88c12022d80088a770313001204490252067703410c1b062d8e08a01202e586a5101b2808822d94249849026e026e06b78ac9840894120608d6088a405aa61f,
  0xc5a090800412000a024924051824162c801c84001080041279400c512288024361c,
  0x17802f8817802f8e6b826b826b82b4001780fc0017803b823b8283a817985f82c00277925f8247c417982f822f8ac00b081a17921782178817ee17b4a61e,
  0x60807e72a213482868029131811d469b90a8b06450602df8075000e20a4c190cc12a1a001dc080c10300e501cc5804a8291e30603234897200e5062c08107518eb80434a524,
  0x120b0307030000032e1004030e0306124b080c03240cae1717,
  0x310f48a01c3311c182488d68a681d5a934aca80762517,
  0x13801d423e606d44bb045d59b414e024dd03d80f856d4a3e04da2137d8c803e021211f20369c6d0c9b1a70055c8da817611f21175e1eccda213634e327c80bb04243176ca524,
  0x1148ada048a02978a500a1a8a2308470035002c04354e5d0c0d0416021e881a902c0c279627a60d102302162e1a96ad8016086a8a500050262782a002a004470827a4a621,
  0x8edf021796ac021896840a0482860a3296e62612,
  0x73c3a460131384002465034db6130070c0611223e4601708024e8a06284002463584c0483999e2e4524,
  0x2c430064b4204a605c109ce32cca339e2018402924a911048e04475b086027232274551b,
  0x60111024205b2dba4d60800044040908800333114860460a09c64101c0000002195cb4361f,
  0xa4044a1845c6146bca8022865464000c49c23800ec91a04280c44278621489004028414465eacb750ca0c5054071ae0828e9002aeb42bee7525,
  0x101028140f0515c162209048050e180c,
  0x14080c924414894b88a14a1408045401c60e610280c1cd0087ca0893c211f5405c89dc14a1449c884a4ac318b4820280408027630a0e47524,
  0x7464822024021d9b54440e505c612098e48ac0a7801481007c69cc2821506128d4dcb08476c29014e7cd6080010484ae34832e7522,
  0x400043184a108a25186250aa20e8ae50a22a38ae3082221d240006601008a980240a4461d,
  0x1242fd3bf401f6744a7e227802918d005418fe9526e1c2492aa0014b97829e205087e39504be29f8429287c928082921458d047e08fc634124cb6731a6a3f4b4e49525
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_40 : Infeasible signs 6 parity (traceBox 9 0x34b4ce93d45ad45eec6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333706022232031236187122221112107320331222027332701777277 0xbcb999bcacaaa9ac95a9ababbaaaabbbabc99ac59baaac6999abcb9b9a9b 0x58a125de41898e46e31b48a57a21688643e10131f00c15a9b37
    #[
  0xbbf3b6bbf3ae0608,
  0xc5e358b5e45a0608,
  0x12c866620a8a680708,
  0x31044af9232c39410a80c90839044c72e1516,
  0x1022c2033c084886600402060c602243014b00f81bd1cb480a161c,
  0x1b0c621167196c1398a43962c20874018e178435906a032c003102f001aa12960d0079383400d420d04a2105002502a28c9409b013480439c0d01b161b02033182890f02038a525,
  0x568162066815a0708,
  0x1c0a634c1002120a008d14082e170e,
  0xa8c70430249010000a503d840023f2a881422d61484c140a9887a6dd45026cb40010c0c0c4a5483865ff6104503e088214455e00e7523,
  0xa1228b4a242013a0450512260a31616801341615,
  0x1c8790a208c55c64b5621100342096c3408f12970a9c2fb2110090018861d0875cbec0744e4194c3190c0804438d0044b0382882058ee42db4a0e2ab8e2d90386f3427ca9527,
  0x48a04029e0482de00c01c4ca0610
]
    (by decide +kernel) (by decide +kernel)

theorem part_41 : Infeasible signs 6 parity (traceBox 6 0x1462d55eec6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333702022232037232127122221112107320331222027332701377277 0xbcb999bcacaaa9ac9ba9ababbaaaabbbabc99ac59baaac6999abc59b9a9b 0x284cd8522594480f3533897d789a486b1cc2ed2c98ca122039b18c4ea29338834ed65b086516112f824820122af3
    #[
  0x12d04360ae02360708,
  0x3e063101c4046488c02a105069b3a340cd006c4b1d2e027f128841b0a6c67108a80234034a6a1950e1b18c404672507701ae0a2a09e2106406cc7118517a219358a938a8ab81ce369529,
  0x1f81b41f81f40608,
  0x36c6400c84003e944610702a41080320001908aa2c26b14c020c841ad62440c84083e9480c841a33656eabf08af44a642829dbc023214804b1c428b00b2dc94226d10c851ae79e0cbe6ce032019c2b540c84083e946ce94115e8c20963712c7940fa50391f5c190938258d0032001841c338ff200c82d152b,
  0x2442322a9586c29228584c360b244640d6d04ea81140b548c482204d823450a012070ccb6204521,
  0x12e22f85002c8033b00e8a2d34342d218982470831083703031a1240441b9040261a0d6b14030f694b7c66f0819c6810d1c47644c0be2864c200a40e2d5b6369524,
  0x2401547c4213c2801a9001100780610a78461090869e0dec01808d88243814642287820b1c94eb12a00aab838971f85edac3613d2c920f280518142b11015a7342f4211293ec9528,
  0x2ed70096740e652e08b5ac01821120e310438c4285ad4150e7823042047ce600cc60116b58288430849ce3a59d0311080a55291516323a4e785746402994b0c1c6259af7c02ed71e773a0805ac6c0954138c69235ef05f3a08353a4a18210805ac386bde02873e26be0371625,
  0xa4007804400b68572886206e838ac120886204560104610087824402b1044c8457159e090464758a3102a220ce2606c478ae057873100151440110446d110609b45b1002b9c9625,
  0xd48d46e44e3c0608,
  0x68f840516083006c841964010c04005a2361614,
  0x1644f220fdc2069821571805c601107ec29e5c0883f401a64309e582a4f51069906ab8e8083f4020fd417180213cb1107ec50155425f090b227295718020fd1171838699204f2e0e41fb08d32421a640b815ce1a64113cb504f2dd93cb4c76c43834c5c1a64113cb4483f7813cb551528,
  0x1d809e4c0209dc26a10542a00a68808014464812e421a010407d104962e595c9651348a970904090926020c50f9c1503880320a40492817975d08812b379580a61063991404aa9528,
  0x15c45e85c559e0608,
  0xa5e54191f61c0608,
  0xc1804300c24a45c264979c0884c246c45248808517409e804a4e08d5c07dc01c20fc3522,
  0xc088089020602f3e9130e80c90724a9874b40ca02012842a83c251d,
  0x10d04760ae02360708,
  0x12352371391360608,
  0x188809683068a05848095001c0006048a02001ca699106c8497120c840034261e,
  0x10000585c0c0c010a08409160000605000a800081f0c41202942717
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_42 : Infeasible signs 6 parity (traceBox 7 0xa9146ad55eec6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333702022232037232127122221112107320331222027332707377277 0xbcb999bcacaaa9ac9ba9ababbaaaabbbabc99ac595aaac6999abcb9b9a9b 0x80cd9c202696a540263
    #[
  0x7568508667520608,
  0x8120c5208120d4c0808,
  0x10c20825208848214a86a74e0610,
  0xf04ea4f40ec0608,
  0x4f00fc0f04e60608
]
    (by decide +kernel) (by decide +kernel)

theorem part_43 : Infeasible signs 6 parity (traceBox 8 0x47ca9546ad55eec6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333702022232037232127122221112107320337222027332707377277 0xbcb999bcacaaa9ac9ba9ababbaaa4bbbabc99ac59baaac6999abcb9b9a9b 0x404d8402a7
    #[
  0x4b8d6a16b89260708,
  0x1434ec292c2c992d6cc02d25a6c1edd1a4484f642925674183518,
  0x206010021060070098300420840982010220c090250420c0228120e2080058120481980904400604409842a44720
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_44 : Infeasible signs 6 parity (traceBox 9 0x24047ea9546ad55eec6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333702022232037232127122261112107320337222027332707377277 0xbcb999bcacaaa9ac9ba9ababbaa4abbbabc99ac59baaac6999abcb9b9a9b 0x18232b04a9c0263
    #[
  0x14c884a034702c2ca0504888c040a094ecdce0c4e14dcca030b548c9e400a26105a6e063523,
  0x29a060421b8c9302318a1c60b6390e4c64711a9c64701aacc6e73883c1c073191062033389c0e4522,
  0x14201cc46e25a21c4900f069cc8e0ec1800362515,
  0x160616520616074a0808
]
    (by decide +kernel) (by decide +kernel)

theorem part_45 : Infeasible signs 6 parity (traceBox 10 0x14524147ea9546ad55eec6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333702022232037232127122661112107320337222027332707377277 0xbcb999bcacaaa9ac9ba9ababbaaaabbbabc99ac59baaac6999abcb5b9a9b 0x78e1a6c2615e965da512d925a24070c6a6d6c523710af557b590c11898246e87c02b9
    #[
  0x1080008002606bb020402082606b2170e,
  0x15d81b615d81360708,
  0x1ab001e318861020b45a4e40c00208c72301e003c2313cb42a4e0104e28b93718821521a28b62e08c4b20c8100051306160c06289d48001e71040185d060a6e30c2ea523,
  0x448b1e31f04180b8026322214d398f927c5a5443139580562928b8f5a542186be43120090c1809bc2e098f8e5739286c742b8657318ca0c2b8175159bde9523,
  0x6820de2ae2b64860da4ae0b60610,
  0x15485b214485b20708,
  0xe41617c217c2720241c23bdc17c07e024dd623c223c217c217d2780a47ca2fc25a0017c035d02fc83bc635c30e5617defc520bd23bfa23d017c46c123bee3bc2840817ecb522,
  0x108442f091e00bda17882f68ee141d22384d7291f22fd48fb45f41de43bd62f848f08be323c417a8170a0ed17c62fc45f085e341c26bc5b0091e90bdea520,
  0x5681da05681360708,
  0xaa00410082086c184010804f40a1002a00d93010190435e0012012e086c2500c710436186c9b382e20482002007f8ac63870246c13d024b076609780043038349650e1409185e0824089551c4e9629,
  0x2a22a60b62d60aa0862b60f60610,
  0x50cf820b34106943020b342c0610,
  0x9d2a9c0925618c56049061a2a7401a386863b00a86a24d402152b4e6e908952715a0427112490c80dc520408ece971248cad98a924001c407732b74d820eec9524,
  0x1702206a0818820338340830848a21a782782746016696a8008a19138262e30a12408029248248838e090592e83c8818400691e6622,
  0x145811a04585d20708,
  0x109b0d72932b20608
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_46 : Infeasible signs 6 parity (traceBox 11 0xd8145a4147ea9546ad55eec6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333702022232037232127122661112107320337222027332707777277 0xbcb999bcaca6a9ac9ba9ababbaaaabbbabc99ac59baaac6999abcb9b9a9b 0xa1c366ced157b249ec14aae4b6b133aa4c6d3d42648892da05de791b9c57a695cba569e6168962849a59048638629514bc54bb21101822a7656091b804a6bbd8eac7
    #[
  0x714241c1a071820205d8138170c,
  0x10200001000000000121280a148720680b86280f,
  0x18a81002201846190e00989a0c840400021902638920192601b02aca82a190a6983d22cf0461e,
  0x30d65143608008234c13940052780000c4046209008606ce09c9026340c488338a4080080b1ce561c,
  0x8060406080605c60808,
  0x16018620200c280900382c428c010804708604084c39c40700a428828c92a40106218107280e461e,
  0x43a00424024010043b03a33832889001182c00946130408288259904097642972461a,
  0x880321909120143004040023804080c012040c960801c814141022000331010040601335ce3621,
  0x814081a041805920808,
  0x81a500060002000000108420910a289d63d8e019020090e24a8a48610749a6761a4461b,
  0x80c303401840100a018001208043a0108a212a0f0263512cd0781f1205009164e361d,
  0x8a0114193030f0407003c59ac09d831c0488268000701432cb801ad56f862d046a09309168c924524a1e813182b00498726433980b83c1c0660c1e803d1dec118cb86ce9624,
  0x6300632162417240808,
  0x103038302e04814000c088303210848144a05e22711,
  0xc8c2cf864c064714120b6e4f32d642054c00900e0c9800c20c2d4238351c,
  0x614060c160417860808,
  0x1065086248a32220a0e31e160c,
  0x200446010c890101b070243e240584046201406c0040040e3105844444640c145a361d,
  0x4c4363404000490a8604223000e06232318e9e2e1eba1d672590aeca80482a14000005ccce4521,
  0xa081a081210038e0808,
  0x2120202021203c20808,
  0x164211024411302e818302f009906a418a034041c0038706004449e0b28391004c4430c30305101438c0c380b20e442a2005c7a20c14408026429e8c7722,
  0x18a820a820f0b040a00900a0290920a6e820a5c8c8a035e2617,
  0x30082010030c8a810080503858220000872702c8a01179942211208145a361a,
  0x404114a04ee80528124a082404248864c04e00b71165e03010104823bb05a680124116e220238928e0903092286d04120c1b4109258240836b2124b093e8497024acb61f,
  0x8000028093068214043c0038042e02934c1208162812242617,
  0xe101c83b845f02f017c0b440578009e20fca778ce701be00bc40f9407511e113da83941f08ef201ea478c17205e713c2138cef280ea25e20fa417188e809f00f800720cee3bcea526,
  0x4e1107100c68015240540c1c06f14598a11a9150d8046c726e011b1046965c010e218a90c631a2a40071311b040d8a06d71c4511b14711a86c526e40c61c0dceb61e,
  0x801832260382c8322b02828808080e62a8283086432006382a0c80c0308208188000802cb02b70184620
]
    (by decide +kernel) (by decide +kernel)

theorem part_47 : Infeasible signs 6 parity (traceBox 11 0xd8545a4147ea9546ad55eec6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333702028232037232127122661112107320337222027332707777277 0xbcb999bcacaaa9ac9ba9ababbaaaabbbabc99ac59baaac6999abcb9b9a9b 0x4880e1829538857a1919b430896c12b969e01b4b2b
    #[
  0x148853605281a60708,
  0x40001a80300e0540000400e540030420000c51180706204c088272a20040284110a1c41c81720620c0a887944720,
  0x140855604a81c60708,
  0x1c487ce1c287ce0708,
  0x88eaca08009820682000b202010820e870012002d82948110ea261a,
  0x1b0504051c0312220b0a22130d0300921710,
  0x643e42e2d098a042d50611c16390c8a440811a8287648842c3616,
  0x2004c2d06c11030100c4780e03b050381e450004081140b04020843716,
  0x341894e14581ce0708,
  0x149815a04185d20708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_48 : Infeasible signs 6 parity (traceBox 6 0xd22966c0c6d75aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333702022232031232127122221112107320331222087332701377277 0xbcb999bcaca6a9ac9ba9ababbaaaabbbabc99ac593aaaca959abcb9b9a9b 0x0
    #[
  0x21012081a080b8a0808
]
    (by decide +kernel) (by decide +kernel)

theorem part_49 : Infeasible signs 6 parity (traceBox 7 0xbd8d2a966c0c6d75aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333702022232031232127122221112107320335222087332701377277 0x5cb999bcaca6a9ac9ba9ababbaaaabbbabc99ac59baaaca959abcb9b9a9b 0x224079829c57a6968984b6595c945164882f345609338e4c6d9c621314a9c40663e1107824ce0168a8d
    #[
  0x3c0742981b022428c2a0a70a6c82420023c15465c07d28162475403c41445084c26c40d21883c76063c29f21cc25a5c201810211636410215613004e34e7529,
  0x20e1a0c020e1b820808,
  0x1b812201e50d140e484a600a6151421b8422080d259e0834129035a053018a4e148ac1586e08dc5370a989130418013e034c0452d2985148a1b3e9820dd13e0e9622,
  0xc40100822d032e02c9082d0133001388dd8aa6063c0628005f86ba0aec824602dd825002dd865f9a1380410a698650241d8ea116461613b6e28004854202048c73a6e7872440370a739ea625,
  0x1415a0ba82ac0e4486202fcad1210c8a6182c81e110c50f0b902bf08602682ca283d80c4a9a28a80ac22b1256302c60539a24b9090c28dca680122b60868815860b002f29527,
  0x250122c1210032e0808,
  0xfb172025a001c1210b7080e0074b304894e0704e0af30a9c22d0b5025a3b70e5a09e540e689486ab838e9709680cd39a824b08b586a1b73e2504a0271e91003c483969526,
  0xc38b100c38b181ca07341ca079e0710,
  0x1820d01b837603740c1099cb532834a22006c81411804c1012cbd0194827c2a7c28a4034700335900608190c11ab50ad30502ba383686e09b98520a63c3709d4a91a03463e292de9529,
  0x4241c1400ca6011c06850114c00884a0080c0b258800c5a029602a3618,
  0x64849602e838d826891c5004c02c882090e8490e207869710930b7412c8249a4d14892502c04d2c7720b1b0594289c22183c10494248c0f382d1068a0d0022e05510b8ea524,
  0x1e505cc01700ad02e614b850b44a18a5c09141398216825c06581cb052e02732c2c3110b0b202d3cb8185822e001604b800b4045185c29140b3c18a82a178b838b66168e9624,
  0xa020a24020a03960808,
  0x62e1624162e072e0808,
  0x1063de832e65cd004e012c04e012a1610,
  0x1c241a09904005219018e0503b0586c3209d156243d9f8c8231d8810240101043002010b4ce4521,
  0xc243828c48464404564902c6c6032640200a0c30be0c160f067e004eda351d,
  0xa0e120c0a0e13860808
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_50 : Infeasible signs 6 parity (traceBox 7 0xbdcd2a966c0c6d75aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333702022232031232127122221112107320335222087332701377277 0xbcb999bcaca6a9ac9ba9ababbaaaabbbabc99ac59baaaca959abcb9b9a9b 0xa132d7489051295407966aef3896cd2670c994c28b2c5092ef2099c70c5deb545085e2b45b2864cab1c22590493c0213
    #[
  0x800683c34353580b4ec2828246ca82c0082e00102e0b00408c0a1c067c8040f8402c3522,
  0xa1602140a16038e0808,
  0xd07c00c46120846440502c60a82a46806ce24874e068694464e46061c060a0e1c9e0e3523,
  0xa0e12040a0e138a0808,
  0x23809786c300d4062033502c31cb0696046a808e0cb010441088a110586084411a824621ce128011a8423246a21a80a0051d068009a991182a00cf881a814718112d419844f2c0e9626,
  0x180c2d02a0d000048ae6a8040401a03948080280c026188720c05831882a282a0a048b89a0082863802018de2888a4625,
  0x6030202a6100f028202020a940e0a40208e2848380a160a2618,
  0x21804020183c151511418063c010601c24644390420030f0440a3617,
  0x20e1a0c020e1b820808,
  0x190805026764ba242058098482037709d0a1a05929160c01a0c1a4e208942425008145e4520,
  0x160806820580b0d1443449040a81b02308a016700d2a0e63858025620a2c9e361c,
  0x120e0a14120e0b860808,
  0xa16021a02160b920808,
  0xa020a200a020b920808,
  0xa020a44020a03860808,
  0x3506b82e816e0a13480a54126093004864c51c0f216086dc1420a1049822462038b045a43910c80e140822503e18b44a983855c30994a8e7622,
  0x19a04cd0210c1064007701670048831540933002182378311050770d5e8ad1818282c9d042182220120060990055100c8c0202843446f16220302001de1008044cc10ee18993021c410c10ee08deb8888ab626,
  0x818080402c702820824b6290d83010501c3007080541c090c134cc3618,
  0x82e098ee3a0c4099a0380260884838ac0380e2098a5111d028826730e248b84398e461b,
  0x14020540b0f4088e4188060b8703f042118620d020490e210920418723aa40210c2499420802e391c6110840a0ec38c84626,
  0x6b040c21e0e04344297c305201861728182d01874053367ca2c2f442163170210ba48c561e88c530471e1710c844c085cc563841c5308f8e747034a320b102253a68e067059a2c0834a952a
]
    (by decide +kernel) (by decide +kernel)

theorem part_51 : Infeasible signs 6 parity (traceBox 7 0x9896e2976c0c6d75aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333702022232031232127122221112107320331222087732701377277 0xbcb999bcac46a5ac9ba9ababbaaaabbbabc99ac59baaaca999abcb9b9a9b 0x0
    #[
  0x448148040810c05a013c04201ba0710
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_52 : Infeasible signs 6 parity (traceBox 8 0x5e498d6e2976c0c6d75aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333702062232031232127122221112107320331222087732701377277 0xbc5999bcaca6a5ac9ba9ababbaaaabbbabc99ac59baaaca999abcb9b9a9b 0x68c1652a515c9220a5472b95e231538a5da2168864d21107b3f049140267
    #[
  0x1a0e020c1a0e038e0808,
  0x1612060c160a078e0808,
  0x1082e422cc1402c4402584884210b84582e5a882582fc2a0ae424ec58209441414c71265015a58294a5884025b02062ca2c014a14ad8ee7e7525,
  0x182a8b028018224982a688220a0282b03058aa23a02c889000802609a02018260202408de00080000b000a124623,
  0x20140a0d120104a050101088040a81508040a0115271922715,
  0x7a013c062013a0708,
  0x1864e260090ad43870a5ac049131a283b322c82b70e2518,
  0x3e06782b011039a406020c14e0831918c441220ac0560e4463408834402681460b560d026851009a184044532a00800180b003c0b90d1cc44622f880440a7626,
  0x568294160b02160012443e4617400d8216d2814a1d8009060044f7420b022b432842130a090c0a4282a80b166a96370e125401166b02ce4a29402a8004082c82209a025c8a022d06781a371068000e38b528,
  0x8268802062a320c82e7202098a03218600908238822d202c0aa2a2082238aa4619,
  0x20a0203030a02310302023c0240025a020202a21714,
  0x2a0aacac10a588554a0081520a92ab0c5c36d0854758295424090542ab835de553902cc10955d2dd0a832d08a87170bb008089542ab0055c6b3c08a9522,
  0x282a189ac081200800e59826080380d03c2982631dc208bc0091900934c0d03a11024019762482a38aa4621,
  0x2040202020002221a0b0303030c1a6e02b8022e1714
]
    (by decide +kernel) (by decide +kernel)

theorem part_53 : Infeasible signs 6 parity (traceBox 8 0x5e698d6e2976c0c6d75aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107333702062232031232127122221112107320331222087732701377277 0xbcb999bcaca6a5ac9ba9ababbaaaabbbabc99ac59baaaca999abcb9b9a9b 0x2a509990a454a89079657280f29538b44d2ed30a94b2b92891492672083d998e18bb452d110a2c32af08a355e8249e0110b45
    #[
  0x5000040040a028430280b004040046302c8a8262b030100244986c0b2880b026098a0080c209822099261902178b00083a4627,
  0xa1602140a16038e0808,
  0x6005866cea961021cb40478208e74208024008224230308294adc0aa63026503c64c23120a06c6582a224c2e88bc630289209e88063c6c06241967527,
  0x408150048810c044018205d01380710,
  0x4101220520184048810805e813a0710,
  0x18a412094c02800081600c0248040a408030191010aa050a2c00960488700849123620,
  0x2400ca012c02341150e6b042a4cd417c8a48044c00a883c0c92057a0b38144a2082900f198c150317064021bcc4d02b4103a0968144825e0488099b553827c00de24a01692a9625,
  0x12241a1022142b120808,
  0x2f80e202c005538c837e552c4362f74859403021a165422d0d4825c08848011908c38209c60508150252baca10a01401a289d027303052c22842fc2bace05a3acc590095a1a286bc9529,
  0x1b15b4036c33e0608,
  0x1612060c160a078e0808,
  0x12074010c044012205b01480710,
  0x10000008531a880c00443088e078090443260504c06bd120340241831a538a1010742a451f,
  0x100016103020222022a020a0212029c020202601714,
  0x4281b0042814c04e014404e010a0710,
  0xbc113420994d408f44164426843420a641202188894506e28f867b058d982b730f24b58ea0922606c216001021b4d259cd784c31a3411e96523845207ac12caa522,
  0x5f097c0bf28bc65f09dcabf18bc217297c25f03bde2f0f803500e00c17985dc8fe05e67752fce8f0a3d68f73bc3b00c7c62f091d73760bee9520,
  0x202a60dc31834e0b628e03c0610,
  0x2146181040e3d2c600d458c2a34081143c586023c3980a251a,
  0x1968289b18c82838e00806a008014829a82d0021aae9e020a2618,
  0x4601820470130052814404281380710,
  0x160a060c1612078a0808
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_54 : Infeasible signs 6 parity (traceBox 6 0x16ea976c0c6d75aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333702022272031232127122221112107320331222087732701377277 0xbcb999bcaca6a9ac9ba9ababbaaaabbbabc99ac59baaaca999abcb9b9a9b 0xb152ed50abd32d54896d123f4078e3053440c35b5e259199458e4968901c3176b5b1499d77884a6182025eed7d52b4367e0127acd
    #[
  0xa1602140a16038e0808,
  0x4e0204026024804a72b4424b0c2d804e107040b40d01090481438c8656046e28266140846304a310e9236a2f800e00529310a04a0145030123e21598be00d220d160550a8882a10a4aa527,
  0x3c07c82da0e4020980e204550518119422e916600e808f4fc302b305180d1c70392ab0c2c41746610e555c4c0b4801302ab54e9230800b1245002c5878b1b022e145c59141078a9626,
  0x40c29b00780da0bbc2ef18f42ba11c8062219ce52097639a2bbc633099c6f90121a4d28f8c5209f0a6758b9a6c2c0c614205243301b0c5d2921ea0333f7139174e9525,
  0x382a29850408040088401004010a670020500202382e230b008884090ac092a80c8a460d6c4d50008124621,
  0x1a0e020c1a0e038e0808,
  0x3028c021c82a18a920214021cf09482b0fc2612,
  0x40842209d618d4281191a405c405c446802e0234c05c25805d7085c105c2aa9c5d70747088c348498f05c0291c05a452308c511b0230c462a3591d4017181720a45438ea524,
  0x20a02440a020b820808,
  0xb002c802c0485007602c85d002a30564487442480de01f8007457e14942d9e18b0016028512e60ac8a1d8cfc0c3a1d1817e2a3b403a38ec12c2c3b6077633c10e8a9623,
  0xba09f0718083c22e0c2441e12ecaba326c01e01f141e36d020f0ae83091ca0c4d58f464d2ca18bb587828c52ad41e717548c09b021e0878a0f90b869b0a6f49b89b0e9526,
  0x24405ce24305ae0708,
  0x10e0aec2520d842522b900520148ea642ec0524948d760b3c2e40cdc2a608f752330f52a6485022951f105280a503e094921480506292d874678b90e9522,
  0xeca306cc2d4404c50e0c06c0498b07202dc2402f4e384190048c427c650c14e2024aa480a0232e06074265230004ea8604acf2300a2298e7525,
  0x80110021091822c2a208816708bc1100150ee826852a39b0d180142900941502e8c71c1050010e39410094208881493a6175c88238222294b118e7624,
  0x810e0054104040870420081040098e5e40fae1c1617,
  0x40810e2410d0a0408194155018e0710,
  0x3428102044010204389b404505aa0710,
  0xa020a44020a03860808,
  0x35301bc0430da20708,
  0x20b15820100938a60180b04bc01020044c49219308a4d281c08a3617,
  0x1e40320358069229ac003011700b863cc406824e15bc205469303b5065a0ae8732005c04b831e41068447257420a800a8806142ad21d14b022320f22c085239e06040c32920272a9626,
  0x2000a403120a6ac27b0215d00b8040427c884904145012c00b880582260310c2bb8241ca2bc412d00b940e8615c8330020000ea23c2a0b9421860d1402ca8c9220246202567428d6058e4d8241cab527
]
    (by decide +kernel) (by decide +kernel)

theorem part_55 : Infeasible signs 6 parity (traceBox 4 0x6c2c6d75aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333702028232031232127122221112107320331222087332701377277 0xbcb999bcacaaa9ac9ba9ababbaaaabbbabc99ac59baaaca999abcb9b9a9b 0x9922240a54f23f38bb59f9a516610eb592c51c59261e4072bb63e3145ab514218f8608c3c100456bdd96b69
    #[
  0x4e012814c05b20708,
  0xc4831004185300c4831004185a20710,
  0x20506041406080004030202022602050604140608000403020202a6171c,
  0x42982c002c0042aa590a59089086b2088591380221030b882c02640300029c02bd02f50237804d8a640042965908ea070b882c1138029082b20c3782bd0259024d8321826400640a0ade1628160ea627,
  0x2c10506043032e2c203060c303ae0710,
  0x1170c06060602060104010425170c060606020601040104a41718,
  0xb09081c1e1b081e03181e92170c,
  0xc785080c78518047831004783860710,
  0xc7010204283280c3810204603a60710,
  0x200831404086342008314040869c0710,
  0xecd1468a104b02094b4c2aa0610,
  0x4301200430130043012004301980710,
  0x100140010044001001400100d40710,
  0xf07880987927882907a02e80610,
  0x8b04c0860825027b818240a2823a0a022ae0618,
  0xd603380c403ae0708,
  0x16581b4155812e0708,
  0x1658138155816c0708,
  0xe483b40d6832a0708,
  0x1d80820901d81981961981e80610
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_56 : Infeasible signs 6 parity (traceBox 5 0x28a578c695a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221112107320731222027332701377277 0xbcb999bcacaaa9ac9ba9ababbaaaa5bba5c99ac99baaac6999abcb5b9a9b 0xc1421b0af70c1012d15ba0129acd
    #[
  0x15a35ca5e25be0608,
  0x18a820828820804071f860b9216063e02970b8e025c011f24142619,
  0x4ab50b9835d2a382658a3629c0837a04ca17a2515,
  0x7b829482218e8b8a37067b842c8470829f8c0504270a2182119803046d021712740001844b17108223a20f801a98828666021c06508a1aa406800304218e0500931c2700338005000e06370223800568a628,
  0x1023e481062e89b3e8cf9b3e160e,
  0x3468d2a3468d9e0708,
  0x1c007c0b61ec021f1a600252518adf30945353094e0801006784870263009409e181401c02e525a38946eb780829b1071d32007005a085c00835b52632ec16259afc00e4262a3d08afa952a
]
    (by decide +kernel) (by decide +kernel)

theorem part_57 : Infeasible signs 6 parity (traceBox 6 0x15728b578c695a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221112107320731222027332701777277 0xbcb999bcacaaa9ac9ba9ababbaaaa5bba5c95ac99baaac6999abcb9b9a9b 0x386caeda31f6499582e58ae5afaa482a1335f488902f16bebad91b1d3c715c9a30ae546964ea51209246e41528e54e3050852eb5c325f08097b8054eb4591ad5
    #[
  0x1a013a4358004c4c906304191065ca8083000c1204710706488104a85ee020442600301ba1a0620602bc0190a5409578cee19219c00c0064e0c4064419186661948cd25ae099c9528,
  0xd701de0afc1b4028f057e223c8178aef108e0afc40b985f1f9011dc577828f08be00bcf1782d7057e005c82fa42f114e0a3c123862f0d1e685cd0b948f1c8e0b5f5178c9624,
  0x1ab041e13540830062060c0b9462089062ce4203cf310e7205aa214415a025108a282d0018040f0906314542882d5001e0b94518050638e428c063116a3192639441626a9624,
  0x760090689037001100903611ce019d112429248fc616a021c280890aa400b447601d95b4b82149211b426d0a9076a1c4c0ee70fc61f1020408e9a6f98904549524,
  0xafc71904680208c09d4bc295bc0834106d6d713c3884270f08b6492208c09387c29c3f29869e8752f311e703116f291e7200d04183411e270f6b0d3c454a200b6480d6d708d050461a71d301c0208c8a22dc0208c088232261a749bab08c34f09528aa479c808231d1526,
  0x13a0c1882d6835b02c202b1851084310018802902908c1880038c03842d18188ef3905a904a004a161882e34125845e830c821882a9002d0100051080b18a77981426100c73803102a938fc3ea626,
  0x2940808b4a84dc004822480a5002400da28983b8ccdc98480494e1202701848140006e09250048212786e350015bc19c0849082400921090d25944928932370c801d9308935373ea526,
  0x6450009046220232c04240891570343a1200051600cd44805188482021d88808020bb086e25791cfe4200a88ee4528,
  0x101d834088211d425030580bce7034630dc89695a101cd72c538040472a870480a63a43f23c45030026948ba3ca3fd80509385528,
  0x8041459414101084008d033a0a012145459288741341619,
  0x462371a8881c3c618184a1420acc08b1260802200028147e94128d48331288492b020c4d0e2854938b84525,
  0xe1b60c482a800814505b023812c5ae00f023810ca04003048403a43c267204813c49418e1230840285003a47813620f18c8a7000b29200b827d120301044827627,
  0x14014f148bc0c402800c20820920c40c2a030a01504da140746840ac0414c7c1401461403d0282080f5acc438348280016e68069228a18560a17e28a7528,
  0x5084700140319c2570083305834b483088455801029201b040003803702a1128a2535005b04150a25520,
  0x8002001200822018468b8460d0221618739906539a8178301086213a0e0882c0884401a4e9bd6461f,
  0x80136020917320a5001684f405645110320885818fa204c0258c4e1c0c01040928a3b149c48180ef0aab344610dcd168248183208d00db862780b00d180220a7d1ea8d578a1ba29626,
  0x44bc10da0c0684a0aed0034e3508555042f67107b3c178e000a12c0284bc01c6c204bd88e388015540c4254a825d8225e4a071ba025e96f1c43097b002aa91a684401c7108f680faaa638097809a112aa12b084bc0197ad0ed072a25e46097a6012f40097a38097ab1526,
  0x3843970b602c602647b211686350145423a0d4cbd00b02e118684084968a6329f883e206ad3c09d42750ad042308f8008116848724cd23e08d4e5a002261146a4a08896ba9527,
  0xa062025025028c7146a41444304050180104582346066500e4632430608ab76284502348880644f80885080adc3c637850c86eb4011012a7525,
  0x52430204de011e14d060682ea101a132006b90e50c98135c62e102308ab869c0320cc81570703405d0880601bc11caf00c720eac172c61500ab0c982034279a44e0846711e9ab205cb04600c7aa529,
  0x1021c56712e418102138856c160e,
  0x838600850302980202a80a8090848882801a48000507a00008a0108e0014143e2620,
  0x6d1b1a19a405f8d8d10a202fc09d84515b0020a0357045f20f6125a2dbb0281910278164b342868a211442288096112c52c82440dc4386c84ec10b88440fee45242224451012ce0d861b05fb50a282feaa52b,
  0xcd9029a3110807c1100f8019b281a8080ccd96089a2c8201f0619b204cd9679ce9001345828d57159b2e003360639d202336514b3e21a68c45201f0c4d1805ce940a68c64201f0b1aaf043364009a2c2201f02c0bd383364209a2cb201f10807e1cb3e2029c2964d18bd1625,
  0x486164900861aca80440c2e22480612c884e8a4609654403c3519,
  0x310985c82070e10d06430981066055044d26b10788e8692118c40a03218508283390a58ce10ad67e4524,
  0x20c696620aca1906945a2abe0610,
  0x20814a124d842020a58828bc160e,
  0x2c465a3a0c0ca12612f703586df111464a02517213188e6209280e71a600621989677a0606351871266018828309cc673080c0a06aa461c19144df62f5c620aa4052a9dfc9527
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_58 : Infeasible signs 6 parity (traceBox 6 0x157a8b578c695a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221112107720731222027332701777277 0xbcb999bcacaaa9ac9ba9ababbaaaa5bba5c99ac99baaac6999abcb9b9a9b 0x244481879e4a6d64e1a305987ab94be512dad52441ad8e52e31af8a4b62033230897d6aad7040177a13
    #[
  0x2a4d540a5d671109464b192ca25033c271ad04271292c24bac210a95a5d51b125c425092c0e2012da25192c64b42a5a714d04c9709c6c71346c225525d49523,
  0x11b09c4097109424b01c404b689464b192c27130e1a714b3cc970b8bb1b0a5d4975aa4d540a5d671109464b192ca25033c271ad04271292c24bac210a95a5d49524,
  0x14189d224185ce0708,
  0xa158220080a199700a84000862300401aa1011062099e218a20201aa0881e0982269832b99a613f84620,
  0x10024803082e90254880118ea902d82010227821180010019042a8229021484cd0638146302058a0e880708320a3204058630942a8c05983b040b8042830a021e881c140e82be0a040c160c1484c71c6afea629,
  0x200825002021ec291a233996008a0000a2490a519006010042102600a42848e241800336a461d,
  0x5022314161c047a050a1b1c161a007a2610,
  0x1500a801500980708,
  0xb4041300c5c0612d9a012600926f3c1515,
  0x5000c1b161200a0fe0005000c13161a0098fe2614,
  0x20009c00806000864f0a2200cc080cc658066084260c620b802331b4318840b000318088180a31ea4620,
  0x10500000a199620800058a0288a640000200a625100412008908026182618860001c201e4002144620,
  0x1821989de5b2f0608611f9960610,
  0x700d8007007c0708,
  0x2828361c0b06800800280846140b07008782710,
  0x8102239c88860000a080021490949082001e002e98b2007a2618,
  0x81080e010120a080208600d1c22886e021201b922a8882588625b0440c020000405c82e381341aa0642ea4622,
  0x42404048c4aa09300c022001010422303c2606071060c4c460058d0226a206a361c,
  0x1c187d21c187ce0708
]
    (by decide +kernel) (by decide +kernel)

theorem part_59 : Infeasible signs 6 parity (traceBox 5 0x2b857ac695a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122227112107320731222027332701377277 0xbcb999bcacaaa9ac9ba9ababbaaaabb5a5c99ac99baaac6999abcb9b9a9b 0x182ca34a2f724a2c80e5ae3127a951421788608a5c127500bdd4aaef
    #[
  0x10a22020e028256ca820702022a0a52de2610,
  0xa6801a0a6805a0708,
  0x211800080a249a0024010a24025a0000076184c040a22b0600410a0204c81238549e361e,
  0x1000c02030028125b4f000002102102129b0a1712,
  0xe300bd0084005e071b8284035486970a4b943880128e388284204b8c9718128cbd031b869702971e710438881293a002388297047100842cbd00388671004b82258412c7ec3e259ea624,
  0x8800a02e0b000080026086a00802300271a0a0090241802218960109a8050000182601b46308012b920a91e4623,
  0x202032a021202a20808,
  0xa0080c1b82a590a4288a400b8000040080ac0882420002500408012210832092a608042310254802eb81a4622,
  0xfe2faafe2f8a0608,
  0x100008120c0408422292483c140908344f2191c9ecf2000082c18000002840810000c91197c9e3622,
  0x2000c9803a00c3066e00338013080c9026862686470c5a82268440c695025a820602131c2684268e13080c965402198619801983110274a8540033923a027b44200c5a825ab00618a624,
  0x8a805602061df420800f20020488824512cf09364159b450b6c0c442a6ca1136561bca0958133822204ce7a6c6198503071d311043382ad14ce79589198a9621,
  0x187040823009372090c98108080edca1612
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_60 : Infeasible signs 6 parity (traceBox 6 0x10f2b957ac695a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122227172107320731222027332701377277 0xbcb999bcacaaa9ac9ba9ababbaaaabbba5c99ac99baa4c6999abcb9b9a9b 0x2648bdd1205a278e3135eed84d185d6492d9628492dac757641768e45631688a4c620320f34e11168200bad02acd
    #[
  0xe7881165081865924d61a66a299e2347081517,
  0xc8d6869c4640c64604480686d71e86d646a766560696464e14d00e14588e351e,
  0x121b0440b024098240902c0902239068a404603864018400196e1a020183a63286c240721886313870a10a41906018264626,
  0x1884ba1ac2cc1964a81be2a80610,
  0x4ec2f04ec2ea0608,
  0x7d87ce7e47d40608,
  0x78007803c8466828d80909807846d065b84078007800500090807866910050214100d003b04cc00078007866286a222840634802f02079018200200039c078911020e82051a11123708168019105f866d00021472904fcaa62c,
  0x1048789070486890102520401960400021fa081860c068002820c1c1eab3326261f,
  0x1a4018081090002a001d28206690c040470a9003a12a04690932867228c80b12742193a382a740500f9496c04c092c8501d4606924282d308a566088106605ac04372c1c6f0d1c3e9529,
  0x16e66656e26a0608,
  0x2c1daa2262c3460e0cd550c592b61610,
  0x13842614ec4df0138c4e10306aa00306ec49a104e82f84b12938683290480c01d4b0d222624159884d80a4024e5a75689211e0d21a0c8c411d40df39058412b4964e71a089527,
  0x95e64ca5e55c0608,
  0x63c286dc10302330a6c24d109813111524c2a8807174a6c82d03244b51099e8e8b247450ce00203b8c606033c20c79024192e986e941530338474e9522,
  0xb0807c03163b0d0a1137f2b4003144c0007c33003390a3e156143a8219c0432d37719ffb600049cef03bc90508488da001c91078c3e105d60f8019de9c15bf196070fa6a524,
  0x5a65980140745945a64824ca0610,
  0x39016608fc2bc033b007211700708a4300b808e413b123c154e199840e004624a018e409705c800a0101417a0c123a5618e4033028310321830724bae7094e01d8534d2703c7248e4b179e9628,
  0x5d82240848325444d828801b403fc1da06892d8e3ab8018803110300014370107c2cbb323ca060a5d0c16798c247ac1821c01c18157078908a002a0a44800c14a01a24b2b9e9625,
  0x906040c00041e0e1400080807040c060014160c08861716,
  0x4100601060a14000626060018040104040c081e861716
]
    (by decide +kernel) (by decide +kernel)

theorem part_61 : Infeasible signs 6 parity (traceBox 7 0xa290fab957ac695a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122227172107320731226027332701377277 0xbcb999bcacaaa9ac9ba9ababbaaaabbba5c99ac99baaac6999abcb5b9a9b 0x78e1a30964b145aea556eb59249d4825f1c98c60a6a6203361576116882008fd76af7
    #[
  0x11802601b40220a042f3219447509d476948d801702f1ec4215421e103c6750898332381c6754938b1e092848d30f870a78d807511082c71974a75505e8460b2cc2e311825d08db6cf0a43a952b,
  0x21202420252031a0808,
  0x2c303c292469302c692031ac7c206ab4302d61ede02c6c28e2a9a16528a7e351f,
  0x282128a92820616dac286b6ba0737061a9a2612,
  0x3468d2a3468d9e0708,
  0xb06248d1160c68d9e84f9d3e160e,
  0x5e25cb5a359e0608,
  0x3d082c08e42755f22c9a0c4b1e012c780c530385de40177914799061c2b48963829aee18258cc3d081070ac27a1101e84413f4230f42086bfb00ce910674900e1588b2687a462e26749005de484fd0004b1cc59347a7e800466c38258d06749898a5c0466c0070ac033a438e15a02ef21838577152a,
  0x1d21da1d21f60608,
  0x11931e2da2dbe0608,
  0x15802b123f0a08425cd359481085420a84c88c2a105489ad2201856064611dd01500561944b9d429208406144605546705917cc031b0b6645dd68ac349031fa84075f110a9aa525,
  0x202425a0292025f22de5722a65202020212a22672421a1e3518,
  0xea2ee6caacbe0608,
  0x2d403600b5096a17b023f904820463c642118023445812d4008aa10096a604556814365ad89a8825a882330d838fa723acda2b34928c01181f530b483f8408b9f5ec44d345ea525,
  0x27405324a92490bacc0f4454c2e412441403ac02420f800f34e9214006410600a4c293e1264900118dc00f882e21244342c9529d2a4970b6c1820a3812e1f0b44049542de9527,
  0xcaace6ea2eba0608
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_62 : Infeasible signs 6 parity (traceBox 12 0x694c49a13665eca2d0fab957ac695a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122227172107320731226027332701777277 0x5cb999bc6caaa9ac9ba9ab6bba6aabbba5c99ac99baaac69996bcb9b9a9b 0xe9c3652ad18fb25dad6582595c99d62d154905426488901e3869639846eccdaf964b6d6da0944cecfc92dd20b45908e18a545086c619168404b5d2280486da54bb1d
    #[
  0x242e825156090308610989a8508870441281300c110304f10200820b0048281820052484f05a9060084704e00e51aa5622,
  0x56090018085c900d43638522064c0ada92cc00d0a2205102290270827100800020053068f156039c410a0a03129c15a400736710a7608b533f108e7087207c006aa9623,
  0x72888b80390ebc94499472801802a40a28804986390c620c288018026207170a390e6a8e078e1000180e311e6a8449822882208051945a1a180a311c28981806418e07dea622,
  0x421004330241a06c0c16018140080f0110a400024110e438084202c4380603106018c6371c,
  0xc4014800208083419c2390601278810453d8029128101c0809082131404a40727c5314010660208c20cf082082008e602628020c0106447296080e040620d8820b0b61f,
  0x18760328164a2820089451ad008093003980a450c9189c3614,
  0x11d1770081a04f0512583e032008469122362534c0940014028e01a4644851db33852ce08920fd140c13f4a698128ca1043a081a0474077003f40a904c8013db3a34a523,
  0x30c42a8d97018e030da61a403206021b6c07882c089234e8a12000b002602fc85f84c768b283b0a05980338ea138165585832848003e607a813007832bc53000491881d20b0a525,
  0xc00e0540c8410001e8188540201042013201809c2881202a2c03902334a4c40080602024000ca022471e,
  0xf221b30004130d6050c003140a40520ca82678c054052368806920a63986128a24013c551c,
  0x308080441516184064e44711940710,
  0xc005c002c014c0808,
  0x4098162a7120c0ab81200890a9c185e21612,
  0x1a0189a3904415069188344990200080020c0003a6058002a0224d8625028041824296c461c,
  0x104086081680100241800006a32104e880c540b93010c1098253b42458000e880b2878230a6551e,
  0x1400a8014007c0708,
  0xa00d400800d40708,
  0x4f0022206431c0009620b400ed80466e1612,
  0x5088707a010d00424692c0806e012886028040e90080a900101311018ee361a,
  0x400410080834c204044e04881d20710,
  0x46313a86130d944e8183c160c,
  0xed0ec4eb0ebe0608,
  0x162016320634072c0808,
  0x20008b219506860708,
  0x6c48ba82c49b860708,
  0x380b8891b20688a74210a100b168821090461001047d4cc688cf94e95040262404bda1263809c435860425a808a6048027c7521,
  0x202202008e332b9c584602111067507ac4400221c745c6473814aa440328c1e451c,
  0x1111b436080c000b05a180444289108a0303844884b838098a036900c06608581c0c361e,
  0x28c46a8e93086011881cd06721126383cb2086c419264e2802886410d4621c88100f381c821ad1410178a201e0a4c76216721c4011c820781bb1482024c328e09622,
  0x2c49b8c6c48b940708
]
    (by decide +kernel) (by decide +kernel)

theorem part_63 : Infeasible signs 6 parity (traceBox 12 0x696c49a13665eca2d0fab957ac695a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232187122227172107320731226027332701777277 0x5cb999bc6caaa9ac9ba9ababba6aabbba5c99ac99baaac69996bcb9b9a9b 0x18235304b1c02d1
    #[
  0x10f827f60040bfc010fb0131b0357ea0876e0426364482e1254ea0010f8a4c6c0021f4687de50cbc9019790120b44e5470065e4076e21975a06197988edc000cbc19869d06a258854e8e3faf0c82e129d180ada48313fb0887dec19793898d8c0cbc3854e902eb4430d3ec197901a895b1529,
  0x2ee4c62ee4ea0608,
  0x1c0b190890522d308a5486d700bcd622111a10e61cb915802c150808b813aa252a451d,
  0xa10c121ad00028cb0966182090238830c44c40026128200c130800c82881282a350794718213820081106e04e294944a5623
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_64 : Infeasible signs 6 parity (traceBox 11 0xc4da13665eca2d0fab957ac695a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122227172107320731226027338701777277 0x5cb999bc6caaa9ac9ba9ababba6aabbba5c99ac99baaac6999abcb9b9a9b 0x2444816baaf3cbb4e28d34a9cc1651a5199aa524b4482671c8dc60a101957b5908915958200c7d6baef
    #[
  0x1284693842760889385811042f500262042250684584c738450594402008030563184a808c084114308b05523,
  0x18740c1a6c4c8061bc80698c0610,
  0x860a409402140d16be82a2022c0c161202800e160c262618,
  0x618830814a834a827a066182619c868830980c146e106e07010d4a966180c390492661876f18ab00618787987a0c4943ac83320049260c0224886e063d10928ca620,
  0x18e6330cef10c6e19d5e0510,
  0x3030c048971820482202c08c0931303122840a0c1617,
  0x1ea9d69e21de0608,
  0x54d822e0192d842f2cc22e0254c443a00c1518,
  0x1149ec163914001c428048a0000016145e42a1c0000428ad94466680030361a,
  0x3c80b202360d301b2081f0c0e220415902381584085c45908305164126459e029106160b4810b8a07252212e82750afb8c7008a012c02b2800e5180c0b90c2240e005d30b8c9625,
  0x126084812608220708,
  0x1b80a6c66010ae04220c4c14d903698da19c8026825b10b639800748676207e0b0001b28ae00b624b831b026400b6040001b0011045a9844112220d01641494c6910ae151279800469c9627,
  0x40d0a04035c080a0c161424048a000a8402005498a4181c2618,
  0x44a81b6148954a0708,
  0x128088d420000002550502040855728088ca1614,
  0x308851b4150984ca6410d0c534056098c2a170280ce2a742856b05128961c91452ed7e451f,
  0x15588a52e88a52e889566a88c1510,
  0x12c78280c631018c6760b3283e1cdbfe8b450922aec31170030c48192c7830c4809c2b602031092c7902031c9c2b430c482b04a802031006b4c22aec082ae9835a7082ae882aec50abb028b815157642203142d9b82963d4283e18bbcc8ac444d1523,
  0xad68da8d6aca0608
]
    (by decide +kernel) (by decide +kernel)

theorem part_65 : Infeasible signs 6 parity (traceBox 10 0x1a1b665eca2d0fab957ac695a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127128227172107320731226027332701777277 0x5cb999bc6caaa9ac9ba9ababbaaaabbba5c99ac99baaac6999abcb9b9a9b 0x38632114d844066421168b6904014ba8d
    #[
  0x419040e0609040e081e090a2618190a2e160e9e1714,
  0x1040e080416081409040e28090c190a2e0e162e8e1714,
  0x2022e02080832020204280c0403220810,
  0x4001d404001f20708,
  0x2040220020403600808,
  0x2000382020402600808,
  0x86021b02041c021b0c041502000316088208221714,
  0x19806a408a02640708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_66 : Infeasible signs 6 parity (traceBox 9 0x3675eca2d0fab957ac695a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333108022232031232127122227172107320731226027332701777277 0x5cb999bcacaaa9ac9ba9ababbaaaabbba5c99ac99baaac6999abcb9b9a9b 0x182321040189b33
    #[
  0x1a48d2443d069a24b0cf6160c,
  0x6020a4080410d0c200a1b4e40d11ccca200481240c04049400c1e10154e40d914cca63524,
  0x7d87e87d87d80608,
  0x3c50fa43c70f900708
]
    (by decide +kernel) (by decide +kernel)

theorem part_67 : Infeasible signs 6 parity (traceBox 9 0x3125eea2d0fab957ac695a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031232127122227172107320731226027332701777277 0xbcb999bcacaaa9ac9ba9ababbaaaabbba5c99ac99baaac69996bcb9b9a9b 0xd9a36764a3582ef5cabd62375496d42654c9187a26c6b1d02673c70d1860accdad9628492d901cc8d788c4cad6452411099d668608c3c128d0098568b61
    #[
  0x10100818101009860808,
  0x2b809b844a057609283250e0b0c620830525004a00ac0ab808904ae2c4a5a2009c05c1004a106016a1e0b170401c023180ec215c88607508e8815761a20125463d0048415a5061e9626,
  0x7050064088201080404b02106009429045084118160552a4109138d70621c490811904719,
  0x4354032820021a80ebb814359431e3b004354410d5036b84a435811d76cc21ac23d08c010d528ca08475db0886b1086b228435465c9a0843541b5c4190d6031e3bab282c0086a1a1ac824358d950bca086a61941649ff30043558b93508ca0a01941f821aab1525,
  0x8e8e8008820ab0a490008a4e800c549608836e2613,
  0x8f802f903f840f8d00066f8a0f880f8a8f8e6f8a2f882f8ae00c1f8e3f883fd85788a80e1f96b008779017ac3790e8041faa17804f8637aea61c,
  0x7d80058023880584658e958253804d802f8071811a0217842f801d8c71821d902f8ca20a2f9805d0059a178c4d9a5f8a0b8811bc7186358089824d84a81a05901d8653842faea623,
  0x701c201146a430040800008c89d0043008a621e23182c193da21882519000fc44028024680c0003a5520,
  0x19e01fc48f86ff145e08fc07781e004be617c50f802f20be1bfc41f801f2c7e00bc54f9e0f007e1afca17842f05fe627c5a8261f10de29fcd7f82bf255e237e117ae9623,
  0x2f015889c17a0af09790901a02911419c646220b601204d800c719c55809011cb150d5c67000c23e0052a6401410a2cc9c761e,
  0x22007902110422024503f702450c5681c306338011062200ad0c3386338c7900450045098f1022049c00befc8a89f71bd48a2230568c338949845682f2b479067934a621,
  0x402031786b8920878000796c0960506026a2612,
  0x6001c8c9b04363016005820f85a60cc8802dc098061181611288eb8c44a06c902c01510225894e02c482800b189571c80099844715e611c2308ddd00884990609ac0828ded2ca2a526,
  0xc2106639028010100d12258044028842150a4128421288591e8528241e842012c24322461c,
  0x3200235842a0a70320cab2102120c41283e18940018682c98c408c652c100304a4204602162551e,
  0x3822823a82982fa6d200a3620610,
  0xd1ac096008a700d12c09608826e260e,
  0x520a7c1a7c0a52467c06cf06e4002900910d2304910ae40629050e1814023e04e40229190e00e4007c074c0f38001409610429016102520667105204670a529a9720,
  0x20460a2c424301b0107420e0041b8e41f150f812193ca6092b119ae3619,
  0x2c049619278818a7966904ea0610,
  0x8482042410f2208286041430f980710,
  0x140855604a81c60708,
  0x1030004160b062604200306070b00040a0cb01712,
  0x113670a0000000962001800d0170c,
  0x4a814614885c20708,
  0x96021611504940708,
  0x2071aa7000400e01230140c40004720221c37827540108d384005218c500680c811491803000484110600c010680ac5622,
  0x140855214885c20708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_68 : Infeasible signs 6 parity (traceBox 10 0x1773135eea2d0fab957ac695a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031232127122227172107320731226027338701777277 0xbcb959bcacaaa9ac9ba9ababbaaaabbba5c99ac99baaac6999abcb9b9a9b 0x203cd9ce1a30598e944ce492db41208ac72a518a3595aaf14218e8654e1152b330401469eb
    #[
  0x5102d081436c68406bc0a3a2160e,
  0x60442ac49329826331b0988037540554813802082a26698582017508040215d10602414088d802168a19264526,
  0x126084812608220708,
  0x148959644a815e0708,
  0x6952a09a4456a03d5315181b0a708c06484284295a22519,
  0x5c02228086152a54c0898201a2005001400301000890a1e161b,
  0x100350093833a1a1028e70bcc60188601b131d97a4344ab6235541f000e4660900c4a09282c7244c694290060303bf617402c2fd1d2000f005404a202c2582aa800318f90600949e9529,
  0x2f42f22f02da0608,
  0x1e29d69ea1da0608,
  0x8ea0e6ae22da0608,
  0x60110422000115c2ce68a20824c1091b8e8273990630116081c6219509a0c1240b940280833ba304523,
  0x1886242582cc20847246581cc3003050c870f5509980bc30cb8684408224265aa4059ea4225408a982e072c058045e3c42661cc7522,
  0xa00849d0c44948a8c101098102e0899049a820a010c14b42618,
  0x5e25fa5e25ce0608,
  0x1ea9d69e21de0608,
  0x8d6ad2ad68ce0608,
  0x38a3d20a20d20a20d238a3ca0610
]
    (by decide +kernel) (by decide +kernel)

theorem part_69 : Infeasible signs 6 parity (traceBox 10 0x177b135eea2d0fab957ac695a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701373102022232031232127122227172107320731226027338701777277 0xbcb999bcacaaa9ac9ba9ababbaaaabbba5c99ac99baaac6999abcb9b9a9b 0x203cd04e25934b54c2672c8aca1220c8d958e5aa30537554a2133ad70cb44224f048dc025b
    #[
  0x8ea0e6ae22da0608,
  0x12cc22e0254c443a0240054d822e0192d84221518,
  0xa20d20a20e20820f40820d80610,
  0x12000a024200929a0020b000000200a0d02cf001140801109001036031044a361c,
  0x23004024420b1c8a000e2140243010000b0a2f314020300800000535c1806064f8000c361f,
  0x1288ed4c1a4b09800c462e9820b015c40f5455c2128255c05c0415960f488490478279e402d0430655c015880c42608255e26a026baa2b907e46048caec2624a0f4866d01422b523,
  0x1e0600191002a88c86908e2622880a8a74081810960a2616,
  0x4886008b091220042020d62588e21c921304a7212e4184ad49820b88c9304a9520c309544084c1105c5521,
  0x1d864a6994ae201450500282a820d46981080ca41088944a001530848045342d36451d,
  0x956661a254abe234ac1299058b0347a8b0a2514,
  0x9e21f61ea9ca0608,
  0x9ea1f61e29ce0608,
  0x124c90678838318e386142000160200394a4a382c822c2d022002c038ac944fca0eb86bc440cb1424c2f33d03c24cc742d520001021a214c7525,
  0x2441685d6a65c040bca065888505e84cac84a56668ccba242d4680a351c,
  0x1560e1b40833aaf8202a206ad408c8a61515,
  0x40241940a8478008236d986d20571814508181021b608c4031040a951c3040c18ba5c8e23106c20ad61b10fb2133308061585f7182a80ac89904b94856b055ea522,
  0x5e25fa5e25ce0608
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_70 : Infeasible signs 6 parity (traceBox 5 0x28a5dcc6d5a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221112107320731222087332701377277 0xbcb959bcacaaa9ac9ba9ababbaaaabbba5c99ac99baaaca999abcb5b9a9b 0x4883611c31a58a57a20333363ebcc236904ae40221
    #[
  0x4180454041805560808,
  0x60000b01e00200c0000300004c088f500c0704983102a3441a8f316a3dc688160280400b0660240c46281b028052188511e4725,
  0x6280628062007360808,
  0x10101288464854cacc601d8b84440c3109ade8742a04d10332994466119416070491281d250b18ac9e4524,
  0x8cd0cc0442d28a1a9e404612409f0646564204064a444406a893060146945ec656425a3523,
  0x4b01d804301780708,
  0xf5cf58f24f220608,
  0x3d88f843d68f1e0708,
  0x2004002880310d6ca132276421adaa84202101e029288c4cc06a0ce0a421e351f,
  0x5181b001e24130a05161e9a170c
]
    (by decide +kernel) (by decide +kernel)

theorem part_71 : Infeasible signs 6 parity (traceBox 6 0x18f28b5dcc6d5a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221112107320731222087332701777277 0xbcb959bcacaaa9ac9ba9ababbaaaabbba5c99ac99baa6ca999abcb9b9a9b 0x244480f1c642d4da7ad734614b966c251229220393aa5918bcd57aeb1421318664610100646af54aaed
    #[
  0xbb0be44a629484e439f0629119ce521a98a9109f1c67014986719f158b1949a3e83e445209f09a01e834522a99c2908a4ccfa8a4ef95b3d69520,
  0x4226ca0004020241064a42560a549d08344a0442438766288c7c0f5696351d,
  0x32141a3002242b0a0808,
  0x2048841209180a434710c0209021208c4107005a6482081486050811c0647244b81e361e,
  0x30416402291a0645202040223408ac844742a049c231591d428e5280d1c6951a9d511b4908c564522,
  0x20c4808280d86e298100a82e198226a002380a00a9c81e0423092c4a0220884e1b8201a20410a0e47905281e4623,
  0x1c8506109102282702090fc67046883c230649c5ced065023e06aeb066823c41025cadc2082be66acdc6d08490506104e9c50670e1c23c21de7526,
  0x341b21340b2e0608,
  0xb865061c074c18672e18971e0610,
  0x6140648061407360808,
  0x1aa70a1b875018a72a1b872e0610,
  0x3f848804f40a58131885f05062d3014b0383049a018c79607ba0598095812b0636246c00fc7168048006ca1214289456010600100340a23b4a24b683ad161a387e68441a89e9625,
  0xd30b100d30b860708,
  0x2d303102d3038e0708,
  0x282c02310a04400252c0204a1a041c408182a864e6da040d4900a2ab7c4818a89e361d,
  0x2412584970d4a021811e9385004a3284330025212641b5418d0806253c0024311143a20a42a6836e0e0d046c08342540606205844e4062242505b804f4116240d1a8e24da103389626,
  0x55855951951e0608,
  0x1ded985de9cc0608,
  0x1128806029c941286068a8c869406180698681a541e2615
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_72 : Infeasible signs 6 parity (traceBox 6 0x18fa8b5dcc6d5a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221112107320731228087332701777277 0xbcb959bcacaaa9ac9ba9ababbaaaabbba5c99ac99baaaca999abcb9b9a9b 0x203ca54e1a5aed4cc2a72cb44a2a524af480e52aae460a6c22032d763ab742027160190a75
    #[
  0x162826082630170a0808,
  0x161026282608171e0808,
  0xb4cd3b43122a0608,
  0x4a9380c102709219406701b20422a221612,
  0x31a020900819020c40d0f1a83a21040a06438751c0160805068820c0c42870c80d22361e,
  0xc16100a0c06118c0808,
  0x282942030a92860708,
  0xe2314842d1008842810020dc363348040203330179a202402c51010119044a1d28b202821310100141dc4a9a4527,
  0x3820188021898208820181080c0a4189a46002a6102230a021a0a0228b0199ca30ea2091002a9e461f,
  0x460cc12283060a3a0db28743010c042212a1614,
  0xe218640af1b988100b546212a20e087a9900c0974008082005d522025d08a98bb008406e13dc41008846889aec8105b9863f2434ad51098c770964c08402041008ec86ec03070d249875a0a21e952c,
  0x7c8423005480b20a2784118e1a8659041a80278635020d005486428235060d061e8e2c020d0011848e82118c0d0302826a9c8a02308c85881ac8398023040d0e0884660c04163510354404186f066a9aa628,
  0x2b84a8352a88c08531a0e1401013960e72068240a4016b884095131810ada540041e451e,
  0xc02b80e9184a739482b8d0838cea2e4291900e0868203921c223909521530c241469c852300c22e0822c0522088487900309b4b24cc9390ca09260028a041013d10235ba2a525,
  0x2c866f98542420c8402c40b049b2c2c42c1bd442c3e9d02c0bd429b09608c83a6d06f3962e58090969b5590c15a48442c09608dec2c866f453a29521,
  0x6e01b200ee031a0708,
  0x6e21b200ec031e0708
]
    (by decide +kernel) (by decide +kernel)

theorem part_73 : Infeasible signs 6 parity (traceBox 5 0x2f65dec6d5a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101373102022232031232127122221112107320731222087332701377277 0x5cb999bcacaaa9ac9ba9ababbaaaabbba5c99ac99baaaca999abcb9b9a9b 0x3464c1729558bcd524f5099d95a64b2dd52226ca815d9e65a711b9a482614b964ca51079220c4c72dd18294a8846e1931abd0809a9805a2c7dbab63
    #[
  0x82814000c02432630408010102c0644811149c48211088ac1140208a07300383e361e,
  0x1340b21340b3e0608,
  0x19099489489360608,
  0xa86108b2a0285ae82ce2a1d0e8238dc822611,
  0x80160400890602648a0708a20c060152061116602614,
  0x1442c64246104a444614420c42886c8a5006200838044b06da54687e351c,
  0x720648006e06fb030287b60a03860e843102798c9f8c1282038a9f8a4f8593a4169512020e802204ba08ab0a4b92129062865708941816825b0c4b8e9802f38231030282409a53c01281438c3c8029a66e02a629,
  0x1a1c22103a1c031e0808,
  0x4c818404c81c00708,
  0x8209cce20a4c9c0820b80dc0610,
  0x29a78a2a201478092edb11b40610,
  0x2250f85c1405060380c170b8801a160a8142a05088302a0c0a89410240e8544014ae271e,
  0x18c042084021807ccf3c0a986a629ad1a8004084228c4a182be4ce049ac2520908e4a1c48029008060714f02e82d32c4200614077128ac700c4cf90863063c8610295880a9527,
  0x8562a1e868a21a048b052280906890091c8c4763c0c128c408140a484ba0408471311c0e3620,
  0x7023a338c01c3378ad310300190b405172b9404723c061c3b4d05669686e729942461c68061007810e10dc44800380321c05661291810e20d8a3820738090af9e1b125ce18186fc5d1945a952b,
  0x569d4450aad4231225407464928516a259c680c381222519,
  0xa04002188a204830290221a0a410800200f21c0e00384400160088e621808380005987841aae448a23a0e4380e1489a4626,
  0x281e1416181e25160808,
  0x6170f014180e0308c2e1d128644a05060541801028540a1406858c0141085438248a271e,
  0x1ed071c5e1170e0708,
  0x40582baba548e43860a4108621310a5b8057282c2517,
  0x161d65084483a0608,
  0x67c66084483a0608,
  0x18672e1c47281ae7061b473e0610,
  0x154058415405920708,
  0x258999c156950e0708,
  0x1439225a09c0a0608
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_74 : Infeasible signs 6 parity (traceBox 5 0x2f75dec6d5a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701373102022232031232127122221112107320731222087332701377277 0xbcb999bcacaaa9ac9ba9ababbaaaabbba5c99ac99baaaca999abcb9b9a9b 0x1c3460b2cd6b6d14a28b2496c80e18296388482d2d6e8608c7d27820099d57b61
    #[
  0x1c2810a1c0050e0438588647059a0710,
  0x20a0218022a03860808,
  0x14ba61f3b01cb861f3be0510,
  0x86400292021842851644c29404a09688ec43167c42421a4456c61c9e5a351d,
  0x45a001c005a05180808,
  0x640080108000c00020014088530ae0c20a02400120a0a4140321401a4310020642991406004260c1ad0241009451162185115110a5626,
  0xa0c8a21b0ac4982e110ae1902e0f0241986608898ea144080260983029142488205982450c40684c4620,
  0x58a4821120825c472971d71e0610,
  0xa1c32102a1c13160808,
  0x352053024401ae0708,
  0x4449122444919a0708,
  0xa82043408d12180841624289860710,
  0x3408d002c28b0824289042c28b820710,
  0x4785081448d14143812004289860710,
  0x44d0d24341119a0708
]
    (by decide +kernel) (by decide +kernel)

theorem part_75 : Infeasible signs 6 parity (traceBox 6 0x1782a45ecd815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221112707320731222027332701377277 0x5cb599bcaca6a9ac9ba9ababbaaaabbbabc99ac995aaaca999abcb9b9a9b 0xb152c7509922a44c68902eb34a34f1c4ca6946a953098cb2672849759057239468c4c62929ac7108b43044ca88da7824560134b21
    #[
  0x5025c026206c4040847f1db203644a5804f14a2107cb0206bc0c6e0124b6602d609b20a8435380c45c2e10a8309263700e8104812e000c08d800a8153a43f015201041408087208320dc81bc69629,
  0x20412000205d00808,
  0x1482501c0460f38828300428408538808e282180602b84b9208208240a50428c28851630834050250208881c51032c40a98861884a6623,
  0x102644a83540d323550d5c160c,
  0x103860d868293061906168a02100602d40a10e00a1cce2616,
  0x440700f05c020471d502e7096428b9342482281a1400208d18ab16029e780238355004004004605403571062058024b030606e6525,
  0x16e01841cd004f0a4a287818000610c78016ce33941e0ea01a18543094a106c02788c6800b10b600a87058042343081b400f002a189240a84460113197a023001204362d48a99ce18529627,
  0x4160814081605960808,
  0x340dd417506c013a026806f04d4ee501908ca49d5a1448ff24a01d446f013c26a1951414c2fc02a39a829a036a47509a846a202864a1052254211000f40d008aa052e9526,
  0x505804060d1c80c18120082022005c9b45a1203147f00018c2c081201800021214da361e,
  0x7010081029098084a00000e0f0180c0a0760c0100018610c0836038808082602000043050203c3623,
  0x4bc03f007c26f037c170017c06f037cc3f023c4bf01fc08f033c11f43fc43f183c60f09bc31f217d84f01bd2df283dc2fe83d26f383de3f09fc05f10bfa2f023c09f403dc4f587e69529,
  0x68040009380f208ea3880093806204ea0b7c93e06552cf82468b4e80060074236004b133b104c03b07101e2039f2410485500411162018863400cb38dea91cf23d29623,
  0x8160418041609940808,
  0x4e0ad2adc4da0608,
  0xa0847411a82720708,
  0x86a7607528580608,
  0x40e0f0d0d410020a82441201586800290804433112c1828a1832583618,
  0x2006008808008a00a0938c3803c03a126009082e58e047025cf10020004005c206488044003040202618a803001c68c012240c3320190190054c5a02d582805d40c0030056e762b,
  0x1404030181406252208c081514ac568172119200a00018c043061440201101005a3828888462d30814be4525,
  0x2a0b5c1ae035d02a14081ae120025531004ec5d6006b210170211ac8d778a96c1685406b915482a0259215190002a395446bf8a82800cb5e5509aca55b854e9524,
  0x8160428041609440808,
  0x4160824081605460808
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_76 : Infeasible signs 6 parity (traceBox 6 0x178aa45ecd815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101733102022232031232127122221112707320731222027332701377277 0x5cb999bcaca6a9ac9ba9ababbaaaabbbabc99ac995aaaca999abcb9b9a9b 0x305cb196aa5daa1329748a3577a24b2cad020f3c70d1851aabcb22d2887c92212069c726318295c8851a19228445a092080516b1db2b13
    #[
  0x2160a120a1603960808,
  0x3885700c54051831506710836206c76308ff208c0aa447810620ae00150338849b0152391800d8438088c51fc31c26710e6e02a412308460c8ca0aa0468646055204e16153e9625,
  0x3c10402811c504094d4c20867c20800808ca8c648010c586044303790102100602b8a3462885463a234a04411e3ce0902ca04ea92754064d007d80423501bc752a,
  0x5c0782c878004000c4e4048280abd670e74a6c0604d4030480e080082f843180da3cc82e4007883027100f09f01c2304482a5e0ca58054c0ee7526,
  0x4160814081605960808,
  0xf8081839f00c108b20a0c97c88ad0a980034398822211062034e608483094c120c2030d07095b49640b782f900520c70018005928b288884068675644403e4e2cce9623,
  0x1880ba04f01ba05010231148619c810c80040910009034b951411be41d413b80290062061c2ba04bd0868309c213a20f0c1ea45d152007a00529159a3c096902381284077649625,
  0x148900002a008ca3c218000a0062c05c4686640394842184ed4b40a80480b9c7c0a4a32e19d20094e0003ce7808c811069c5aee40046950a0c0d21b07528,
  0x7820e005821a3cc0f064cd0b880710,
  0x418045c041805520808,
  0x12008c0a03aa10427830480c022530682ea04208d72833c995c043192ad26451b,
  0xef0e544a40424db70840284184024611084ef193c03b311869100f47a059f800604a4482081884a223c6cd0aa52267019e1408404121040c2109902125a78006411ba820201c86487fa952a,
  0x8160418041609940808,
  0x6240101a88218004008e4018440094a2288018022028020384a0d0882d0554a8422bb02fa8b200ec4620,
  0x2b428c033a027c0b0c06194320e7c080c2a10025056402a4237003b20420db41308575286c021c16e04363007480c27d003b0832082030cb2100c8ecaf810a067f006ce874210aa9626,
  0x5c0dac0df068f013c20302df024500a00b00222868f0eca138872d020509fa15944268e76007e2a2c410883c0c3009ae7300245148a201c4420a0a1c4e0830702b0631588101cb47ce9627,
  0xd503444252c046404a4640c0846198486656c412c014404a585256a0c04210e64b1a3522,
  0x20218a80063a480a160e0302044d113800e4830029908422000c2a671112864c601aac5e4520,
  0x2002800217001001004002011450c6031d0c4c1616,
  0x5002430a460b11680140088a36025404c1614,
  0x4023a01064420a010c4b2410c9040216190b82201015a8642a116680452014c361c,
  0x1204670294206831a078608540a3c112001001242ba4031844200da00fca10045301cc80685bc8c5d15f4925412282c104ac88580298099017c216400104be06580159a27822e70f651dc1014a9629,
  0xec476060994e21d86de2a3076c499c20e040c41502320c82ac8a6f03d442c5947a15003843b00cc2674180276283aa7609464241074df956bda2489d8e9523,
  0x19914483140cb8c5831c0c4c160e,
  0x1819442622c18641003c40f09c8537028c2301ab006a13752620964059103c0515060b4028a0630166b47a906041803b403928a06f6135747a8860a202a6c0ac1104e49022c0b449eb6952a
]
    (by decide +kernel) (by decide +kernel)

theorem part_77 : Infeasible signs 6 parity (traceBox 6 0x15c2a55ecd815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221112707320737222027332701377277 0x5cb999bcaca6a9ac9ba9ababbaaaabb5abc99ac99baaaca999abcb9b9a9b 0xd193060ab963ac482a9431d5aa992da44ce09130f40a54f1c61e68c34b2cbcd3aaeb14965578446e51538224c3c80e636abc60a4b29144020cc3d5daeb088dc10061eb454bb59
    #[
  0x1c022601e800b205ae001c0048000406ca00171c090191025b0e87035c2856045b02b202b7324304600209009f063e022b060e2204009501bd07480004080e2396047d840e120e1a9724,
  0xd86c408d84a20708,
  0x14181a614181e60708,
  0x1200bdb00740044c180e08d9001c8603811b240ca085e088d83056009f008986828713e001c08073224010ac0839380e04158907270e80407000e4046c027000a684a7005ac1922001ca261c20cb10391c1cdeb627,
  0xcd83b80cd83ac0708,
  0xcc8bae0ca8ba60708,
  0x782640d40e04740b005c080678c4870ce2c8e0220c8d729211404022a3f71802c49424805eca465c440858420e0522045fc10679004c20c7525,
  0x10102802010b03609048e810080082042d8250662210000c4180001838507804048110028583621,
  0x238107057e01dc06b805f023e091c15383372c2e117c40b8217085e3c1c9778307285e4d40977a42f2cbe391c12f8617111e08bcea802bf042e191c0178477054f20bce17ba9625,
  0x19208d80ee815c0a000290192866d21482090108805b20221091908824928222090f1b0e24046c004481b0e920092072c11b03ef009260449648424006c09b404004b710b7b1b49369a9627,
  0x80030a00909a6002030400989a60710,
  0x81c381a1420250a0808,
  0xdc0a9027808502602c400980261e0801000fc01e0608007021418d1228026126c23102296cd00283d2085432024b809b0008023006c08d0a14015a27722,
  0x173a8277428380608,
  0x8382520213825d02ce8206023b02578094024a860300461211027d128a0e11082724168a05001a0815920c8a209c1e902d81000626007f020e060b84ae82169c43823b002282674416901e880752a627,
  0x14a8da824c81ac0708,
  0xa028200510dc021941e883321250187859e800405ea0a6472b0065287870781049c282078a0c81380cf0007824501420228049800f003d046538ca098003d149e50ca6a64419529626,
  0x482e200482e00708,
  0x180124001000a40808,
  0x4408001c9140a010800004009c0002000e82711,
  0x3480ca04141bf292c8eb081c607101c28f114c4d259b4a7e08618a8301deb049b487551b4875452010d2434a18004007e49f802141d407e08610d2181ea648191243710da9527,
  0x2c0020000c01940808,
  0x5a041608520d100808,
  0x1c02014190a400148080605c0b00c004512e4a91044a10008000a10204aa23718,
  0x598282031403340018037057029380a2826f18c43bd8613096e0c20115407e266f3cde98cca1991660246083002882eb15da1144808124e011a023420e8c0e045578ed21d989625,
  0x2c90ba62ca0ba20708,
  0xca8bae0cc8ba20708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_78 : Infeasible signs 6 parity (traceBox 8 0x578bc95caa55ecd815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122221172707320737222027332701377277 0x5c5999bcaca6a9ac9ba9ababbaaaa5bbabc99ac99baaaca999abcb9b9a9b 0x101cc7c62f11490442650c9d420200c8d82a97
    #[
  0x11806110202c80608806280a0408c60e1cc088d400b8f080a60c8a459862000d4109ea26822b90a2012c4622,
  0x46c8e2098860d0634094103420d40a800d20a943f0850031906c20616366463c341f7391a6a9098920608fc06aa434ee2016c27181fc7cd09c786201e002a018aa9525,
  0x102ef50f2f02a0608,
  0x5601dc056013a0708,
  0x253098e154056e0708,
  0xf1f05901ef3e0608,
  0x14e00bc177945f05de117c01788bf145e011d69c0138194f011c0a8015070ee72fc1178d1f023e029c03b8817005ef9dc0838138185eaa3c00bbc961f,
  0x1802c00080e8000be805882000a3c820c800aaf3e2614,
  0x100d072f10f3a0608
]
    (by decide +kernel) (by decide +kernel)

theorem part_79 : Infeasible signs 6 parity (traceBox 9 0x24457abc95caa55ecd815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127122227172707320737222027332701377277 0x5c5999bcaca6a9ac9ba9ababb4aaabbbabc99ac99baaaca999abcb9b9a9b 0x101c3187b691421b486642bc4202636a5402d1
    #[
  0x43a0836043209340808,
  0x649000c920510960192404b69b180a942250c10fe0c9516d1daf90264901148284c131692db10d3b81314a463f8360747046490a09431827b200d3b464f64417d146520af19242202a578be880731f0ab01422904180a95217d10967e8a688922310c6324811035a71526,
  0x6080000432190c838bc00048802219050249ce1808c8b4581404872182c020625001214b400119a3623,
  0x40064000401840808,
  0x10804a410a04b00708,
  0x8184281250470106820610804340710,
  0x1433063004434340850a22188500908a0083484d4c2001a11a114a0282480708b989200213c250c511a561e,
  0x9b183406238e02b8006c28d1ca421b0a3412915880a91d190d4218875413fc21b21fc01b583408db8e065493c00c6126d09b6119e71195360d40e0a0d315061b715189526,
  0x40602040224093202000206083204260810
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_80 : Infeasible signs 6 parity (traceBox 10 0x15724557abc95caa55ecd815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127162227172707320737222027332701377277 0x5c5999bcaca6a9ac9ba9ababbaaaabbbabc95ac99baaaca999abcb9b9a9b 0x182cd7ca126ceb5482d11c31898a5a22153864c6101005a2aed63b1d
    #[
  0x807051a0842042a0850000400d4170e,
  0x40164000400640808,
  0x61a060a160a17820808,
  0x440001118282808241813089380082001040e06438000e00230001e1605084b2361d,
  0x2689122268910e0708,
  0x10220100c138020308809846588040082840a620182a088302528c230c71184e09f87218e461e,
  0x13c027886200e820c02651a5a001019c0224844c38301155a2634ca105540e569010c4802a71a0a073474586c71f661b142d082a3444862482d0bb247070a521,
  0x4120914302818040e0d140000639172409a2502100221f0181068a3103450c451c,
  0x162016320634072c0808,
  0x11100022161c824041000064e801102928068020c126114c16056180019450312c8c361e,
  0x3080c004000c2030090600188c0710,
  0x8058801100420045500aa715411791989ada245d2760c2a385401568150c15205470aa0d711173156e054640082ac82a00a844b10c119aed154020104008aa23b26a523,
  0x400400402256e25ed4ea0c0610
]
    (by decide +kernel) (by decide +kernel)

theorem part_81 : Infeasible signs 6 parity (traceBox 10 0x157a4557abc95caa55ecd815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232031232127162227172707720737222027332701377277 0x5c5999bcaca6a9ac9ba9ababbaaaabbbabc99ac99baaaca999abcb9b9a9b 0xc982675cc3d62a68a9654266569168a254e81769e4b6711b9a5166127b1b2c50931d67e8b480e5ba31278a1018226761e0968b37009d582aef
    #[
  0x981130137004c109811302af0d9800e869c041c12be3b58be0024d255e0984552845768860330457885718d43a2000e101c949a9b58013004300fc82441180a3004742df00132c9626,
  0x32817583400b4a0b6c13a86213994394c4c206433e800990186828608201d8813a94a81d2e099048f2c642886808542186430487a1903541e961e,
  0x6318a40a0620b110418661a82630944a98e4e9b21080883306208020b088a289a461a,
  0x5d0653842502ba0212066f86c38c0906a7989e068b82790241161b8a9e2253861b8a53ba539c1bce2e121b8cba021202123f048609102e0ca61c,
  0xb0c05020c029c03020c261450245dc788180c2613,
  0x803018030447d0b0040400806c190640900404064000c8580063006139000204002026371c,
  0x81604160816058c0808,
  0x59021916815862000c0008741c8403886201942a00443800012a03318e01820c580e6388c8780c461f,
  0x5001c009002018a06b210f04260710,
  0x1c00948231001c011b86630ce3062a063886db8206823f8a2a0e06887f82630238822a12068a38865c141c1238bc4d96310431023f8271081c541c261c0e2a024d860d8a3126a623,
  0x20002060700114078123c0c00020200d8e0d63164bc4637810025f010308c361b,
  0x2180212021c03980808,
  0x2020212020203ca0808,
  0x3bc18f83b0055e40fc457801f097e1afc15f832f041e6d8012f827f341e1d4061fa92f3d5e69bc00f881f0c7e493ed27828f057e99fc507829f187e10fc5179a9622,
  0x120020828020438a500e11603880104100d1020338049e388a824c0286892b9850011049e8ac2a0782500104b8a0925346186621,
  0x800082098a409006328b01802039000388e4118aa88141304c42994400004391a0682e461c,
  0x11b06f4012c07a824b20bc0b3c2128af507b00d501aa105e2d52425c2258425052e297832f047110e202f0b1c02841236089437abe25b84a0894012f69620,
  0x2022a02021a0aaf136222260a1a170e,
  0x801006068221c086400262882030088119e62602e192ca20806003f0380301902869980091c68e4e4620,
  0x28360c94e0c8ca0f83e0e9c03886420c8098386710827014e0080e0b826799c608860580c461d,
  0x4110082084090d0043e0d048690208082e5611024181e21806025e20a388e361b,
  0x28c30f09187023421502b02d237293bc06395a55a2517,
  0x1c181061c1030e1438388647059a0710,
  0xe9035c0e103320708,
  0x2808f2560e954ca02051744a460b194125b2254c2a117359f2942b094066c06984de451e,
  0x34801f8132815d143f0a34893285480014803f00fd96698af30049821f96be1649967e927406890234840a020a6089109402f3070883728c1f8c4988be000a103f0a7e9c348c74069ea4a625
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_82 : Infeasible signs 6 parity (traceBox 8 0x5a0bcd5caa55ecd815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107333102022232031232127122221172707320737222027332701377277 0x5cb999bcaca6a9ac9ba5ababbaaaabbbabc99ac99baaaca999abcb9b9a9b 0x2842a70cbc422450499c023f
    #[
  0x20202aa021203220808,
  0x22e1a2a0a2e13260808,
  0x43a0836043209340808,
  0x404000000424200900c6403018080228010000d2c1812,
  0x107800084100681586280082404b8a40a70068660c68a69a080102e04e02686100728f0600268718a39c09030c30488028440212a5e220a11239a6627,
  0x60a4000b060941200000c82924180c
]
    (by decide +kernel) (by decide +kernel)

theorem part_83 : Infeasible signs 6 parity (traceBox 8 0x5a2bcd5caa55ecd815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107333102022232031272127122221172707320737222027332701377277 0x5cb999bcaca6a9ac9ba9ababbaaaabbbabc99ac99baaaca999abcb9b9a9b 0x3a70d9a9b45dac922b0486dd572c54b1daca84eabbd32452a8945a045a78e1a305987944cad9d919254e41458e43e31318449ed6db18a10d64325b0893c12bd00a2d66b1b
    #[
  0x636071a063606320808,
  0x252898e154856e0708,
  0x2020212020203ca0808,
  0x20e0540e030887c301c0a81c8205f280c081b0012032002e2715,
  0x1802a200061e8b218a600082218082a108470b24411436187a0c9ea408a02126461b,
  0x3801e05634a23008d12fe1318714a42a7036331821c10d4107040e141c0471c11b706c646bc544836606d6713038087015fc2ea0c461036826d215101b211ab034ea523,
  0x1b61163122ce49034a1b63300610,
  0x80a1cca444038c66044041ce7062cb28a40660908861440c81e5060ca1da2c60cac5260aa6aa5e2c65061c01c64252844070884267523,
  0xda6de2da6dbe0608,
  0x6820c840a1a070a8584064a9e9a068b0a04808a5092e42617,
  0xbc870454ea40940144940c873e4a4f48214031064c4863d64a608c08a0a8548320088c8c328702c8166ebcd2403ee751f,
  0x1008001000060d81a000e0601211300a4205a10020f53924101c2a8046e361a,
  0x291a44c500884100b018200021232a00934090888c48000159c84151a46c05335056c451f,
  0x80e40028802aa5c48029a02fe0e7e9e10d200cb1e22263517,
  0x6340714063c06300808,
  0x140e800210e60c002258340006c291222800801902001c56900ab11260c100908aa010180188c095e4620,
  0x100c14090501804061280c0d1e06078040601018300c1814,
  0x80009848c60000064020cc18767a261e162686004c5f160a5a3519,
  0x5844001c0f4700a18098403c18180c,
  0x1b426e064905b8324846482dc08222ee0a120a490822157088014b78092b0905121a4914922a484492e11010002480898aee156e80d802d80490c6c0a909c9989622,
  0x123013100a280a2e0808,
  0x22491424500892a60ca839d02e081108d050708442a610441452a98069215e85772bc657d0456691bb42690bf94fe193bd45208809539392082088c1126de69524,
  0x1dcb07185c2170d412d70c7c33808bcc172afc6d73a9c677a41d617135f217217debf723c247097d61788bc0ef60bdf6830bc45f0f80a7728bce9521,
  0x9415249415220608,
  0x242030a0232023a0808,
  0x1440a1d64083e0608,
  0x81040121e08608188405087823002488515f0bcc23c0ba0cd960840a03e49e862c12a70f0c10e0a0100c70509a08104008141029414291505f3a7624,
  0xc01f483218c83080c8503e10304715830a0c00f823e159c36709a82442190664a848212850434e753831b20fad154240244f48468a91f42d631f6c9522,
  0xa360840b2c1d4020b408720e0610,
  0x122013100a380a260808
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_84 : Infeasible signs 6 parity (traceBox 6 0x1682b85eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031232127122221112707320731222027332701377277 0xbcb999bcaca6a9ac9ba5ababbaaaabb5abc99ac99baaaca999abcb9b9a9b 0x68c3052c904a1260aa5c80e18c6d9f8a10bc54ab330ca9c22430499c0259
    #[
  0xcc8bae0ca8ba60708,
  0x22e1a2a0a2e13260808,
  0x49029208480090180036f0a2608d80490e49244809b446e050006942a48c6e046d05b8089174902dc09dc0844024862414926a4841204ee042229253368eb7989260d8108ba9625,
  0x20280000081b15000000808004340098000120280c00312002404018035263817,
  0x8040640700813048a40a40008ca200409024202400002019080bb074100480321020b4371c,
  0x20941b000091443b02c01000031089800801020302802100400040002441100c0104c3102471be371f,
  0x1540a688f70af0004050d04550132117503ba4de084201dc6108021186460c9a5d8c320842215660818322065413002a85a31998004001510918199210fe3b894408efa1558a525,
  0x404409002118020080609246088001080020826698840006218a6030082a080208148900c14992ad08e4621,
  0xc02082408020d600808,
  0xa213bc12f06f51018791003202dc06e61c0857a820c4df8007c00c0399181811f4038a8d60c242860009218d0f0010303028c38253a19c422f543814bc7c6c7421e9623,
  0x1018228081842e08e023610d04aa0710,
  0xc34043804340d300808,
  0x1048ac2e390809882313a05c04a9a40a42e349a888664259a4400055142969b378e45a451f,
  0x1018228081842628a0a263090ca20710
]
    (by decide +kernel) (by decide +kernel)

theorem part_85 : Infeasible signs 6 parity (traceBox 7 0x96168ab85eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031272127122221112707320731222027332701377277 0xbcb999bcaca6a9a49ba9ababbaaaabb5abc99ac99baaaca999abcb9b9a9b 0x0
    #[
  0xcc8bae0ca8ba60708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_86 : Infeasible signs 6 parity (traceBox 8 0x51496568ab85eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232631272127122221112707320731222027332701377277 0xbcb999bcaca6a9ac9ba9ababbaaaabb5abc99ac99baaaca999abcb5b9a9b 0x0
    #[
  0x28280a02c58824081280a82a5ac2819924081e46a82a0c9607b8260982a591a028b68799a461d
]
    (by decide +kernel) (by decide +kernel)

theorem part_87 : Infeasible signs 6 parity (traceBox 8 0x51696568ab85eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232631272127122221112707320731222027332701777277 0xbcb999bcaca6a9ac9ba9ababbaaaabb5abc99ac99baaaca999abcb9b9a9b 0xe9c365d6c15a32426c15d9bd5096d72c5dea932a84b69d412374c9175aa54481879ed3ca34e24b34615ea452c516392636412f8e18c8d668a10bbc322d0897d4a8246ea5c0267
    #[
  0x18f06a818d06a60708,
  0xa0603260a0602a60808,
  0x4b8da234b81ae0708,
  0x5164200382b13419108283000c0602c2c0080200813039020c402029a23717,
  0xa884060b78619022a940d2838008c43204c811ae027488b845518c8703582af83849905154647941c0070084c01c00060bfa0154e47b917208e1034c43e455f870923daa524,
  0x308005800140060806409822480081980a18a42e086650928480c803006168a810a22188020982409b23489a4623,
  0x4348e905885e74294072384461b0b6028803b822008a4c11180e6045154c1909e400d50a4e4784dc06900d010a03682a4052801b01c026c58b927b09784a3c9090006899614581de9529,
  0x3184d40c6c4c6046c0b81a3461b006d054206c47f086c47f1aa421b123541b20e181b12a441b306f238306c6b80cdc038146c0f0098867f8ae060d0a6c4380d18838a06d638a952e9529,
  0x10082e808284e00708,
  0x140011000004a0572030080c4f0200802ea2710,
  0x132128426002c44ec02acee10aac6d72b5c49b08e808b0a0044a0a03835392881fdb8464a2a0020a187c83503b005b28686356200702102853d0c48280d0d522ae029e9526,
  0x888a8012819080440a8282009031182cb858204242031b04e690330100e250495424e131084632288f01e4526,
  0x86060204188e841102968aa682d084068a802002080c1294f82619,
  0x4090c20cc4068ec082518a004406e84c7e4e42001462800254666b6666351d,
  0x2c008c002c010c0808,
  0x501c108281d0280300000800010461b8e20106c450200004ed80a2519425910e0a8081a8241a00a83060018c80892238a4138084629,
  0xc8128224438a48e64020400038c4c86dc54096070a5565266ca8ca9544802c698a6403827cc24238a34014674cbc264244e4de91afd6e683507526,
  0x5e49e49dc5ac0608,
  0x1240da049ce5c0e942532a800121d0461c141d6190cba866483c67922f42a03866e1248881ab00f00050014005020c8d401f527044ec40500cc24623eaa3328d9470a016e9527,
  0x2810018611014f017462608205090d4c480820c9864cf1a51b095046c71450a4c4032403201e0cf06ec15e50d1951640114a0d506ce7621,
  0x1100b801100b00708,
  0x8200404020081518024101d4a050b0140e00000000600008082e0002000a4271b,
  0xb812c1d482b030200401b060404001918c805c04c5234c480313202263c48a2857239306000346262422860ad054c007105807eb18700005ac7623,
  0xdcf1bb1aedba0608,
  0xace4db48fa920608,
  0x133533ac50c380608,
  0x1489592548859a0708,
  0x10015022810a80314012610a6170c,
  0xe406781d98220008a29442bc8841004011641310e0300b209341c918181c60a144528a00f24922164007800f1936086003b00d10f2408e436e820f3d3e01a8010086613fab03cf07d89627,
  0x2ca0ba62c90ba40708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_88 : Infeasible signs 6 parity (traceBox 9 0x2446c8b199f2b95eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031232127122221172707320731222027332701377277 0xbcb999bca6a6a9ac9ba9abab54aa6bbbabc99ac99baaaca999abcb9b9a9b 0x3860a10198db436d21132824c6e4402d1
    #[
  0x43a0836043209340808,
  0x1061b060e1a241a1c22600c0c0c8e170e,
  0x8040844080409840808,
  0xa06c42100002004020282402031c800c6040888024021404110407c04832882044030683c2e3622,
  0x2c80b882ca0ba20708,
  0x2000232020403900808,
  0x40609a6040608240808,
  0x8184a6081842608f023808d02360710
]
    (by decide +kernel) (by decide +kernel)

theorem part_89 : Infeasible signs 6 parity (traceBox 9 0x2456c8b199f2b95eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031232127162221172707320731222027332701377277 0xbcb999bca6a6a9ac9ba9abab5aaa6bbbabc99ac99baaaca999abcb9b9a9b 0xf9e31b74e16ead16cd157b25d6c18fae456b15284ca5d22376828901e66671799a5da6153b2d2c8aca2a5646490f904c639458c57a29468847eaed8286080979b1d00a9568b37
    #[
  0x18150221880238880000c8080000c164121d0120200405200882689600028268800105c0100200010000584622,
  0x40484822808040000e088040000280800812340012e2811,
  0x2050080600028010028ea02000048122600812001242811,
  0x6340632162017260808,
  0x16261706162616260808,
  0x4160814081605960808,
  0xbaebdf38f3ae0608,
  0x5246d6029b060e52624e021e0616021646567e0b36da5e3517,
  0x2e001c03000340708,
  0x1006020340005000b02d12030c80c2e180e,
  0x60306e011480380210860189ee0094e31846090685bd5200a60194c01182e03854018a8214e461e,
  0x616060e160617860808,
  0x178212847109fe1bd4133844b0340017825e0012004a3af0d9700bc00964d50712ba4b1566192c546ae8d14cf0894db3924b057802a4a38921215fe1b3c50d9a9622,
  0x1000141014100e0c080c26000801180810,
  0x28000a2e034980c2f038000c24180c,
  0x30801162280084c00c20486198014510b206b243518188861ca784f5904194284583480241ac6018561d,
  0xc106043112c30c04800304197b25c8106826c420414046885073d106003041864431b192ae088281481468b6460ca4f2ac98761f,
  0x22000a0207a150180282b068080602a2c01830280f,
  0x25043e18247267e39c04013090b2e185221613,
  0x11224e0b1230a8f1298981288253606dc32e1614,
  0xc15416f6863c6d05bda8067f013a0340414328875804fc414a5454b0740a0a1c00e8011220ce15c0484d556522f40cb088073f042790c073f1d96fd4244150ae0ba352d9982bd6f8f9106a584135510ae0851fa6010eb8a60af986a58093731a87ce71524,
  0x9241514008a44a3002864705014a61a22a260c8409b18098b07d15223619,
  0x424528403c47c12ec29b1878a4d04608da5a6cae9303c80f11b041e3878c3e497480fa134f661b6a20f2e556f9b3e4566193427caca087c403de9521,
  0x2ba01b811b4636924b020028984928d000a4a2774f6f009213ba0774ac9920200da26e0024854a092532dde49642428da509085b80925892e2dc0491c4978483494624dd6f4848c248ca527,
  0x14b6190e804280438904229b1c00073300116422413cb7c28061dda3618,
  0x16221704162a16220808,
  0x16025319000136110801604bd02581080016050b0964008002c29ea182a818ce0a8e22182a008124850b2b0b0818d0050c42d058e18c8052437212145644428c901964b160ca525,
  0x40a4080010120c40500900200828040038044224100403600901b032243815,
  0xa36122212360b260808,
  0x12260a3a0a26132a0808,
  0x2060b420a0602660808,
  0x88001000008120082c08000040000880a0603a024080002804000030a20602826281a
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_90 : Infeasible signs 6 parity (traceBox 8 0x6cab199f2b95eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102822232031232127122221172707320731222027332701377277 0xbcb999bcaca6a9ac9ba9abab5aaa6bbbabc99ac99baaaca999abcb9b9a9b 0x18229504b44023f
    #[
  0x4280408042805860808,
  0x4380446083409240808,
  0x438051c043804320808,
  0x61004140160304044181408844c00820b64700874020d38211050283154ac361b
]
    (by decide +kernel) (by decide +kernel)

theorem part_91 : Infeasible signs 6 parity (traceBox 9 0x28a634b1d9f2b95eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031232127722221172707320731222027332701377277 0xbcb999bcaca6a9ac9ba9ababbaaa6bbbabc99ac99baaac6999abcb5b9a9b 0x0
    #[
  0xa16021a02160b920808
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_92 : Infeasible signs 6 parity (traceBox 10 0x14628b634b1d9f2b95eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031232127722221172707320731222027332701777277 0xbcb999bcaca6a9ac9ba9ababbaaa6bbbabc99ac99baaac6999abc59b9a9b 0x0
    #[
  0x8160418041609940808
]
    (by decide +kernel) (by decide +kernel)

theorem part_93 : Infeasible signs 6 parity (traceBox 11 0xae946a8b634b1d9f2b95eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031232127722221172707320731222027332707777277 0xbcb999bcaca6a9ac9ba9ababbaaa6b5babc99ac99baaac6999abcb9b9a9b 0x0
    #[
  0x6120612160217860808
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_94 : Infeasible signs 6 parity (traceBox 12 0x4c4aed46a8b634b1d9f2b95eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031232127722221772707320731222027332707777277 0xbcb999bcac46a9ac9ba9ababbaaa6bbbabc99ac99baaac6999abcb9b9a9b 0x0
    #[
  0x10b07030b03070b4700080f0010500810100d23981714
]
    (by decide +kernel) (by decide +kernel)

theorem part_95 : Infeasible signs 6 parity (traceBox 13 0x2f24c6aed46a8b634b1d9f2b95eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102062232031232127722221772707320731222027332707777277 0xbc5999bcaca6a9ac9ba9ababbaaa6bbbabc99ac99baaac6999abcb9b9a9b 0xb962a50abd32d16d2911295408fcf30538b44d265308b4b1cd63a51159254a4070c14abc42bd60a191b844cad3d538232ad6c0245
    #[
  0x606060a060607c20808,
  0x8ea8ca8ea8ca0608,
  0x8340804020080b028000c29058948a112e8a6a8100101414294e2717,
  0x200420808138300084602046100480902649906518a609862480a1a0840480c7010022008650ce461f,
  0x88189801c01846fd0a6c12e202416803cc78f093524d1cdd2264984ae92b3281c2098043187396820250af3ce0cb9322141c6a6c26a224423ab937a9522,
  0x8b929b82498031069b80208028810f0207801000a40a20846a84dd8031046aa641964988288a289c288807884196498e0784208a390007ba07bc41807288310a07c86a8ea622,
  0x84840c805e803980c0020202e7820c8ec90725821886c00c16046a8e3d8a02160780258471024a880c9467980a24020e51b80f8618c0220022042b001b2016005410341241a6a623,
  0xab00e20d6005d83cf84b60c6803800bb00f70d94082c384843e0dc4615824080e02c8c0128938844a081670da00f803c1058187c41b0e1f18ccf90810d923e2cac41a4319329625,
  0x204483020cc0604540954a5349044461148943004190109c210687800b1160c00e451d,
  0x30911822102904474791ea5502241c8e47215798028173138c2665140a48e6061300808a021d4224523,
  0x4486c8464102864ac2480684cc02861002864a286a3c203042064a921438351e,
  0x9e500006f4400a9e6486c2121a0c5080068a289f08024696721a351a,
  0x2c1ac6cc4542084284980600802e87502402b020c68c2a0a106f0424b10a25678c4ec5442fc4cc7c21c62f80462605522de2002c45582187525,
  0x1848d044827448448424853c549248475884858a4902845b268a292c1a484488c0f0c45bc0d8b0e39ec1c2b0751d,
  0x60406ac060407220808,
  0x402040003215028345a49209e4c000040021279302712,
  0x8060448040609820808,
  0x1000486ec848cb4548690290649e5aeb42a7459c49a9087c692048c2187eeb435c8916210200c84b6420c751c,
  0x7191282e43130e82632b81c06a105d14e041300658897d2a2d9ae001b44d24430b3c8c451f,
  0x6340632162017260808,
  0x445901d310704bc07a0650ea824834a02400d004c22a0024cb0460542002081823c618e172c28014c2c18a3c58a0c05210b1c4b208122094b918c7624,
  0x84a6380a1a834198140086219806310846286240b22719a6998d212866d104111040618c461d,
  0x820093a044404260808,
  0x2000981400100000c00110203038000f1084a14a00f0600008000003c4e271a
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_96 : Infeasible signs 6 parity (traceBox 13 0x2f34c6aed46a8b634b1d9f2b95eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x707333102062232031232127722221772707320731222027332707777277 0xbcb999bcaca6a9ac9ba9ababbaaa6bbbabc99ac99baaac6999abcb9b9a9b 0x182c516e9254ad64821f1c3182aed14b5442650c96c226704a54024f
    #[
  0x2020212020203ca0808,
  0x1236008101050081010911b1c170c,
  0x9c02988418a600122812ba324200013c302611,
  0xc0208e4d0a80a8ac22002018c241964298060088448281282a0c10ea0b0c09830461a,
  0xa0110964b01512091620608001841448804005112f0040606844141a03005c8a246b38304520,
  0x18288220d20943204500001007029152134209cb384208b004004248650020302008104c1102604f0b8561e,
  0xd7740259bc80cbf2aa638b092c0a403c6f380000a308c1c7127854448aa1ab06ce183832785482784288ec489e150325b94db4760a32c2028c246c1603d315a828960cbf10fef883fbe0a0827a0a32401e940ddd4391d92e89af300a32d1522,
  0x18188220060908c51009e58467080906c301a008084462ae403c30548023235921cc201ba19ec4522,
  0x9805810005906b423022905b06a0030201163064873c50514b003c54e0964449e30b124310810668006009d83003c42c0980161cb4d382272d50e7624,
  0x2200c8e000020e080361921821241b01940e133245d4320004844622138b0361b,
  0x3dc10c210061539003ae08d42405a2c11740d432202ad040307c08b02848f7f3048d7a07c40a2855e801a01480e40800a11002ab19ac44076b888b0956c9523,
  0x20d828340a16028382808aa4f2d318a643042281023239349c84430100e361a,
  0x4861d21622880430e90b153a160e
]
    (by decide +kernel) (by decide +kernel)

theorem part_97 : Infeasible signs 6 parity (traceBox 8 0x636b1d9f2b95eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031232127722221172707320731222087332701377277 0xbcb999bcaca6a9ac9ba9ababbaaa6bbbabc99ac99baaaca999abcb9b9a9b 0x992226ea81689e51670d185aaabcb2675de5116b6724418f8e59a312f8a5a2212d8646e1146824ca0122b05
    #[
  0x61a060c160217860808,
  0xa0e12040a0e138a0808,
  0x8160418041609940808,
  0x10c060147171006ac166a1622170c,
  0xa220a04022a03860808,
  0x162e0636062e17260808,
  0x2c812c050b04b0016076182f903341ac8223067c00b0042c023038825860c7422c048e006a2500a0880351022788d4350835211c188c02c541148d4488cb08908e0046188c461a69626,
  0x33982b0ab6007906450c56881106568a3383380c5f087902708819aa113c080e199c2202339a19802240708233845f024d841100338067a8c706338a818a080a110ea621,
  0x140206218a00034823002020210420d61001586d1de28c3282a184e08101222c65000008398681c130a80e058d21265622,
  0xca200090700c1e0987420092d974b218941a0f368048483c030800060732e22361c,
  0x10a060d0e060a060b04060f0e0e280ec5293a1712,
  0xa020a200a020b920808,
  0x1084060000828a0a0102801096828000060c0630041c301c440e82c81a261d,
  0x3348821ca04b7184c096035800e2200ac7090813e09300cb18448a129942e3104c1730b2c208710463d728d032715920e3398a7f0c5062d5828013d945a0e31c1c393270432608cc9529,
  0xa220a100a020b920808,
  0xa16021a02160b920808,
  0x600062c0004102808080030020003260810,
  0x1034110e0c280c2c0808,
  0x122013100a380a260808,
  0x22a0208022a03860808
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_98 : Infeasible signs 6 parity (traceBox 6 0x19fab95eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031232127122281172707320731222027332701377277 0xbcb999bcaca6a9ac9ba9ababbaaaabbbabc99ac99baaaca999abcb9b9a9b 0x30531b0cb444065a2a94228b04016aa63
    #[
  0x88968482020880020808288c028484941c0e1b20900a2028028864261b,
  0x2212d82c080b0d8880e090a02464930400434091c00442023992cfc32188444611180c0928114ea3623,
  0x742050be02bb407429700743ae0a4427831c80f20ca021d008c61710a42050ea0611607400b00140a90d042420076c9d0b6540b2047a1d10a4029292043c1046617718006c0d0464e11216114567a952d,
  0x212022a0202036a0808,
  0x806040882008203090488960458045c0454028002f22616,
  0x20203520202026a0808,
  0x3018a00208d4c06fa01241038cd50680027c158040f10820b4414f82830cdc09b8137026e04820904503824984dc09147314020241e11541059e41001e6c28168884112a00c7d2208a2c048a291410e1a962b
]
    (by decide +kernel) (by decide +kernel)

theorem part_99 : Infeasible signs 6 parity (traceBox 4 0x6d0d855aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102028232031232127122221112707320731222027332701377277 0xbcb999b6acaaa9ac9ba9ababbaaaabbbabc99ac99baaaca999abcb9b9a9b 0x3a70d98eb44cad7d93063ab95cac5daa909a84ce996ba44eabbc224344a3501e51a714b9a5a2a9cc2452c509106ea3860a59ac7577880c8dd2084486cfc124500a2d7badd
    #[
  0x3468d2a3468d9e0708,
  0x818d0e1031104081910e1030d860710,
  0x40018204101e00708,
  0x3400200f00708,
  0xc70e0632040044460805c344c24244f308c61e070346c88619400144502e141c7e3522,
  0x3da8c07b51c0a46b0291c60148820a473419b00bb1b406e81084faa003364012a18035f7801ed60a1bac2ad9d8859f20a73a40485a0025e7c162f08207b55967c804d1882979f803889013ea82948f003889064d18080a460066c822e4186523c0d533809ed682201f2c268b041ed4480a4480148dd1629,
  0x60242001302004c038a306a14409800000008000911ae01413015064094108000243040881000210089012824720,
  0x18d063220808ac0708,
  0x10f042820d08a20708,
  0xd003400d00bc0708,
  0x4001b204101b00708,
  0x4880a2230714940708,
  0x18560181c4010341a080400601e0081201412014150a85a028060240500817064060c40a0683c024120c4498e3724,
  0x10540906ca9024113ac010280a06003140390282806878060200805016010120109c371b,
  0x1000020000000303c0205400480801000000400402440e00800249e2718,
  0x11001c00d003c001003400100b40710,
  0x5020940860325341200305830186005d04ec0a0831881c100563b8c1680025007c28f41cf92344e44015816d00d7049a0aac14f06d714ae0814a0606571a0a18ac52082c4250548c45281a9628,
  0x400402024000a4000a0080f00100000200590100900400084001242012404104089e371b,
  0x11002401100b40708,
  0x106c090880a064310e8321a8300480a010200e41804019068180080820018863719,
  0x543990a643958a0708,
  0x5a813a062816a0708,
  0x201865a20186ca0708,
  0x1472a02230e02330e023202ba170c,
  0x1d1a0ea11a80a04017c02ec0212c1e4e0c0e0cf3833901b36077308a70140892220d2100fb005b40204018b0272016a8303a05f6040e8748428f20488056d8512c02da3cb682a721,
  0x30a922428294940708,
  0x4d013a05001b20708,
  0x401302e0041200a04004c1889003600c198020042885880d00201003805052348688260d20440901196471e,
  0x91023a10804b40708,
  0x249853014d89a20708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_100 : Infeasible signs 6 parity (traceBox 6 0x14a31a6d2d855aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333182028232031232127122221112707320731222027332701377277 0xbcb999bcacaaa9ac9ba9ababbaaaabbbabc99ac99baaac6995abcb9b9a9b 0xa94264ce9175a26c6814bb4f3cb1ce2653496cc21f2ca2ca1a7248dc80e18291fb4510191faf10887da78234eaec024b
    #[
  0x28c02b8015042a1cf412b8a8305463d4c50a842004981854e0a8e83086c10d81d58e150014028c0050436051c0da4226044c042a788040a8015005632385a402ae204002381ca8acf10142828b1004152cc429e350a86962e,
  0x124ed42e2f1260608,
  0x5888406220548742023c00442006067402826027424430448d4bc659485ccc2042844344101204f003c618c75ea06be018058a5801a410edae7526,
  0x87290050e8282830404083c8282828a9602220806848a04742619,
  0x274497005809d00e460b198a2226846edd0c0060b00888e90a5c48510b8a0b8cd49520889c2e2b7420b032c5d2002c8682b74a2e54bc47a005942e10d05350b2f82e10d2e9527,
  0x465080c88048302829c042e8282828a0212a68886041808622619,
  0xf6f0a1c0f1043564ca0b2247ac0059ce1d76c4e07e08b394621ac293a488b93510703ca059c3967313619424bc4421c0f3167308542f00703ce542f08703c0e07e001670394170059c88703f2aa179a3dbc11d76c63dbc836b842ca0b0016706059c9043542059c10167351527,
  0xc683660c483c60708,
  0x2c28b022c28b0a040811204081ca0710,
  0x141815614981c60708,
  0xd6ea4330f4260608,
  0x3459126345919a0708,
  0x244b8316080084842606860886040806850b12861c081248282619,
  0x1a628b030a8e8081003290000c81090e838a8286001ea012662619,
  0x8284041c30f1e08382042410f9c0710,
  0x11582ba10582720708,
  0x832a9b222f11455600f4171288884e10d072a0bb40341044c114bd4ae428d0d1001c44d20b04a34036c12a0f244221088683311443440462221298260d08b89524,
  0x81010111b1d040810010eca170c,
  0x682720216860282461a060306024e860a662612,
  0x243854e24385ca0708,
  0x2a1238426300c80c3a4da10e8bc01d06906400ed4eb50144056c5e4b67452462a03940cb0968a3713fc07d0ccc0260a9042248be04d088822f410003748a943c5145a443074e9528,
  0x2c08b520c483ce0708
]
    (by decide +kernel) (by decide +kernel)

theorem part_101 : Infeasible signs 6 parity (traceBox 6 0x14ab1a6d2d855aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333182028232031232127122221112707320731222027372701377277 0xbcb999bcacaaa9ac9ba9ababbaaaabbbabc99ac99baaac6999abcb9b9a9b 0x68c1628497bb3f6b24132b371c319f8a456b544060896d66b130492c028b
    #[
  0x4458d264458d9e0708,
  0x11c006804882511026052c54b804d19e6094c6089811101620141048c05010c192c141038614f0088804604af0779004c70c006306e02c1c53a062e0006055c186961338ca0974b09be3014341078123a6962b,
  0x8008e2a00a47024001010388ac0b0a42090031900008880a8a84100a03086309ec20166000c408e64620,
  0x119958a2f14050482021986ca62e129892e10488542a9e12944c2490f082048810204003109e0bc4523,
  0xf808fba0f800fc067821f821f8247825f822f92a80308067f96278607900f862f8c5f86778ad80a8f802f822f8087821f860f840f8027a207842f8017803f961f8c0f801f806feaa624,
  0x49855214181d60708,
  0x1bf2a08517125d245ceb7e412825d004a0b7e66b0587873473a352e86410a8c00b84904d0e09870894109029e28823048112825d00a71beeb090237802409041049e8ba45c2128437e6a527,
  0x240212d0e26320dc428322c080240108940a301189852036108946814109c563110085c249128645a4525,
  0x8286041430f1a08482042410f9c0710,
  0x2158424054a2cf8b0b0b1c2c4422b200c80d3839151bc2581908442096041578b05210a147bd09606de226c0420d90a9b2854e2c18544150a6d8154855658485484220b269527,
  0x4450480a1846724086ca884542c342d479cb4b0049462a48c45040460a965c703520,
  0x889220814c8be5090442476226042a460820d2a400880830150b1c04260a089ca82011cc764521,
  0x9e61e29e61de0608,
  0x41855604985c20708
]
    (by decide +kernel) (by decide +kernel)

theorem part_102 : Infeasible signs 6 parity (traceBox 5 0x31b6d2d855aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333182028232031232127122221112707320731222087332701377277 0xbcb999bcacaaa9ac9ba9ababbaaaabbbabc99ac99baaaca999abcb9b9a9b 0x1628e0c92ed04994831f1c96c60a10194b844b6b5412656b6aec028b
    #[
  0x6ae6043087a26045007e24a60610,
  0x249150864905960708,
  0x163893015389640708,
  0x114459221e49c29a70269cd2e0610,
  0x6a06c84b00b06a82904a84a60610,
  0x248093814a059e0708,
  0x16389ac15389260708,
  0x5409301420da20708,
  0x245830824583080c58d000c58d820710,
  0x3b03cc3b03b23ac3903ac3aa0610,
  0xc589080c58908345830034583820710,
  0x245030a24603040c60d020c50d820710
]
    (by decide +kernel) (by decide +kernel)
end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem infeasible : Infeasible signs 6 parity bounds :=
  (split_infeasible 20 (-1) (by decide) (split_infeasible 53 (-1) (by decide) (split_infeasible 19 (-1) (by decide) (split_infeasible 7 (-2) (by decide) (transportCertifiedBox part_0 (by decide +kernel)) (split_infeasible 38 (-1) (by decide) (split_infeasible 45 (0) (by decide) (split_infeasible 29 (-1) (by decide) (split_infeasible 30 (-1) (by decide) (transportCertifiedBox part_1 (by decide +kernel)) (transportCertifiedBox part_2 (by decide +kernel))) (transportCertifiedBox part_3 (by decide +kernel))) (transportCertifiedBox part_4 (by decide +kernel))) (split_infeasible 57 (-1) (by decide) (transportCertifiedBox part_5 (by decide +kernel)) (split_infeasible 6 (-1) (by decide) (transportCertifiedBox part_6 (by decide +kernel)) (transportCertifiedBox part_7 (by decide +kernel)))))) (split_infeasible 7 (0) (by decide) (split_infeasible 28 (-1) (by decide) (transportCertifiedBox part_8 (by decide +kernel)) (split_infeasible 11 (-1) (by decide) (split_infeasible 54 (-1) (by decide) (transportCertifiedBox part_9 (by decide +kernel)) (split_infeasible 42 (-1) (by decide) (split_infeasible 47 (0) (by decide) (split_infeasible 30 (-1) (by decide) (transportCertifiedBox part_10 (by decide +kernel)) (transportCertifiedBox part_11 (by decide +kernel))) (transportCertifiedBox part_12 (by decide +kernel))) (transportCertifiedBox part_13 (by decide +kernel)))) (split_infeasible 47 (0) (by decide) (split_infeasible 42 (-1) (by decide) (split_infeasible 59 (-1) (by decide) (transportCertifiedBox part_14 (by decide +kernel)) (split_infeasible 49 (-2) (by decide) (transportCertifiedBox part_15 (by decide +kernel)) (split_infeasible 41 (-2) (by decide) (transportCertifiedBox part_16 (by decide +kernel)) (split_infeasible 56 (-1) (by decide) (transportCertifiedBox part_17 (by decide +kernel)) (transportCertifiedBox part_18 (by decide +kernel)))))) (split_infeasible 47 (-2) (by decide) (transportCertifiedBox part_19 (by decide +kernel)) (transportCertifiedBox part_20 (by decide +kernel)))) (transportCertifiedBox part_21 (by decide +kernel))))) (split_infeasible 43 (-1) (by decide) (split_infeasible 18 (-1) (by decide) (transportCertifiedBox part_22 (by decide +kernel)) (split_infeasible 13 (0) (by decide) (transportCertifiedBox part_23 (by decide +kernel)) (transportCertifiedBox part_24 (by decide +kernel)))) (split_infeasible 39 (0) (by decide) (split_infeasible 30 (-1) (by decide) (transportCertifiedBox part_25 (by decide +kernel)) (split_infeasible 48 (0) (by decide) (transportCertifiedBox part_26 (by decide +kernel)) (transportCertifiedBox part_27 (by decide +kernel)))) (transportCertifiedBox part_28 (by decide +kernel)))))) (split_infeasible 13 (0) (by decide) (split_infeasible 59 (-1) (by decide) (split_infeasible 44 (-2) (by decide) (transportCertifiedBox part_29 (by decide +kernel)) (split_infeasible 31 (-2) (by decide) (transportCertifiedBox part_30 (by decide +kernel)) (split_infeasible 29 (-1) (by decide) (split_infeasible 48 (0) (by decide) (transportCertifiedBox part_31 (by decide +kernel)) (transportCertifiedBox part_32 (by decide +kernel))) (split_infeasible 6 (-1) (by decide) (transportCertifiedBox part_33 (by decide +kernel)) (transportCertifiedBox part_34 (by decide +kernel)))))) (split_infeasible 42 (-1) (by decide) (split_infeasible 5 (-1) (by decide) (transportCertifiedBox part_35 (by decide +kernel)) (split_infeasible 39 (-2) (by decide) (transportCertifiedBox part_36 (by decide +kernel)) (split_infeasible 51 (-2) (by decide) (transportCertifiedBox part_37 (by decide +kernel)) (split_infeasible 37 (0) (by decide) (split_infeasible 40 (-1) (by decide) (transportCertifiedBox part_38 (by decide +kernel)) (transportCertifiedBox part_39 (by decide +kernel))) (transportCertifiedBox part_40 (by decide +kernel)))))) (split_infeasible 6 (-1) (by decide) (transportCertifiedBox part_41 (by decide +kernel)) (split_infeasible 18 (-1) (by decide) (transportCertifiedBox part_42 (by decide +kernel)) (split_infeasible 31 (-2) (by decide) (transportCertifiedBox part_43 (by decide +kernel)) (split_infeasible 32 (-2) (by decide) (transportCertifiedBox part_44 (by decide +kernel)) (split_infeasible 5 (-1) (by decide) (transportCertifiedBox part_45 (by decide +kernel)) (split_infeasible 48 (0) (by decide) (transportCertifiedBox part_46 (by decide +kernel)) (transportCertifiedBox part_47 (by decide +kernel)))))))))) (split_infeasible 48 (0) (by decide) (split_infeasible 11 (-1) (by decide) (split_infeasible 18 (-3) (by decide) (transportCertifiedBox part_48 (by decide +kernel)) (split_infeasible 59 (-1) (by decide) (transportCertifiedBox part_49 (by decide +kernel)) (transportCertifiedBox part_50 (by decide +kernel)))) (split_infeasible 46 (-1) (by decide) (split_infeasible 49 (-2) (by decide) (transportCertifiedBox part_51 (by decide +kernel)) (split_infeasible 57 (-1) (by decide) (transportCertifiedBox part_52 (by decide +kernel)) (transportCertifiedBox part_53 (by decide +kernel)))) (transportCertifiedBox part_54 (by decide +kernel)))) (transportCertifiedBox part_55 (by decide +kernel))))) (split_infeasible 26 (-1) (by decide) (split_infeasible 13 (0) (by decide) (split_infeasible 30 (-1) (by decide) (split_infeasible 5 (-1) (by decide) (transportCertifiedBox part_56 (by decide +kernel)) (split_infeasible 23 (-1) (by decide) (transportCertifiedBox part_57 (by decide +kernel)) (transportCertifiedBox part_58 (by decide +kernel)))) (split_infeasible 28 (-1) (by decide) (transportCertifiedBox part_59 (by decide +kernel)) (split_infeasible 15 (-2) (by decide) (transportCertifiedBox part_60 (by decide +kernel)) (split_infeasible 5 (-1) (by decide) (transportCertifiedBox part_61 (by decide +kernel)) (split_infeasible 59 (-1) (by decide) (split_infeasible 51 (0) (by decide) (split_infeasible 33 (0) (by decide) (split_infeasible 9 (0) (by decide) (split_infeasible 37 (0) (by decide) (transportCertifiedBox part_62 (by decide +kernel)) (transportCertifiedBox part_63 (by decide +kernel))) (transportCertifiedBox part_64 (by decide +kernel))) (transportCertifiedBox part_65 (by decide +kernel))) (transportCertifiedBox part_66 (by decide +kernel))) (split_infeasible 9 (0) (by decide) (transportCertifiedBox part_67 (by decide +kernel)) (split_infeasible 55 (-1) (by decide) (transportCertifiedBox part_68 (by decide +kernel)) (transportCertifiedBox part_69 (by decide +kernel))))))))) (split_infeasible 55 (-1) (by decide) (split_infeasible 5 (-1) (by decide) (transportCertifiedBox part_70 (by decide +kernel)) (split_infeasible 15 (0) (by decide) (transportCertifiedBox part_71 (by decide +kernel)) (transportCertifiedBox part_72 (by decide +kernel)))) (split_infeasible 59 (-1) (by decide) (transportCertifiedBox part_73 (by decide +kernel)) (transportCertifiedBox part_74 (by decide +kernel))))) (split_infeasible 48 (0) (by decide) (split_infeasible 59 (-1) (by decide) (split_infeasible 18 (-1) (by decide) (split_infeasible 56 (-1) (by decide) (transportCertifiedBox part_75 (by decide +kernel)) (transportCertifiedBox part_76 (by decide +kernel))) (split_infeasible 28 (-1) (by decide) (transportCertifiedBox part_77 (by decide +kernel)) (split_infeasible 57 (-1) (by decide) (split_infeasible 30 (-1) (by decide) (transportCertifiedBox part_78 (by decide +kernel)) (split_infeasible 34 (-2) (by decide) (transportCertifiedBox part_79 (by decide +kernel)) (split_infeasible 23 (-1) (by decide) (transportCertifiedBox part_80 (by decide +kernel)) (transportCertifiedBox part_81 (by decide +kernel))))) (split_infeasible 40 (-1) (by decide) (transportCertifiedBox part_82 (by decide +kernel)) (transportCertifiedBox part_83 (by decide +kernel)))))) (split_infeasible 28 (-1) (by decide) (split_infeasible 40 (-1) (by decide) (transportCertifiedBox part_84 (by decide +kernel)) (split_infeasible 44 (-2) (by decide) (transportCertifiedBox part_85 (by decide +kernel)) (split_infeasible 5 (-1) (by decide) (transportCertifiedBox part_86 (by decide +kernel)) (transportCertifiedBox part_87 (by decide +kernel))))) (split_infeasible 31 (0) (by decide) (split_infeasible 35 (-1) (by decide) (split_infeasible 50 (0) (by decide) (split_infeasible 34 (-2) (by decide) (transportCertifiedBox part_88 (by decide +kernel)) (transportCertifiedBox part_89 (by decide +kernel))) (transportCertifiedBox part_90 (by decide +kernel))) (split_infeasible 13 (0) (by decide) (split_infeasible 5 (-1) (by decide) (transportCertifiedBox part_91 (by decide +kernel)) (split_infeasible 6 (-1) (by decide) (transportCertifiedBox part_92 (by decide +kernel)) (split_infeasible 29 (-1) (by decide) (transportCertifiedBox part_93 (by decide +kernel)) (split_infeasible 49 (-2) (by decide) (transportCertifiedBox part_94 (by decide +kernel)) (split_infeasible 57 (-1) (by decide) (transportCertifiedBox part_95 (by decide +kernel)) (transportCertifiedBox part_96 (by decide +kernel))))))) (transportCertifiedBox part_97 (by decide +kernel)))) (transportCertifiedBox part_98 (by decide +kernel))))) (split_infeasible 52 (0) (by decide) (transportCertifiedBox part_99 (by decide +kernel)) (split_infeasible 13 (0) (by decide) (split_infeasible 10 (-1) (by decide) (transportCertifiedBox part_100 (by decide +kernel)) (transportCertifiedBox part_101 (by decide +kernel))) (transportCertifiedBox part_102 (by decide +kernel)))))))

end LightsOutBounds.N16

end

section

namespace LightsOutBounds.N29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_0 : Infeasible signs 6 parity (traceBox 3 0xa394f2b6 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534353434000330530075101023430110733401107530077777 0x8cc7798979898ccc99c79cc97bc5ca989cbbc7958cbbc775cc9bb99 0x1e38a9c03330c68c2bb54218b2a1280199aad52e1892a10c4150a971c316dad7149b43085421822a152e080333562b2d48a99
    #[
  0x300ec00300ea0708,
  0x1b00dba6c13605200681482523a905b8e345520b7006823441a29b046803411a137146c46c036ec4162026e11a08d2cdce761e,
  0xc013e0125824908d0014a8230a60c0525835680618c1808490a24823d1a0c026e02b7823d02c3840c04490a18266182559d6f00868ce880b7ab4a8bb8ca0c0255880c2430923d1ea624,
  0x7c07c07c07a0608,
  0x6044e6034a609a0600c0601b4a3182d2b66309b26044e6036a618c2dd29062b66309b2551c,
  0x27c0450d7a038c684482584368d513a2e433540f806601745258f3809680a7662e86f78029a9409a2816f34f17bb2406401c8896197423906262c83087223354419cdd412ce385ea526,
  0x12404c01514836024a0a5e61dd82b1015028a11000821a0920d8b5990150497192e00a82ff05dd9c126412187008c34ea60d6615002ad0d801b010a24971edf54132a523,
  0x330280c0806218704b0c1495412a003806c1322212980820306403044061424a0901438a65b321f30178c040226a6259bcd06323811d24e7622,
  0xaa407104e2255208dc2aa10e208e251c4c388c7109c58388038a4e209c43aa40aa06a90b8c2719a38e07109c47550071247180e2a550e715dc682a87552ca521,
  0x1104346501480dca1881943461826f26ce34288af44dc2c046da8b46c06cc6c0f8a35e34018450218435c6d06cc18ede018ea6c7522,
  0x40021d4613505a8e6826a0b504416d404603e1c8828c14609100882d414611a0c8c820010ec61518c2061019121a8068d223880c8c67621,
  0x480c02cb5cd4bf3045f5c213f018dfdc085cf73609c4920801751c01a5f3833758202a104d30a071309faec868372bd6fc4991b1193fc268dc284fc024d32081c4fc3b2f012a7cd1b0f04b96d207135b2a9081b04009f8bc2f9a52173c6153a392030632d2984d3171526,
  0xe82ba00e82b80708,
  0xd00c400d00b20708,
  0x4500453b3804d002d00115824502450a6788d008d002d006ad015a8115844514f284d05a4500453a6788d00c45024502221e6780d0015a824517385ea61e,
  0x200009030000302c024091e41115011000019400006800020280248b02c011481856371b
]
    (by decide +kernel) (by decide +kernel)

theorem part_1 : Infeasible signs 6 parity (traceBox 4 0x4c0a3d4f2b6 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534353434000330530075101023430110733401107570077777 0x8cc7794979898ccc99c79cc97bc5ca989cbbc7958cbbc779cc9bb99 0xc142154865321010054ea654bae7
    #[
  0x3406c26ce35e347b8e6c4dca3446d63446d834435f8086d26de3426c46c835e34db886c46cc35a37ff1e6de751d,
  0x4d004302684428ec158338441a041582518427c605401f80215a07001a020ac0415812c41a10414d081c225c2b404202404481e0241516c81cce2142169a2146468e07271e260c96b524,
  0x1005090414040110572114851148420541109811084364c8b480805040201c47701931840bd95e15b480511e5523,
  0x9c038458489a615e8604c52888230088649058414204204069528a0505800e0884c6069594831225a9c805e38424fe0004404c5287523,
  0x4020042911ce1001f810481104a071c2001d87101f0701c111c4b8055520465784671877350c4128d65521,
  0x8028482845944b044108140510452c4095a10ba116188529250c41ac210e84081704684490438878be561e,
  0x1c06000807000806c01c05c0610
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_2 : Infeasible signs 6 parity (traceBox 5 0x2a84c2a3d4f2b6 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005536353434000330530075101023430110733401107570077777 0x8cc7798979898ccc99c79cc97bc5ca989c5bc7958cbbc779cc9bb99 0x3464a8582e562b150aa472b8d4265229112695c68d501e57670d29754260b2cb28b1492cd203862a161a2842a10ca6422d75b6a5d488200a8517adf
    #[
  0x20616084bd053701bc151887a854601ea146938a0a7f0aab63b46073cc8234ea038021055501eab28cc3388943848025064d814600b16ca8207027009916160e162d4621dae28f6a526,
  0x15d02a9059c98940e14802a0e9404c90834a4940014832800d386941e2a10941814862a082a12fd80f3007e86f300942f2804940987849402498c3f4669aa5422a620,
  0x7905db0082820f2087d08098857420ca082f2549045d4227c09f21c63825b841cc480604580059eb2dc79e800010015c602613270cba901d8613e14b81c5b18100b17af8b6545b0ab622,
  0xa002c00c0d44c88e08f4a400ad2480cc430248e082ac86501405420806c66164867a408856048220054eeecf0894e08f1880ae3dc6367524,
  0x304d0420041684f11c0b00482704039012011096024350c444618cb1dc114e090038600027142804505e78121e85621,
  0x4000e83582722041120e10908225092081416622921402b403c00218c087431ad841c2105c0420bc08a06fd73a2250c28a0452059b643c27622,
  0x10109120810ba210109120810b9a0710,
  0x108b084a36a2108b084a369a0610,
  0x104542600d095c69863dc0c46c80d8312640a4f10afbc120100e81080a8248a20878e24c2456882440c8c0e0942809185443f611e7523,
  0x16c13302f3022b808f288230d86209297125423f44f894b0285633452f88457043a4608ef31041002b90da058044103b63c1408a080a2a28d4205e610b0d815f0db6a523,
  0x1100280a209b82a403692909e846c27c28d14d863431a28d1c6926c21a20d7c68ec01969b71d805f020c20de06b6761c,
  0x2004d82a408f184062031c38e09c8e080309a9083887c62005308a041410cb8804a8e3c64a01f06386a541411809084b0111645601a27621,
  0xd54583c0625c1449000f0205a0425c105a04908203c00720994e0453820790e53810d4584c00242004c000d40025c101d042d8398b0a79c081d0a25c140c0e07422050225c29aa8eb720,
  0x22c25260899009a027e4308a19dd046212d2825ea20b63c1b8806c206e501b141b840dc1052497a7cc402310034818b6044c8414c31a440531a07021bc0694210a9c0d865b011dc49424c1b96b624,
  0x43c11b012550051001b063d008a2003600360b65c11b2046c001b1928a386c18878036000d871e87c360243c421e01e81cf4020d4d810121e846c125ec01b0797b4c3616b620,
  0xe82ba00e82b80708,
  0x9002b009002a80708,
  0x2780ec048027020053801018811600a4f3601c045001410018814080044025130020c0c4581270020c065327063d1026408421e088a844208232092e87625,
  0xa00a1aa00a00a00a19f05f094054a8a04a01405430a04ab85710,
  0x40400920525881240370316f20dc006e058080a0201dd90124324a0849010102248e09280922c491c124f24a00dc149280370324a20dc45258e24801b8b8dcac6e1eb61f,
  0x9d80414014408b4621104480154c12003c00178b118253809fd81bc45390120c14427a5c1dc23c12051e040055dc6e401200144847d2538c12062446144483c255ec120655c414600656884c2cd0041eb528,
  0x7c8138033804bb027c8c3e01380138003e003e167c85188918847caf19023e049b8e7c84bb60bb04f9823e003e0e3e209c089bb4da8919183e54a61d,
  0xdc00dc0a5b805b843686800138004900dc045b932585b888c984c9c636814a8a3692928692bea504a5025b842486ee9eee845bc91304b78624825bdca61e,
  0x214039ebd000214039ebce0610,
  0x80828492809b0408050e082e145084b0142814682614,
  0x40a000a040a000b05f905b8170c,
  0x1480a40f8152054ad482a46290948aa64532a90be48a5352129014f67611
]
    (by decide +kernel) (by decide +kernel)

theorem part_3 : Infeasible signs 6 parity (traceBox 6 0x1852a94c2a3d4f2b6 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005536353434000330530075101023430710733401107570077777 0x8cc7798979898ccc99c79cc97bc5ca989cbbc7958cbbc779c69bb99 0x305ca8562a682a166ac74c9150acb4480f30d542715dadf3461509628a849105323950a9118c354b8a10a84304542a44130d58aac40243
    #[
  0x5e01678077829d853b033b0012820609088c38801f0d54840c001906ef8e2b884b84908832047e0ec98efc003e861f04c988518438806b1e320c51806b06190432028a828ab66484c30e8428518e5e6ea628,
  0x75818f06b812e016b4070111e0ccce66466634f53a3c57ace3d2599128e228ce288c5168a31708414211e7cf422388700984a3d661440140d1e4050a147ea521,
  0x16013808841602915580d0e7008202e824c01088a60506940146090820a1050828404e90b002a29415900c8e9c1620878212308197109d47622,
  0x1640b602a011044896060d0c90a5451a09d049023410418d14d026800838d19404d42454bd05a966801a8a810e8488454904503ce7620,
  0x28070422efd228070422efbe0610,
  0x2100c404c002281031c8621850c800604684851c28adc17893709bb01470a42b05c940802a04740800e44683a0582f0761d,
  0x421238c8516de1091c6428b66160e,
  0xc0a001c0508b40c0a001c0508ae170e,
  0xa41a412919484a51526520d4c0a42534a906904a46521294549948353029094ce7614,
  0x303f115254b0ec214ec896ac0306cd15721150c016c5ccb59d14e5515,
  0x201b80185662d9018025070c2330a5841816630d4148a1891a1221430c6c60cd101d60aa406e73a043014844b10650a3e761e,
  0x1480a4252429014a0a40522291d480a4ea4952114b0a50520a909493496537a96149c7615,
  0x28801e1b6a5c28801e1b6a540610,
  0x6003003e07184f8f3041808c08602302180cc16c42307b104c0490417198012832827cc180cc3660130a8b11244761c,
  0xe82ba00e82b80708,
  0xe21d6a299c2d10184206a30740b3008f0acc8c384da00116b98d580e7a00a0317041dce2988b218e2c0a5029965b1a7842f8c4dbfec14c271acc4dd4711941f05e6a523,
  0x1484fc25618804e06a441e3440a8045ce3c1051c1160831a00a2c54ab030a120007040800805a003063834036e0518128208085a06dc7621,
  0x9002b009002a80708,
  0x901600802803096098028030c60281402700018c6d02501e71d208c10c428a9106915270c6a054004095908e20c218440545624,
  0x22065017822429840c0070094b1c0b5049806c47808201008801500891460e642085020c206aa9980d6781002431c102508824c03220c507447623,
  0x482e002a02d1630a7c00601614b810466a09501908ac26a6155c1084c20421a88b011c20030f1030218b260c40cd2a8853a39d0c3667621,
  0x1782f0002f81b01a77808f8a5f8d98022f8150047782f0045f8e17a84786478617cc2f908f81500b980647864780778647804795b005380ef0122f9817dc2f9ca620,
  0x1f006c036017097820c7460b5315804c198117045840c756685450828c10e28788382c4198307116863c90e0c02898c4cd0e0a934cde7621,
  0xcc002d4022000e20071081c402d600430c0b0077002200998045a92058088412c0082188441302c609e0c71083e451f2213d646612550216a085a1443803e430e25b04098228058713c38e2bc388eb625,
  0x103981d048f2e2f10989e0485941a84082e04a84e2614
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_4 : Infeasible signs 6 parity (traceBox 6 0x185aa94c2a3d4f2b6 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005536353434000330530075101023430710733401107570877777 0x8cc7798979898ccc99c79cc97bc5ca989cbbc7958cbbc779cc9bb99 0x1a30aecb299284962905c61870c5622953a991018229904a9d5e8055aa5d48aa1
    #[
  0x20610068a0b052c225a0c020610068a0b052c225a0a2616,
  0x378bb4c9e6378bb4c9ce0510,
  0x8f6ab68f6a9a0608,
  0x706700706520608,
  0x12c17a89eb138c125c0bd19c60b8cd12c2e308712096625ca97044b3096112d0970fb20b8c525f2aa3a111340b25e52e88258af41388c25b8bc39c59551aa521,
  0x4e060805c20ab4068084d81d40a92070809c01c2202057d850401f6019ec49aa5f1c443c10b2b42110810804461e5ce13ec71456033cc11541028ace19c2ea2126382081e5aa525,
  0x122840670a801228406708a0610,
  0x3401a29b04d80dc46e03704d80dc16e544006826ce3681b04d846c3361b714dd23401a69b01b9f1001a0b7c8dd2761c,
  0x4999825d5800277c0a6984117560219210c933202ce0c02bfa80409f005d5838a524003968783c009fdd00823e4909df2035da185d58411f3455d58823d081d6e34303240509df040ac43c7da833fba010396803b3c15994a182b10bd59f04f423c946b6286bb034602bf1625,
  0x2020483009400060b055a08441a3185087c302613,
  0x40004100400041105f905b8170c,
  0xe50850e5084e0608,
  0xe82ba00e82b80708,
  0x9002b009002a80708
]
    (by decide +kernel) (by decide +kernel)

theorem part_5 : Infeasible signs 6 parity (traceBox 5 0x2a652cb694fab6 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534353434000330530075101023430110737401107530077777 0x8cc7798975898ccc99c79cc97bc5ca989cb5c7998cb5c779cc9bb99 0x284cb9522240a3d859e57a711aa99346148965c6516e9245e4072cd18b7d47ad7142032a908ab55082596011aabb
    #[
  0x10040038641423f9077802f425cc23e8a094609424dc0db40800020087884178a70d219842e443ace01c40c0a0a4a028a200e200e201e6c00a70024d2178820141e4a5b007d40084a26ea3ac429b001c8203cb529,
  0x13800d000d010678b38033802d012d002678467826784678b381ed0006782d008678e67e33813380867926791380ad00a678e678e67fea61b,
  0xbc412531015002403009900790881406a33e3001c15e00904c8ed82220a1b9804b856c2870260280b00080080148cf6c40e107627620,
  0xde012f92d00005071c019a803d8097974b82979a380454065f0aec06f182de02051a19011edabc0c9d0205000b08fd00e91a5f042728ec0ea5885986320c46060b56a621,
  0x14028130e611400c1316605a0b563026086128c184a10d4988a0cd068398733661cc0343364561b,
  0x7a17a07a1780608,
  0x47022300350ae7826a8c23010b8a118e8e8411807c8a118035050b8211842304470ed6011d06470047028eae470e4700470c471ff3807c8f9a00118611830b96350b410623068e8a6a9e8e9ed65ea627,
  0x29008001c0b62870148a1c80e31005884e4a7221009888602402900481040e300071cc0c408303522148480f20698548001c3201b118c5e7622,
  0x17a0069007a8669055f804e91b7801a0b8b8a2282ff054e0c1a0669022b8b450e110ae4f2088608887a887a822286348e8c8a1a0722068caeca04e48008a2db8608c6a621,
  0x2c461a2c290094230460030b5c862060a9062cb5c8c70c48c4cc5ec442f0f8c30cc5e30a2c42d0c466209442f6751e,
  0x2d84b6e04c0a890b03026a8a07540f023cc490841e420f04168e350479e862d02d9c074f3844720e07403cc616965b4c814c3cc007521e485b4a445e16be2d9eb520,
  0x17a01d61d44cb3188412f423d443815322012278527a88475414291ce4261c212f480f10141ae1127a811c64cbde117ae616de2394c22826166449910280851c16e0a523,
  0x1000f81c1004280022c07048108a270c,
  0x3002d80017b85f042053bcbe08610a8be417c45f88ef097e547ca17802f197e947ce17df9012a0517c447902f117e7540d2019b07b005780e77dc2f30be747e0a522,
  0x16008415a04e00a10e28143048408a11684210cb040a0a28196048440a06581214ee03160c580a1225801600b0438145820a84771d,
  0x1ebe02775b05b5388121510485482f04125128444b82338a4b12e140d900c44b85056cc60e77080e742775b14f920461a760d902e56cd79869cc27c81912e04c34f6912e0e4f911a51288ce29313e44673bd482b64015b322f04c44bf3c1dd6d6411a39869cf1525,
  0x7c13401c04c060814054c4c21c02c41c8a8b2066121024d008acc6084746016c0e54233aa029c45d10e49402422d0e9561e68a0a223e7524,
  0x74510188e208302310406542ed0dcc31a30030ccca40499c30c0f110d4466403022045440deec69a841a200842de223e7520,
  0x6c26d03486c5804348a463426d0f8d2ce34034ac066c46d234a18e35c360a483586c26d852c5252ccc34a4d116751e,
  0x3043c1f110460040082911486c65081c210010e1087000c40062841107c6f3218800048e5e65d6108125512e90eaad04707b2e7522,
  0x1740403c10843a20046c80112680224d008135f0aefca126c0811170042aa0009b00219304732608ec98215360410ba0041f00003e000a1e861a8b08b07bf864d80008b806bff0d83260943640546c80341e0cf32608e9b02146c8168d90039b020f1622
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_6 : Infeasible signs 6 parity (traceBox 5 0x2a752cb694fab6 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534353434000330530075101023430170737401107530077777 0x8cc7798975898ccc99c79cc97bc5ca989cbbc7998cb5c779cc9bb99 0xc982ad5cb156a8f54a16ba648a85120542b74f1c542b2d47ab134614796284947aa158ea6451051e28728f1828428f42aab56e86080954a1500a3d50b25
    #[
  0x183300608514a5e4161ac1d8a9452d6c0582b006085058194b600c598a9452d65617,
  0x20018876c3300900c8024022041000802403848201080a404521100038ec6b4033101c86e4340b314188e4070e120014e6761e,
  0x4221915844020d2e800146308980b0282446cd20b0c96c0008309e0b0282446361c,
  0x1c717a01c7178e0708,
  0x8c8d6a4468c844718c45e8c04488c28ca45b19a8eba80448d448e519044e47118e45a4488d644445e751b,
  0x1781781781780608,
  0x5c707a05c7079e0708,
  0x500a8420294234a0ca48818cdced0090cdc419a448308188812182adaaab9c04c0146b8458839a6ca54a84f28e0ce1c832c30865620465e7525,
  0xd81088ba46101c41c474ed44604592b80282602780b2604270a41ac5ec40c406424c81c81daa9670084c95e1ca5d241621a82a7522,
  0x1e6c6a84f380b61e30079d0b685aa21e610f0cb69f18387805b4279843c144832daaf39879c22220f11210c5a5b1612dbe6a1079303a00f04e42cd420f223cf6a522,
  0x1011e21315285600aa00f0c91058118206200026053c38b008831c116152202049430f70018184ec05e59c104842c84881228580c83129a13d0967624,
  0x590164805900de853802b214b20ab20059065902591e591f0b802c030b802c005924b206b20a590a5932de882c0c59410b810b9e85805906de8d0baeb236a61f,
  0x1170025c02104634025c0048a2104094225c02a423d52b882718621128dd4210409422108210c21083d4433d60e00048425d646de12c2b3d6421a5048506c550e12c8420cc68633d612e06364b526,
  0x1258620169020b4984ba4709c93a022930035a00c768a152586508778302d2000b493db2a6021de41a24982278308e1ca4043b826b40165ff50c92c2da8ecc113c1800b490db84a309e0c217fd00959654169279da28769d704c2be213c1b010ef0f2d28051623,
  0x1450070808084a404e4028d846a00230897035e9314803001af1ad40e060e708a2c8473824d028d881f821356a083b58c330866a5a9009a06a422060e330e3c8673e6a621,
  0x1e007004a0260918498a380870c1140841a2b715512bc04008e09a0c8c6281800c0c7381421a309c082934c38c0c002d8f3a28508e6c7621,
  0x7060ce4021c080ad4e0c0d481f6804c42e440c718cf806287021d650e602b4d28250c503198f5041a40e2e661a4024367520,
  0x4094c34c586a48416148b8a694408380e049c275a3a0a48442f67182346645248aa638e40824178a252788b1c5981561e47521,
  0x22042029c4c00190434a3e7ad00204201101080840ea43102040e001801368043168c6c42409b0cd983435a20d3468e3405a59608b5e7621,
  0xa40788f54cc47843c2250104255744a59740786500bb451c24411879024cba88c824a2608c67947b2a42a4e8c624e751f,
  0x8bf21267c804c320261f7087c660057104724b02a7f110638401def024cf90b102108ec5c18255005a308e95481c8bf23911ac01cc4041d8b1866a0288f0c237fad7a24d096bde38d9b050a1b227ad82ca4d4514fe054e87164dbf0d30c818ec5801fe0d51623,
  0xd000318274014d0cd0061002f982420095827400531442004206d80685045306851abf06f98610045b02638c95d71286420d660a6380211642131b0e530e420ee0955568a622,
  0xa6063c434c07088091906324439088c1106054c42b41d506c6a751471c002510820358e608830780c301ae9c01de020e641c20f08b42d80c12c83e0d186c0878746c39025c00c101b6a527,
  0x6401704e00601b861c01b08706622921c402441382811c0887831a1b3096161e3600910ca84d00221824550a5430ca87103067430213c2d3467623,
  0x6c11001b09b020816610f00c04b818a20818d827c20491f1c9076434620c357001404b12518e870082b19f1d286d83281823c2c67620,
  0x1ea8016030b80d902c30810068012800a8b01488c10101002ac840a849c14100010000a8a7a8269849b871c02160a0ac7f004ac860506a18c379b3804590437a29b8e699f168631d6a624
]
    (by decide +kernel) (by decide +kernel)

theorem part_7 : Infeasible signs 6 parity (traceBox 5 0x2d652eb694fab6 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534353434000330530075101023430110737401707530077777 0x8cc7798975858ccc99c79cc97bc5ca989cbbc7998cbbc779cc9bb99 0x203ca3ce2c53461659628b8d66ae72441478e18b8d548a10aa430451e08028f5cec556faa1
    #[
  0x3426ec50418834ca56347100a4c6c26cb12310cc041a79c0dc06c4186a4d10e35348637234e188184a6037c751d,
  0x1803108074100309c46114b3087a6110ef21801101a7318409b4216982228553386843000bd84a020205521,
  0xd4a4c09c00c23044c420844510cb862841861864c61864449c97423ca94268005b3fcb0244d34c4e04fc54e0ceca33fa7520,
  0x2c8459007641da00ec25908b214a456802edd5db00ec6680547125210ec4681e3b00b2f4a411d8b649ec90076076e0d01ced28ece3b4e3b1cb2896401db8a521,
  0x54a2465437c2082d41248bce140fc330654a646c8e5460863043c208a7ca7063140800800be7ca300c8e3c048c4903c070027664849454815c0b67527,
  0x581836452800105550d9c128005710f3149843d819806970cf6b5c060d8f3840e860780188c60106803cc625280a18154028d6090bf184c1398926050f794012d0aaad4747983302b6a527,
  0x17501488b27824b8cfe819c829a8410901402710a9886c086a30e9c04c400520c7f000d8ccc840df0768246061404c202b49e7106b99e1292ce0212844485000e6a0829042acea623,
  0x600106208d018012b0a8803806e305199820000642f0d604dc41218221788186121afb0086081460251ca04007042890c0223877e10f31fde7623,
  0xcd010902490809830c883f00d882c98253144c80cb8322829e805814df843b88491e6a888704580888940300030e0104011e03070b095810228336823d9e59822b0a1f870932f2000d0cf202035aa627,
  0x85002e835998a0811e80a482658acc082e81710281000b803686659e5e1edb84ac88275f690c658e17007180ef80a49e13014d80e392369e9c820f0207801708e38eebdea622,
  0x2a009480ff013f023888c68cb100230a468f2a02311aa30423000d806a04a3064d8778005c02d48254901c02e3186316949e948d71004d8f460c78362a26db885c0c31163fcea623,
  0x101631c510600c601c6384018208035841000000a880404609001885242610651e40801b804004195484c584614030c70ce5624,
  0x8181de0402304146d1d072c40106d2370f051890714871008020ca346ece0d99bb62e65438778051f6c0883ad06d0c1b28453670b042452228a72b580d8cd60882006dca524,
  0x4501e531148568c2211a005f6b4547158915022abf2ca67cd5a20889796d5a90440a2a8bed62219e5e19e268284545e52a2a34556a51c,
  0x90004e0105f041786540905e182f04a81a9c0d11e485f08c0023bc023e182f348f8e3bc911e2b6000f01c600011e011f185f8c23d305e285f15981f2c42300082f288fdeb620,
  0x14028128255743141282a5340e8628055b43e822805725610,
  0x1781781781780608
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_8 : Infeasible signs 6 parity (traceBox 5 0x2d752eb694fab6 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534353474000330530075101023430110737401707530077777 0x8cc7798975898ccc99c79cc97bc5ca989cbbc7998cbbc779cc9bb99 0x80f1c51e6965b593059a1942498553ac71441478e18a9d668a10a3c32cb080950805cea6548abb
    #[
  0x16584f422ee9778a800c5e305c062ca820c5e0bcc21a8eb9921d016214fc8801d2c021033f0409a023042a84528d505926a18009e00384fc591af03c4cd310c8384262f6a524,
  0x144c28e6812c0ec8554a806809561242892c268aec8104d5028480c81e9521063cc10055e284c16286106114298ee6c022b27521,
  0x7a17a07a1780608,
  0x1b0002f865f82c0088f84c0005f80f00a5f9cf004c0062f82c00a5f8e8f82f004c0088f842f88c0602f81e09a5f80c01a2f89800e8fa65f9e5f8c2f922f942fa6a620,
  0x12c42c09f015867c2180212cf826ca361bf049046cc5228104c0ee022020810f8260e429a3082861c6348529070e0416483658a0e7620,
  0x16829a01682780708,
  0x638c5291401f7007eca708d951950138404d004d2bf6320881a20301c1a03a02d510e13aa4212484825d562e504642940849505a15f221a00b7714abac081a1e03a0a85036ea525,
  0x98d04c7001c11803cabceb843867c43c68c80844ce1023841c2b14888304952a0e6eac026042544c295c50c2165570c850e6c40622fa7524,
  0xdc68021908602a843250c1d88aa820c39408a028c412117110045c11609e0c412dd84c11004d83f0e0a78d0410000b3c1d01c4860c4220822015e7624,
  0x3db0f9e3d40f1c0708,
  0x15f011019c00579413152e2440292044d141c152c661130c79d2526ceea1ebe10264440f42389bc52e622103a0c6160e827516610d86584c11d0044089b48c3026fca523,
  0x129016412500a30e2d02c8a28c41d81f2023486be65904de390a7a5445185a011bc78f08d03858790a3660c1620b9790a03f1c85bcaa0ae6833c81984768d1cf9856a523,
  0x11848e6d408c28c844561044c4464484444728dc8f119044e4448d8d4c8ced4044cd4e45e4408de4448d845c751d,
  0xd00b014400a0c70e9401401906f8aac77c1a51120c2480810e052804810e0b3089047581cc8e061023860a314184020c81408e05282b8f046a8385547625,
  0x2810a8c041ab08800861408548c82aeac92fa2613,
  0x20174c0f0ab8103b2587895a160e,
  0x13e01fc2d03034097e105068f816a30fe11d420f98ff2400a7a99f0909f1068768083f88bf03002500b15952a6a541c00845200a0ad5117c23a8dc07ad490fc60510b5235580aaca526
]
    (by decide +kernel) (by decide +kernel)

theorem part_9 : Infeasible signs 6 parity (traceBox 5 0x2b0558b6d4fab6 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534357434000330530075101023430110737401107530077777 0x8cc7798979898ccc99c79cc97bc5ca585cbbc7998cbbc779cc9bb99 0x2444a8501e38aed489a30a5cb29928b2d71b4f2441668e18295daa110af58d8608b74100542aa54ba8f
    #[
  0xc0480da460a00008d025800a22210500d800a62f3e00e3457830428506321360880268090210410151060c1746b43ce00582501801408a58b18081046367626,
  0x28490a69e07c28490a69e07c0610,
  0x448013402ac11190c6b8208c4806008f20358023c606a104710cf081ac030c28110c088a4ac008e30d70026843740016921c2c8696434711201ec205692948b1420962085694ed4f4c82889153b66b625,
  0xdc26c434a348a4634c34ca44355b8a35310a34aa5834edfea406db4866d6a426ce34aa606cc346367116366751d,
  0x1016212c2bd223423a1011cf843401008d26c04341081011c20834b02145048b4bc70234c3d9830c21451f3ed00122142011961e7620,
  0x283a15034004f50440d21d270b411005a33848b22c61378360142e0b9090cec1394e3407ab7c5e58afa5521,
  0x520a90a902a412833d05488a497a05234a1e50552094314e6f805229441f0148d287941ca6e7617,
  0x8e40648214152a152825b995c0a0072deb38096f0048b9c043689814a0048e422480b73a01f4dc052001132000124ac0c54a6ce0f6e085b80367100a403ea521,
  0x2b3b807a118a473401087a18cb7017a1180b71a44a2c010f420805158251602cb71a1b05180196e08c14604f42263d08c22dc651087b107a100a10f40239a005b8d08dfca307a0c51e84081e8408dfca314580656771ec1461428ae09e84560f41c11622,
  0x10f02830a9380c5068b8449830f02208249809c049389400555049395c40410105e06ac0a24829388181456526a865182c5023104100c519ad11bc4165e0e31023d226ecea622,
  0xe00580580586590580e010e10c30d50ca592e045885845922942862b68450c059885cb3e84a59c8542862b6751d,
  0x94801d800ec03053564803b471da08ed203b351a8251c22520c768a3b400ec0b40a81d844a411da10ed01290c3b400ec11db2c3b041d8c0ec79a00894f8b61d,
  0xe8848cc51e8307a0187800c0334018f43449180c041242c1d0956804f81186090d081808434115611a00cc3cc0c0209200ab11940230c40300030096f160c0118668c33cc3feb621,
  0x1e8048780288906a1af800a28e36110d818a22c1a870f8251621b2086c08288114411b21c878243e321e2af814bd806c800d811b214a28a1b0f06a58a20d45feb61e,
  0x16829a01682780708,
  0x15c4700385402c8e38038238870019039838e19ac835c4e8ce8490a5501b838398039e19a3843a418e38a3834361b6751f,
  0x73045206418220c220c88340730020c2312020d4104a7312f684730820d0310052044194628241bc418c20d041803102b4da419a104a10530704837820feb51f,
  0x442221b5188808c0460c609192440220237118a8c722235be316441b002334884452464a3088804436a4b5091d4761c,
  0x1781781781780608
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_10 : Infeasible signs 6 parity (traceBox 5 0x2b1558b6d4fab6 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534357434000330530075101027430110737401107530077777 0x8cc7798979898ccc99c79cc97bc5ca985cbbc7998cbbc779cc9bb99 0x284c911353532d0501e38d3d8e9a53260b2a952eb1ca1269e40733954e30529910aa5628608a3c10059a98573b0d
    #[
  0x5f00be20b4846c208e66380c7246c4168024153384fd01faa08c345b06c2365508c0119d4530460241533b569508e45a5ab480fd116802d0423ddb201682abf6a522,
  0xc08109e06b5a46805a2013424dd657ce970e888c3a46309852c00e9a13523082220604c052d69c08134c134226ea618e2440554488804916135c5540244461b6b520,
  0x8c743606009488183d1e049a3e064276363511,
  0x2012096062410421080d06a0d88682e2022e400d09a6100402d2d114448ee5616,
  0x2dc08d6004e285508aac140021a42097063e4508200ec104e820301240093b1c6f8209830b609be14b784240f0ea11be311aac7984082300c0c3a8e0d0f0b6393b0c970634801be1269007674b624,
  0x1b00b44e0200c3c6ac2408708c440046c225a7064542022c068370674a104c022480880de55eea4696c8601656014cf866461f046c7523,
  0x137019d00158e4900a30cce82ef942f04b90a4c02490e2306038300022586850691868902df802c1067043b8e8386b39f499c7b0057a495969b1273807388810ea88e2f0e57801bc495a6a625,
  0x180190a20322304071840470819a08096680ee23f1c085684ae28420786004301cd14c0a04f3e02440f820c323398000843c01610064fba7622,
  0xf02588aa80213e081f11580037c02e0015008c0040bc609e00cf040f8c07cc19e108f12088203c33e009a008b8087c01360883f300f9e880b03e308f1007cca80515e20af700faeb622,
  0x277a8150ad2ad29c002863871b002d7a00c6542c514105d78e586e18cb60e24f33a60ec8c4211125148f14b10ae5490531124cb405a53197875801e432b6d4a3195a8a4380f19c315f30020874008d425a53597afee24513a673c0891211694d633cb89f07fb1525,
  0x46008a36022249a46308f424621104400d482270821a8a8d0222a315192d406a39114894686106b50c88620834011288c4761e,
  0x784fc0888286280c8044c5c42ca448e802884445081053c86842829c20520981762d6e0645244489a80846060e4443152443440b6ac0ddc7525,
  0x90da8084948e0436081a050484aa0800a4da9c2613,
  0xde029e84940367843f0ebe041485b2101f80148254100a0434864986c91454040a03878a0a022a08c902be0a4988b3c049860a04699b5d0e34825f109411089c1489130a34843f062a1cb3b6a626,
  0x3608d001070483c0f90469c403200060c3166c3361900528b1021a21b33a8912f040ac0c32e7833c58904b9a1830ca8d0e922761f,
  0x1d00d00085341870c10484218008207a30c47038c05d00a4c3061c1134008308198159002014c2af1438c3c3529160508400418121102004124c4ab0959c7626,
  0xd8020a836c2684826a182868200886342820818416c1189d4fac549a9c73511e99424f2aa1bb2e9a0118160f1b1025cea9c6524,
  0x30000850ce820029c31c62c049000e68148e300e82392b420d68c20004651ca40a0000e224658079028ca923da70e48e004e8878a584420cfa7526,
  0x16c058185109872c08002d1c88e9831a4a70d2165423a22e1c700143118870861a7806431805090944163a50031024042510240865850ab070c6847624,
  0x7e017c005065f0cfd232402a0192067b695071500149014387e79ec387815200a814a12c9013d592662a123f087e78fc43f40de256711a6834c8be34693b2490a40c91054a17c42a3aa527,
  0x68078006006042c05a08e1e0046825a00220a8218604306055002c60420a04000dcc2a50520d186920e10529f82b4d566a31d70ed822012a0606e7624
]
    (by decide +kernel) (by decide +kernel)

theorem part_11 : Infeasible signs 6 parity (traceBox 5 0x2cc55ab6d4fab6 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534357434000330530075101023470110737401107530077777 0x8cc7798979898ccc59c79cc97bc5ca989cbbc7998cbbc779cc9bb99 0x182c514cadf244072bd65eac460a6362032e752e10129700b8d58a91
    #[
  0x58018804df199e213cbf8803f481e423c00784ff095e31fda5f9d8012c012fcb30040f13407a8061f907f10dfe07c1c81160699e243ca67845f487e317e8e008cf59fec3bfca525,
  0x1a00670220644e05ee9467093660cc49bb16c3936119ca6780671c1027505a032d84207619d11e09373a6f333ce4ddc67019e219c6198067519ec26fca520,
  0xd603730c233a720c1003f107e4180127004e009c59d671988148805240023dc5ac0429398c2d010b1fe9d128a31e1233105a402eb27067ba80b2334705c84e08de8076249f6a525,
  0x2288308000865346780910620c410830803ac240230821004ba03008004301001c4394060481c7c0421ae8002180a69e5623,
  0x14a007c84440a7080b10424040b800b8cc50c88821780c904e19d3204888e3c0488887c801b8ce596a908e9868088808ab921058450020b8acd1a0b8b72c0bd04400017944420200e078c889ea626,
  0x7a4026008d093421cc21981a82ad015d44da8d75323620640c10527611a4234e4684b3052017a4a0613b98181e46c06d09c2391a5130e4d148d1934139fce12934d91a3539ea525,
  0x46424901000878121837b94ab09d06c3cc9894f42a1a80c043d2aad089225588868baf98f4433cc61c0e8135813a024f245529b81248a98a0ab1341b1e88d00900c01661e9ea525,
  0x281b801601617100ae01b0420e3831609b08a843d74623504f802024030414d902d616426185801ca0e29f1590280538b9410c843c41e31f240427624,
  0x674e40266483c7d01f3c160c,
  0xc42c56c40c402c82d92a660e948f9460e60e6022c8f92304f9894493660e60ec5e9082c461729663e751b,
  0x14013023823009a0518614114239084062810e88b0c00e6c2a20bd0970f4cb1c189052080c20031d3d1822c0121b20c70ea85082a00489e00e021bd090ee7626,
  0xad02408286045806470ca6039a08350c2f08448037067fab62822b00b602d58a05824184b022630a17827b0d07147406d60046821f0000862896ca97ba02c592238a12a5148e008cb6d29282a626,
  0x938197011f01b651a80ca146f091a13f49e09a1d0b3204d4041acb1790624419618c5c804c1279819311d120ed165a41fd0725462a5ced9143248901237aa521
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_12 : Infeasible signs 6 parity (traceBox 5 0x2cd55ab6d4fab6 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534357434000730530075101023470110737401107530077777 0x8cc7798979898ccc99c79cc97bc5ca989cbbc7998cbbc779cc9bb99 0xf9e2b174e153ae76cb15a324a2c147ae58a3d52c752ea132a95c691128f456d4d01e6d670d2cb305985abb54250928f20b2c70c148e5a1aa110195084040171b53692a5d54a99
    #[
  0x6e005018840825610a0238a9841a21b11c808103068505b830853610a042e5342240c200284147046b935ca02832a5ab1884e761f,
  0x378210018039041847c20c2a6045046c40c283288043821462102106e560528100600041062a21380c349406a01c81464cb602f094567621,
  0x4610580a408c13510b908c51608b005848c12238541482ec1521401c8868f30a19d1458abc0761230c8828cf2e2851058414022185488ce7622,
  0x123a81a0700000852110249a0561880cb880063426080142382c0a2640d8a4129924202e0c8422a624620,
  0x51e802014ed054e2009778080d3d46d1e8027c460f,
  0x1d0a8c00e10e00f04e804a03f04200241464911940644b2c41905f82fc298084141041c32753700d886470439b2540059f5a20e3c4ce7621,
  0x704101200360d4005025a04201208b821428c00a805814440d0808ee8a180ba04380e475393411a021861230e1ca82b650c3b41cbce7621,
  0x24c122e20c420b4831b840e451170083046acc1ca103011a30828c212608c4043100418222e200fc4498020c43fa000f0851806ec3608319a10518452010603041083906310758440d50420f8b624,
  0x138026784f2848a802210f28845048a82678a45068a8a45128a9422033803a014d00e6782ad4c220045006780ad0a678cad064504d008ad08d0068a8a4526d012d06aa621,
  0x31000810421810b00f801414c207157801073208224786d827a08914492ec03e81500282ba74404c18f923c35a18d14a9ac0b0a43b4864e7622,
  0x1781781781780608,
  0x6ea1084859121a08c206ac0be048950ce0a240138ad0284e82e0e2314170b3a115c4e48049181223fc409b46e00dc61bae7f823c1ad6750846e881d5c7e37e167fc8d0232191bbaa526,
  0x7a44f49433222e09441b01c6808be33ac49880ae0078720848f8856394a4208505844519e831c446404100056841422b0822584535740411c1932500c24298acf4793929252f8996e6044008baa529,
  0x2818f009822c30612405100000a20c014706401260360098a24d1450905402bc256203d458a140321aa0a80418b440b7066022d112406592ce7623,
  0x1d862c234088107023802212900403cc22818504a022c1581853d184805101880a30620311935430968c322988282885027c62f0d4c67621,
  0x80200ff01a00027c017e00df3c1f82500230049802c1f840fcc07e12a004b014600707e1980907f825800400005f10a02a600138069c03cc0000fc1340081f58c046b61f,
  0xb40691806082b4029880eb8aad02f9987c807582b41ab4063e00450a7c8931009882eb820d8c531e45471c00a6006e80b414370a9f1e300237067c8b009ef984a678a621,
  0x16800000e09514d8434216008015894023200102606240980151d60248906207006865400618d0c9903f37c3260cc9c4013239f04587152208230c74e7625,
  0x1140a5c8087b0c48006b0437421800007041200178510524569272400ba182328278e3da71b2116a008602100a414405d08278444c12f249050c5e1e1ec244e213008860846810800aa30c034eb624,
  0xec0220232410ad44522020889080f1c3cc09192ec298085c14806813a097008955445230e05792bc340d23208d6761c,
  0x914087320bc8c3a0415a39b304398015871d028901039840e473da1039256b04b5812f3685608d980d2850e6313f09308815860e609221c9f8a74071209122047464b61f,
  0x1b50d3822ec87cc01f707c14e045d8ebb00bb38f881f061e94f959f2f5d94f98176087caab84f9acf90aec33e423e1df338f8a2e807cacf91b68b1f3ea520,
  0xa43522a91d482a4b2802920a0aa425232918a1250f522d22293748d526be14a0ea52282940d4e47618,
  0x3786344240cb19180840185813ce040c10c2011690400766407309c25821651440a0ac8326403087950c02819d1cd803024a945118a67621,
  0xdd029503450006064080d004c984af8352087482200a6e085416c9851e04540213127b04ea0e6e0481825adc67806e0a4d90880467860c8e13038606540a130772a467988edea623,
  0x81804c3882602020200c8920863b022290460a089798120396403808ca020a28843a5e461c,
  0x143200d10da5958a817a1182562a09e846481cb420396a00e5b0856283bb3d424efc025d580839701204fc147ce643243049df80426b8d7a1184c1df2ce5c609cb8c8039680562a0447cc0872e0f60ef84f4231056283b5da830396d71620,
  0x186c3e232280038210686032009c170585c462710,
  0xe04c007031c08e047082c030110383084c33e1c10870c6003421c08f887c7aa53731a80256021d01530c7005608e1072010d021c1915bc7622,
  0xa42382384c0294c38048a38e94084468874e6801d28440c21c494868f786fcc5961c8e26a40284f140c238e1da1cc0d2f362a05881d24967525,
  0x1e829b83b504da907c80bb001f02da04f986bb0f188976865d869b94f98f19083e085d84da021f02bb0c1e8a9c241e921f049b841f0a3e0c1f163e041e9e1f0e5d0eda943e605d86a624,
  0x25820802418d0c080803860090610094a3e00408708a8336b63117001c30a1510d10cbd40880f040804810a1814872810d82001240081c3031a00d2867625
]
    (by decide +kernel) (by decide +kernel)

theorem part_13 : Infeasible signs 6 parity (traceBox 4 0x578b116d2b7 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534353434000330530075107023430110733401107530077777 0x8cc7798975898ccc99c75cc95bcbca989cbbc7998cbbc779cc9bb99 0xf9e3a59ab7dc36562d120b260ac517ae58a7d52dd50a3d32444a4547a97532d6501e51e70d2973093d4f9628a5d17922039668c14a84406562b2d53a9f0809478048686d6bac7
    #[
  0x10547084822a8e1096ffe160c,
  0x1b0e36061b1aa2c051406c8a43c036106c821b062892514e517a288836046c821b0a5ece43c2360487861b046c8702161b1a87aa95401b1c5ed61b0e6c9e1b16b520,
  0x14ed105e30cc260846d4a1e33a0e1391a53b42129cf1304881e56430c035161531d09584ea7816551f,
  0x21c028003f403f4039147d0a4a06048ab7c2c4422e48454e54c03dd229863a80158a06020f4013c81582506c0f403a8c834273ca454e26820a923f46f8f2346b03de1b9e060a1bb2b524,
  0x28803300b580b200288a330a74826d823d80440006860a0b5a80369c1e83270d0484a8084400558d1580e20c6688749e4082d1009d8d0482479aae967e8750327eab505a33027b1ea624,
  0x40008ea011000508e822825604d25c805805e1020ca848c518339080884077e00a19588a4f560810020c907423813f45ee4e0282c000bc7622,
  0x6203d0c62c9423020c1c6092869411810600943489183a500f863009808614603165bd2c646f40622b1a0c1e761b,
  0x12702430032027e064b888f00b10a54137b800800320632020812650d620ed280b98c3a80540cdb000802a89c2190ca070582869221871610430dae04219e21b98c80b17ca622,
  0x70c4070237d25c4a418e1802ac826d4a2e000c10784c720e2a40574c72003c840986773454c015c46f8267121a866d42355b004e025408441ab2b3de195e15c4194e2e101a96b523,
  0xcd004619aa0354223090b3140742cbc700a004986784c73a0a030b001190351a3a011c7280e2c36173b7a7a0848e950b36d5942d008b3587965f2c9ea520,
  0xc38e20a85981482ba0ce032470cb1c09d08c8274b0639204c8a653c91030d2571c08604724180385ab1ce0e761b,
  0xa48a4548ea40a60536f84a44a56a40a4d4aaf4651aa5ea6e516f96a5ea66fa650e7516,
  0xc02208e0e10884458e6c22c879278150cd40e8c64104c08e7880987c839209a2000811db704306086e0a2fed1c1de4800860b47522,
  0x2201b300d1103e099028480801182356882808174c46f445a8080a801a266ecfbf08700ae423644b914407c4792c079b4c1f19e37990c68a01f79e223c78a521,
  0x22e056004994302060283487280620d224730431062e58c43771abc80b4012657f40620d9a1a0c220da72bd1718c497b1f0f3c621969b7b0c72a21e9a2ef3956a522,
  0x13c21404006c0842e0840414284a6d06c180e84a86040e14e9c084c9d029e1461529c2c901444022a18006fa85e2be6c64167521,
  0x1280520b008d02e42082110538a4484a01c10d046963208610511100643230050e540227033528504722c3b0c5160cb44317310567620,
  0x5301f388530e9182290853103e0338002901231a9182290e290a5300d000530e2906678576989182149f3802a61ea612a6027c8253174d08a6554d1e53087cbca620,
  0x17c644808208268244268250250e20378368e08a2a088044e14a20150438e38268209e29ed82fc45150966461582a49c85ec1e01e47523,
  0x701018c0108300e08c1380210438c1502a348090e304208610468042142a94129a1086424f6c6118623cf3c65620,
  0xfe0412360c0730d222b06460c90a958f00d809a8c549c6c10d8c67064212bf33c88730c36389d2016a08c2e008b5536950f3279055311fc354cc18404812ef32a4ea523,
  0x18a020c020c8418948020c46280418d8a241a583428310830882f20ccc5031429062730d06a2917082e418e831a4f441a720d6e66d8a3083c3136a51f,
  0xd980cb02d982398039820e02740a5688cb085686cb028282651cd98e74015c8a9f816b0e6501c20cbc9056a02b08ae1e568ccb08cb06ae0e0e0e82be654439a8480ea621,
  0x1002025018e01e103888c0321a31258a0007603e04a0b346042100800c782060a81020d608a64921821254a061001208e84705383891b87622,
  0x20161c1e20261d140808,
  0x7cc00f522e8a0f84abc23e528c400f807ce24e060f906d000f426d481f0c5d802ef44e021f022e820f443e482ecb09982e841f2c2e800f969c1e4dd6abe65d822e922edeb522,
  0x2020212021a021a02120202026a030a0810,
  0x2c908230008c008c4a1724118a620154c08b20c118a08c23e671cf00c41a1181592002304471608c411c30230ce782a08d1640846001188500008c34764c11b72686046406a9cc40eb622,
  0x880096221892d0e047c4a16c000300811e0bc1076481b08c280794a0e4085f064c844e011b81803281d9441011906a1a04049ab00805650110426820dc100e682b1d600c0bc1114282f00ecdeb624,
  0x91840e12ae860e0074002b02958f360263883a04aeac85012b8a1201660f23005f8c808d4a8053060e0ace08d602270a358f8b8233840e0442043388f9ae120159aca44031840e36a624,
  0x7cc83e04f960f802ec29b9e320be7b0f425d0138036a53e409b9df302ecd1f121e96320be6d8c829b80bb39764daa21ed4bb3e5661f0c1e84f9a87d10f4ea521,
  0x4020034820523b00008e000381e9e209341eaf8789c8e3614
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_14 : Infeasible signs 6 parity (traceBox 5 0x24e57ab116d2b7 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534353434000330530077107023430110733401107530077777 0x8cc7798975898cc499c75cc97bcbca989cbbc7998cbbc779cc9bb99 0x4882a11c31508a10a85548608a84100542a9d4ca9f
    #[
  0x244083ad009869407c4c400f809c04201f1830c8063a016186801801c1862058078e2ef9104c043c42c08f0ec852080c21a9ce804430c0a13cbbe7624,
  0x9028c00e011008042011808a0c3804ca0201135b089806a060187000867401a00406016360951d51050e4a01b01b92283203ac093b098c58610205d07625,
  0x581042a800b06e80824c900482802180202928c9401c313048861021c0a0e1184247d015810210244826820c118083220160461e383222021c9a47624,
  0x5401028484d05862c408a9627809810c61847ce1401c0780e849482c81dc5820ba8403c0a5a78f0c518a28858439a292a8096852a40c9167525,
  0x8844e50044644108ca8450220091014608020e500b4e202d8844ad8044009c93e9c22ccc0ca8579a5ec44e090500b4b2f292a7522,
  0x160050284114505145024044251b1cb009c086705010833c22c085150885933641030502e01b43101850ef827068a285068487c10a2c2de7622,
  0xf019063c64c02a00106780544b2049806ce0431e0190c18026082110041044c219188c4984262041760544702913441028867e018148de7622,
  0x6401c0740300d80656c4c34a0d080c702e409c1956404b8050806a154a507d40820c32424dad4e44451c1124843d274058c44c7cc0b62187525,
  0x4020005011c005c009c00620450170e,
  0x1c28b01c9a4126800824d23a00cac220b0192584011504dc2c820183618
]
    (by decide +kernel) (by decide +kernel)

theorem part_15 : Infeasible signs 6 parity (traceBox 5 0x24f57ab116d2b7 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534353434006330530077107023430110733401107530077777 0x8cc7798975898ccc99c75cc97bcbca989cbbc7998cbbc779cc9bb99 0xd9a29f64c14faa15cb158aa50a854faa94c9150a240a854fb0d3c7158a9934614f9628ac56faad2441718e18a7c50853ea8430453e08029f542a5d6faa7
    #[
  0x92000480011202029a9d0086048c008e0c3e96869654101e3e261a,
  0xa8b040b30508a444480140508a5120a1c80108cf042808801b00a8d3409d1489044e66148118044400418b0ca0e5c77f7944c12e7620,
  0xa47290948ea55a41522fe00a465242935482a45531a90d496a6752129814ae7613,
  0x6230236466030804c107210148011827858c2780838820615c2e3617,
  0x7897448c42c90409cc8c404648868420a542348600cc234840040210654088088afc22dabbec5ea643806ae5541109debbe7521,
  0x3513401036c4f029c450818c10120305a19c6c410864c34078c10e34236c04c80eb84348d601001005c148521811665e40612606e7523,
  0x14012017c27a210283884027a20734a004006a7390230c8077201015282c4d4aa8704e0e60730398290201cf2810b80e2e761e,
  0x38121811931a10310f8cf00780860df82186063060119c3405400d1430e3551a4fc0af8e0c43ed8a1cc16c421a00d2ce5e761e,
  0x1c001c001c019a0808,
  0x13c244020c444304f402022120c40c244c30068b7428cc30e9c48d855c8c86b4d4830a44844644030c44eb3678444621175efbe7522,
  0x5215daa7cc0d0114c58a435312f9c2ed014c168027c8df308a443e40a635a008a4514af76894c20a4268062901a0b8a47299f230c525b40f3e7ea51f,
  0x3b090b903b0c76809482768a3b0494803b063b0e76823b02590a7691290129027688768c76812900769aed82edbbdb841d863b00b204ed881d8eb21c59103b061d9eb21676dea623,
  0x6c43098010c810ceac00a9c035041500040e10c27d408c000a8c1d8c6802d68c2a480c84a14037020c9843dc1dbe040810c210c6084604007f4e0c8e32e621d60c86481665de590e4c4210eab526,
  0xd0045c00e6150c4169e2b03f8050c00b085c488803980c4991501cc59c02f2942d285a25684d03189185aa5c42e7778611cc11714ad442d085bb6256168f57885a50b6ea524,
  0x2003022067416628b042018521a0811ca82b402401b3b48c1410608910c817cd122051d38ca4b063980cd864921a0322c7004a22ec12191967623,
  0x3b082842810442f0d5046451409000500403644bb05798081863851c990781321a105c04bc70441327c8c08004d160814a203ca585201347622,
  0xf08c215ac1c1800d4b8220a82a0ac08250260bdc83b4d90208849094b047f3900835e04b06f47dfe5520,
  0xd402c0a443400d4c0674479e84ae8258068125d68015e7825e0d84caf48e2000cc70e45050c1de30e5c064438415046824416e7522,
  0xbb000f803e61976049b8a1f026580176089b966d000f8187c083e001f071f2283d2195965d8207c027002321a0f812ec11b4583e066d4707a00f9681ea62ec717440f9281f56b621,
  0x1308bc10b694a241080e4b30225cbde94024224a244270493f05a5895e27ebc4258bee4ae7518,
  0xf00f041421e35001b86140ae08f00a8c605ba5051db8ea022421200f000840aa258890e488624a108c023cf4200840288600627a12412a7622,
  0x800e00c01852850828114254245009c74201b0279c840584100c2804034e8160852e40142221416006c92c21b2028c58b585968c5167621,
  0xd5a45ad5a4560608,
  0x96a06a96a05e0608,
  0x480980c00e9000e0320200630a5408b0020a2c4700880520c20728103040850000029e01408e8e2eb170de9c980c640e18a9a2dd3418e2084c7623,
  0x2508308485ac14f3e900c042008510a84346322b008e8410b2e010018820c81020908bac6c3663860a088340281213d704086312949c6867622,
  0x1014814805003c210e104b84240110f9210aa42640cc0e0c3cf200e0012011078e26c3c6a548c8bba2447a03c26448d026e12e7522,
  0x4c2682b010d944083002419c168001c0b0002000042298118033025849f85a0844999388300a7941100108249ab0065622
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_16 : Infeasible signs 6 parity (traceBox 4 0x51cb156d2b7 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534353434000330570075107023430110733401107530077777 0x8cc7798975898ccc99c79cc97bcbca989cbbc7998cbbc775cc9bb99 0x2e58a855285769950ae3249150a240ac491e542a5d4c9238a84d29155aa7cc1253e58929f28494fa9755240729f18294f880cb5d4ba990808029953eb8d50abd
    #[
  0x2c8176c27694b202523b24564b28e00ec059081de03b187621d80948164059210ec67688ed78ecc76e2edb5db79da01dbe590164125230ec05904eda34040ef2a522,
  0x3508d52164335419a0b34642e01a80b275f30046247448e802305920474ac40988791cc6b223504d521f23354564891d616401abc1185643b116477ca520,
  0x100203e0bc448290040882c8090240894102200408a4e00cba4712,
  0xc05990282802d450192c02841043caa84560810d4254cd502a6a8e8102808043c010a55629094010e56a55028855a8082bc7521,
  0x700dc0ba040009b064c1c405642050e1c02100b40b204dc12f0a1419414140950024307001c08d0c4c0142218486206005f0a3438d217c018ba7721,
  0x4998518843a0c80810a60000a0e1e0a1a203608322615,
  0x5012809403e81a405213e05483a402825403482f44520e919483a41523a955482501281d40ea08f8052054b6671b,
  0x120a467c2f98508a0302632500a348090a508b6b0063c500b31402ea5614,
  0xe300e3027104e3027104aa023884e3058d003896388038811b831b84e3107106aa187124aa047112389438a838811b9ae321c600e30a38aeaa7ea61d,
  0x7c07c07c07a0608,
  0x1e80a03982a01998a10f06a0348d98d49f980a00a5af1f484f05984a0ca16488a0d480481f05494a0ef00a5cf1e661e,
  0x3904d00e416000318414d494631100d0ab0b101cf01180440469911d6412c12201e046012c91039120d0045e101bd288de761e,
  0xf980d0034d002900d0005306532923007c827c8c5300a6082900f99453092300290853227c86f9a6531f2308f9805312d020d00e5301230a291e290aa652531ea620,
  0x308014017809d420fcf428bd20044313d0750072411c4670639305402ac06d019f910702ac5311eac04791862137ae3a07a1307e66fe10909760845113d0d1880d9028e0c72a525,
  0x21e10d405118a2043c2d9401a8ca23a8a043c06c00a218d885162d9017b028a21b02d9010f2b6421b19610435fcaa22894bdaca22365f1b00bd98a2b43c41b34a522,
  0xc801904027472c5f080ce64264060084224400c55c0c2883286ac24c034ac44300796a580a898a40a1c2a205842021b41002d23709b47524,
  0xde6da6de6d960608,
  0x190abc644aa45c08456456446158d42ec6ec274044b00e44ebf4148140140144164750444a425c616ebc41542e8bdc1567520,
  0x74aa90581045b000969802409803006569a0302240644583100248580b440800968cc4f03c2dca30058cb60b443f818030e5b43f47523,
  0x6106570027e0b37099b8e2b400a0199d08ce0aad40760081c18008838930382095186804088004410572073021e8d03878df04710a25c723884be01f9801cc20a0103f00211a0067034001c0c2834b625,
  0x1100b401100aa0708,
  0x8e80ba08e80ba0708,
  0x4001a056848014010d120056cd3402805804d41080171528694c2e104103942822a40d102044998029a1cd218404008abc556761f,
  0x80801208e0218000008200d00ba0710
]
    (by decide +kernel) (by decide +kernel)

theorem part_17 : Infeasible signs 6 parity (traceBox 5 0x29051eb156d2b7 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534353434000330570075107023430110733401107570077777 0x8cc7798975898ccc99c79cc97bcbca989cbbc7998cbbc759cc9bb99 0xd9a2a164a5d82e52eb199aa954a132cb61a9112e3407953a97532ac4e1a69260b29f57650910542a7c70c53e2950ab153220329f52eab420200aed6fa1d
    #[
  0x67319ea4dd8338f4010ce833c233b5030866133ca3398670ce0fd00ed013dd0866d40c3862138619e8b6023380cf586615b0ed024cfa19fb8214a51f,
  0x52045208104e5200104273004182419a8356310231084190c5004180628a1050418293df0718e61e5202520a20f04180105a41801040520a104220f4419a1068104eb521,
  0xe10884108f0380a20898a08222119848908220ca450840a88a20080c719e2080e0600e461c,
  0x74289801a0002c040ec20b000760da0041600164003b184a062c810b028942c3b180ec134004c31c0e9494ab3b628ed04de80160330420943876980ec00b028cf041d929c0407612340476e2b624,
  0xcf0529c0132189d08400893430ee58f40ccf000b413b040290c2d06168709c10ad01a1121dc84b2104a94c504e7450ee09a710a582070602038030408005e430b4b8100cf88e4fc118c103d003e5ab625,
  0x1eb890f042409ed84240460887608e306910439a81c86ab80608243804386b082048a7608bc82de808ed4de891d8f61025b9a8c043500e3081cbe3e841c90b784354ea621,
  0x240ba0a908a0f9ca282140cf1824e2801e0a90450228314054822422939404f00cc15253d4cf1878f3c13e404d4761c,
  0x1781781781780608,
  0xe0870140013124841c11211a1c6802505070b04e013c3343ac0098b1401e383083803eb5022e0950e2404c08739c2244302dbc058327621,
  0x661230ca06e093215808f30a4c5c14d0d4905055343e08c8e3c93213820f042411252900f1cb8028099404d4761b,
  0x1c052033c007091883c75c40908b048c8081a33e186c070801e16900241284876d7050c438119244848c81e11c0424244932119383b67621,
  0x10fe10063de18cd4864b9901511408214809d7a0a31efb202c504f6e808533812c63005e53047f9c07a11c22c631eddf11c26d70152741283a00533a049e202ab00444b99026809092b9e105e5040e90062dc6047cd601846430b188031ef1c26d6306ef4b9e22f71624,
  0xbb059608da049b867c80da1e9c065d8557083e065d06da045d907c843e0176a5385119021f0157889b84da087c821f1c1f027c80bb0e3e081f1c7cfea61e,
  0x5e0a708097400a8491b009b862f0b3d600d9007a9017802f428cf04209612c002412240c2f282f050bc505e45460425cc1520aa908a51c104c2700097145e12048d19e0a70098d54b622,
  0x5f85e0802f97b0045f808f922f862fa22f8ec0028f828f8780068f8e5f8d500a8f828fc120002f805f81200a5f8d50205f848f82c0022f922fa28ff6a61e,
  0x20813833238c2860c6413260c3d302980829a65cc8e6471810c1e0813836859914c803008278c20c86d0a3208c0c65a761d,
  0x36006060088c32c0b10510010308102081085831e10700b0e7465a4a606c00c820718d186a0887620410538248102a886110a0c35604b140da7623,
  0x80041f87401280474082f84df1b8040bc6e8317071be074020f81a0134080fc6a00e40087e90bf63f8a6024007ac1e678dd0619ef43c63fbcbf107eb0bf6a521,
  0x40440f1a40384247d6da0410c97307876c1614,
  0x7a0589804a064a0c9501380acb929506df8495004a311d0495046c027a10f4034588954d0f02e680a280b7062f187a0e950cdf864a2e43a228846c54a61e,
  0x6826a40778213c298ce564c490013c4a6022e4206801a4213c30325031006860d1a0d020d2c425870ce0d0427ca2e4c4f8227fc069c13c1245c0d0331b227d6068eb521,
  0x8f80f00047821782478c1781501e178350022f84478c17832001200a7796a800c00c8f9847d39801500e7789b000d8164788778047812012178417ae178c8f8217daa621,
  0x7c00200a304d40a30420311016009a048c3081844291084449102d42910cd493518d4a88048c0a300b029a044411a1a8c291a6771d,
  0x142a24024dd823c4360020e58a300445a204f834408a5ab00f80081103a88c2979c32480f05f089481e30549de8761c,
  0x18d80aa485944a0708,
  0x5201482a40a44a912918a5e521fc32906a47533a919488a53522a9794ec7612,
  0x13824620408f063805e14c10c8cf006a01100482c821c50938102644503d3009844c34650e3071e30f8820928d801c264e0238b5e7620,
  0xba14a442931006e7850429a2c20a02509290f83161c49ee849425649e118944803c1123588294c1628c2065e761b
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_18 : Infeasible signs 6 parity (traceBox 7 0xab14b29151eb156d2b7 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534353434000330570075107023430110733401107770077777 0x8cc7798975898ccc99c79cc97bcbca985cbbc7998cb5c779cc9bb99 0x78e1a542aecc165425092a16164072a1182950b4155220330b0809aaaa10098553a9f
    #[
  0x809445a4421980de18aa02663a6c81914de4110e10c666242109544040010999a1604499f21080cc92885444d3390ef21326669688814402f016ad8ef30550cf2f10dea524,
  0xeb0e50809186da858d014c979d82aa014c9c6102508a408a6902180c200c28063886078f443ee30271140784f30a488a61076d04c29259063010998e918838920fdca621,
  0xb863c4108a44cd878024ab86e20b867823c23c478010f3448d878ea6210a78866c78624425c10250624e1203d83c3484a447a23ce7523,
  0x290a901496a40525d49aa41a41292549ca5f539a935483482524a9394be7612,
  0x290a90148b5255202914a4aa40a93d484a78527a959495481527a9094f07612,
  0x1088943481ba09084d010a288068044839a41b1d70e84148398047862cf5734d04a8c0884a315089086c0183881828e54804b21104347621,
  0x582340201a500c84244542940648a8413232f0188ef866c0011db02501341090832a8411a2945cd0d0c10c71e0048e1868ec1a3cf5c7621,
  0x4823826800ce285582c14c001c2386a4e850a540ca6925801d697e1d60c70cbb4258ed0474829e48e482f0e6827663925aa7521,
  0x304864920911044b202210b0901009580b20b348e8524a26020d409bc16361a,
  0x810b840037405a09d80a431a3d4091181c71432b081025c5260a71058e8c6403a05cb825c20853c103902c1a8005784022891e2171ce4c7622,
  0x6407c128608c2c2a02588a44cc44c24dc4006c2202a04494282a04c88388d8245000660214aa6eafa7253a0a427ce10841c04e62e7523,
  0xf08446c2073091840c7340d800882203104111c40c8c1065230cd060c158488a8f064406a6b0067802011061a24d1844106915204347621,
  0x50128014184865007c189044885029041e0148ecc12870904480a4252609044d47811239e11486509ba41e0148ecc1288a9094f07620,
  0x8c02c008c02b00708,
  0x1781781781780608,
  0xa6805a0a6805a0708
]
    (by decide +kernel) (by decide +kernel)

theorem part_19 : Infeasible signs 6 parity (traceBox 7 0xab54b29151eb156d2b7 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534353434000330570075107023470110733401107770077777 0x8cc7798975898ccc99c79cc97bcbca989cbbc7998cb5c779cc9bb99 0xd19305ca9d4cab158a942994ca9d58a444b7563adf3c81509e38a85859a5ca60b333284958901ca8460a5429ad4cabb53eaa440653e114c8200ac58ea59
    #[
  0x4843c148640a0c45c28cee482825c23c6b926c800a686b8b019f1c48628a114cce64ec102942c86c00dc3d00982085ce24e3241c8b967524,
  0x11a80058452822e08564f03581e8c1c8831c6150265cc18ce2a020f46a35071404e84b84e31cc60084ade150e1e8e60060b5601c0398c7ae2094e15183b4201d42e0e52a4471418cab524,
  0x2e1b60d8be8baae49ba00510,
  0x867e48051687d0f4d20145a1f43d34867de460e,
  0xc150050ca20c518068ea0cc350f180319420c3a1631945c446b2618c318030a600609bc1b0561b,
  0x909242c3805004e02c9b8500cee841582400c290011c6992024710012820841905354400a533e561c,
  0xa40ec0f800868c8a52682b048d68106868c4698e050101405dc8ce2fa442bde2ce3823942cc3968005c474524c1560b25d67521,
  0x6085060c04c1a60c885182144ca045007000610a6d8867c8621b81ca06b614c2910de067053e11c193046101a81c053181890c0944cc167622,
  0x8405810d4848e04b042828425bcb030c0b050d8b268730d30d65b02a45808433ec5922885a47519,
  0x2012048370630c8110210240ae00c618030d29a8620650d446cb08e5648284220a11008d27287124630422ae5620,
  0x11380494224802dc2494a1b4cf8085bce2dc42dc6249e12566e06400e5bc0a5468996528e24ae40104010248a09002492124864c26e1a2dce528c124e5280370612602df4b522,
  0xa415221486a42a40294d4d6a4ba41290d490a4fa41290d488a5b535a97d4967613,
  0x13c154900264101025c0872d7919c3ce413e1614,
  0x11c4f484842405cca981075855942605c6492244e5671c5d61099051c810611e24a108bc072e70010a246bca3583524ae7520,
  0x38402a2d015638402a2d01560610,
  0x1781781781780608,
  0xc44608604f4060a2c0c5860c2d42dcf8ac462cc302f76c6f2849486022dcc40614314324c4a60094261230c612620751f,
  0x220460d194440225a304898d42220c60919e8c1227910918760246a111fe151946b31132c567617,
  0xbe815a734009c0c4511a00bca1569a56b51514e031114678515211427086221da021e529c02d01444115a2110315b4cf0ce10229056b15a61e503cb4a520,
  0xe419521422c0144b8cc08887214156396cd42c32c6a0e43eb841485902e040215816aac22c4a0a58aadc080b9f08e751f,
  0x1e1c1f361e201e040808,
  0x306870572c0e4049808874003f2dbe4a0e4ad1c430003c0e3616,
  0x14823c03318a0f200525d23c4a4a432843d084805075218918f005071279e28a28f822800988498507a430911eae761c,
  0x8214100306b426824109a0ed043208c05a1a3081842609a18b438f38c0d6861821840c3460298a1821948c88305180930c34e761f,
  0x7768467768240608,
  0x310506824f1b142310862098a020c320c50690831a0c3418e41cd06120c33111ab4906c398141822098c42083120cac5218a43146418e418548449f341aea521,
  0x1f04280742348648485d4228464ed1e3420e11c65911c424054254a90628c7400ee19486898600a35e20a420008404244f460ce6ae7523
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_20 : Infeasible signs 6 parity (traceBox 7 0xaa14ba9151eb156d2b7 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534353434000330570075107023430110733401707770077777 0x8cc7798975898ccc99c79cc97bcbca989c5bc7998cbbc779cc9bb99 0x68c29f2c514faa124414f8e18a7d50b4114b1c40608a6599b0b04012aa59
    #[
  0xa84d18a8ee84288296dce2846883067c47cc5085c868a5087012447de29c8885003d21e2a843dc68429410451126030524c10a09c7523,
  0x104125044205e2089266185419000108a4238040091020800386e2088920112f2888430821501d5087a219d8215565525,
  0x6c5708cce6c84c41cf1029c83e80c65ce0c20cc7c2ac00d7202afbf036000c6ec8cd00d40e01ce0cc5f01ee6dc751e,
  0x206253c93a1d03218071d028582c00a6a440e89f0c96744011d0418aef20b7901b0e2593d50de4494c62d90afb8e90108dbc60187074853dca51e,
  0x1902c10500c18512c00c06511910591200c06c1121df02c1e504c545712,
  0x1f04a45528d48ca4b524291d4cca43522295d4aff04a45528d4967610,
  0xc079a11f088881c46808c101181c54e30c1438f500a44861691461b6e01610b04a414a18d0440e100280855550c9843e09134a547620,
  0x1a89f02222230489a44322111088a2444226b501182d4122291a08868c06a13505188d4e46091851824496a011091d4761d,
  0x1484a24f034844a8487f17480f05e84a0f9a0494f10a12f03e8d994f06a0398848a49af0049b481e86482f0ea48f16661f,
  0x93051e65282f80708,
  0xece8c48820802920c05021dc1422a428244b7c0fc0382a4c14ac14168302ac8ac050f2c2ac6392dea98a1d050878aadea4a0327522,
  0xadf498cdf28e0608,
  0xa9f4d8c9f2ae0608,
  0x1781781781780608
]
    (by decide +kernel) (by decide +kernel)

theorem part_21 : Infeasible signs 6 parity (traceBox 7 0xaa54ba9151eb156d2b7 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534353434000330570075107023430710733401707770077777 0x8cc7798975898ccc99c79cc97bcbca989cbbc7998cbbc779cc9bb99 0xc172d758a950a9f502132a1488950a9f57621029f3c714faa1106950982ca854fadf54e20a29f24414faa11039508c14a854faad10194f8404a7d50aa7616012ab41
    #[
  0xd00a6233e641480d00c491b2c219463282460892f454232989c11821680507b06e08ca11246499e90126286a6703184919cd55302cb020f10ca9531c37195f40817126ea524,
  0x1502c480110d5411b884120153a3005070bc100a4422028862c4730608870013dfe451e,
  0x4210040e00940c91635c0cd608011d008415128342904c508408214c4288131a0cc229243823ac00ec561e,
  0x2b00e01403480a44208c18864006155837c74839c08a80ac60c41c1c30ead74801500a827000d59c08a961812a22b8122e761e,
  0x1781781781780608,
  0x8424499c134451948a5308c030230a786a46648254bb68c6842084252640cc86552003de25c8c2b885001c010008c11c27e7521,
  0x1022e22904a001034402710904d411003f10a1ab834e0c82ca024813c10401a9004e5c39b4c906b82080a26c31f74f3c0251486e7620,
  0x2412f12104e432401c3c9030814a59c0c912701383a51c48224412425484907037231c01c849557210909292950384891095c761f,
  0x6020e22004389280a41311c3894820e1201c3a0807200180d486a43205a96d486a410e6b9108150902071004c041c12011008c647620,
  0x384b0262d986384b0262d9860610,
  0x78206240043065404018304604e410200808a80600886bd09900f410690c00310a421e58f1de96b8b6e30c0042e450d4729041fa7620,
  0x2007ce00c1824be2151a4c3e0610,
  0x60a0068180d0304400670b07b8640361ce18c318450103084002005079976802a4c29c0002648e091e32e561f,
  0x61240880d8600800d0b082d05c698118c100020c680e30616a82188609c21c00a4608c900c300400218c42da5620,
  0xa446c86c2dc86c18026c0dd94846dc6ce342354a40340a4ca466d66fe3486d4a5e6c4a4235c6e434034c34c3526fe751f,
  0x1582240422380a808ac126017023062471a0c60630008c4870214b806896a089ac1083421213c148248426b028004860830401d144ce7621,
  0x2829016058348e3046000438593d83281a8e60c20801304700c314400693c8ba0008609482980182648a08de22e5621,
  0x5236302d848021608c1ef84b4e0638310e107002010b0ce288164041c045910841600c1c3836c01609c401962c4280a950a46761f,
  0x24c9334c10c44e1080301ccb605231a001044506146b60c4dba88990f02714d940ee221a4551d,
  0x8c02c008c02b00708,
  0x16851842233e0168e047a40090099094622087246806080e21d085022410259f6cf879825a18e2099a101020373560294002709000043014e5070c3d27625,
  0x180221601214d08800c40020340080b080a01030c01e031420985b0a125a884d382910c010120a70586a154125620,
  0x411e7428f12b80cd420478d5a160e,
  0x28e5042702b210434192815a160e,
  0x13096084240520c2084100801c031032880284284b786f14002840aaa1d4254728471827b4d306c2d0320a5da5620
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_22 : Infeasible signs 6 parity (traceBox 5 0x28e560b116dab7 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534357434000330530075107023430110733401107530077777 0x8cc7798979898ccc99c75cc97bcbca589cbbc7998cbbc775cc9bb99 0xa8329f50994faa1488956ae54079508638a854fa97346150862ca854f8c0ca7ca1253ea854c9057a390eaa71829508610a84304542c5410055aa654facb
    #[
  0x1401c7409106e2560a1108465819818aa533c263b5940c72d27012281393806118582a98032807b32c41318b41eee22358c00578081e12d344a09a018ba141822919986006500f2a526,
  0x20004129510426940380504a68ce500608670491c4800c194138230c609c218e310e09c1196541400111d65620,
  0x180bb3798a8492a015010802054c82614c806472000824e827421140804c822015c3e209b8e744320a63461e6432a0a624cde761f,
  0x7c07c07c07a0608,
  0x1c015831033208a1338434282309098026411a09544382c011e21a0088e6bb020860030cb026038f11b82c013209214782a01007883cd5e7622,
  0x4091481074020c102321102070101c0800406349e2712,
  0x2004a269e07c2004a269e07c0610,
  0x5d85b5497436d017690f921f212ec776807c087ad6d485d887c2a6e06d01769cba336a70f4f1910f988f880f823e007c036822ec25da43e68f8d4de0da943e6175b2e9ea524,
  0x59000581408253808a8c50800585f102480e2800508ab8813b0208089300452aea00e71802900b02c70e25082b1c05973b0665009602760f351ee4038c1a2e164d860e00de8c2b163f56a625,
  0x608482380c215900241580921860608018005044983085812f0d6003067e0351561ed6438209163163c31240218aa0b072402955abe7621,
  0x110444480eb80f4088e74d280e4248a564546d0e54828474080c28c7021dc19e142282584b045885e09408da8a00c41de48604e6fe7523,
  0xf02acd9c02d05e820073631c111a06452600200f060c2a402a157801070e32e8448a444241320c82028a2258a10d886024c51c2d73e7621,
  0xea31401c0ee503850a351019044a7110104a20238e0422210b9c866c7028416381512c3e4520,
  0xcc10213602012f4a1c32418d002ca2a53401c886c2045151100a4480240138d84581bc02518104e514838b04d8658f2002c48c567620,
  0x33829b8d04086783ba01380304023380d0081988819e9b8e338c3380b600ea00338c3380ea02b606339019d04d8c198d6c049c18d0024d9a9c1e9c00b60e8194b656a621,
  0x4813629f02209b82a401b0d2151003e2960422c6c7103a41c94e3410809b004025821aa1f019006c46e4241c91020224208289567620,
  0x104004080c08038001a0007000828180064020d4780004070381c462718,
  0x602e84795818206ac06cc20848220a212b8855e91491686c6c2dc460c2011dec42a0c3cc856088604dc63024924b62161467521,
  0xe0682a8770000d60c05006e01e580270a125e388318810421819002031801c010863c2a8015a0a1462a865d65620,
  0x808c94b846820d4f8af040ce2de78080c0c0684784e881dc8206a4a0c581f3a264a8e680f045840deb8868c366751e,
  0x3011008c0ec407204a39880c43201180038c1cf30007298844040e59002502a63623b142901ae6305105c826761b,
  0x19442c0492481c282423430138a140427a72c80e8433601068514b029e0c300292c914231b1939eb002059098516761c
]
    (by decide +kernel) (by decide +kernel)

theorem part_23 : Infeasible signs 6 parity (traceBox 5 0x28f560b116dab7 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534357434000330530075107023430110733401107570077777 0x8cc7798979898ccc99c75cc97bcbca589cbbc7998cbbc779cc9bb99 0x58a29f24414f8e18a7d658a10a7d538608a7c10053ea5d54aa1
    #[
  0xac02d700ec8a968481065580558655819912ec80ec812d00d7084010968c4002ec84c1869680810c6b8e8163ae89588615066b9615066b8e55b62a8415181556a620,
  0xc021403c24400f03100180050828aac90a01e01e861420a3b7189027820a105012806050a00b10c04dc062305a58898c262c18bcc567621,
  0x9e02b200138609810b8f1582f7841380948c27049e003b0062824f02c604271e27006282628631009e0ab202ed8aa802a806e3941386138213b93309be0f29564f068a869494452013bea625,
  0x8c22223509a83182220c638880d416a0a3008928cf22011108928c046091011dad44b0111108a68c246e113c8d6761c,
  0xc1031900a7028388110b7a022b84f600c113338322004e809500349846021a0aed0ced080884af8e7200348ced549e07190eff0695166094ed360880726ea61f,
  0x290340a312d41481a051895a160e,
  0x9602c28174165801bd001588dd0e9602b5009f000a823d82088e518498901e8aa181220a3488c9002986158058026a08b552b3000886d48c1a00f380b51d4306d49270c40d5ca623,
  0x2412f12605242140a700a001030438209a00b050e41c1860a5c1240220010a50424104013811c11820c9860f4428e29f4879208128d9f107dc7623,
  0x2505480c8a2a092009067003e38c05280944243850948e4804428c0160064958389046041696a0050d60cc808428925e0654b1e49548ae47622,
  0x2b09588dc22415709f0060d1804a00c022cc30625085802ce48024b4f04484241370d2a0600301180859094d4a6981cc56761e,
  0x1a00079012681a0027900ad12ad0056802206ad143384ad193801380c5680568a338138008a8833a2794c9c04d028790ead26339f38050470a61c,
  0x1781781781780608
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_24 : Infeasible signs 6 parity (traceBox 4 0x562b116dab7 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534357434000330530075107027430110733401107530077777 0x8cc7798979898ccc99c75cc97bcbca989cbbc7998cbbc779cc9bb99 0x3464b3582bd5cb147a9f54a156a648b5d4ba24079a8ad755271179a30ab4b145bea3d66ae52441478e5ca30536b10190aaa708095d8055ab5d4fae3
    #[
  0x1360a5c505008c20f84328049814711f2038925582fd79e20bf4298107c43c616d58f18c2e5166526c20b1cb3602c52ec642141614b223c40598c933c0660b843e586512fdb26fea526,
  0x1100880ec23a05e1048a7403a140020087c45e0502028c140ac0a91189a5c12e01714aee3cf3e3910808c8472238d380ec761e,
  0x7009a08602d80708,
  0x20480068306820614061600841c96009546a6070ec6060ede2619,
  0x1fa02fd02a2c02780c11002d0455c008e0133056a003d00a1e0c6c06ab818e87dba04230a87867c401d619f10ef887419317a005a022d061682a0c0c6c165a0b77c18222d7286a721,
  0x10800c001c824a800a802d80e1780b4002f8e6b8cfc01800e9b8c5f8077822f841782d80617844780f006178c17cccc08b40f9804b4083b8f5022178a179017902feaa621,
  0x408900480240961a201240a41880820820180024016862073619b1890c5807601b1840034108204082086e6ae08d00d9e20436b9b409043450828d2c6c67626,
  0x115808a8115848a811582d0048a8c679de580d01c2200d0028ab68a81a001380c8aae220c450e8a8022028aa8d00f1582223c67c0678a450e8a9ea61d,
  0x81000400140104001480be9a80dcc29aa0fc2612,
  0x4020002848c9c001c001e8204028f005a8488f4f82615,
  0x15053841800c21104c806414e099081841801c50e0888428e0c3df02a0c9c7e203a147002971c3112208d30f4812b101800c71c306c41ba7622,
  0x5400501200a810a005268885cbae01d0470b085100c21a7002c51082a4dc80459480110d9802cc2260e804049cb101057139e761f,
  0x2be004d8040c003218e90cd0084e011d229ba1c19805b0223a1137284082134413639ba010402134c8be016c3433883a403dc8819200c825b0141010192c749640d109a8af28c5aaeb622,
  0x24b0c34064c880090d246612dc443286d1c1c50f0a1e04ab31e802dcc8c81a000f4c21813e01dd952ba71048cf24b887916e04dc201848175a55ea51f,
  0x878136410d81c878436011b0590f043600515243c6035005102be0b0d801e800bda2360121e49b2101a9451421b03835206c060d4787c086c846c16a2d11b0003531611eb620,
  0x14e064a52ce237031e80c3828e333c851886408d4142065804a330c80600438a07d16a606fe515e805123681788320c5e151276182090d0e18c98274102f418583018adea524,
  0xa42c005446d2ac2cc08922040c0cc4a065c638b00c08004c7807cca0ea4012600201e34e6c20885c03d02cd4065c6bc27c8a444780e20103fa7526,
  0x1a2827386160277061e0053047902908adc80038434889c8008865306728e938f180a4d00800088021e08a28c1c013ba6288009864f2af884fca8fa8fab8273ce328ae622551ac39ea624,
  0x14901c406a86231d84094e1470026aa4c0bd60760494ac400bf01031acf1a0c3d4f326a4571c8710ce05dcc3a140514b201184b51d364c19867806d8840d15cd269ea523,
  0xdc00018708d0a6813810104c04d85380802570e007a029b00d0060664119118144882e20854e846c03408a0c4001c8700010810f40f5ca90a501e7624,
  0xe009408c45480c4440302002f4040c50d0a078244200e184500f824860118c0ae67c217434c5806865d094e326b9ec70408a420f67523,
  0xa7029f8cad4c4e17b4e1c94e809d0191120e04e8099412b4a0e1905020a21cc6481ded01d127b754e0922320ad570f5ca43908e6132b07421d0fc88b1586a521,
  0x1768176077a7148b3804f900f8d7cd0291d4c28a487cc0f998a6314c0919e297fbd019e5148e14887c20a477cc32334f9c0a40298ad00c52594c514b2a520,
  0x140025f80e01c5f84d0006f9300005f83001aa00100025f99800180022f842f926f800faa8f848fb9300530285fc45f805f9e5f9710051038a61c,
  0x14a11241248092a7280d2ade580249c920124b12546e032868da0eec0493a95716e424806e250001241248424e670792432496b794494849fc0dea51f,
  0x2f5162e21b02668436019a40d82548823186c65b80b29cc1044e92448b29cfb0282d7ac0119e153ad60205af5bc84016466d1e3023320128d31e44a00237846bb53ea523,
  0x138421f00531c724053185300680e33c0149e1f0e918c148ca68029903e4c33c01f1a3e48148014923e54725848ce1f02a69ada9e1f0433d8149ebb7eb51e
]
    (by decide +kernel) (by decide +kernel)

theorem part_25 : Infeasible signs 6 parity (traceBox 6 0x154340614b156dab7 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534357434000330570075107023430110733401107530077777 0x8cc7798979898ccc99c79c697bcbca989c5bc7998cbbc779c69bb99 0xb9629f54a14faa14c9150a240a854fa993cd0ce1a30aeda99628494bb6953ea4480e4d230529f10194f8459a08029f51ea5d50ab1
    #[
  0x440a10148a6c26c1fc086853043221005d800002c5911cc8e7403a02218b006c81b71e14b1424c0c0b118c8c9d04439b1c45c761f,
  0x7811203d08482f801209e12414cc06622901e825022879e00a0ea4028394104822423d69e10482a401230940f0149528414484d67620,
  0x500a70140e6c09e1e015c0a6c34c0bc002003121201f1c080109622a6089088860100319e1a58906399009840c53639219684347062183803e7623,
  0x40084117838601a060047441c21109008e0f1c0b8144001485201711300470040381070e5003a8173441038704140321dc761e,
  0x10f068702909036150404845c8e0a9c00003c0519dc2615,
  0x29a08ca00d7820b423ee3047021e846042138007b142a047f42152011f04daa63c413441a8000130c11c74b210a3b493004cc5350393914200c28c217a404e483088638204c61950c6554b623,
  0x6009600b097823a0870a58d2c50e32c09618847141a50071cd033a107c0e84381583831c9068402c30a18b207421c6430c754761f,
  0x5a09b860c09412e016069055401728e82041204ae0db84c442019700600307202ac181864262e00c040866c314a0a2480848f481103165c7622,
  0xdb827f0138045c13f10e8a850980398e7f06399622023993b780e7007f02ad047322454cdb8050800b007f087f10dba096123986b880451f72022200450a7f6aa620,
  0x130c406b41b06804d101ce2560c20c24c6fc200c1000c2aca5cae001126ce04e3c88203c86a244e4d014440a10a5d0740003298d3cb5e7524,
  0x13c23487060024c4c42b40402084a483445467c2c0a5ce1167d244b80008a418a0c0ea4c835c084e0e6d6a288c4b18d2401250255e7523,
  0x9bf5c85bf9940608,
  0x164804078918f0090462862c70c490434228e70628ec06296e8ca704de3806c2044cc235035c48070e1cc6264d8c101d229621e7522,
  0x8e80ba08e80ba0708,
  0x4851043035c6a877151080827021021c23c6b065c650a30a4821c208628ed125ea92a0a271070032a9c01ce5c4d0a08608450e5d49367524,
  0x13842564012845a0034880386c74478483fc634861a0634820380384838463fc65a06384ec39e529e528e3c24074a167cad0270fc4ec4038a2d0c965c0382164430f4b521,
  0x8c8887048e8804cc8a1e5e1f028ccc009c3e2612,
  0xcc27866410c850c6485048d03c23c63ce8c23c411265e6587aa7983c024a65f48e650a46f4720e10e64025d0dca4e26e7520,
  0x7033800b04b002c1a105600583141961a18284214c1634b0a8421452c6160858758b9601c013c61418a2c5062831400a3a1dc761f,
  0x10518042d0e1a1e440e090e1e8e10808a201e8e4c2614,
  0x420840c20824442172082025c2243bd0ce0448f7a29705a188402e7a59c680a834213920b8d1c112b472021a5c01270910e34761f,
  0xa4224a504cc850320078e24d482a44a4426e522a4c24c24a51450e50878e788a4679f200f6a780cee7ac7ae751d,
  0x4c33002403824403964488dc45494e38a643180100f2c7986708c145444638c6c0106dc478ef0658838e08edc079c3ac66e7521,
  0x102b1e4382218278280c20900518f048005b314821064442016190190789ed008284830410d400420f6561e
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_26 : Infeasible signs 6 parity (traceBox 6 0x154b40614b156dab7 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534357434000330570075107023430710733401107530077777 0x8cc7798979898ccc99c79c697bcbca989cbbc7998cbbc779c69bb99 0x3464a3d82e58a9d47aa154a1329948a3d6fa240a3cf1c596692cadf30594b945224965901ca5d47ae558eb5c60a52e214f8608094fb3300c6d73acd
    #[
  0xec42d60023860d461f08cd160d46118008c01602c8ca28001606add0814e590011940d467840160c044004440d56045e4bce238102d0238a08d208ca85f21a8c3e4c2c80118e3e5c477eb525,
  0xa431026cc3c6d40e443c2084c08004f1a60204204205654070480400460808214415c8e860e0415024c0ccb38470651c0628dc00c02ef3e7525,
  0x1482540f044036c50820846c414098640c28414e28a28e1504840966de142dd2296acedc0a425401d015880eacc8042a82882827887862b41667526,
  0x7073839c3ce023402802a08e04181380bc04e06c470c18d051832830609424f8636b38db101500d490c4062e1888c16a42a2c5447620,
  0x19d82410041001c801c881c80e1061c817204c388980e6504fe001c964f8e480ee1036b021c881c8cc38e48007b041c87220041124f889120740c7b10481d8f02071a4112070d9dfca624,
  0x1584ac24809c0a484181561951ca867016409c14a8a5472a3ab007043811c10e3ce04ac33879c3ce003831c13a5ce00e9f3810e047727621,
  0x1d7025400b3881f856288f30e94131d82d8881494d8962f02a38af30ee88e944ee88414821f80050299104490798a0a0089043f123a026e9a5f04f8840a10b928ae92aea6a622,
  0xad6628205445214264488c22b8010464700520636a44c82994e520231364188471511d083442b824706104c2644a4565202104e52141b56f68815d4056088fab520,
  0x13802d000d0193804d01ba03d3802d01a678cd010d02ed010d00c6790d00d380ed002d00ed006d024d00c679e67cea617,
  0x29849074824f040163c10c1b00cb0e1833e5ba182080cd262901c39e3872019f1580ce834852224306b921e141047024c33423f8c5147621,
  0x4010e00708808e44400c200c21ac3d74871039680820810083848000e598025041d6d6a980480148320410654a8761c,
  0xa6aa5d482a52a5ea57f2948ca59f1d488a5ea56a5ea60a48a707511,
  0x108058a840c4e998a4109e40e60b951c080f58d682517,
  0xd9e3650dc83601b903629b923640d891439ba4362290e6e78d80a401b9a6e00dbe6ec8da88615,
  0x548ad44432da18044e18a2080183c0c885408408044c63427523d684838459e440c84a0a60a3c16e0c16e84464842494aa86327522,
  0xff068d9a5490b81054862a1c0d90d483380ac686f10771021c08f120468e9b8454982a019b829c0063060d8254880d80c681f0a0aa08468ce3042a1e2a1ec6dca620,
  0x100c0a8120903a0482a00834af1043c8020d03c5c3710,
  0x2a022805820a1ea02e003638a1050640c6410a10d955234ec0a085061487094918504280148ac08299ac7364901cb28761d,
  0x10b3c1e1e1e201e0d10011c9c170c,
  0xa546c4342a546c4dc2347b96340344a446d0a7ea5ea5e340a42a5a6dc6d434a34eddca46357112a74a44751c,
  0x2688200be6412268ccccee8596161834c2e0a309934ec05607d6a3bcf9e5206b084806ca4a520030b8a420443730da825412c545c9942388522,
  0x105c2ab00649910028d00648e09c89202648223167dc409c00ed60ec6a61604c623361420140c281809c4280e09c678f897005a8c140e970e325028061432b51f,
  0x60045405000006a050b07038340000028c004058d0299e2715,
  0x1b288a284a280a2821a89b284d9086c041a8c6c0e51066c1651070f00d9006c16d906d9601a88a286a28036043602d900511d2a82361b97386c06d95ca61e,
  0x1384736439e80451005ece06a010f00361a1b075f0297b0036143603144086cc17c000d451b0021e0c36006c800d81835299702360106a590f105106a2c706a797b2c3644b620,
  0x17c82e780ca02f3801193948eac0c3b14d60635025902a6001d9670811d011d00e78c356c7680e7862f00a00670927096a6027c8c53008e8aac20e790290c0bdca620,
  0x7c04a01200125891cf225032818905484502662b30cf04cc43c1891c4cf200280e718a082507a7940048650312489004f6761e
]
    (by decide +kernel) (by decide +kernel)

theorem part_27 : Infeasible signs 6 parity (traceBox 5 0x341614b156dab7 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534357434000330570875107023430110733401107530077777 0x8cc7798979898ccc99c79cc97bcbca989cbbc7998cbbc779c69bb99 0x80f2a13801509a00a8558a9f3059569424a8480e542a5d588c14a7c40053ea843045420802a153ea9d6fa99
    #[
  0x1b0216031aa8130a13021e9a170c,
  0x1480a41528a915480a54282be25e8af89537520549aa47520a91d49ef417a69405f767615,
  0x2a00f040854803819c005029481e2ac054903cd1e2a519d8a6027c29aa0a80046a40ae000892c1181882d602f4d26da3141d6761f,
  0x3615205b80349362292c69e3418861b00d826cc1a01b04d863411b37c15ba66c1522b736202dcd1ab8d046ca761b,
  0x18046018c00c4118046013106300b1132820b012860b189000c1a3003102941b150f83b10ac41bd1ef46be9e7719,
  0x80160a7831820808a820c13c02308aaaf853440801c8ae4434223b91833c30608c1dc8ec05460c20419a9c18478c04f76761e,
  0xb82d00bf0098e141062052c40e1462000e05216680120192008a1c032091044821413d37c08804dc11a7a324a0c4004a2c4041869d50a6ab045c67624,
  0x3214910d846402c1ce00c034810a2b800688d403c03700a962002c7271810c08424402a46926c5204b505e9a7191c0a4353ca761f,
  0x58904890408050a1e8286128a224c0e321a82821a822a4a2618,
  0x29024824811612e007c18008815208200760a4084186c71a23718d966c14992404b0aa4f520ad0c4122091ae9205bca761d,
  0x409e1a80a0f4194010279a40482bc1218401e2a8f5004009628154ea0540a9356e5618,
  0x570060018015c20b04f8225055c22404902b1006021812601181a600ca18c42b198c4e9802602b16a7717,
  0x204026480a024b208341c000080c90352ca04824d078345e3615,
  0x5801701600f402e0060848c18028109041045c00c0c104b941882010609290240a42a90c11ab03211333c68ecc70c086143129412e6cb062767623,
  0xa41291d48ea44a41295548aa49a42a90548ea47533525e932a41526a9054f67613,
  0xb204b2022c002c02b2002c02de822c04b200b20338062c0e2c03380adec2590c8581380ade822c4c590e858f3802b2065912590338033842591659030bd6a61f,
  0x1021e161e03990a1e161b029a170c
]
    (by decide +kernel) (by decide +kernel)

theorem part_28 : Infeasible signs 6 parity (traceBox 4 0x616b156dab7 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x4005534357434000330570075107023430110733401107530877777 0x8cc7798979898ccc99c79cc97bcbca989cbbc7998cbbc779cc9bb99 0x2a3ca1509e4ca854ca444ac5539e40a8556abb3c71509e38a854ca9134616f9628a9c9291203956a975aeb7460a54220335108aa41005caa8571a9f
    #[
  0x114249a05a044c23841081c0b42080276dc4c864c224c584080c8411174563a25c10a4c224edc4b58106b58b4a25013e11e7521,
  0x4f8877820d002e44210898c48b8413ce13c277801a426a40351413c470dc068a77909f462e765ce4210806880d05384a4912920213c84f94424e13cc490a0d0e1a4213c80d1206885674b525,
  0x149049d06ba86bf88930f70850e00ba88358c5d12848230840490d301308475846702048c27065d56fa80049c5d0a18031d0e220c13005d0e18026c022219670462049d0eba88abd6a624,
  0x140228380242228340401059008b410320dd6c040d31065b0080412024114c4e361c,
  0x80048348040080a348dda28482080241840498428234c8ce4141d81df6008063423581c260228a1504186121c4f0b55940215c1ec1c67524,
  0x1051985041204000498180e0c045a0c3020289006562615,
  0x1e085500e5f89b00580045f82c0045f96f018f0045f905f80c0045f84c0025f8c5f82c05a5f805f862fa02f825f902f9c5f82f01c5f8b2018c056a61d,
  0x9902ae0907129446f0223802f39de5828ad504a1188e44043590c473966308c40bc8592bd972e4f0200470bb4144c453ac47488e2900abd2835089ac2cc27db9250d11b4c5ea525,
  0x9f44bc113b15d40374602841f0350d438c4b00ca180a69d862621882a1c80fc6c294aa50c125a0efe09c8003833e84319080384c71c00af7e6a09a8e2283621ce4518ee0fd2a525,
  0x38c76071c3be41c09c09cc280610,
  0x984d08b44a828041826403da98224a1844cc8c154e30624c6503c26423160ae8ce3050423c46485a665232a30c656e86ebaa8e2427523,
  0x944b02082300e44b4208408424624624ab0e91531215030614808248e9f0140f0644ea4504848e24e090f8a56cc9c64834308626e91e7524,
  0x422210888a3859018a012313d841ca1210845420314024631c6d1e3618,
  0x424211e044c2014080534410c601008120a0100a91c9e3614,
  0x21104842840904a820a050489272408284412551c50282761e3616,
  0x4580418045805180808,
  0xa114128279842081502d5040f4150921c44081a82504f108390e2104408910b53e5618,
  0x4012e05a8504282222282001071a1042c90020c6229720b8280190b041c9188001a104003048024a20bc29023436650806b06119101881c2027623,
  0x15c484248a4802065450482ce3c0a046dcd186c540684e200c46bb6e8a5543cc484b9848e55e22c30020e546542206154ae01527522,
  0x442220a30b5056042232320880442461356488a448461c60a308445226914088d1826aaa3008bc441228231c8c6761c,
  0x28880b0134440203982b4c28661466288804d244a08a10d00b1608528472ce20017a053002883106561d,
  0x43a005c003a05180808
]
    (by decide +kernel) (by decide +kernel)
end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem infeasible : Infeasible signs 6 parity bounds :=
  (split_infeasible 27 (-1) (by decide) (split_infeasible 15 (-1) (by decide) (split_infeasible 7 (-1) (by decide) (transportCertifiedBox part_0 (by decide +kernel)) (split_infeasible 48 (-2) (by decide) (transportCertifiedBox part_1 (by decide +kernel)) (split_infeasible 20 (-1) (by decide) (transportCertifiedBox part_2 (by decide +kernel)) (split_infeasible 5 (0) (by decide) (transportCertifiedBox part_3 (by decide +kernel)) (transportCertifiedBox part_4 (by decide +kernel)))))) (split_infeasible 45 (-1) (by decide) (split_infeasible 11 (-1) (by decide) (split_infeasible 19 (-1) (by decide) (transportCertifiedBox part_5 (by decide +kernel)) (transportCertifiedBox part_6 (by decide +kernel))) (split_infeasible 43 (-1) (by decide) (transportCertifiedBox part_7 (by decide +kernel)) (transportCertifiedBox part_8 (by decide +kernel)))) (split_infeasible 22 (-1) (by decide) (split_infeasible 24 (-1) (by decide) (transportCertifiedBox part_9 (by decide +kernel)) (transportCertifiedBox part_10 (by decide +kernel))) (split_infeasible 38 (-1) (by decide) (transportCertifiedBox part_11 (by decide +kernel)) (transportCertifiedBox part_12 (by decide +kernel)))))) (split_infeasible 45 (-1) (by decide) (split_infeasible 34 (-1) (by decide) (split_infeasible 30 (-1) (by decide) (transportCertifiedBox part_13 (by decide +kernel)) (split_infeasible 39 (-2) (by decide) (transportCertifiedBox part_14 (by decide +kernel)) (transportCertifiedBox part_15 (by decide +kernel)))) (split_infeasible 7 (-1) (by decide) (transportCertifiedBox part_16 (by decide +kernel)) (split_infeasible 8 (-1) (by decide) (transportCertifiedBox part_17 (by decide +kernel)) (split_infeasible 11 (-1) (by decide) (split_infeasible 22 (-1) (by decide) (transportCertifiedBox part_18 (by decide +kernel)) (transportCertifiedBox part_19 (by decide +kernel))) (split_infeasible 20 (-1) (by decide) (transportCertifiedBox part_20 (by decide +kernel)) (transportCertifiedBox part_21 (by decide +kernel))))))) (split_infeasible 34 (-1) (by decide) (split_infeasible 24 (-1) (by decide) (split_infeasible 7 (-1) (by decide) (transportCertifiedBox part_22 (by decide +kernel)) (transportCertifiedBox part_23 (by decide +kernel))) (transportCertifiedBox part_24 (by decide +kernel))) (split_infeasible 5 (0) (by decide) (split_infeasible 32 (0) (by decide) (split_infeasible 20 (-1) (by decide) (transportCertifiedBox part_25 (by decide +kernel)) (transportCertifiedBox part_26 (by decide +kernel))) (transportCertifiedBox part_27 (by decide +kernel))) (transportCertifiedBox part_28 (by decide +kernel))))))

end LightsOutBounds.N29

end

section

/- An explicit linear change of the eight column coordinates embeds the side
9 Walsh constraints into the side 29 system. Eight row sign changes normalize
the larger board's distinguished coefficients while preserving every row bound. -/
namespace LightsOutBounds.N9

namespace Transfer

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cols : Array ℕ := #[0x0, 0x4, 0xf, 0xb, 0x32, 0x33, 0x2e, 0x2f, 0x21, 0x8, 0x7, 0x11, 0xd, 0x17, 0x1b, 0x19, 0x35, 0x1d, 0x1a, 0x2c, 0x24, 0x34, 0x12, 0xa, 0xe, 0x23, 0x31, 0x30, 0x2b, 0x28, 0x2, 0x27, 0x26, 0x2a, 0x29, 0x22, 0x16, 0x15, 0x14, 0x13, 0xc, 0x10, 0x3, 0x25, 0x1e, 0x2d, 0x9, 0x18, 0x6, 0x5, 0x1c, 0x1, 0x36, 0x1f, 0x20]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def inverseCols : Array ℕ := #[0x0, 0x33, 0x1e, 0x2a, 0x1, 0x31, 0x30, 0xa, 0x9, 0x2e, 0x17, 0x3, 0x28, 0xc, 0x18, 0x2, 0x29, 0xb, 0x16, 0x27, 0x26, 0x25, 0x24, 0xd, 0x2f, 0xf, 0x12, 0xe, 0x32, 0x11, 0x2c, 0x35, 0x36, 0x8, 0x23, 0x19, 0x14, 0x2b, 0x20, 0x1f, 0x1d, 0x22, 0x21, 0x1c, 0x13, 0x2d, 0x6, 0x7, 0x1b, 0x1a, 0x4, 0x5, 0x15, 0x10, 0x34]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows : Array ℕ := #[0x0, 0x95, 0x9a, 0xf, 0xc4, 0x51, 0x5e, 0xcb, 0x32, 0xa7, 0xa8, 0x3d, 0xf6, 0x63, 0x6c, 0xf9, 0x84, 0x11, 0x1e, 0x8b, 0x40, 0xd5, 0xda, 0x4f, 0xb6, 0x23, 0x2c, 0xb9, 0x72, 0xe7, 0xe8, 0x7d, 0x86, 0x13, 0x1c, 0x89, 0x42, 0xd7, 0xd8, 0x4d, 0xb4, 0x21, 0x2e, 0xbb, 0x70, 0xe5, 0xea, 0x7f, 0x2, 0x97, 0x98, 0xd, 0xc6, 0x53, 0x5c, 0xc9, 0x30, 0xa5, 0xaa, 0x3f, 0xf4, 0x61, 0x6e, 0xfb, 0x16, 0x83, 0x8c, 0x19, 0xd2, 0x47, 0x48, 0xdd, 0x24, 0xb1, 0xbe, 0x2b, 0xe0, 0x75, 0x7a, 0xef, 0x92, 0x7, 0x8, 0x9d, 0x56, 0xc3, 0xcc, 0x59, 0xa0, 0x35, 0x3a, 0xaf, 0x64, 0xf1, 0xfe, 0x6b, 0x90, 0x5, 0xa, 0x9f, 0x54, 0xc1, 0xce, 0x5b, 0xa2, 0x37, 0x38, 0xad, 0x66, 0xf3, 0xfc, 0x69, 0x14, 0x81, 0x8e, 0x1b, 0xd0, 0x45, 0x4a, 0xdf, 0x26, 0xb3, 0xbc, 0x29, 0xe2, 0x77, 0x78, 0xed, 0x12, 0x87, 0x88, 0x1d, 0xd6, 0x43, 0x4c, 0xd9, 0x20, 0xb5, 0xba, 0x2f, 0xe4, 0x71, 0x7e, 0xeb, 0x96, 0x3, 0xc, 0x99, 0x52, 0xc7, 0xc8, 0x5d, 0xa4, 0x31, 0x3e, 0xab, 0x60, 0xf5, 0xfa, 0x6f, 0x94, 0x1, 0xe, 0x9b, 0x50, 0xc5, 0xca, 0x5f, 0xa6, 0x33, 0x3c, 0xa9, 0x62, 0xf7, 0xf8, 0x6d, 0x10, 0x85, 0x8a, 0x1f, 0xd4, 0x41, 0x4e, 0xdb, 0x22, 0xb7, 0xb8, 0x2d, 0xe6, 0x73, 0x7c, 0xe9, 0x4, 0x91, 0x9e, 0xb, 0xc0, 0x55, 0x5a, 0xcf, 0x36, 0xa3, 0xac, 0x39, 0xf2, 0x67, 0x68, 0xfd, 0x80, 0x15, 0x1a, 0x8f, 0x44, 0xd1, 0xde, 0x4b, 0xb2, 0x27, 0x28, 0xbd, 0x76, 0xe3, 0xec, 0x79, 0x82, 0x17, 0x18, 0x8d, 0x46, 0xd3, 0xdc, 0x49, 0xb0, 0x25, 0x2a, 0xbf, 0x74, 0xe1, 0xee, 0x7b, 0x6, 0x93, 0x9c, 0x9, 0xc2, 0x57, 0x58, 0xcd, 0x34, 0xa1, 0xae, 0x3b, 0xf0, 0x65, 0x6a, 0xff]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pins : Array ℕ := #[0x0, 0x1, 0x2, 0x3, 0x4, 0x9, 0x11, 0x1f]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rowMasks : Array ℕ := #[0x0, 0x5665a578c0fda1, 0x5f5ece2d3c80c2, 0x93b6b55fc7d63, 0x64e5004da8e904, 0x3280a5356814a5, 0x3bbbce609469c6, 0x6dde6b18549467, 0x6f760831313008, 0x3913ad49f1cda9, 0x3028c61c0db0ca, 0x664d6364cd4d6b, 0xb93087c99d90c, 0x5df6ad045924ad, 0x54cdc651a559ce, 0x2a8632965a46f, 0x7447f041c1c1f0, 0x22225539013c51, 0x2b193e6cfd4132, 0x7d7c9b143dbc93, 0x10a2f00c6928f4, 0x46c75574a9d555, 0x4ffc3e2155a836, 0x19999b59955597, 0x1b31f870f0f1f8, 0x4d545d08300c59, 0x446f365dcc713a, 0x120a93250c8c9b, 0x7fd4f83d5818fc, 0x29b15d4598e55d, 0x208a361064983e, 0x76ef9368a4659f, 0x7878007e01fe00, 0x2e1da506c103a1, 0x2726ce533d7ec2, 0x71436b2bfd8363, 0x1c9d0033a91704, 0x4af8a54b69eaa5, 0x43c3ce1e9597c6, 0x15a66b66556a67, 0x170e084f30ce08, 0x416bad37f033a9, 0x4850c6620c4eca, 0x1e35631accb36b, 0x73eb080298270c, 0x258ead7a58daad, 0x2cb5c62fa4a7ce, 0x7ad06357645a6f, 0xc3ff03fc03ff0, 0x5a5a554700c251, 0x53613e12fcbf32, 0x5049b6a3c4293, 0x68daf07268d6f4, 0x3ebf550aa82b55, 0x37843e5f545636, 0x61e19b2794ab97, 0x6349f80ef10ff8, 0x352c5d7631f259, 0x3c173623cd8f3a, 0x6a72935b0d729b, 0x7acf84359e6fc, 0x51c95d3b991b5d, 0x58f2366e65663e, 0xe979316a59b9f, 0x7f80007ffe0000, 0x29e5a5073efda1, 0x20dece52c280c2, 0x76bb6b2a027d63, 0x1b65003256e904, 0x4d00a54a9614a5, 0x443bce1f6a69c6, 0x125e6b67aa9467, 0x10f6084ecf3008, 0x4693ad360fcda9, 0x4fa8c663f3b0ca, 0x19cd631b334d6b, 0x7413080367d90c, 0x2276ad7ba724ad, 0x2b4dc62e5b59ce, 0x7d2863569ba46f, 0xbc7f03e3fc1f0, 0x5da25546ff3c51, 0x54993e13034132, 0x2fc9b6bc3bc93, 0x6f22f0739728f4, 0x3947550b57d555, 0x307c3e5eaba836, 0x66199b266b5597, 0x64b1f80f0ef1f8, 0x32d45d77ce0c59, 0x3bef362232713a, 0x6d8a935af28c9b, 0x54f842a618fc, 0x56315d3a66e55d, 0x5f0a366f9a983e, 0x96f93175a659f, 0x7f80001fffe00, 0x519da5793f03a1, 0x58a6ce2cc37ec2, 0xec36b54038363, 0x631d004c571704, 0x3578a53497eaa5, 0x3c43ce616b97c6, 0x6a266b19ab6a67, 0x688e0830cece08, 0x3eebad480e33a9, 0x37d0c61df24eca, 0x61b5636532b36b, 0xc6b087d66270c, 0x5a0ead05a6daad, 0x5335c6505aa7ce, 0x55063289a5a6f, 0x73bff0403e3ff0, 0x25da5538fec251, 0x2ce13e6d02bf32, 0x7a849b15c24293, 0x175af00d96d6f4, 0x413f5575562b55, 0x48043e20aa5636, 0x1e619b586aab97, 0x1cc9f8710f0ff8, 0x4aac5d09cff259, 0x4397365c338f3a, 0x15f29324f3729b, 0x782cf83ca7e6fc, 0x2e495d44671b5d, 0x277236119b663e, 0x711793695b9b9f, 0x7fffff80000000, 0x299a5af8c0fda1, 0x20a131ad3c80c2, 0x76c494d5fc7d63, 0x1b1affcda8e904, 0x4d7f5ab56814a5, 0x444431e09469c6, 0x12219498549467, 0x1089f7b1313008, 0x46ec52c9f1cda9, 0x4fd7399c0db0ca, 0x19b29ce4cd4d6b, 0x746cf7fc99d90c, 0x220952845924ad, 0x2b3239d1a559ce, 0x7d579ca965a46f, 0xbb80fc1c1c1f0, 0x5dddaab9013c51, 0x54e6c1ecfd4132, 0x28364943dbc93, 0x6f5d0f8c6928f4, 0x3938aaf4a9d555, 0x3003c1a155a836, 0x666664d9955597, 0x64ce07f0f0f1f8, 0x32aba288300c59, 0x3b90c9ddcc713a, 0x6df56ca50c8c9b, 0x2b07bd5818fc, 0x564ea2c598e55d, 0x5f75c99064983e, 0x9106ce8a4659f, 0x787fffe01fe00, 0x51e25a86c103a1, 0x58d931d33d7ec2, 0xebc94abfd8363, 0x6362ffb3a91704, 0x35075acb69eaa5, 0x3c3c319e9597c6, 0x6a5994e6556a67, 0x68f1f7cf30ce08, 0x3e9452b7f033a9, 0x37af39e20c4eca, 0x61ca9c9accb36b, 0xc14f78298270c, 0x5a7152fa58daad, 0x534a39afa4a7ce, 0x52f9cd7645a6f, 0x73c00fbfc03ff0, 0x25a5aac700c251, 0x2c9ec192fcbf32, 0x7afb64ea3c4293, 0x17250ff268d6f4, 0x4140aa8aa82b55, 0x487bc1df545636, 0x1e1e64a794ab97, 0x1cb6078ef10ff8, 0x4ad3a2f631f259, 0x43e8c9a3cd8f3a, 0x158d6cdb0d729b, 0x785307c359e6fc, 0x2e36a2bb991b5d, 0x270dc9ee65663e, 0x71686c96a59b9f, 0x7ffffffe0000, 0x561a5a873efda1, 0x5f2131d2c280c2, 0x94494aa027d63, 0x649affb256e904, 0x32ff5aca9614a5, 0x3bc4319f6a69c6, 0x6da194e7aa9467, 0x6f09f7cecf3008, 0x396c52b60fcda9, 0x305739e3f3b0ca, 0x66329c9b334d6b, 0xbecf78367d90c, 0x5d8952fba724ad, 0x54b239ae5b59ce, 0x2d79cd69ba46f, 0x74380fbe3fc1f0, 0x225daac6ff3c51, 0x2b66c193034132, 0x7d0364ebc3bc93, 0x10dd0ff39728f4, 0x46b8aa8b57d555, 0x4f83c1deaba836, 0x19e664a66b5597, 0x1b4e078f0ef1f8, 0x4d2ba2f7ce0c59, 0x4410c9a232713a, 0x12756cdaf28c9b, 0x7fab07c2a618fc, 0x29cea2ba66e55d, 0x20f5c9ef9a983e, 0x76906c975a659f, 0x7807ff81fffe00, 0x2e625af93f03a1, 0x275931acc37ec2, 0x713c94d4038363, 0x1ce2ffcc571704, 0x4a875ab497eaa5, 0x43bc31e16b97c6, 0x15d99499ab6a67, 0x1771f7b0cece08, 0x411452c80e33a9, 0x482f399df24eca, 0x1e4a9ce532b36b, 0x7394f7fd66270c, 0x25f15285a6daad, 0x2cca39d05aa7ce, 0x7aaf9ca89a5a6f, 0xc400fc03e3ff0, 0x5a25aab8fec251, 0x531ec1ed02bf32, 0x57b6495c24293, 0x68a50f8d96d6f4, 0x3ec0aaf5562b55, 0x37fbc1a0aa5636, 0x619e64d86aab97, 0x633607f10f0ff8, 0x3553a289cff259, 0x3c68c9dc338f3a, 0x6a0d6ca4f3729b, 0x7d307bca7e6fc, 0x51b6a2c4671b5d, 0x588dc9919b663e, 0xee86ce95b9b9f]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def idx (j : Fin 55) : Fin 55 := Fin.ofNat 55 cols[j.val]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def idxInv (j : Fin 55) : Fin 55 := Fin.ofNat 55 inverseCols[j.val]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def row (s : Fin 256) : Fin 256 := Fin.ofNat 256 rows[s.val]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pin (i : Fin 8) : Fin 55 := Fin.ofNat 55 pins[i.val]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def basis (i : Fin 8) : Fin 256 := Fin.ofNat 256 (2^i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def flip (i : Fin 8) (s : Fin 256) : Fin 256 := Fin.ofNat 256 (s.val ^^^ 2^i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def msk (s : Fin 256) : ℕ := rowMasks[s.val]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sign (m j : ℕ) : ℤ := if m.testBit j then -1 else 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def perm : Fin 55 ≃ Fin 55 := ⟨idx, idxInv, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem perm_apply (i : Fin 55) : perm i = idx i := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sign_xor (m m' i : ℕ) : sign (m ^^^ m') i = sign m i * sign m' i := by
  simp only [sign, Nat.testBit_xor]
  cases m.testBit i <;> cases m'.testBit i <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem flip_sign (i : Fin 8) (s : Fin 256) (j : Fin 55) :
    N29.signs (flip i s) j = N29.signs s j * N29.signs (basis i) j := by
  have ht : ∀ a : Fin 256, ∀ b : Fin 55, N29.signs a b = sign (msk a) b.val := by decide +kernel
  have hf : ∀ i : Fin 8, ∀ s : Fin 256, msk (flip i s) = msk s ^^^ msk (basis i) := by decide +kernel
  simp only [ht, hf, sign_xor]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Feasible (x : Fin 55 → ℤ) : Prop :=
  (∀ j, -(N29.bounds j).2 ≤ x j ∧ x j ≤ (N29.bounds j).2) ∧
  (∀ j, x j % 2 = N29.parity j % 2) ∧
  ∀ s, -6 ≤ ∑ j, N29.signs s j * x j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem twist {x : Fin 55 → ℤ} (hx : Feasible x) (i : Fin 8) :
    Feasible (fun j => N29.signs (basis i) j * x j) := by
  obtain ⟨hb, hp, hs⟩ := hx
  have hsides : ∀ a : Fin 8, ∀ j : Fin 55,
      N29.signs (basis a) j = 1 ∨ N29.signs (basis a) j = -1 := by decide +kernel
  refine ⟨fun j => ?_, fun j => ?_, fun s => ?_⟩
  · rcases hsides i j with h | h <;> simp only [h, one_mul, neg_one_mul]
    · exact hb j
    · obtain ⟨_,_⟩ := hb j
      omega
  · rcases hsides i j with h | h <;> simp only [h, one_mul, neg_one_mul]
    · exact hp j
    · have := hp j
      omega
  · simpa only [flip_sign, mul_assoc] using hs (flip i s)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalize {x : Fin 55 → ℤ} (hx : Feasible x) :
    ∃ y, Feasible y ∧ ∀ i, 0 ≤ y (pin i) := by
  have hpin : ∀ i j : Fin 8, N29.signs (basis i) (pin j) = if i=j then -1 else 1 := by decide +kernel
  suffices hh : ∀ t : Finset (Fin 8), ∃ y, Feasible y ∧ ∀ i ∈ t, 0 ≤ y (pin i) by
    obtain ⟨y,hy,h⟩ := hh Finset.univ
    exact ⟨y,hy,fun i => h i (Finset.mem_univ _)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨x, hx, by simp⟩
  | insert i t hi ih =>
    obtain ⟨y,hy,ht⟩ := ih
    by_cases h : 0 ≤ y (pin i)
    · exact ⟨y,hy, by simpa [h] using ht⟩
    · refine ⟨_,twist hy i, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hpin, if_pos rfl, neg_one_mul]
        omega
      · have hne : i ≠ j := fun he => hi (he.symm ▸ hj)
        rw [hpin, if_neg hne, one_mul]
        exact ht j hj

end Transfer

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem infeasible_of_29
    (bad : Infeasible N29.signs 6 N29.parity N29.bounds) :
    Infeasible N9.signs 6 N9.parity N9.bounds := by
  intro x hb hp hrows
  let y : Fin 55 → ℤ := fun j => x (Transfer.idx j)
  have data : ∀ j : Fin 55,
      -(N29.bounds j).2 ≤ (N9.bounds (Transfer.idx j)).1 ∧
      (N9.bounds (Transfer.idx j)).2 ≤ (N29.bounds j).2 ∧
      N9.parity (Transfer.idx j) % 2 = N29.parity j % 2 := by decide +kernel
  have signs : ∀ s : Fin 256, ∀ j : Fin 55,
      N29.signs s j = N9.signs (Transfer.row s) (Transfer.idx j) := by decide +kernel
  have hy : Transfer.Feasible y := by
    refine ⟨fun j => ⟨(data j).1.trans (hb _).1, (hb _).2.trans (data j).2.1⟩,
      fun j => (hp _).trans (data j).2.2, fun s => ?_⟩
    calc
      -6 ≤ ∑ j, N9.signs (Transfer.row s) j * x j := hrows _
      _ = ∑ j, N29.signs s j * y j := by
        simpa only [signs, y, Transfer.perm_apply] using
          (Equiv.sum_comp Transfer.perm (fun j => N9.signs (Transfer.row s) j * x j)).symm
  obtain ⟨v,⟨box,par,rows⟩,pins⟩ := Transfer.normalize hy
  apply bad v (fun j => ?_) par rows
  refine ⟨?_,(box j).2⟩
  have bp : ∀ j : Fin 55, (N29.bounds j).1 = -(N29.bounds j).2 ∨
      ((N29.bounds j).1 = 1 ∧ N29.parity j % 2 = 1 ∧ ∃ i, Transfer.pin i = j) := by decide +kernel
  rcases bp j with h | ⟨h,p,⟨i,hi⟩⟩
  · rw [h]
    exact (box j).1
  · have hv := pins i
    rw [hi] at hv
    have hpv := par j
    omega

end LightsOutBounds.N9

end


open LightsOutBridge in
theorem OMA.solution : OMA.R_oeis_a353071_R1.H3 := by
  refine ⟨Side5.worstCost_eq, ?_, Side11.worstCost_eq, ?_, ?_, ?_⟩
  · exact le_antisymm (Walsh.Grid4.upper_of_infeasible LightsOutBounds.N4.infeasible) Lower4.lower
  · exact le_antisymm (Walsh.Grid9.upper_of_infeasible
      (LightsOutBounds.N9.infeasible_of_29 LightsOutBounds.N29.infeasible)) Lower9.lower
  · exact le_antisymm (Walsh.Grid16.upper_of_infeasible LightsOutBounds.N16.infeasible) Lower16.lower
  · exact le_antisymm (Walsh.Grid29.upper_of_infeasible LightsOutBounds.N29.infeasible) Lower29.lower
