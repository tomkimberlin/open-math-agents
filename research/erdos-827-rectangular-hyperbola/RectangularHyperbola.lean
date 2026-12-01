import FormalConjectures.ErdosProblems.«827»

/-!
# Five points with ten distinct circumradii on a rectangular hyperbola

Twenty-five distinct points on a nondegenerate rectangular hyperbola contain five
points whose ten triples determine pairwise distinct circumradii. The seven-parameter
lemma uses coordinatewise monotonicity, single crossing, and a finite order argument.
The argument covers arbitrary Euclidean similarities of the model curve xy = 1.

The conclusion uses `Erdos827.HasDistinctCircumradii` from Formal Conjectures
at revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53 (Lean 4.33.1).
The general 37-point question permits configurations on arbitrary curves.
See https://lefttosolve.com/p/Erdos827.erdos_827.variants.n_five_le .

Contributor: @tomkimberlin, assisted by Codex.
-/

namespace Erdos827Hyperbola

/-- Four times the squared circumradius, in the squared parameters on (t,1/t). -/
noncomputable def score (a b c : ℝ) : ℝ :=
  (1 + a*b) * (1 + a*c) * (1 + b*c) / (a*b*c)

theorem score_swap (a b c : ℝ) : score a b c = score b a c := by
  unfold score
  ring_nf

theorem score_cycle (a b c : ℝ) : score a b c = score b c a := by
  unfold score
  ring_nf

theorem score_inverse (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    score a⁻¹ b⁻¹ c⁻¹ = score a b c := by
  unfold score
  field_simp
  ring

theorem score_change (a b u v : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    score a b v - score a b u = (1+a*b)*(v-u)*(1-1/(a*b*u*v)) := by
  unfold score
  field_simp
  ring

theorem score_strictMono (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    StrictMonoOn (score a b) (Set.Ici 1) := by
  intro u hu v hv huv
  change 1 ≤ u at hu
  change 1 ≤ v at hv
  have h1 : 1 < a*b*u*v := by
    have : 1 ≤ a*b*u := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hu
    calc 1 < v := lt_of_le_of_lt hu huv
         _ = 1*v := (one_mul v).symm
         _ ≤ _ := mul_le_mul_of_nonneg_right this (by linarith)
  have hp : 0 < 1 - 1/(a*b*u*v) := by
    have := (div_lt_one (by linarith : 0 < a*b*u*v)).mpr h1
    linarith
  have := score_change a b u v (by linarith) (by linarith) (by linarith) (by linarith)
  have hpos : 0 < (1+a*b)*(v-u)*(1-1/(a*b*u*v)) :=
    mul_pos (mul_pos (by positivity) (sub_pos.mpr huv)) hp
  linarith

theorem score_four_difference (a b c d u v : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (score a d u - score b c u) - (score a d v - score b c v) =
      (a*d-b*c)*(u-v)*(1+1/(a*d*b*c*u*v)) := by
  unfold score
  field_simp
  ring

/-- For parameters s,t,w, (h,k) below is an explicit centre. Applying the
same identity cyclically gives the same squared distance to all three points. -/
theorem center_score (s t w : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) (hw : w ≠ 0) :
    4 * ((s - (s+t+w+1/(s*t*w))/2)^2 +
      (1/s - (s*t*w+1/s+1/t+1/w)/2)^2) = score (s^2) (t^2) (w^2) := by
  unfold score
  field_simp
  ring

private def triples : Fin 10 → Fin 5 × Fin 5 × Fin 5 :=
  ![(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4),
    (0,3,4), (1,2,3), (1,2,4), (1,3,4), (2,3,4)]

private def comparable (p q : Fin 5 × Fin 5 × Fin 5) : Prop :=
  p.1 ≤ q.1 ∧ p.2.1 ≤ q.2.1 ∧ p.2.2 ≤ q.2.2 ∧ p ≠ q

private def exceptions : Fin 5 → Fin 10 × Fin 10 :=
  ![(2,3),(2,6),(4,6),(5,6),(5,7)]

/-- The lexicographic list contains every strictly increasing triple of indices. -/
theorem triples_complete : ∀ i j k : Fin 5, i < j → j < k →
    ∃ s, triples s = (i,j,k) := by decide

/-- Exactly five of the 45 pairs of distinct triples are incomparable. -/
theorem checked_comparisons : ∀ i j : Fin 10, i < j →
    (¬ comparable (triples i) (triples j) ↔ ∃ k, exceptions k = (i,j)) := by
  unfold comparable
  decide

private noncomputable def tripleScore (f : Fin 5 → ℝ) (i : Fin 10) : ℝ :=
  let p := triples i
  score (f p.1) (f p.2.1) (f p.2.2)

private theorem score_coordinatewise {a b c x y z : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hax : a ≤ x) (hby : b ≤ y) (hcz : c ≤ z)
    (hlt : a < x ∨ b < y ∨ c < z) : score a b c < score x y z := by
  have s₁ := score_strictMono b c hb hc
  have s₂ := score_strictMono c x hc (ha.trans hax)
  have s₃ := score_strictMono x y (ha.trans hax) (hb.trans hby)
  have e₁ := score_cycle a b c
  have e₂ := score_cycle x b c
  have e₃ := score_cycle b c x
  have e₄ := score_cycle x y c
  have e₅ := score_cycle y c x
  have h₁ := s₁.monotoneOn ha (ha.trans hax) hax
  have h₂ := s₂.monotoneOn hb (hb.trans hby) hby
  have h₃ := s₃.monotoneOn hc (hc.trans hcz) hcz
  rcases hlt with h | h | h
  · have := s₁ ha (ha.trans hax) h
    linarith
  · have := s₂ hb (hb.trans hby) h
    linarith
  · have := s₃ hc (hc.trans hcz) h
    linarith

private theorem comparable_scores {f : Fin 5 → ℝ} (hf : StrictMono f)
    (range : ∀ i, 1 ≤ f i) {i j : Fin 10} (h : comparable (triples i) (triples j)) :
    tripleScore f i < tripleScore f j := by
  obtain ⟨h₁,h₂,h₃,hne⟩ := h
  apply score_coordinatewise (range _) (range _) (range _) (hf.monotone h₁)
    (hf.monotone h₂) (hf.monotone h₃)
  by_contra! hn
  exact hne (Prod.ext (hf.injective (le_antisymm (hf.monotone h₁) hn.1))
    (Prod.ext (hf.injective (le_antisymm (hf.monotone h₂) hn.2.1))
      (hf.injective (le_antisymm (hf.monotone h₃) hn.2.2))))

/-- On the side of the hyperbola with squared parameters at least one,
an outer pair with a larger product has a strictly larger score at every apex. -/
theorem outer_gt_of_product {a b c d x : ℝ}
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hx : 1 ≤ x) (hprod : b*c ≤ a*d) :
    score b c x < score a d x := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < x := by linarith
  let e := b*c/a
  have hepos : 0 < e := div_pos (mul_pos hb0 hc0) ha0
  have he : a*e = b*c := by dsimp [e]; field_simp
  have hce : c < e := by
    apply (lt_div_iff₀ ha0).2
    nlinarith [mul_pos (sub_pos.mpr hab) hc0]
  have hed : e ≤ d := (div_le_iff₀ ha0).2 (by linarith)
  have hsum : 0 < a+e-(b+c) := by
    apply pos_of_mul_pos_left (b := a)
    · nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc))]
    · exact ha0.le
  have hid : score a e x - score b c x = (1 + 1/(b*c)) * (a+e-(b+c)) := by
    have exp (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
        score v w x = (1+v*w)*x+(1+1/(v*w))*(v+w)+(1+1/(v*w))/x := by
      unfold score
      field_simp
      ring
    rw [exp a e ha0.ne' hepos.ne', exp b c hb0.ne' hc0.ne', he]
    ring
  have hlt : score b c x < score a e x := by
    have := mul_pos (by positivity : (0:ℝ) < 1+1/(b*c)) hsum
    linarith
  have he1 : 1 ≤ e := by linarith
  have hd1 : 1 ≤ d := he1.trans hed
  have hm := (score_strictMono x a hx ha).monotoneOn he1 hd1 hed
  have h₁ := score_cycle x a e
  have h₂ := score_cycle x a d
  linarith

set_option maxHeartbeats 10000000 in
/-- An order certificate for the seven squared parameters. Each variable rᵢⱼₖ
represents the score of one triple. The first hypotheses compare neighboring
scores, the next group enforces single crossing, and the final ten describe
collisions that would be forced if every five points had a repeated radius. -/
theorem seven_order_obstruction (r015 r016 r023 r024 r025 r026 r034 r035 r036 r045 r046 r056 r123 r124 r125 r126 r134 r135 r136 r145 r146 r156 r234 r235 r236 r245 r246 r256 r345 r346 : ℝ)
    (h0 : r015 < r016)
    (h1 : r024 < r025)
    (h2 : r026 < r036)
    (h3 : r046 < r146)
    (h4 : r135 < r235)
    (h5 : r146 < r156)
    (h6 : r156 < r256)
    (h7 : r235 < r245)
    (h8 : r235 < r236)
    (h9 : r245 < r345)
    (h10 : r245 < r246)
    (h11 : r246 < r256)
    (h12 : r345 < r346)
    (h13 : r124 < r034 ∨ r035 < r125)
    (h14 : r125 < r035 ∨ r036 < r126)
    (h15 : r123 < r035 ∨ r045 < r124)
    (h16 : r123 < r024 ∨ r045 < r135)
    (h17 : r123 < r026 ∨ r046 < r134)
    (h18 : r134 < r046 ∨ r056 < r135)
    (h19 : r123 < r015 ∨ r045 < r234)
    (h20 : r123 < r016 ∨ r046 < r234)
    (h21 : r234 < r046 ∨ r056 < r235)
    (h22 : r234 < r026 ∨ r056 < r345)
    (h23 : r245 < r026 ∨ r036 < r345)
    (h24 : r235 < r145 ∨ r146 < r236)
    (h25 : r023 < r015 ∨ r145 < r234)
    (h26 : r234 < r135 ∨ r156 < r246)
    (h27 : r234 < r136 ∨ r156 < r245)
    (h28 : r234 < r126 ∨ r156 < r345)
    (h29 : r245 < r126 ∨ r136 < r345)
    (h30 : r034 < r026 ∨ r126 < r134)
    (h31 : r134 < r126 ∨ r256 < r345)
    (h32 : r035 < r026 ∨ r126 < r135)
    (h33 : r135 < r126 ∨ r246 < r345)
    (h34 : r045 < r036 ∨ r136 < r145)
    (h35 : r145 < r136 ∨ r236 < r245)
    (h36 : r015 = r023 ∨ r015 = r123 ∨ r025 = r123 ∨ r035 = r123 ∨ r035 = r125)
    (h37 : r016 = r023 ∨ r016 = r123 ∨ r026 = r123 ∨ r036 = r123 ∨ r036 = r126)
    (h38 : r026 = r034 ∨ r026 = r234 ∨ r036 = r234 ∨ r046 = r234 ∨ r046 = r236)
    (h39 : r026 = r035 ∨ r026 = r235 ∨ r036 = r235 ∨ r056 = r235 ∨ r056 = r236)
    (h40 : r036 = r045 ∨ r036 = r345 ∨ r046 = r345 ∨ r056 = r345 ∨ r056 = r346)
    (h41 : r126 = r134 ∨ r126 = r234 ∨ r136 = r234 ∨ r146 = r234 ∨ r146 = r236)
    (h42 : r126 = r135 ∨ r126 = r235 ∨ r136 = r235 ∨ r156 = r235 ∨ r156 = r236)
    (h43 : r126 = r145 ∨ r126 = r245 ∨ r146 = r245 ∨ r156 = r245 ∨ r156 = r246)
    (h44 : r136 = r145 ∨ r136 = r345 ∨ r146 = r345 ∨ r156 = r345 ∨ r156 = r346)
    (h45 : r236 = r245 ∨ r236 = r345 ∨ r246 = r345 ∨ r256 = r345 ∨ r256 = r346) : False := by
  grind (splits := 5000)

private theorem score_swap_last (a b c : ℝ) : score a b c = score a c b := by
  unfold score
  ring_nf

private theorem crossing_sign {a b c d x y : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hx : 1 ≤ x) (hxy : x < y) :
    score b c x < score a d x ∨ score a d y < score b c y := by
  by_cases hp : b*c ≤ a*d
  · exact Or.inl (outer_gt_of_product ha hab hbc hx hp)
  · have hap : 0 < a := by linarith
    have hbp := hap.trans hab
    have hcp := hbp.trans hbc
    have hdp := hcp.trans hcd
    have hxp : 0 < x := by linarith
    have hyp := hxp.trans hxy
    have h := score_four_difference a b c d x y hap.ne' hbp.ne' hcp.ne' hdp.ne' hxp.ne' hyp.ne'
    have pos : 0 < (a*d-b*c)*(x-y)*(1+1/(a*d*b*c*x*y)) :=
      mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (lt_of_not_ge hp)) (sub_neg.mpr hxy))
        (by positivity)
    by_cases h₁ : score b c x < score a d x
    · exact Or.inl h₁
    · right
      linarith

/-- The scores of the ten triples of five ordered parameters are pairwise distinct. -/
def DistinctFive (v : Fin 5 → ℝ) : Prop :=
  ∀ i j k i' j' k' : Fin 5, i < j → j < k → i' < j' → j' < k' →
    (i,j,k) ≠ (i',j',k') → score (v i) (v j) (v k) ≠ score (v i') (v j') (v k')

private theorem distinct_of_no_exceptions {v : Fin 5 → ℝ} (hv : StrictMono v)
    (hr : ∀ i, 1 ≤ v i)
    (ht : ∀ k, tripleScore v (exceptions k).1 ≠ tripleScore v (exceptions k).2) :
    DistinctFive v := by
  have neq {i j : Fin 10} (hij : i < j) : tripleScore v i ≠ tripleScore v j := by
    by_cases hcoord : comparable (triples i) (triples j)
    · exact (comparable_scores hv hr hcoord).ne
    · obtain ⟨k,hk⟩ := (checked_comparisons i j hij).mp hcoord
      simpa [hk] using ht k
  intro i j l i' j' l' hij hjl hi'j' hj'l' different
  obtain ⟨s,hs⟩ := triples_complete i j l hij hjl
  obtain ⟨q,hq⟩ := triples_complete i' j' l' hi'j' hj'l'
  have hne : s ≠ q := fun e => different (hs.symm.trans ((congrArg triples e).trans hq))
  have key : tripleScore v s ≠ tripleScore v q := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact neq h
    · exact (neq h).symm
  simpa [tripleScore,hs,hq] using key

private theorem bad_patterns {a b c d e : ℝ} (ha : 1 ≤ a)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (bad : ¬ DistinctFive ![a,b,c,d,e]) :
    score a b e = score a c d ∨ score a b e = score b c d ∨
    score a c e = score b c d ∨ score a d e = score b c d ∨
    score a d e = score b c e := by
  have hm : StrictMono ![a,b,c,d,e] := by
    refine Fin.strictMono_iff_lt_succ.mpr ?_
    intro i
    fin_cases i <;> simp [Matrix.cons_val] <;> assumption
  have hr (i : Fin 5) : 1 ≤ ![a,b,c,d,e] i := ha.trans (hm.monotone (Fin.zero_le i))
  by_contra! h
  apply bad
  apply distinct_of_no_exceptions hm hr
  intro k
  fin_cases k <;> simp [exceptions,triples,tripleScore,Matrix.cons_val] <;> tauto

/-- Among seven distinct squared moduli on the same side of one, after inversion
when necessary, there are five with all ten scores distinct. -/
theorem seven_parameters (u : Fin 7 → ℝ) (hu : StrictMono u) (hr : ∀ i, 1 ≤ u i) :
    ∃ i j k l m : Fin 7, i < j ∧ j < k ∧ k < l ∧ l < m ∧
    DistinctFive ![u i,u j,u k,u l,u m] := by
  by_contra hn
  have bad (i j k l m : Fin 7) (hij : i < j) (hjk : j < k) (hkl : k < l) (hlm : l < m) :
      ¬ DistinctFive ![u i,u j,u k,u l,u m] :=
    fun hg => hn ⟨i,j,k,l,m,hij,hjk,hkl,hlm,hg⟩

  apply seven_order_obstruction
    (score (u 0) (u 1) (u 5))
    (score (u 0) (u 1) (u 6))
    (score (u 0) (u 2) (u 3))
    (score (u 0) (u 2) (u 4))
    (score (u 0) (u 2) (u 5))
    (score (u 0) (u 2) (u 6))
    (score (u 0) (u 3) (u 4))
    (score (u 0) (u 3) (u 5))
    (score (u 0) (u 3) (u 6))
    (score (u 0) (u 4) (u 5))
    (score (u 0) (u 4) (u 6))
    (score (u 0) (u 5) (u 6))
    (score (u 1) (u 2) (u 3))
    (score (u 1) (u 2) (u 4))
    (score (u 1) (u 2) (u 5))
    (score (u 1) (u 2) (u 6))
    (score (u 1) (u 3) (u 4))
    (score (u 1) (u 3) (u 5))
    (score (u 1) (u 3) (u 6))
    (score (u 1) (u 4) (u 5))
    (score (u 1) (u 4) (u 6))
    (score (u 1) (u 5) (u 6))
    (score (u 2) (u 3) (u 4))
    (score (u 2) (u 3) (u 5))
    (score (u 2) (u 3) (u 6))
    (score (u 2) (u 4) (u 5))
    (score (u 2) (u 4) (u 6))
    (score (u 2) (u 5) (u 6))
    (score (u 3) (u 4) (u 5))
    (score (u 3) (u 4) (u 6))
  · exact score_coordinatewise (hr 0) (hr 1) (hr 5)
      (hu.monotone (by decide : (0 : Fin 7) ≤ 0)) (hu.monotone (by decide : (1 : Fin 7) ≤ 1)) (hu.monotone (by decide : (5 : Fin 7) ≤ 6)) (Or.inr (Or.inr (hu (by decide : (5 : Fin 7) < 6))))
  · exact score_coordinatewise (hr 0) (hr 2) (hr 4)
      (hu.monotone (by decide : (0 : Fin 7) ≤ 0)) (hu.monotone (by decide : (2 : Fin 7) ≤ 2)) (hu.monotone (by decide : (4 : Fin 7) ≤ 5)) (Or.inr (Or.inr (hu (by decide : (4 : Fin 7) < 5))))
  · exact score_coordinatewise (hr 0) (hr 2) (hr 6)
      (hu.monotone (by decide : (0 : Fin 7) ≤ 0)) (hu.monotone (by decide : (2 : Fin 7) ≤ 3)) (hu.monotone (by decide : (6 : Fin 7) ≤ 6)) (Or.inr (Or.inl (hu (by decide : (2 : Fin 7) < 3))))
  · exact score_coordinatewise (hr 0) (hr 4) (hr 6)
      (hu.monotone (by decide : (0 : Fin 7) ≤ 1)) (hu.monotone (by decide : (4 : Fin 7) ≤ 4)) (hu.monotone (by decide : (6 : Fin 7) ≤ 6)) (Or.inl (hu (by decide : (0 : Fin 7) < 1)))
  · exact score_coordinatewise (hr 1) (hr 3) (hr 5)
      (hu.monotone (by decide : (1 : Fin 7) ≤ 2)) (hu.monotone (by decide : (3 : Fin 7) ≤ 3)) (hu.monotone (by decide : (5 : Fin 7) ≤ 5)) (Or.inl (hu (by decide : (1 : Fin 7) < 2)))
  · exact score_coordinatewise (hr 1) (hr 4) (hr 6)
      (hu.monotone (by decide : (1 : Fin 7) ≤ 1)) (hu.monotone (by decide : (4 : Fin 7) ≤ 5)) (hu.monotone (by decide : (6 : Fin 7) ≤ 6)) (Or.inr (Or.inl (hu (by decide : (4 : Fin 7) < 5))))
  · exact score_coordinatewise (hr 1) (hr 5) (hr 6)
      (hu.monotone (by decide : (1 : Fin 7) ≤ 2)) (hu.monotone (by decide : (5 : Fin 7) ≤ 5)) (hu.monotone (by decide : (6 : Fin 7) ≤ 6)) (Or.inl (hu (by decide : (1 : Fin 7) < 2)))
  · exact score_coordinatewise (hr 2) (hr 3) (hr 5)
      (hu.monotone (by decide : (2 : Fin 7) ≤ 2)) (hu.monotone (by decide : (3 : Fin 7) ≤ 4)) (hu.monotone (by decide : (5 : Fin 7) ≤ 5)) (Or.inr (Or.inl (hu (by decide : (3 : Fin 7) < 4))))
  · exact score_coordinatewise (hr 2) (hr 3) (hr 5)
      (hu.monotone (by decide : (2 : Fin 7) ≤ 2)) (hu.monotone (by decide : (3 : Fin 7) ≤ 3)) (hu.monotone (by decide : (5 : Fin 7) ≤ 6)) (Or.inr (Or.inr (hu (by decide : (5 : Fin 7) < 6))))
  · exact score_coordinatewise (hr 2) (hr 4) (hr 5)
      (hu.monotone (by decide : (2 : Fin 7) ≤ 3)) (hu.monotone (by decide : (4 : Fin 7) ≤ 4)) (hu.monotone (by decide : (5 : Fin 7) ≤ 5)) (Or.inl (hu (by decide : (2 : Fin 7) < 3)))
  · exact score_coordinatewise (hr 2) (hr 4) (hr 5)
      (hu.monotone (by decide : (2 : Fin 7) ≤ 2)) (hu.monotone (by decide : (4 : Fin 7) ≤ 4)) (hu.monotone (by decide : (5 : Fin 7) ≤ 6)) (Or.inr (Or.inr (hu (by decide : (5 : Fin 7) < 6))))
  · exact score_coordinatewise (hr 2) (hr 4) (hr 6)
      (hu.monotone (by decide : (2 : Fin 7) ≤ 2)) (hu.monotone (by decide : (4 : Fin 7) ≤ 5)) (hu.monotone (by decide : (6 : Fin 7) ≤ 6)) (Or.inr (Or.inl (hu (by decide : (4 : Fin 7) < 5))))
  · exact score_coordinatewise (hr 3) (hr 4) (hr 5)
      (hu.monotone (by decide : (3 : Fin 7) ≤ 3)) (hu.monotone (by decide : (4 : Fin 7) ≤ 4)) (hu.monotone (by decide : (5 : Fin 7) ≤ 6)) (Or.inr (Or.inr (hu (by decide : (5 : Fin 7) < 6))))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 0) (hu (by decide : (0 : Fin 7) < 1)) (hu (by decide : (1 : Fin 7) < 2)) (hu (by decide : (2 : Fin 7) < 3)) (hr 4) (hu (by decide : (4 : Fin 7) < 5))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 0) (hu (by decide : (0 : Fin 7) < 1)) (hu (by decide : (1 : Fin 7) < 2)) (hu (by decide : (2 : Fin 7) < 3)) (hr 5) (hu (by decide : (5 : Fin 7) < 6))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 0) (hu (by decide : (0 : Fin 7) < 1)) (hu (by decide : (1 : Fin 7) < 2)) (hu (by decide : (2 : Fin 7) < 5)) (hr 3) (hu (by decide : (3 : Fin 7) < 4))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 0) (hu (by decide : (0 : Fin 7) < 1)) (hu (by decide : (1 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 4)) (hr 2) (hu (by decide : (2 : Fin 7) < 5))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 0) (hu (by decide : (0 : Fin 7) < 1)) (hu (by decide : (1 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 6)) (hr 2) (hu (by decide : (2 : Fin 7) < 4))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 0) (hu (by decide : (0 : Fin 7) < 1)) (hu (by decide : (1 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 6)) (hr 4) (hu (by decide : (4 : Fin 7) < 5))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 0) (hu (by decide : (0 : Fin 7) < 2)) (hu (by decide : (2 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 5)) (hr 1) (hu (by decide : (1 : Fin 7) < 4))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 0) (hu (by decide : (0 : Fin 7) < 2)) (hu (by decide : (2 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 6)) (hr 1) (hu (by decide : (1 : Fin 7) < 4))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 0) (hu (by decide : (0 : Fin 7) < 2)) (hu (by decide : (2 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 6)) (hr 4) (hu (by decide : (4 : Fin 7) < 5))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 0) (hu (by decide : (0 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 4)) (hu (by decide : (4 : Fin 7) < 6)) (hr 2) (hu (by decide : (2 : Fin 7) < 5))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 0) (hu (by decide : (0 : Fin 7) < 4)) (hu (by decide : (4 : Fin 7) < 5)) (hu (by decide : (5 : Fin 7) < 6)) (hr 2) (hu (by decide : (2 : Fin 7) < 3))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 1) (hu (by decide : (1 : Fin 7) < 2)) (hu (by decide : (2 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 4)) (hr 5) (hu (by decide : (5 : Fin 7) < 6))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 1) (hu (by decide : (1 : Fin 7) < 2)) (hu (by decide : (2 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 5)) (hr 0) (hu (by decide : (0 : Fin 7) < 4))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 1) (hu (by decide : (1 : Fin 7) < 2)) (hu (by decide : (2 : Fin 7) < 4)) (hu (by decide : (4 : Fin 7) < 5)) (hr 3) (hu (by decide : (3 : Fin 7) < 6))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 1) (hu (by decide : (1 : Fin 7) < 2)) (hu (by decide : (2 : Fin 7) < 4)) (hu (by decide : (4 : Fin 7) < 6)) (hr 3) (hu (by decide : (3 : Fin 7) < 5))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 1) (hu (by decide : (1 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 4)) (hu (by decide : (4 : Fin 7) < 6)) (hr 2) (hu (by decide : (2 : Fin 7) < 5))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 1) (hu (by decide : (1 : Fin 7) < 4)) (hu (by decide : (4 : Fin 7) < 5)) (hu (by decide : (5 : Fin 7) < 6)) (hr 2) (hu (by decide : (2 : Fin 7) < 3))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 2) (hu (by decide : (2 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 4)) (hu (by decide : (4 : Fin 7) < 6)) (hr 0) (hu (by decide : (0 : Fin 7) < 1))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 2) (hu (by decide : (2 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 4)) (hu (by decide : (4 : Fin 7) < 6)) (hr 1) (hu (by decide : (1 : Fin 7) < 5))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 2) (hu (by decide : (2 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 5)) (hu (by decide : (5 : Fin 7) < 6)) (hr 0) (hu (by decide : (0 : Fin 7) < 1))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 2) (hu (by decide : (2 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 5)) (hu (by decide : (5 : Fin 7) < 6)) (hr 1) (hu (by decide : (1 : Fin 7) < 4))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 3) (hu (by decide : (3 : Fin 7) < 4)) (hu (by decide : (4 : Fin 7) < 5)) (hu (by decide : (5 : Fin 7) < 6)) (hr 0) (hu (by decide : (0 : Fin 7) < 1))
  · simpa only [score_swap, score_swap_last] using
      crossing_sign (hr 3) (hu (by decide : (3 : Fin 7) < 4)) (hu (by decide : (4 : Fin 7) < 5)) (hu (by decide : (5 : Fin 7) < 6)) (hr 1) (hu (by decide : (1 : Fin 7) < 2))
  · exact bad_patterns (hr 0) (hu (by decide : (0 : Fin 7) < 1)) (hu (by decide : (1 : Fin 7) < 2)) (hu (by decide : (2 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 5))
      (bad 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide))
  · exact bad_patterns (hr 0) (hu (by decide : (0 : Fin 7) < 1)) (hu (by decide : (1 : Fin 7) < 2)) (hu (by decide : (2 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 6))
      (bad 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide))
  · exact bad_patterns (hr 0) (hu (by decide : (0 : Fin 7) < 2)) (hu (by decide : (2 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 4)) (hu (by decide : (4 : Fin 7) < 6))
      (bad 0 2 3 4 6 (by decide) (by decide) (by decide) (by decide))
  · exact bad_patterns (hr 0) (hu (by decide : (0 : Fin 7) < 2)) (hu (by decide : (2 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 5)) (hu (by decide : (5 : Fin 7) < 6))
      (bad 0 2 3 5 6 (by decide) (by decide) (by decide) (by decide))
  · exact bad_patterns (hr 0) (hu (by decide : (0 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 4)) (hu (by decide : (4 : Fin 7) < 5)) (hu (by decide : (5 : Fin 7) < 6))
      (bad 0 3 4 5 6 (by decide) (by decide) (by decide) (by decide))
  · exact bad_patterns (hr 1) (hu (by decide : (1 : Fin 7) < 2)) (hu (by decide : (2 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 4)) (hu (by decide : (4 : Fin 7) < 6))
      (bad 1 2 3 4 6 (by decide) (by decide) (by decide) (by decide))
  · exact bad_patterns (hr 1) (hu (by decide : (1 : Fin 7) < 2)) (hu (by decide : (2 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 5)) (hu (by decide : (5 : Fin 7) < 6))
      (bad 1 2 3 5 6 (by decide) (by decide) (by decide) (by decide))
  · exact bad_patterns (hr 1) (hu (by decide : (1 : Fin 7) < 2)) (hu (by decide : (2 : Fin 7) < 4)) (hu (by decide : (4 : Fin 7) < 5)) (hu (by decide : (5 : Fin 7) < 6))
      (bad 1 2 4 5 6 (by decide) (by decide) (by decide) (by decide))
  · exact bad_patterns (hr 1) (hu (by decide : (1 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 4)) (hu (by decide : (4 : Fin 7) < 5)) (hu (by decide : (5 : Fin 7) < 6))
      (bad 1 3 4 5 6 (by decide) (by decide) (by decide) (by decide))
  · exact bad_patterns (hr 2) (hu (by decide : (2 : Fin 7) < 3)) (hu (by decide : (3 : Fin 7) < 4)) (hu (by decide : (4 : Fin 7) < 5)) (hu (by decide : (5 : Fin 7) < 6))
      (bad 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide))

private noncomputable def branch (t : ℝ) : Bool × Bool :=
  (decide (0 < t), decide (1 ≤ t^2))

private noncomputable def normSq (t : ℝ) : ℝ :=
  if 1 ≤ t^2 then t^2 else (t^2)⁻¹

private theorem normSq_ge (t : ℝ) (ht : t ≠ 0) : 1 ≤ normSq t := by
  unfold normSq
  split_ifs with h
  · exact h
  · exact (one_le_inv₀ (sq_pos_of_ne_zero ht)).mpr (le_of_not_ge h)

private theorem branch_norm_injective {s t : ℝ} (hb : branch s = branch t)
    (hn : normSq s = normSq t) : s = t := by
  have hsign : 0 < s ↔ 0 < t := decide_eq_decide.mp (congrArg Prod.fst hb)
  have hsize : 1 ≤ s^2 ↔ 1 ≤ t^2 := decide_eq_decide.mp (congrArg Prod.snd hb)
  have hsq : s^2 = t^2 := by
    by_cases hs : 1 ≤ s^2
    · simpa [normSq, hs, hsize.mp hs] using hn
    · simpa [normSq, hs, mt hsize.mpr hs] using hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with same | neg
  · exact same
  · by_cases hs : 0 < s
    · have := hsign.mp hs
      linarith
    · have := mt hsign.mpr hs
      linarith

/-- The 25-point result on the standard rectangular hyperbola in parameter form. -/
theorem twenty_five_parameters (S : Finset ℝ) (size : 25 ≤ S.card)
    (nonzero : ∀ t ∈ S, t ≠ 0) :
    ∃ p : Fin 5 → ℝ, Function.Injective p ∧ (∀ i, p i ∈ S) ∧
      ∀ i j l i' j' l' : Fin 5,
      i < j → j < l → i' < j' → j' < l' → (i,j,l) ≠ (i',j',l') →
      score ((p i)^2) ((p j)^2) ((p l)^2) ≠
        score ((p i')^2) ((p j')^2) ((p l')^2) := by
  classical
  obtain ⟨b,_,hb⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S) (t := (Finset.univ : Finset (Bool × Bool))) (f := branch) (n := 6)
    (fun _ _ => Finset.mem_univ _) (by simp; omega)
  let T := S.filter fun t => branch t = b
  have tcard : 7 ≤ T.card := hb
  have him : (T.image normSq).card = T.card := Finset.card_image_of_injOn (by
    intro u hu v hv he
    exact branch_norm_injective
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) he)
  obtain ⟨U,hU,cardU⟩ := Finset.exists_subset_card_eq
    (s := T.image normSq) (n := 7) (him ▸ tcard)
  let e := U.orderEmbOfFin cardU
  have pre (q : Fin 7) : ∃ t ∈ T, normSq t = e q :=
    Finset.mem_image.mp (hU (U.orderEmbOfFin_mem cardU q))
  have epos (q : Fin 7) : 1 ≤ e q := by
    obtain ⟨t,ht,he⟩ := pre q
    exact he ▸ normSq_ge t (nonzero t (Finset.mem_filter.mp ht).1)
  obtain ⟨a,b,c,d,k,hab,hbc,hcd,hdk,hk⟩ := seven_parameters e e.strictMono epos
  let ix : Fin 5 → Fin 7 := ![a,b,c,d,k]
  have order : StrictMono ix := by
    refine Fin.strictMono_iff_lt_succ.mpr ?_
    intro i
    fin_cases i <;> simp [ix,Matrix.cons_val] <;> assumption
  choose p hp hval using fun i : Fin 5 => pre (ix i)
  have hpS (i) : p i ∈ S := (Finset.mem_filter.mp (hp i)).1
  refine ⟨p, fun i j he => order.injective (e.injective
    ((hval i).symm.trans ((congrArg normSq he).trans (hval j)))),hpS,?_⟩
  have hbranch (i j : Fin 5) : 1 ≤ (p i)^2 ↔ 1 ≤ (p j)^2 :=
    decide_eq_decide.mp (congrArg Prod.snd
      ((Finset.mem_filter.mp (hp i)).2.trans (Finset.mem_filter.mp (hp j)).2.symm))
  have ident (i j l : Fin 5) : score (e (ix i)) (e (ix j)) (e (ix l)) =
      score ((p i)^2) ((p j)^2) ((p l)^2) := by
    rw [← hval i, ← hval j, ← hval l]
    by_cases hi : 1 ≤ (p i)^2
    · simp [normSq,hi,(hbranch i j).mp hi,(hbranch i l).mp hi]
    · simp only [normSq, if_neg hi, if_neg (mt (hbranch i j).mpr hi),
        if_neg (mt (hbranch i l).mpr hi)]
      apply score_inverse <;> exact pow_ne_zero _ (nonzero _ (hpS _))
  have vals : (fun i => e (ix i)) = ![e a,e b,e c,e d,e k] := by
    funext i
    fin_cases i <;> rfl
  intro i j l i' j' l' h₁ h₂ h₃ h₄ hdiff
  rw [← ident, ← ident]
  have ke := hk i j l i' j' l' h₁ h₂ h₃ h₄ hdiff
  change score (![e a,e b,e c,e d,e k] i) _ _ ≠ _ at ke
  simpa only [← vals] using ke

noncomputable def point (s : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[s,1/s]

private theorem sq_point_dist (s : ℝ) (o : EuclideanSpace ℝ (Fin 2)) :
    dist (point s) o ^ 2 = (s-o 0)^2 + (1/s-o 1)^2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [point, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- The equal-distance condition for the endpoints of a chord determines a
linear equation on the differences between two potential circle centres. -/
private theorem chord {s t h k H K : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (hst : s ≠ t)
    (hc : (s-h)^2+(1/s-k)^2 = (t-h)^2+(1/t-k)^2)
    (HC : (s-H)^2+(1/s-K)^2 = (t-H)^2+(1/t-K)^2) :
    s*t*(h-H) = k-K := by
  have line : (s-t)*(h-H)+(1/s-1/t)*(k-K) = 0 := by
    linear_combination (HC-hc)/2
  have z : (s-t)*(s*t*(h-H)-(k-K)) = 0 := by
    calc _ = s*t*((s-t)*(h-H)+(1/s-1/t)*(k-K)) := by field_simp; ring
         _ = 0 := by rw [line,mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hst))

/-- Every circle through the three parameter points realizes the stated score. -/
theorem circle_score {s t w : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (hw : w ≠ 0)
    (hst : s ≠ t) (hsw : s ≠ w) (htw : t ≠ w)
    (o : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (ds : dist (point s) o = r) (dt : dist (point t) o = r)
    (dw : dist (point w) o = r) : 4*r^2 = score (s^2) (t^2) (w^2) := by
  let H := (s+t+w+1/(s*t*w))/2
  let K := (s*t*w+1/s+1/t+1/w)/2
  let F (x : ℝ) := (x-H)^2+(1/x-K)^2
  have f₁ : 4*F s = score (s^2) (t^2) (w^2) := center_score s t w hs ht hw
  have f₂ : 4*F t = score (s^2) (t^2) (w^2) := by
    calc _ = 4*((t-(t+w+s+1/(t*w*s))/2)^2+(1/t-(t*w*s+1/t+1/w+1/s)/2)^2) := by
               dsimp [F,H,K]
               ring_nf
         _ = _ := (center_score t w s ht hw hs).trans (score_cycle _ _ _).symm
  have f₃ : 4*F w = score (s^2) (t^2) (w^2) := by
    calc _ = 4*((w-(w+s+t+1/(w*s*t))/2)^2+(1/w-(w*s*t+1/w+1/s+1/t)/2)^2) := by
               dsimp [F,H,K]
               ring_nf
         _ = _ := (center_score w s t hw hs ht).trans (score_cycle _ _ _)
  have sd := sq_point_dist s o
  have td := sq_point_dist t o
  have wd := sq_point_dist w o
  rw [ds] at sd
  rw [dt] at td
  rw [dw] at wd
  have e₁ := chord hs ht hst (sd.symm.trans td) (show F s = F t by linarith)
  have e₂ := chord hs hw hsw (sd.symm.trans wd) (show F s = F w by linarith)
  have z : s*(t-w)*(o 0-H) = 0 := by linear_combination e₁-e₂
  have hH := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left
    (mul_ne_zero hs (sub_ne_zero.mpr htw)))
  rw [hH, sub_self, mul_zero] at e₁
  have hK := sub_eq_zero.mp e₁.symm
  rw [hH,hK] at sd
  exact (congrArg (4*·) sd).trans f₁

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The three labelled points lie on one circle of radius r. -/
def CommonRadius (x : Fin 5 → Plane) (i j k : Fin 5) (r : ℝ) : Prop :=
  ∃ o, dist (x i) o = r ∧ dist (x j) o = r ∧ dist (x k) o = r

/-- On every similarity image of xy=1, 25 distinct parameter points
contain five whose ten triangles have pairwise different circumradii. -/
theorem rectangular_hyperbola_five (S : Finset ℝ) (size : 25 ≤ S.card)
    (nonzero : ∀ t ∈ S, t ≠ 0) (g : Plane ≃ Plane) (scale : ℝ) (hscale : 0 < scale)
    (hg : ∀ x y, dist (g x) (g y) = scale * dist x y) :
    ∃ p : Fin 5 → ℝ, Function.Injective p ∧ (∀ i, p i ∈ S) ∧
    ∀ i j k i' j' k' : Fin 5,
      i < j → j < k → i' < j' → j' < k' → (i,j,k) ≠ (i',j',k') →
      ∀ r, CommonRadius (fun e => g (point (p e))) i j k r →
          ¬ CommonRadius (fun e => g (point (p e))) i' j' k' r := by
  obtain ⟨p,pi,mem,distinct⟩ := twenty_five_parameters S size nonzero
  refine ⟨p,pi,mem,?_⟩
  have lift_radius {i j k : Fin 5} (hij : i < j) (hjk : j < k) {r : ℝ}
      (hh : CommonRadius (fun e => g (point (p e))) i j k r) :
      4*(r/scale)^2 = score ((p i)^2) ((p j)^2) ((p k)^2) := by
    obtain ⟨o,hi,hj,hk⟩ := hh
    have back (x : Plane) (h : dist (g x) o = r) : dist x (g.symm o) = r/scale := by
      apply (eq_div_iff hscale.ne').mpr
      calc _ = dist (g x) (g (g.symm o)) := by rw [hg,mul_comm]
           _ = r := by simpa using h
    exact circle_score (nonzero _ (mem i)) (nonzero _ (mem j)) (nonzero _ (mem k))
      (fun eq => hij.ne (pi eq)) (fun eq => (hij.trans hjk).ne (pi eq))
      (fun eq => hjk.ne (pi eq)) (g.symm o) (r/scale) (back _ hi) (back _ hj) (back _ hk)
  intro i j k i' j' k' hij hjk hi'j' hj'k' hne r hs ht
  exact distinct i j k i' j' k' hij hjk hi'j' hj'k' hne
    ((lift_radius hij hjk hs).symm.trans (lift_radius hi'j' hj'k' ht))

open Erdos827
private theorem sorted_three_indices {α : Type*} [DecidableEq α]
    (f : Fin 5 → α) (hf : Function.Injective f) (T : Finset α)
    (hT : T ⊆ Finset.univ.image f) (cardT : T.card = 3) :
    ∃ i j k : Fin 5, i < j ∧ j < k ∧ T = {f i, f j, f k} := by
  classical
  let U := Finset.univ.filter fun i => f i ∈ T
  have imageU : U.image f = T := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hi).2
    · intro hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hT hx)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have cardU : U.card = 3 := by
    simpa only [← imageU, Finset.card_image_of_injective _ hf] using cardT
  let e := U.orderEmbOfFin cardU
  refine ⟨e 0,e 1,e 2,e.strictMono (by decide),e.strictMono (by decide),?_⟩
  calc
    T = U.image f := imageU.symm
    _ = (Finset.univ.image e).image f :=
      congrArg (fun B : Finset (Fin 5) => B.image f) (U.image_orderEmbOfFin_univ cardU).symm
    _ = {f (e 0), f (e 1), f (e 2)} := by
      rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
      simp

/-- Five distinct labelled points in X give the exact witness finset of the problem
when no two distinct increasing triples admit circles of the same radius. -/
theorem five_image_of_sorted_radii (f : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (hf : Function.Injective f) (X : Finset (EuclideanSpace ℝ (Fin 2)))
    (inside : ∀ i, f i ∈ X)
    (different : ∀ i j k i' j' k' : Fin 5,
      i < j → j < k → i' < j' → j' < k' → (i,j,k) ≠ (i',j',k') →
      ∀ r : ℝ, (∃ o, dist (f i) o = r ∧ dist (f j) o = r ∧ dist (f k) o = r) →
        ¬ ∃ o, dist (f i') o = r ∧ dist (f j') o = r ∧ dist (f k') o = r) :
    (Finset.univ.image f) ⊆ X ∧
    (Finset.univ.image f).card = 5 ∧
    HasDistinctCircumradii (Finset.univ.image f) := by
  classical
  refine ⟨?_, by simp [Finset.card_image_of_injective _ hf], ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact inside i
  · intro T hT T' hT' cT cT' neT r hr hr'
    obtain ⟨i,j,k,hij,hjk,rfl⟩ := sorted_three_indices f hf T hT cT
    obtain ⟨a,b,c,hab,hbc,rfl⟩ := sorted_three_indices f hf T' hT' cT'
    apply different i j k a b c hij hjk hab hbc ?_ r ?_ ?_
    · intro eq
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      exact neT rfl
    · obtain ⟨o,h⟩ := hr
      exact ⟨o,h _ (by simp),h _ (by simp),h _ (by simp)⟩
    · obtain ⟨o,h⟩ := hr'
      exact ⟨o,h _ (by simp),h _ (by simp),h _ (by simp)⟩

/-- If X contains at least 25 distinct parameter points on a Euclidean similarity
image of the rectangular hyperbola, it contains a five-point subset satisfying
the circumradius predicate from Erdős 827. -/
theorem twenty_five_hyperbola_finset (S : Finset ℝ) (size : 25 ≤ S.card)
    (nonzero : ∀ t ∈ S, t ≠ 0) (g : Plane ≃ Plane) (scale : ℝ) (hscale : 0 < scale)
    (hg : ∀ x y, dist (g x) (g y) = scale * dist x y)
    (X : Finset Plane) (inside : ∀ t ∈ S, g (point t) ∈ X) :
    ∃ Y ⊆ X, Y.card = 5 ∧ Erdos827.HasDistinctCircumradii Y := by
  classical
  obtain ⟨p,hp,hmem,different⟩ := rectangular_hyperbola_five S size nonzero g scale hscale hg
  let f (i : Fin 5) := g (point (p i))
  have hinj : Function.Injective f := by
    intro i j eq
    exact hp (congrArg (fun z : Plane => z 0) (g.injective eq))
  exact ⟨Finset.univ.image f, five_image_of_sorted_radii f hinj X
    (fun i => inside _ (hmem i)) different⟩

end Erdos827Hyperbola

#print axioms Erdos827Hyperbola.twenty_five_hyperbola_finset
