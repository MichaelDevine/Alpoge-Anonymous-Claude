module

public import Proofs.CoreArithmetic.CoreArithmeticNs3614LogCardSumPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀] {D : ConvexMeasureNs2180 B} (t : CoreArithmeticNs3194 D Z W) (T : ConvexMeasureNs1988 B Z W V X)
  (T₀ : ConvexMeasureNs1988 B Z₀ W₀ V X₀) (s : B → Finset Z₀) (H : Finset D.C) (i : D.C)

def convex_measure_le_of_log_lem_6 (ι : Z₀) :
    ∀ p, CoreArithmeticNs2198 Z₀ W₀ X X₀ t → matrix_linear_mem_lem_2650 (fun v => X v × X₀ v) (fun _ : Q D => towerBound Z₀ W₀ t) p → ℚ :=
  IsAbsPropPred52 t (MatrixLinearNs622 (insert i H)) (IsCoreArithmeticExistsPred314 (insert i H)) fun q z => if coreArithmeticDef_1098 D q = some i then ι else z
    (polynomial_rings_dvd_of_mvpoly_poly_lem D q)

def convex_measure_prop_lem_12 : (∀ p, matrix_linear_mem_lem_2650 (fun v => X v × X₀ v) (fun _ : Q D => towerBound Z₀ W₀ t) p) → ℚ :=
  mvpoly_poly_lin_indep_le_lem (fun h : CoreArithmeticNs2198 Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => convex_measure_le_of_log_lem_6 t H i h.2 p h.1

def drop (b : B) (ι : Z₀) : B → Finset Z₀ := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

def IsCoreArithmeticNePred2 (ι : Z₀) : (∀ p, matrix_linear_mem_lem_2650 (fun v => X v × X₀ v) (fun _ : Q D => towerBound Z₀ W₀ t) p) → ℚ :=
  mvpoly_poly_lin_indep_le_lem (wt t T T₀ (drop s (D.val_fld_816 i) ι)) (convex_measure_le_of_log_lem_6 t H i ι)

omit [Fintype V][DecidableEq V][∀ v, Fintype (X v)][∀ v, Fintype (X₀ v)][Fintype Z₀][Fintype W₀] in
theorem core_arithmetic_ne_lem_158 (b : B) (ι : Z₀) (h : CoreArithmeticNs2198 Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = propIndicator (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  simp only [wt, ← mul_assoc, ← prod_eq_lem_524]
  congr 2
  refine core_arithmetic_eq_lem_7614 ?_
  rw [drop, Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S, mem_erase]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun b' => if e : b' = b then e ▸ h2 else h3 b' e⟩,
    fun ⟨h1, h2⟩ => ⟨⟨h1, h2 b⟩, fun b' _ => h2 b'⟩⟩

omit [Fintype B] [DecidableEq B] in
theorem core_arithmetic_iff_lem_286 {H : Finset D.C} {i : D.C} {q : Q D} :
    MatrixLinearNs622 (insert i H) q ↔ coreArithmeticDef_1098 D q = some i ∨ MatrixLinearNs622 H q := by
  rw [MatrixLinearNs622, MatrixLinearNs622, core_arithmetic_iff_lem_148, or_assoc]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem core_arithmetic_eq_lem_10462 (ι : Z₀) {q : Q D} (hq : coreArithmeticDef_1098 D q ≠ some i) (h : CoreArithmeticNs2198 Z₀ W₀ X X₀ t)
    (x : towerBound Z₀ W₀ t) :
    convex_measure_le_of_log_lem_6 t H i ι (.inr q) h x =
      IsAbsPropPred52 t (MatrixLinearNs622 H) (IsCoreArithmeticExistsPred314 H) (fun q z => z (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) (.inr q) h x := by
  simp [convex_measure_le_of_log_lem_6, IsAbsPropPred52, core_arithmetic_iff_lem_286, core_arithmetic_iff_lem_148, hq]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem core_arithmetic_ne_lem_132 (ι : Z₀) {q : Q D} (hq : coreArithmeticDef_1098 D q = some i) (h : CoreArithmeticNs2198 Z₀ W₀ X X₀ t)
    (x : towerBound Z₀ W₀ t) :
    convex_measure_le_of_log_lem_6 t H i ι (.inr q) h x = propIndicator (q.isLeft → x.1.2 = h.1.2.2 (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) * propIndicator (x.1.1 = ι) *
      (post t q (core_arithmetic_eq_lem_13762 t q (h.2 ι)) x.2.2 *
        propIndicator (∀ ι', ι' ≠ ι → x.2.1 ι' = core_arithmetic_eq_lem_13762 t q (h.2 ι'))) := by
  simp [convex_measure_le_of_log_lem_6, IsAbsPropPred52, gen, core_arithmetic_le_lem_12, core_arithmetic_eq_lem_14440 t (core_arithmetic_iff_lem_148.2 (.inl hq)), hq, core_arithmetic_iff_lem_286]

variable {ε γ₀ : ℝ} (hD : D.CoreArithmeticNs3170 ε γ₀)
include hD

theorem sum_eq_lem_54 : convex_measure_prop_lem_12 t T T₀ s H i = IsCoreArithmeticEqPred1650 t T T₀ s (insert i H) + ∑ ι, IsCoreArithmeticNePred2 t T T₀ s H i ι := by
  funext x
  simp only [convex_measure_prop_lem_12, IsCoreArithmeticEqPred1650, IsCoreArithmeticNePred2, mvpoly_poly_lin_indep_le_lem, Pi.add_apply, Finset.sum_apply, core_arithmetic_ne_lem_158,
    Fintype.sum_prod_type (α₁ := CoreArithmeticNs2198 Z₀ W₀ X X₀ t)]
  conv_rhs => rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have hn : ∏ p, convex_measure_le_of_log_lem_6 t H i (h.1.2.1 (D.val_fld_816 i)) p h (x p) =
      ∏ p, IsAbsPropPred52 t (MatrixLinearNs622 (insert i H)) (IsCoreArithmeticExistsPred314 (insert i H)) (fun q z => z (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) p h (x p) := by
    refine prod_congr rfl fun p _ => ?_
    rcases p with v | q
    · rfl
    simp only [convex_measure_le_of_log_lem_6, IsAbsPropPred52]
    split_ifs with hq <;> simp [core_arithmetic_not_of_abs_lem hD, hq]
  rw
    [← hn, ← sum_eq_lem_1806 (h.1.2.1 (D.val_fld_816 i)) fun ι => wt t T T₀ s h * ∏ p, convex_measure_le_of_log_lem_6 t H i ι p h (x
      p),
    ← sum_add_distrib]
  refine sum_congr rfl fun ι _ => ?_
  by_cases e : h.1.2.1 (D.val_fld_816 i) = ι <;> simp [e]

variable {H i} (hi : i ∉ H)
include hi

omit [Fintype B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem core_arithmetic_eq_lem_2718 {q : Q D} (hq : coreArithmeticDef_1098 D q = some i) (h : CoreArithmeticNs2198 Z₀ W₀ X X₀ t) (x : towerBound Z₀ W₀ t) :
    IsAbsPropPred52 t (MatrixLinearNs622 H) (IsCoreArithmeticExistsPred314 H) (fun q z => z (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) (.inr q) h x =
      propIndicator (q.isLeft → x.1.2 = h.1.2.2 (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) * propIndicator (x.2.1 = fun ι => core_arithmetic_eq_lem_13762 t q (h.2 ι)) := by
  simp only [IsAbsPropPred52, gen]
  rw [core_arithmetic_eq_lem_9318 t (core_arithmetic_not_lem_2 hi hq),
    core_arithmetic_eq_zero_lem_194 fun h' => absurd h' (core_arithmetic_not_lem_18 hD hi hq), mul_one]

theorem core_arithmetic_eq_lem_25314 [Nonempty Z₀] :
    TensorRestricts (convex_measure_prop_lem_12 t T T₀ s H i)
      (tensorKronecker (IsCoreArithmeticEqPred1650 t T T₀ s H) (IsLogNeZeroPred Z₀ (IsAbsExistsPred304 V fun q => coreArithmeticDef_1098 D q = some i))) := by
  rw [convex_measure_prop_lem_12, IsCoreArithmeticEqPred1650, IsLogNeZeroPred, core_arithmetic_eq_lem_5604]
  refine core_arithmetic_prop_lem_2024 (Equiv.refl _) (fun _ => (mul_one _).symm) fun p => ?_
  rcases p with v | q
  · exact Loc.core_arithmetic_eq_lem_20506 (fun y => (y, Classical.arbitrary Z₀)) fun h _ y => by simp [convex_measure_le_of_log_lem_6, IsAbsPropPred52]
  by_cases hq : coreArithmeticDef_1098 D q = some i
  · refine Loc.core_arithmetic_prop_lem_8 (fun y (k : MatrixLinearNs1814 t) => post t q k y.2.2)
      (fun y k => ((y.1, Function.update y.2.1 y.1.1 k, y.2.2), y.1.1)) fun h _ y => ?_
    simp only [Equiv.refl_apply, core_arithmetic_ne_lem_132 t H i _ hq, core_arithmetic_eq_lem_2718 t hD hi hq, core_arithmetic_iff_lem_92, hq,
      true_implies, core_arithmetic_ne_lem_88]
    by_cases hy : y.1.1 = h.2
    · rw [Fintype.sum_eq_single (core_arithmetic_eq_lem_13762 t q (h.1.2 y.1.1))]
      · simp [hy]
        ring
      · intro k hk
        simp [core_arithmetic_eq_zero_lem_742 hk]
    · simp [core_arithmetic_eq_zero_lem_742 hy]
  · exact Loc.core_arithmetic_eq_lem_20506 (fun y => (y, Classical.arbitrary Z₀)) fun h _ y => by
      simp [core_arithmetic_eq_lem_10462 t H i h.2 hq, hq]

theorem core_arithmetic_prop_lem_1522 (ι : Z₀) : TensorRestricts (tensorKronecker (IsCoreArithmeticNePred2 t T T₀ s H i ι) (wittSubspaceDef_20 t V ∅))
    (tensorKronecker (wittSubspaceDef_20 t V {i}) (IsCoreArithmeticEqPred1650 t T T₀ (drop s (D.val_fld_816 i) ι) H)) := by
  rw [IsCoreArithmeticNePred2, wittSubspaceDef_20, wittSubspaceDef_20, IsCoreArithmeticEqPred1650, core_arithmetic_eq_lem_5604, core_arithmetic_eq_lem_5604]
  refine core_arithmetic_prop_lem_2024 (coreArithmeticDef_1226 t fun _ => only (D.val_fld_816 i) ι) (fun h => ?_) fun p => ?_
  · simp only [coreArithmeticDef_1226, Equiv.coe_fn_mk, mul_one, one_mul, core_arithmetic_ne_lem_158]
    by_cases hz : h.1.1.2.1 (D.val_fld_816 i) = ι
    · simp [hz]
    have hl : ∀ b, only (D.val_fld_816 i) ι b ≠ some (h.1.1.2.1 b) := fun b => by
      unfold only; split_ifs with hb
      exacts [fun e => hz (by subst hb; exact (Option.some.inj e).symm), nofun]
    simp [wt, matrixLinearDef_956, hl]
  rcases p with v | q
  · exact Loc.core_arithmetic_eq_lem_20506 (fun x => (x.2, x.1)) fun h _ x => by simp [convex_measure_le_of_log_lem_6, IsAbsPropPred52, coreArithmeticDef_866, coreArithmeticDef_1226]
  by_cases hn : polynomial_rings_dvd_of_mvpoly_poly_lem D q = D.val_fld_816 i
  · have hc : only (D.val_fld_816 i) ι (polynomial_rings_dvd_of_mvpoly_poly_lem D q) = some ι := by simp [only, hn]
    refine Loc.subst (fun x => propIndicator (coreArithmeticDef_1098 D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), (x.1.1, Function.update   x.1.2.1 ι x.2.1, x.1.2.2)))
      fun h hS x => ?_
    by_cases hq : coreArithmeticDef_1098 D q = some i
    · simp [core_arithmetic_ne_lem_132 t H i ι hq, coreArithmeticDef_866, coreArithmeticDef_1226, hq, core_arithmetic_eq_lem_2718    t hD hi hq, core_arithmetic_eq_lem_1386, hc,
        core_arithmetic_eq_lem_22814 t _ _ q hc, core_arithmetic_ne_lem_200, core_arithmetic_eq_lem_25608                     t (core_arithmetic_iff_lem_848 q),
        core_arithmetic_eq_lem_14440 t (core_arithmetic_iff_lem_488.2 hq)]
      ring
    have coeff_ne_zero_of_val_lem : h.1.1.2.1 (polynomial_rings_dvd_of_mvpoly_poly_lem D q) ≠ ι := by
      rw [hn]; exact core_arithmetic_eq_lem_4918 (left_ne_zero_of_mul (by            rwa [mul_one, core_arithmetic_ne_lem_158] at hS))
    have key := core_arithmetic_eq_lem_23226 t (IsCoreArithmeticExistsPred314 H q) q coeff_ne_zero_of_val_lem (fun ι' =>     core_arithmetic_eq_lem_13762 t q (h.1.2 ι')) x.1.2.1 x.2.1
      (core_arithmetic_eq_lem_13762 t q h.2) x.1.2.2
    beta_reduce at key
    simp [core_arithmetic_eq_lem_10462 t H i ι hq, coreArithmeticDef_866, coreArithmeticDef_1226, IsAbsPropPred52, gen,    hq, core_arithmetic_eq_lem_1386, hc,
      core_arithmetic_eq_lem_22814 t _ _ q hc, core_arithmetic_eq_lem_25608 t (core_arithmetic_iff_lem_848                     q), core_arithmetic_eq_lem_25608 t
        (hq ∘ core_arithmetic_iff_lem_488.1)]
    linear_combination (-(propIndicator (q.isLeft → x.1.1.2 = h.1.1.2.2 (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) *
      propIndicator (MatrixLinearNs622 H q → x.1.1.1 = h.1.1.2.1 (polynomial_rings_dvd_of_mvpoly_poly_lem D q)))) * key
  · have hq : coreArithmeticDef_1098 D q ≠ some i := fun e => hn (core_arithmetic_not_of_abs_lem hD e)
    have hc : only (D.val_fld_816 i) ι (polynomial_rings_dvd_of_mvpoly_poly_lem D q) = none := by simp [only, hn]
    exact Loc.core_arithmetic_eq_lem_20506 (fun x => (x.2, x.1)) fun h _ x => by
      simp [core_arithmetic_eq_lem_10462 t H i ι hq, coreArithmeticDef_866, coreArithmeticDef_1226, IsAbsPropPred52, core_arithmetic_eq_lem_1386, hc,
        core_arithmetic_eq_lem_10428 t _ _ q hc, core_arithmetic_eq_lem_25608 t (core_arithmetic_iff_lem_848 q), core_arithmetic_eq_lem_25608 t
          (hq ∘ core_arithmetic_iff_lem_488.1)]
      ring

variable (F : Flat) (y : V → EuclideanPlaneR2) {U : ℝ}
  (hU : ∀ s, IsCoreArithmeticEqPred1650 t T T₀ s H ≠ 0 → F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred1650 t T T₀ s H) (D.coreArithmeticDef_1124 y)) ≤ U)
include hU

theorem log_card_abs_le_lem_8 [Nonempty Z₀] (h0 : convex_measure_prop_lem_12 t T T₀ s H i ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (convex_measure_prop_lem_12 t T T₀ s H i) (D.coreArithmeticDef_1124 y)) ≤
      U + integralDef_36 (D.pos '' {a | D.val_fld_1856 a = some i}) * Real.log (Fintype.card Z₀) := by
  have hr := core_arithmetic_eq_lem_25314 t T T₀ s hD hi
  have hn : IsCoreArithmeticEqPred1650 t T T₀ s H ≠ 0 := fun e => hr.matrix_linear_ne_zero_lem_18 h0 (by rw [e]; funext; simp [tensorKronecker])
  refine (F.tensor_liouville_le_lem_2 hr _).trans ((F.tensor_liouville_le_lem_8 _ _ _).trans (add_le_add (hU s hn) ?_))
  rw [log_card_eq_lem_48, abs_eq_lem_1288]
  exact mul_le_mul_of_nonneg_right (abs_le_lem_1818 hD i) (Real.log_natCast_nonneg _)

theorem core_arithmetic_le_lem_2782 (ι : Z₀) (h0 : IsCoreArithmeticNePred2 t T T₀ s H i ι ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticNePred2 t T T₀ s H i ι) (D.coreArithmeticDef_1124 y)) ≤ U - t.matrixLinearDef_886 i := by
  have hr := core_arithmetic_prop_lem_1522 t T T₀ s hD hi ι
  have he := sum_ne_zero_lem_84 (V := V) t
  have h1 := (F.tensor_liouville_le_lem_2 hr (D.coreArithmeticDef_1124 y)).trans (F.tensor_liouville_le_lem_8 _ _ _)
  rw [F.mul _ _ _ h0 he] at h1
  linarith [sum_le_lem_1462 t hD F y i, sum_le_lem_1182 t F y,
    hU _ fun e => hr.matrix_linear_ne_zero_lem_18 (core_arithmetic_ne_zero_lem_108 h0 he) (by rw [e]; funext; simp [tensorKronecker])]

theorem log_card_abs_le_lem_16 [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.PolynomialRingsNs1990 (D.coreArithmeticDef_1124 y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.matrixLinearDef_886 i) (h0 : IsCoreArithmeticEqPred1650 t T T₀ s (insert i H) ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred1650 t T T₀ s (insert i H)) (D.coreArithmeticDef_1124 y)) ≤
      U + integralDef_36 (D.pos '' {a | D.val_fld_1856 a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have h_le_hyp_13138 : F.g (D.coreArithmeticDef_1124 y) ≤ G := (F.convex_measure_le_lem_806 _).trans hG
  have h2 := Real.log_nonneg one_le_two
  have hL := Real.log_natCast_nonneg (Fintype.card Z₀)
  have hV := mul_nonneg (abs_le_lem_2134 (Set.toFinite (D.pos '' {a | D.val_fld_1856 a = some i})).isBounded) hL
  have val_fld_4718 := mul_nonneg ((F.log_le_lem_16 _).trans h_le_hyp_13138) h2
  have hI := log_card_abs_le_lem_8 t T T₀ s hD hi F y hU
  have hR : ∑ ι, IsCoreArithmeticNePred2 t T T₀ s H i ι ≠ 0 →
      F.val (core_arithmetic_eq_lem_4396 (-∑ ι, IsCoreArithmeticNePred2 t T T₀ s H i ι) (D.coreArithmeticDef_1124 y)) ≤ U := fun hw => by
    rw [← neg_one_smul ℚ, F.smul (by norm_num)]
    refine (F.log_card_sum_le_lem_2 _ _ (core_arithmetic_le_lem_2782 t T T₀ s hD hi F y hU) hw).trans ?_
    linarith [mul_le_mul_of_nonneg_right h_le_hyp_13138 hL]
  rw [← add_neg_cancel_right (IsCoreArithmeticEqPred1650 t T T₀ s (insert i H)) (∑ ι, IsCoreArithmeticNePred2 t T T₀ s H i ι),
    ← sum_eq_lem_54 t T T₀ s H i hD] at h0 ⊢
  by_cases matrix_linear_eq_zero_lem_1390 : convex_measure_prop_lem_12 t T T₀ s H i = 0
  · rw [matrix_linear_eq_zero_lem_1390, zero_add] at h0 ⊢
    linarith [hR fun e => h0 (by rw [e, neg_zero])]
  by_cases hw : ∑ ι, IsCoreArithmeticNePred2 t T T₀ s H i ι = 0
  · rw [hw, neg_zero, add_zero]
    linarith [hI matrix_linear_eq_zero_lem_1390]
  exact (F.add _ _ _ matrix_linear_eq_zero_lem_1390 (neg_ne_zero.2 hw) h0).trans (add_le_add (max_le (hI matrix_linear_eq_zero_lem_1390)
    ((hR hw).trans (by linarith))) ((div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm.trans_le
    (mul_le_mul_of_nonneg_right h_le_hyp_13138 h2)))

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
