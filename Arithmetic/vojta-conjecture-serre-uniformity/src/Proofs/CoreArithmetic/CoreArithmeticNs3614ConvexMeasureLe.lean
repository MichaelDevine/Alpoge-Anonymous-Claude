module

public import Proofs.CoreArithmetic.CoreArithmeticNs3614LogCardSum

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : ConvexMeasureNs2180 B} (t : CoreArithmeticNs3194 D Z W) (T : ConvexMeasureNs1988 B Z W V X) (T₀ : ConvexMeasureNs1988 B Z₀ W₀ V X₀) (s : B → Finset Z₀)
  (H : Finset D.C) (i : D.C)

def convex_measure_le_of_log_lem_6 (ι : Z₀) :
    ∀ p, CoreArithmeticNs2198 Z₀ W₀ X X₀ t → matrix_linear_mem_lem_2650 (fun v => X v × X₀ v) (fun _ : Q D => towerBound Z₀ W₀ t) p → ℚ :=
  IsAbsPropPred52 t (MatrixLinearNs622 (insert i H)) (IsCoreArithmeticExistsPred314 (insert i H)) fun q z => if coreArithmeticDef_1098 D q = some i then ι else z (polynomial_rings_dvd_of_mvpoly_poly_lem D q)

def convex_measure_prop_lem_12 : (∀ p, matrix_linear_mem_lem_2650 (fun v => X v × X₀ v) (fun _ : Q D => towerBound Z₀ W₀ t) p) → ℚ :=
  mvpoly_poly_lin_indep_le_lem (fun h : CoreArithmeticNs2198 Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => convex_measure_le_of_log_lem_6 t H i h.2 p h.1

def drop (b : B) (ι : Z₀) : B → Finset Z₀ := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

def IsCoreArithmeticNePred2 (ι : Z₀) : (∀ p, matrix_linear_mem_lem_2650 (fun v => X v × X₀ v) (fun _ : Q D => towerBound Z₀ W₀ t) p) → ℚ :=
  mvpoly_poly_lin_indep_le_lem (wt t T T₀ (drop s (D.val_fld_816 i) ι)) (convex_measure_le_of_log_lem_6 t H i ι)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] in
theorem core_arithmetic_ne_lem_158 (b : B) (ι : Z₀) (h : CoreArithmeticNs2198 Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = propIndicator (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  rw [wt, wt, ← mul_assoc (propIndicator (_ ≠ ι)), ← prod_eq_lem_524]
  congr 1
  refine core_arithmetic_eq_lem_7614 ((Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S).trans ?_)
  rw [mem_erase, and_assoc]
  refine and_congr_right fun _ => ⟨fun k b' => ?_, fun k => ⟨k b, fun b' _ => k b'⟩⟩
  by_cases e : b' = b
  exacts [e ▸ k.1, k.2 b' e]

omit [Fintype B] [DecidableEq B] in
theorem core_arithmetic_iff_lem_286 {H : Finset D.C} {i : D.C} {q : Q D} :
    MatrixLinearNs622 (insert i H) q ↔ coreArithmeticDef_1098 D q = some i ∨ MatrixLinearNs622 H q := by
  rw [MatrixLinearNs622, MatrixLinearNs622, core_arithmetic_iff_lem_148, or_assoc]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem core_arithmetic_eq_lem_10462 (ι : Z₀) {q : Q D} (hq : coreArithmeticDef_1098 D q ≠ some i) (h : CoreArithmeticNs2198 Z₀ W₀ X X₀ t) (x : towerBound Z₀ W₀ t) :
    convex_measure_le_of_log_lem_6 t H i ι (.inr q) h x = IsAbsPropPred52 t (MatrixLinearNs622 H) (IsCoreArithmeticExistsPred314 H) (fun q z => z (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) (.inr q) h x := by
  simp only [convex_measure_le_of_log_lem_6, IsAbsPropPred52, core_arithmetic_iff_lem_286, core_arithmetic_iff_lem_148, hq, false_or, ite_false]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem core_arithmetic_ne_lem_132 (ι : Z₀) {q : Q D} (hq : coreArithmeticDef_1098 D q = some i) (h : CoreArithmeticNs2198 Z₀ W₀ X X₀ t) (x : towerBound Z₀ W₀ t) :
    convex_measure_le_of_log_lem_6 t H i ι (.inr q) h x = propIndicator (q.isLeft → x.1.2 = h.1.2.2 (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) * propIndicator (x.1.1 = ι) *
      (post t q (core_arithmetic_eq_lem_13762 t q (h.2 ι)) x.2.2 * propIndicator (∀ ι', ι' ≠ ι → x.2.1 ι' = core_arithmetic_eq_lem_13762 t q (h.2 ι'))) := by
  simp only [convex_measure_le_of_log_lem_6, IsAbsPropPred52, gen, core_arithmetic_le_lem_12, core_arithmetic_iff_lem_286, core_arithmetic_iff_lem_148, hq, true_or, ite_true, core_arithmetic_eq_lem_14440 t trivial,
    forall_true_left]

variable {ε γ₀ : ℝ} (hD : D.CoreArithmeticNs3170 ε γ₀)
include hD

theorem sum_eq_lem_54 : convex_measure_prop_lem_12 t T T₀ s H i = IsCoreArithmeticEqPred1650 t T T₀ s (insert i H) + ∑ ι, IsCoreArithmeticNePred2 t T T₀ s H i ι := by
  funext x
  simp only [convex_measure_prop_lem_12, IsCoreArithmeticEqPred1650, IsCoreArithmeticNePred2, mvpoly_poly_lin_indep_le_lem, Fintype.sum_prod_type (α₂ := Z₀), Pi.add_apply, Finset.sum_apply, core_arithmetic_ne_lem_158]
  rw [sum_comm (γ := Z₀), ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have right : ∀ p, IsAbsPropPred52 t (MatrixLinearNs622 (insert i H)) (IsCoreArithmeticExistsPred314 (insert i H)) (fun q z => z (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) p h (x p) =
      convex_measure_le_of_log_lem_6 t H i (h.1.2.1 (D.val_fld_816 i)) p h (x p) := by
    rintro (v | q)
    · rfl
    · by_cases hq : coreArithmeticDef_1098 D q = some i <;> simp only [convex_measure_le_of_log_lem_6, IsAbsPropPred52, hq, ite_true, ite_false]
      rw [core_arithmetic_not_of_abs_lem hD hq]
  simp only [right]
  rw [← sum_eq_lem_1806 (h.1.2.1 (D.val_fld_816 i)) fun ι => wt t T T₀ s h * ∏ p, convex_measure_le_of_log_lem_6 t H i ι p h (x p),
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
  simp only [IsAbsPropPred52, gen, core_arithmetic_eq_lem_9318 t (core_arithmetic_not_lem_2 hi hq), core_arithmetic_not_lem_18 hD hi hq, IsEmpty.forall_iff,
    core_arithmetic_eq_zero_lem_910, mul_one]

theorem core_arithmetic_eq_lem_25314 [Nonempty Z₀] :
    TensorRestricts (convex_measure_prop_lem_12 t T T₀ s H i) (tensorKronecker (IsCoreArithmeticEqPred1650 t T T₀ s H) (IsLogNeZeroPred Z₀ (IsAbsExistsPred304 V fun q => coreArithmeticDef_1098 D q = some i))) := by
  rw [IsCoreArithmeticEqPred1650, IsLogNeZeroPred, core_arithmetic_eq_lem_5604]
  refine core_arithmetic_prop_lem_2024 (Equiv.refl _) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.core_arithmetic_eq_lem_20506 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [convex_measure_le_of_log_lem_6, IsAbsPropPred52]
  by_cases hq : coreArithmeticDef_1098 D q = some i
  · refine Loc.core_arithmetic_prop_lem_8 (fun (x : towerBound Z₀ W₀ t) k => post t q k x.2.2)
      (fun x k => ((x.1, Function.update x.2.1 x.1.1 k, x.2.2), x.1.1)) fun h _ x => ?_
    simp only [core_arithmetic_ne_lem_132 t H i _ hq, core_arithmetic_eq_lem_2718 t hD hi hq, Equiv.refl_apply, core_arithmetic_iff_lem_92, hq,
      forall_true_left, core_arithmetic_ne_lem_88]
    by_cases e : x.1.1 = h.2
    · rw [← e, ← sum_eq_lem_1458 (core_arithmetic_eq_lem_13762 t q (h.1.2 x.1.1)) fun k => post t q k x.2.2, sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp [e]
  · exact Loc.core_arithmetic_eq_lem_20506 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [core_arithmetic_eq_lem_10462 t H i _ hq, hq]

theorem core_arithmetic_prop_lem_1522 (ι : Z₀) : TensorRestricts (tensorKronecker (IsCoreArithmeticNePred2 t T T₀ s H i ι) (wittSubspaceDef_20 t V ∅))
    (tensorKronecker (wittSubspaceDef_20 t V {i}) (IsCoreArithmeticEqPred1650 t T T₀ (drop s (D.val_fld_816 i) ι) H)) := by
  rw [IsCoreArithmeticNePred2, wittSubspaceDef_20, wittSubspaceDef_20, IsCoreArithmeticEqPred1650, core_arithmetic_eq_lem_5604, core_arithmetic_eq_lem_5604]
  refine core_arithmetic_prop_lem_2024 (coreArithmeticDef_1226 t fun _ => only (D.val_fld_816 i) ι) (fun h => ?_) ?_
  · rw [mul_one, one_mul, core_arithmetic_ne_lem_158, core_arithmetic_ne_lem_158]
    by_cases e : h.1.1.2.1 (D.val_fld_816 i) = ι
    · simp [coreArithmeticDef_1226, e]
    have key : ∀ b, ¬only (D.val_fld_816 i) ι b = some (h.1.1.2.1 b) := fun b => by
      rw [only]
      split_ifs with hb
      · exact fun k => e (hb ▸ (Option.some.inj k).symm)
      · simp
    simp only [wt, coreArithmeticDef_1226, matrixLinearDef_956, Equiv.coe_fn_mk, key, ite_false]
  rintro (v | q)
  · exact Loc.core_arithmetic_eq_lem_20506 (fun x => (x.2, x.1)) fun h _ x => by simp [convex_measure_le_of_log_lem_6, IsAbsPropPred52, coreArithmeticDef_866, coreArithmeticDef_1226]
  by_cases hb : polynomial_rings_dvd_of_mvpoly_poly_lem D q = D.val_fld_816 i
  · refine Loc.subst (fun x : towerBound Z₀ W₀ t × MatrixLinearNs1814 t × CoreArithmeticNs96 t => propIndicator (coreArithmeticDef_1098 D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), x.1.1, Function.update x.1.2.1 ι x.2.1, x.1.2.2)) fun h hh x => ?_
    have hc : only (D.val_fld_816 i) ι (polynomial_rings_dvd_of_mvpoly_poly_lem D q) = some ι := ite_eq_left hb
    have hz : h.1.1.2.1 (polynomial_rings_dvd_of_mvpoly_poly_lem D q) ≠ ι := by
      rw [mul_one, core_arithmetic_ne_lem_158] at hh
      exact hb ▸ core_arithmetic_eq_lem_4918 (left_ne_zero_of_mul hh)
    by_cases hq : coreArithmeticDef_1098 D q = some i
    · simp only [core_arithmetic_ne_lem_132 t H i _ hq, core_arithmetic_eq_lem_2718 t hD hi hq, coreArithmeticDef_866, Sum.elim_inr, coreArithmeticDef_1226, Equiv.coe_fn_mk,
        core_arithmetic_eq_lem_1386, core_arithmetic_eq_lem_22814 t _ _ q hc, hc, core_arithmetic_eq_lem_25608 t (core_arithmetic_iff_lem_848 q),
        core_arithmetic_eq_lem_14440 t (core_arithmetic_iff_lem_488.2 hq), core_arithmetic_ne_lem_200, hq, forall_true_left, Option.elim_some]
      ring
    · simp only [core_arithmetic_eq_lem_10462 t H i _ hq, IsAbsPropPred52, gen, coreArithmeticDef_866, Sum.elim_inr, coreArithmeticDef_1226, Equiv.coe_fn_mk,
        core_arithmetic_eq_lem_1386, core_arithmetic_eq_lem_22814 t _ _ q hc, hc, core_arithmetic_eq_lem_25608 t (core_arithmetic_iff_lem_848 q),
        core_arithmetic_eq_lem_25608 t (mt core_arithmetic_iff_lem_488.1 hq), hq, IsEmpty.forall_iff, core_arithmetic_eq_zero_lem_910, one_mul, Option.elim_some]
      rw [mul_left_comm, core_arithmetic_eq_lem_23226 t _ q hz fun ι => core_arithmetic_eq_lem_13762 t q (h.1.2 ι), mul_assoc]
  · have hq : coreArithmeticDef_1098 D q ≠ some i := mt (core_arithmetic_not_of_abs_lem hD) hb
    have hc : only (D.val_fld_816 i) ι (polynomial_rings_dvd_of_mvpoly_poly_lem D q) = none := ite_eq_right hb
    refine Loc.core_arithmetic_eq_lem_20506 (fun x => (x.2, x.1)) fun h _ x => ?_
    simp only [core_arithmetic_eq_lem_10462 t H i _ hq, IsAbsPropPred52, coreArithmeticDef_866, Sum.elim_inr, coreArithmeticDef_1226, Equiv.coe_fn_mk,
      core_arithmetic_eq_lem_1386, core_arithmetic_eq_lem_10428 t _ _ q hc, hc, core_arithmetic_eq_lem_25608 t (core_arithmetic_iff_lem_848 q),
      core_arithmetic_eq_lem_25608 t (mt core_arithmetic_iff_lem_488.1 hq), Option.elim_none, mul_comm]

variable (F : Flat) (y : V → EuclideanPlaneR2) {U : ℝ}
  (hU : ∀ s, IsCoreArithmeticEqPred1650 t T T₀ s H ≠ 0 → F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred1650 t T T₀ s H) (D.coreArithmeticDef_1124 y)) ≤ U)
include hU

theorem log_card_abs_le_lem_8 [Nonempty Z₀] (h0 : convex_measure_prop_lem_12 t T T₀ s H i ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (convex_measure_prop_lem_12 t T T₀ s H i) (D.coreArithmeticDef_1124 y)) ≤
      U + integralDef_36 (D.pos '' {a | D.val_fld_1856 a = some i}) * Real.log (Fintype.card Z₀) := by
  have hres := core_arithmetic_eq_lem_25314 t T T₀ s hD hi
  have hN : IsCoreArithmeticEqPred1650 t T T₀ s H ≠ 0 := fun h => hres.matrix_linear_ne_zero_lem_18 h0 (by rw [h]; exact funext fun _ => zero_mul _)
  refine (F.tensor_liouville_le_lem_2 hres _).trans ((F.tensor_liouville_le_lem_8 ..).trans (add_le_add (hU s hN) ?_))
  rw [log_card_eq_lem_48, abs_eq_lem_1288]
  exact mul_le_mul_of_nonneg_right (abs_le_lem_1818 hD i) (Real.log_natCast_nonneg _)

theorem core_arithmetic_le_lem_2782 (ι : Z₀) (h0 : IsCoreArithmeticNePred2 t T T₀ s H i ι ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticNePred2 t T T₀ s H i ι) (D.coreArithmeticDef_1124 y)) ≤ U - t.matrixLinearDef_886 i := by
  have hres := core_arithmetic_prop_lem_1522 t T T₀ s hD hi ι
  have hN : IsCoreArithmeticEqPred1650 t T T₀ (drop s (D.val_fld_816 i) ι) H ≠ 0 := fun h =>
    hres.matrix_linear_ne_zero_lem_18 (core_arithmetic_ne_zero_lem_108 h0 (sum_ne_zero_lem_84 t)) (by rw [h]; exact funext fun _ => mul_zero _)
  have h := (F.tensor_liouville_le_lem_2 hres (D.coreArithmeticDef_1124 y)).trans (F.tensor_liouville_le_lem_8 ..)
  rw [F.mul _ _ _ h0 (sum_ne_zero_lem_84 t)] at h
  linarith [hU _ hN, sum_le_lem_1182 t F y, sum_le_lem_1462 t hD F y i]

theorem log_card_abs_le_lem_16 [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.PolynomialRingsNs1990 (D.coreArithmeticDef_1124 y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.matrixLinearDef_886 i) (h0 : IsCoreArithmeticEqPred1650 t T T₀ s (insert i H) ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred1650 t T T₀ s (insert i H)) (D.coreArithmeticDef_1124 y)) ≤
      U + integralDef_36 (D.pos '' {a | D.val_fld_1856 a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have hg : F.g (D.coreArithmeticDef_1124 y) ≤ G := (F.convex_measure_le_lem_806 _).trans hG
  have diff_on_diff_exists_lem_8 := Real.log_natCast_nonneg (Fintype.card Z₀)
  have h_log_eq_hyp_6 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have val_fld_4718 : 0 ≤ G * Real.log 2 := mul_nonneg ((F.log_le_lem_16 _).trans hg) h_log_eq_hyp_6.le
  have hV : 0 ≤ integralDef_36 (D.pos '' {a | D.val_fld_1856 a = some i}) * Real.log (Fintype.card Z₀) :=
    mul_nonneg (abs_le_lem_2134 (Set.toFinite _).isBounded) diff_on_diff_exists_lem_8
  set R := (-1 : ℚ) • ∑ ι, IsCoreArithmeticNePred2 t T T₀ s H i ι with hR
  have hsum : IsCoreArithmeticEqPred1650 t T T₀ s (insert i H) = convex_measure_prop_lem_12 t T T₀ s H i + R := by
    rw [sum_eq_lem_54 t T T₀ s H i hD, hR, neg_one_smul, add_neg_cancel_right]
  have h_ne_zero_hyp_504 : R ≠ 0 → F.val (core_arithmetic_eq_lem_4396 R (D.coreArithmeticDef_1124 y)) ≤ U := fun h => by
    have := F.log_card_sum_le_lem_2 _ (D.coreArithmeticDef_1124 y) (core_arithmetic_le_lem_2782 t T T₀ s hD hi F y hU) (right_ne_zero_of_smul h)
    rw [hR, F.smul (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hg diff_on_diff_exists_lem_8]
  rw [hsum] at h0 ⊢
  by_cases hI : convex_measure_prop_lem_12 t T T₀ s H i = 0
  · rw [hI, zero_add] at h0 ⊢
    linarith [h_ne_zero_hyp_504 h0]
  have h_eq_hyp_1148 := log_card_abs_le_lem_8 t T T₀ s hD hi F y hU hI
  by_cases h_step_hyp_14068 : R = 0
  · rw [h_step_hyp_14068, add_zero]
    linarith
  have hunit : F.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := Bool) univ) (D.coreArithmeticDef_1124 y)) ≤ G * Real.log 2 := (div_le_iff₀ h_log_eq_hyp_6).1 hg
  exact (F.add _ _ _ hI h_step_hyp_14068 h0).trans (add_le_add (max_le h_eq_hyp_1148 (by linarith [h_ne_zero_hyp_504 h_step_hyp_14068])) hunit)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
