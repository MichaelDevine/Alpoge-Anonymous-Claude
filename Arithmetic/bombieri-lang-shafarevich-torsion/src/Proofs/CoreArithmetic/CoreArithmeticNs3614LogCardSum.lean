module

public import Proofs.CoreArithmetic.CoreArithmeticNs3614CoreArithmetic2916

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
variable {B Z W V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {D : ConvexMeasureNs2180 B}
  (t : CoreArithmeticNs3194 D Z W)

theorem log_card_sum_eq_lem_16 : ∑ b, t.core_arithmetic_eq_lem_36 b = ∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b) * Real.log (Fintype.card t.MatrixLinearNs380) +
    ∑ j, D.mvpolyPolySuppDef j * Real.log (Fintype.card t.AbelianHeightsNs490) := by
  simp only [CoreArithmeticNs3194.core_arithmetic_eq_lem_36, sum_add_distrib, ← mul_sum, ← sum_mul, sum_fiberwise]
  ring

theorem core_arithmetic_eq_lem_9664 :
    TensorRestricts (tensorKronecker (core_arithmetic_eq_lem_23790 (fun _ : B => t.MatrixLinearNs380) fun b => IsAbsExistsPred304 V fun q : Q D => q.isLeft ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b)
      (core_arithmetic_eq_lem_23790 (fun _ : D.J => t.AbelianHeightsNs490) fun j => IsAbsExistsPred304 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (wittSubspaceDef_20 t V ∅) := by
  rw [core_arithmetic_eq_lem_23790, core_arithmetic_eq_lem_23790, core_arithmetic_eq_lem_5604]
  refine core_arithmetic_prop_lem_2024 (Equiv.refl _) (fun _ => one_mul _) ?_
  rintro (v | q)
  · exact Loc.core_arithmetic_eq_lem_20506 (fun _ => Classical.arbitrary _) fun h _ x => by simp [coreArithmeticDef_866, ConvexMeasureNs1208]
  have hf : ∀ (h : ComplexAnalyticNs196 t) (k : MatrixLinearNs1814 t), coreArithmeticDef_866 t V ∅ (.inr q) h (k, Classical.arbitrary _) = propIndicator (k = core_arithmetic_eq_lem_13762 t q h) :=
    fun h k => core_arithmetic_eq_lem_25608 t (core_arithmetic_iff_lem_848 q) ..
  rcases q with a | j | j
  · exact Loc.core_arithmetic_eq_lem_13762 (core_arithmetic_eq_lem_13762 t (.inl a)) _ (fun x k => propIndicator (x.1 (D.node a) = k.1)) (fun h _ => hf h)
      fun h _ x => by simp [core_arithmetic_eq_lem_13762, polynomial_rings_dvd_of_mvpoly_poly_lem, ConvexMeasureNs1208]
  · exact Loc.core_arithmetic_eq_lem_13762 (core_arithmetic_eq_lem_13762 t (.inr (.inl j))) _ (fun x k => propIndicator (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [core_arithmetic_eq_lem_13762, ConvexMeasureNs1208]
  · exact Loc.core_arithmetic_eq_lem_13762 (core_arithmetic_eq_lem_13762 t (.inr (.inr j))) _ (fun x k => propIndicator (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [core_arithmetic_eq_lem_13762, ConvexMeasureNs1208]

theorem sum_ne_zero_lem_84 : wittSubspaceDef_20 t V ∅ ≠ 0 :=
  (core_arithmetic_eq_lem_9664 t).matrix_linear_ne_zero_lem_18 (core_arithmetic_ne_zero_lem_108 (log_card_sum_ne_zero_lem_4 _ _) (log_card_sum_ne_zero_lem_4 _ _))

theorem sum_le_lem_1182 (F : Flat) (y : V → EuclideanPlaneR2) :
    ∑ b, t.core_arithmetic_eq_lem_36 b ≤ F.val (core_arithmetic_eq_lem_4396 (wittSubspaceDef_20 t V ∅) (D.coreArithmeticDef_1124 y)) := by
  have h := F.tensor_liouville_le_lem_2 (core_arithmetic_eq_lem_9664 t) (D.coreArithmeticDef_1124 y)
  rw [F.mul _ _ _ (log_card_sum_ne_zero_lem_4 _ _) (log_card_sum_ne_zero_lem_4 _ _), log_card_sum_eq_lem_20, log_card_sum_eq_lem_20] at h
  simpa only [abs_eq_lem_1288, abs_eq_lem_38, matrix_abs_eq_zero_lem_10, log_card_sum_eq_lem_16] using h

def WittSubspacePointsNs4 (H : Finset D.C) : Q D → Prop
  | .inr (.inr j) => D.val_fld_3616 j ∈ H
  | q => ¬IsCoreArithmeticExistsPred314 H q

def absDef_108 (H : Finset D.C) : V ⊕ Q D → ComplexAnalyticNs196 t × CoreArithmeticNs96 t → MatrixLinearNs1814 t × CoreArithmeticNs96 t → ℚ
  | .inl _, _, _ => 1
  | .inr (.inl a), h, x => artinGaloisDef_450 t (IsCoreArithmeticExistsPred314 H (.inl a)) (.inl a) (core_arithmetic_eq_lem_13762 t (.inl a) h.1) x.1 x.2
  | .inr (.inr (.inl j)), h, x =>
    propIndicator (x.2 j = h.2 j) * if D.val_fld_3616 j ∈ H then 1 else propIndicator (x.1 = core_arithmetic_eq_lem_13762 t (.inr (.inl j)) h.1)
  | .inr (.inr (.inr j)), h, x => propIndicator (x.1 = core_arithmetic_eq_lem_13762 t (.inr (.inr j)) h.1) *
    if D.val_fld_3616 j ∈ H then t.η j (h.1.1 (D.convexMeasureDef_774 j)) (h.2 j) (h.1.2 j) else 1

omit [Fintype B] [DecidableEq B] in
theorem core_arithmetic_iff_lem_160 {H : Finset D.C} {j : D.J} : IsCoreArithmeticExistsPred314 H (.inr (.inl j)) ↔ D.val_fld_3616 j ∈ H := by simp [IsCoreArithmeticExistsPred314, coreArithmeticDef_1098]

omit [Fintype B] [DecidableEq B] in
theorem core_arithmetic_eq_lem_24608 {H : Finset D.C} {j : D.J} : ¬IsCoreArithmeticExistsPred314 H (.inr (.inr j)) := by simp [IsCoreArithmeticExistsPred314, coreArithmeticDef_1098]

omit [DecidableEq V] in
theorem core_arithmetic_eq_lem_5406 (H : Finset D.C) : wittSubspaceDef_20 t V H = mvpoly_poly_lin_indep_le_lem (fun _ => 1) (absDef_108 t H) := by
  funext x
  simp only [wittSubspaceDef_20, mvpoly_poly_lin_indep_le_lem, one_mul, Fintype.sum_prod_type (α₁ := ComplexAnalyticNs196 t)]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_eq_single (fun j => (x (.inr (.inr (.inl j)))).2 j) fun o ho => ?_]
  · simp only [Fintype.prod_sum_type, coreArithmeticDef_866, absDef_108, Sum.elim_inl, Sum.elim_inr, ← prod_mul_distrib]
    congr 2
    refine prod_congr rfl fun j _ => ?_
    rw [core_arithmetic_eq_lem_25608 t core_arithmetic_eq_lem_24608]
    by_cases hj : D.val_fld_3616 j ∈ H
    · simp [core_arithmetic_eq_lem_14440 t (core_arithmetic_iff_lem_160.2 hj), hj, post, core_arithmetic_eq_lem_13762, mul_comm]
    · simp [core_arithmetic_eq_lem_25608 t (mt core_arithmetic_iff_lem_160.1 hj), hj]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j)))) (by simp [absDef_108, core_arithmetic_eq_zero_lem_742 hj.symm])

theorem core_arithmetic_mem_lem_468 (H : Finset D.C) :
    TensorRestricts (wittSubspaceDef_20 t V H) (tensorKronecker (tensorKronecker (core_arithmetic_eq_lem_23790 (fun _ : B => t.MatrixLinearNs380) fun b => IsAbsExistsPred304 V fun q : Q D => WittSubspacePointsNs4 H q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b)
      (core_arithmetic_eq_lem_23790 (fun _ : D.J => t.AbelianHeightsNs490) fun j => IsAbsExistsPred304 V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.val_fld_3616 j ∉ H ∧ q = .inr (.inl j))))
      (core_arithmetic_eq_lem_23790 t.Dc fun j => IsAbsExistsPred304 V fun q : Q D => q = .inr (.inl j) ∨ (D.val_fld_3616 j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [core_arithmetic_eq_lem_5406, core_arithmetic_eq_lem_23790, core_arithmetic_eq_lem_23790, core_arithmetic_eq_lem_23790, core_arithmetic_eq_lem_5604, core_arithmetic_eq_lem_5604]
  refine core_arithmetic_prop_lem_2024 (Equiv.refl _) (fun _ => by simp) fun p => ?_
  refine Loc.core_arithmetic_prop_lem_1552 (core_arithmetic_eq_lem_6966 (core_arithmetic_eq_lem_6966 (core_arithmetic_prop_lem_2674 _ p) (core_arithmetic_prop_lem_2674 _ p))
    (core_arithmetic_prop_lem_2674 _ p)) id (absDef_108 t H p) ?_ (fun h _ y => by rw [prod_eq_lem_524, prod_eq_lem_524]; rfl) fun _ _ _ => rfl
  rintro h h' ⟨⟨hl, hm⟩, hc⟩
  funext x
  rcases p with v | a | j | j
  · rfl
  · by_cases ha : IsCoreArithmeticExistsPred314 H (.inl a)
    · simp [absDef_108, core_arithmetic_eq_lem_14440 t ha, post]
    · simp [absDef_108, core_arithmetic_eq_lem_13762, hl (D.node a) (core_arithmetic_iff_lem_92.2 ⟨ha, rfl⟩)]
  · have hcj := hc j (by simp)
    by_cases hj : D.val_fld_3616 j ∈ H
    · simp [absDef_108, hj, hcj]
    · simp [absDef_108, core_arithmetic_eq_lem_13762, hj, hcj, hm j (by simp [hj]), hl (D.convexMeasureDef_774 j) (core_arithmetic_iff_lem_92.2 ⟨mt core_arithmetic_iff_lem_160.1 hj, rfl⟩)]
  · have h_le_hyp_3750 := hm j (by simp)
    by_cases hj : D.val_fld_3616 j ∈ H
    · simp [absDef_108, core_arithmetic_eq_lem_13762, hj, h_le_hyp_3750, hc j (by simp [hj]), hl (D.convexMeasureDef_774 j) (core_arithmetic_iff_lem_92.2 ⟨hj, rfl⟩)]
    · simp [absDef_108, core_arithmetic_eq_lem_13762, hj, h_le_hyp_3750]

theorem log_card_abs_le_lem_14 (F : Flat) (y : V → EuclideanPlaneR2) (H : Finset D.C) :
    F.val (core_arithmetic_eq_lem_4396 (wittSubspaceDef_20 t V H) (D.coreArithmeticDef_1124 y)) ≤
      ∑ b, integralDef_36 (coreArithmeticDef_2916 D '' {q | WittSubspacePointsNs4 H q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b}) * Real.log (Fintype.card t.MatrixLinearNs380) +
        ∑ j, D.mvpolyPolySuppDef j * Real.log (Fintype.card t.AbelianHeightsNs490) - ∑ j with D.val_fld_3616 j ∈ H,
          D.mvpolyPolySuppDef j * (Real.log (Fintype.card t.AbelianHeightsNs490) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.tensor_liouville_le_lem_2 (core_arithmetic_mem_lem_468 t H) _).trans ?_
  rw [F.mul _ _ _ (core_arithmetic_ne_zero_lem_108 (log_card_sum_ne_zero_lem_4 _ _) (log_card_sum_ne_zero_lem_4 _ _)) (log_card_sum_ne_zero_lem_4 _ _),
    F.mul _ _ _ (log_card_sum_ne_zero_lem_4 _ _) (log_card_sum_ne_zero_lem_4 _ _), log_card_sum_eq_lem_20, log_card_sum_eq_lem_20, log_card_sum_eq_lem_20, add_assoc, add_sub_assoc,
    sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  simp only [abs_eq_lem_1288]
  refine add_le_add le_rfl (sum_le_sum fun j _ => le_of_eq ?_)
  by_cases hj : D.val_fld_3616 j ∈ H
  · simp only [hj, not_true, false_and, or_false, true_and, abs_eq_zero_lem_460, matrix_abs_eq_zero_lem_10, ite_true]
    ring
  · simp only [hj, not_false_iff, false_and, or_false, true_and, abs_eq_zero_lem_460, or_comm (a := _ = Sum.inr (Sum.inr j)),
      matrix_abs_eq_zero_lem_10, ite_false]
    ring

variable {ε γ₀ : ℝ} (hD : D.CoreArithmeticNs3170 ε γ₀)
include hD

theorem sum_le_lem_1306 (F : Flat) (y : V → EuclideanPlaneR2) :
    F.val (core_arithmetic_eq_lem_4396 (wittSubspaceDef_20 t V ∅) (D.coreArithmeticDef_1124 y)) ≤ ∑ b, t.core_arithmetic_eq_lem_36 b := by
  refine (log_card_abs_le_lem_14 t F y ∅).trans ?_
  simp only [notMem_empty, filter_false, sum_empty, sub_zero, log_card_sum_eq_lem_16]
  exact add_le_add (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (abs_le_lem_916 hD fun _ h => h.2)
    (Real.log_natCast_nonneg _)) le_rfl

omit [Fintype B] in
theorem abs_le_lem_1886 (i : D.C) :
    integralDef_36 (coreArithmeticDef_2916 D '' {q | WittSubspacePointsNs4 {i} q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = D.val_fld_816 i}) ≤ integralDef_36 (D.mvpoly_poly_val_exists_lem (D.val_fld_816 i)) - D.sumDef_326 i := by
  refine le_trans (abs_le_lem_514 ?_ ((Set.toFinite _).union (Set.toFinite _)).isBounded) (hD.rem i)
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact .inl ⟨a, ⟨hq.2, fun h => hq.1 (core_arithmetic_iff_lem_488.2 h)⟩, rfl⟩
  · exact .inl ⟨D.convexMeasureDef_372 j, ⟨hq.2, fun h => hq.1 (core_arithmetic_iff_lem_488.2 ((hD.prop_fld_1060 j).symm.trans h))⟩, rfl⟩
  · exact .inr ⟨j, mem_singleton.1 hq.1, rfl⟩

theorem sum_le_lem_1462 (F : Flat) (y : V → EuclideanPlaneR2) (i : D.C) :
    F.val (core_arithmetic_eq_lem_4396 (wittSubspaceDef_20 t V {i}) (D.coreArithmeticDef_1124 y)) ≤ ∑ b, t.core_arithmetic_eq_lem_36 b - t.matrixLinearDef_886 i := by
  refine (log_card_abs_le_lem_14 t F y {i}).trans ?_
  have h : ∑ b, integralDef_36 (coreArithmeticDef_2916 D '' {q | WittSubspacePointsNs4 {i} q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b}) ≤ ∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b) - D.sumDef_326 i := by
    rw [← add_sum_erase _ _ (mem_univ (D.val_fld_816 i)), ← add_sum_erase _ _ (mem_univ (D.val_fld_816 i))]
    have := sum_le_sum (s := univ.erase (D.val_fld_816 i)) fun b _ =>
      abs_le_lem_916 (r := fun q => WittSubspacePointsNs4 {i} q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b) hD fun _ h => h.2
    linarith [abs_le_lem_1886 hD i]
  have := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg (Fintype.card t.MatrixLinearNs380))
  simp only [mem_singleton, log_card_sum_eq_lem_16, CoreArithmeticNs3194.matrixLinearDef_886, ← sum_mul]
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
