module

public import Proofs.CoreArithmetic.CoreArithmeticNs3614CoreArithmetic2916Part2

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
      (core_arithmetic_eq_lem_23790 (fun _ : D.J => t.AbelianHeightsNs490) fun j =>
        IsAbsExistsPred304 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (wittSubspaceDef_20 t V ∅) := by
  rw [core_arithmetic_eq_lem_23790, core_arithmetic_eq_lem_23790, core_arithmetic_eq_lem_5604, wittSubspaceDef_20]
  refine core_arithmetic_prop_lem_2024 (Equiv.refl _) (fun _ => mul_one 1) fun p => ?_
  rcases p with v | a | j | j
  · exact Loc.core_arithmetic_eq_lem_20506 (fun _ => Classical.arbitrary (MatrixLinearNs1814 t × CoreArithmeticNs96 t)) fun h _ y => by
      simp [ConvexMeasureNs1208, coreArithmeticDef_866]
  · exact Loc.core_arithmetic_eq_lem_13762 (core_arithmetic_eq_lem_13762 t _) (fun k => (k, Classical.arbitrary (CoreArithmeticNs96 t)))
      (fun y k => propIndicator (y.1 (D.node a) = k.1)) (fun h _ k => core_arithmetic_eq_lem_25608 t (core_arithmetic_iff_lem_848 _) _ _ _ _)
      fun h _ y => by simp [ConvexMeasureNs1208, core_arithmetic_eq_lem_13762, polynomial_rings_dvd_of_mvpoly_poly_lem]
  all_goals
    exact Loc.core_arithmetic_eq_lem_13762 (core_arithmetic_eq_lem_13762 t _) (fun k => (k, Classical.arbitrary (CoreArithmeticNs96 t)))
      (fun y k => propIndicator (y.2 j = k.2)) (fun h _ k => core_arithmetic_eq_lem_25608 t (core_arithmetic_iff_lem_848 _) _ _ _ _)
      fun h _ y => by simp [ConvexMeasureNs1208, core_arithmetic_eq_lem_13762, polynomial_rings_dvd_of_mvpoly_poly_lem]

theorem sum_ne_zero_lem_84 : wittSubspaceDef_20 t V ∅ ≠ 0 :=
  (core_arithmetic_eq_lem_9664 t).matrix_linear_ne_zero_lem_18 (core_arithmetic_ne_zero_lem_108 (log_card_sum_ne_zero_lem_4 _ _) (log_card_sum_ne_zero_lem_4 _ _))

theorem sum_le_lem_1182 (F : Flat) (y : V → EuclideanPlaneR2) :
    ∑ b, t.core_arithmetic_eq_lem_36 b ≤ F.val (core_arithmetic_eq_lem_4396 (wittSubspaceDef_20 t V ∅) (D.coreArithmeticDef_1124 y)) := by
  refine Eq.trans_le ?_ (F.tensor_liouville_le_lem_2 (core_arithmetic_eq_lem_9664 t) _)
  rw [F.mul _ _ _ (log_card_sum_ne_zero_lem_4 _ _) (log_card_sum_ne_zero_lem_4 _ _), log_card_sum_eq_lem_20, log_card_sum_eq_lem_20, log_card_sum_eq_lem_16]
  simp only [abs_eq_lem_1288, abs_eq_lem_38, matrix_abs_eq_zero_lem_10]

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
theorem core_arithmetic_iff_lem_160 {H : Finset D.C} {j : D.J} : IsCoreArithmeticExistsPred314 H (.inr (.inl j)) ↔ D.val_fld_3616 j ∈ H := by
  simp [IsCoreArithmeticExistsPred314, coreArithmeticDef_1098]

omit [Fintype B] [DecidableEq B] in
theorem core_arithmetic_eq_lem_24608 {H : Finset D.C} {j : D.J} : ¬IsCoreArithmeticExistsPred314 H (.inr (.inr j)) := by
  simp [IsCoreArithmeticExistsPred314, coreArithmeticDef_1098]

omit [DecidableEq V] in
theorem core_arithmetic_eq_lem_5406 (H : Finset D.C) : wittSubspaceDef_20 t V H = mvpoly_poly_lin_indep_le_lem (fun _ => 1) (absDef_108 t H) := by
  funext x
  simp only [wittSubspaceDef_20, mvpoly_poly_lin_indep_le_lem, Fintype.sum_prod_type, one_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_eq_single fun j => (x (.inr (.inr (.inl j)))).2 j]
  · simp only [Fintype.prod_sum_type, ← prod_mul_distrib]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (prod_congr rfl fun j _ => ?_))
    dsimp only [coreArithmeticDef_866, absDef_108, Sum.elim_inr]
    by_cases hj : D.val_fld_3616 j ∈ H
    · rw [core_arithmetic_eq_lem_14440 t (core_arithmetic_iff_lem_160.2 hj), core_arithmetic_eq_lem_25608 t core_arithmetic_eq_lem_24608, if_pos hj, if_pos hj]
      simp [post, core_arithmetic_eq_lem_13762, mul_comm]
    · rw [core_arithmetic_eq_lem_25608 t (mt core_arithmetic_iff_lem_160.1 hj), core_arithmetic_eq_lem_25608 t core_arithmetic_eq_lem_24608, if_neg hj, if_neg hj]
      simp
  · intro o ho
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j))))
      (mul_eq_zero_of_left (core_arithmetic_eq_zero_lem_742 (Ne.symm hj)) _)

theorem core_arithmetic_mem_lem_468 (H : Finset D.C) :
    TensorRestricts (wittSubspaceDef_20 t V H) (tensorKronecker (tensorKronecker (core_arithmetic_eq_lem_23790 (fun _ : B => t.MatrixLinearNs380) fun b =>
            IsAbsExistsPred304 V fun q : Q D => WittSubspacePointsNs4 H q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b)
      (core_arithmetic_eq_lem_23790 (fun _ : D.J => t.AbelianHeightsNs490) fun j => IsAbsExistsPred304 V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.val_fld_3616 j ∉ H ∧ q = .inr (.inl j))))
      (core_arithmetic_eq_lem_23790 t.Dc fun j =>
        IsAbsExistsPred304 V fun q : Q D => q = .inr (.inl j) ∨ (D.val_fld_3616 j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [core_arithmetic_eq_lem_5406, core_arithmetic_eq_lem_23790, core_arithmetic_eq_lem_23790, core_arithmetic_eq_lem_23790, core_arithmetic_eq_lem_5604, core_arithmetic_eq_lem_5604]
  refine core_arithmetic_prop_lem_2024 (Equiv.refl _) (fun _ => by simp) fun p => Loc.core_arithmetic_prop_lem_1552
    (core_arithmetic_eq_lem_6966 (core_arithmetic_eq_lem_6966 (core_arithmetic_prop_lem_2674 _ p) (core_arithmetic_prop_lem_2674 _ p))
      (core_arithmetic_prop_lem_2674 _ p)) id (absDef_108 t H p) ?_ (fun h _ y => by rw [prod_eq_lem_524, prod_eq_lem_524] <;> rfl)
    fun _ _ _ => rfl
  rintro a b ⟨⟨h1, h2⟩, h3⟩
  funext x
  rcases p with v | c | j | j
  · rfl
  · by_cases hA : IsCoreArithmeticExistsPred314 H (.inl c)
    · simp only [absDef_108, core_arithmetic_eq_lem_14440 t hA]; rfl
    · simp only [absDef_108, core_arithmetic_eq_lem_13762, h1 (D.node c) (core_arithmetic_iff_lem_92.2 ⟨hA, rfl⟩)]
  · have matrix_linear_eq_lem_9940 := h3 j (core_arithmetic_iff_lem_92.2 (Or.inl rfl))
    by_cases hj : D.val_fld_3616 j ∈ H
    · simp only [absDef_108, if_pos hj, matrix_linear_eq_lem_9940]
    · simp only [absDef_108, if_neg hj, core_arithmetic_eq_lem_13762, matrix_linear_eq_lem_9940,
        h1 (D.convexMeasureDef_774 j) (core_arithmetic_iff_lem_92.2 ⟨mt core_arithmetic_iff_lem_160.1 hj, rfl⟩),
        h2 j (core_arithmetic_iff_lem_92.2 (Or.inr ⟨hj, rfl⟩))]
  · have e2 := h2 j (core_arithmetic_iff_lem_92.2 (Or.inl rfl))
    by_cases hj : D.val_fld_3616 j ∈ H
    · simp only [absDef_108, if_pos hj, core_arithmetic_eq_lem_13762, e2, h1 (D.convexMeasureDef_774 j) (core_arithmetic_iff_lem_92.2 ⟨hj, rfl⟩),
        h3 j (core_arithmetic_iff_lem_92.2 (Or.inr ⟨hj, rfl⟩))]
    · simp only [absDef_108, if_neg hj, core_arithmetic_eq_lem_13762, e2]

theorem log_card_abs_le_lem_14 (F : Flat) (y : V → EuclideanPlaneR2) (H : Finset D.C) :
    F.val (core_arithmetic_eq_lem_4396 (wittSubspaceDef_20 t V H) (D.coreArithmeticDef_1124 y)) ≤
      ∑ b, integralDef_36 (coreArithmeticDef_2916 D '' {q | WittSubspacePointsNs4 H q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b}) * Real.log (Fintype.card t.MatrixLinearNs380) +
        ∑ j, D.mvpolyPolySuppDef j * Real.log (Fintype.card t.AbelianHeightsNs490) - ∑ j with D.val_fld_3616 j ∈ H,
          D.mvpolyPolySuppDef j * (Real.log (Fintype.card t.AbelianHeightsNs490) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.tensor_liouville_le_lem_2 (core_arithmetic_mem_lem_468 t H) _).trans_eq ?_
  rw [F.mul _ _ _ (core_arithmetic_ne_zero_lem_108 (log_card_sum_ne_zero_lem_4 _ _) (log_card_sum_ne_zero_lem_4 _ _)) (log_card_sum_ne_zero_lem_4 _ _),
    F.mul _ _ _ (log_card_sum_ne_zero_lem_4 _ _) (log_card_sum_ne_zero_lem_4 _ _), log_card_sum_eq_lem_20, log_card_sum_eq_lem_20, log_card_sum_eq_lem_20, sum_filter,
    add_assoc, add_sub_assoc, ← sum_sub_distrib, ← sum_add_distrib]
  simp only [abs_eq_lem_1288]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : D.val_fld_3616 j ∈ H <;>
    simp only [hj, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or,
      or_comm, abs_eq_zero_lem_460, matrix_abs_eq_zero_lem_10, ↓reduceIte] <;> ring

variable {ε γ₀ : ℝ} (hD : D.CoreArithmeticNs3170 ε γ₀)
include hD

theorem sum_le_lem_1306 (F : Flat) (y : V → EuclideanPlaneR2) :
    F.val (core_arithmetic_eq_lem_4396 (wittSubspaceDef_20 t V ∅) (D.coreArithmeticDef_1124 y)) ≤ ∑ b, t.core_arithmetic_eq_lem_36 b := by
  refine (log_card_abs_le_lem_14 t F y ∅).trans ?_
  simp only [log_card_sum_eq_lem_16, notMem_empty, filter_false, sum_empty, sub_zero, add_le_add_iff_right]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (abs_le_lem_916 hD fun q h => h.2)
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))

omit [Fintype B] in
theorem abs_le_lem_1886 (i : D.C) :
    integralDef_36 (coreArithmeticDef_2916 D '' {q | WittSubspacePointsNs4 {i} q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = D.val_fld_816 i}) ≤
      integralDef_36 (D.mvpoly_poly_val_exists_lem (D.val_fld_816 i)) - D.sumDef_326 i := by
  have hR : (D.IsCombinatoricsGraphLtPred14 i).Finite := (Set.toFinite _).union (Set.toFinite _)
  refine (abs_le_lem_514 ?_ hR.isBounded).trans (hD.rem i)
  rintro _ ⟨a | j | j, ⟨hk, hn⟩, rfl⟩
  · exact Or.inl ⟨a, ⟨hn, fun h => hk ⟨i, mem_singleton_self i, h⟩⟩, rfl⟩
  · exact Or.inl ⟨D.convexMeasureDef_372 j,
      ⟨hn, fun h => hk ⟨i, mem_singleton_self i, (hD.prop_fld_1060 j).symm.trans h⟩⟩, rfl⟩
  · exact Or.inr ⟨j, mem_singleton.1 hk, rfl⟩

theorem sum_le_lem_1462 (F : Flat) (y : V → EuclideanPlaneR2) (i : D.C) :
    F.val (core_arithmetic_eq_lem_4396 (wittSubspaceDef_20 t V {i}) (D.coreArithmeticDef_1124 y)) ≤ ∑ b, t.core_arithmetic_eq_lem_36 b - t.matrixLinearDef_886 i := by
  have hL : 0 ≤ Real.log (Fintype.card t.MatrixLinearNs380) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  refine (log_card_abs_le_lem_14 t F y {i}).trans ?_
  rw [log_card_sum_eq_lem_16, CoreArithmeticNs3194.matrixLinearDef_886, ← add_sum_erase _ _ (mem_univ (D.val_fld_816 i)),
    ← add_sum_erase _ _ (mem_univ (D.val_fld_816 i))]
  simp only [mem_singleton]
  linarith [mul_le_mul_of_nonneg_right (abs_le_lem_1886 hD i) hL,
    sum_le_sum fun b (_ : b ∈ univ.erase (D.val_fld_816 i)) => mul_le_mul_of_nonneg_right
      (abs_le_lem_916 hD (r := fun q => WittSubspacePointsNs4 {i} q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b) fun q h => h.2) hL]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
