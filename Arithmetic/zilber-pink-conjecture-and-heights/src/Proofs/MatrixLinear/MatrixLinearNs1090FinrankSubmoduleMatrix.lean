import Proofs.MatrixLinear.MatrixLinearNs1090MatrixSumEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1090
open Matrix Filter Topology PureShimura.L PureShimura.MatrixLinearNs806
variable {n m : ℕ} {L : MatrixMatrixSumStruct n}

section
variable {K : Type} [Field K] {T : Finset ℤ} {P : ℤ → CoreArithmeticNs1920 n K} (h : MatrixLinearNs1280 L T P)
include h
theorem MatrixLinearNs1280.finrank_submodule_matrix_exists_lem (k : ℤ) : P k * P k = P k := by
  by_cases u : k ∈ T
  · conv_rhs => rw [← mul_one (P k), ← h.sum, Finset.mul_sum, Finset.sum_eq_single_of_mem k u fun l _ o => h.matrix_linear_eq_lem_5210 k l o.symm]
  · rw [h.off k u, mul_zero]
theorem MatrixLinearNs1280.left (c : ℤ → K) (k : ℤ) : P k * ∑ l ∈ T, c l • P l = c k • P k ∧ (∑ l ∈ T, c l • P l) * P k = c k • P k := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single k (fun l _ o => by rw [mul_smul_comm, h.matrix_linear_eq_lem_5210 k l o.symm, smul_zero])
    fun u => by rw [h.off k u, zero_mul], Finset.sum_eq_single k (fun l _ o => by rw [smul_mul_assoc, h.matrix_linear_eq_lem_5210 l k o, smul_zero])
    fun u => by rw [h.off k u, mul_zero], mul_smul_comm, smul_mul_assoc, h.finrank_submodule_matrix_exists_lem]
  exact ⟨rfl, rfl⟩
theorem MatrixLinearNs1280.ext {A B : CoreArithmeticNs1920 n K} (e : ∀ k l, P k * A * P l = P k * B * P l) : A = B := by
  rw [← mul_one A, ← one_mul A, ← mul_one B, ← one_mul B, ← h.sum]
  simp only [Finset.mul_sum, Finset.sum_mul, e]
theorem MatrixLinearNs1280.artinGaloisDef_260 {t : K} (t0 : t ≠ 0) : (∑ l ∈ T, t ^ l • P l) * ∑ l ∈ T, t ^ (-l) • P l = 1 ∧ MatrixLinearNs2814 L (∑ l ∈ T, t ^ l • P l) := by
  refine ⟨?_, fun x => h.ext fun k l => ?_⟩
  · rw [Finset.sum_mul, ← h.sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [smul_mul_assoc, (h.left _ k).1, smul_smul, ← zpow_add₀ t0, add_neg_cancel, zpow_zero, one_smul]
  · rw [← mul_assoc, (h.left _ k).1, mul_assoc (P k), mul_assoc (ad L K _), (h.left _ l).2]
    conv_lhs => rw [← one_mulVec x, ← h.sum]
    simp only [sum_mulVec, smul_mulVec, matrix_linear_eq_lem_13338, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm,
      Finset.smul_sum, smul_smul, ← mul_assoc]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases o : k = j + l
    · rw [o, zpow_add₀ t0, mul_comm (t ^ j)]
    · rw [← matrix_linear_eq_lem_13338, h.matrix_linear_le_of_matrix_lem_2 j l k x o, smul_zero, smul_zero]
theorem MatrixLinearNs1280.convexMeasureDef_370 {H : Set (CoreArithmeticNs1920 n K)} : (∀ g ∈ H, FilteredRingGrading P g) ↔ ∀ k, CoreArithmeticNs50 H (⨅ l < k, LinearMap.ker (P l).mulVecLin) := by
  simp only [CoreArithmeticNs50, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun f k g u w a l b => ?_, fun f g u k l b => ext_iff_mulVec.2 fun x => ?_⟩
  · rw [← one_mulVec w, ← h.sum, sum_mulVec, mulVec_sum, mulVec_sum]
    refine Finset.sum_eq_zero fun j _ => (lt_or_ge j k).elim (fun o => by rw [a j o, mulVec_zero, mulVec_zero]) fun o => ?_
    rw [mulVec_mulVec, mulVec_mulVec, f g u j l (b.trans_le o), zero_mulVec]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact f k g u _ (fun j o => by rw [mulVec_mulVec, h.matrix_linear_eq_lem_5210 j k o.ne, zero_mulVec]) l b
end

theorem matrix_linear_eq_lem_11710 : IsLinearRecurrenceEqPred140 := fun S IsMvpolyPolyCardExistsPred10 D ℓ p y m s T P h f x w k linear_recurrence_eq_lem_476 => by
  obtain ⟨c, hc⟩ := ((eventually_all_finset (insert k T)).2 fun l _ => core_arithmetic_eq_lem_16604 (P l)).exists
  obtain ⟨B, b⟩ := IsMvpolyPolyCardExistsPred10 D ℓ y m s (c + c)
  obtain ⟨r, A, -, abelianHeightsDef_526, j, -⟩ := core_arithmetic_exists_lem_586 x x
  have convexMeasureDef_642 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 p.out.ne_zero
  have z : (r : ℚ_[ℓ]) • (fun i => (x i : ℚ_[ℓ])) = fun i => (A i : ℚ_[ℓ]) := funext fun k => by
    simpa [submoduleDef_248] using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun j k).symm
  refine (smul_eq_zero.1 ((mulVec_smul _ _ _).symm.trans ?_)).resolve_left (Nat.cast_ne_zero.2 abelianHeightsDef_526.ne' : (r : ℚ_[ℓ]) ≠ 0)
  rw [z]
  refine norm_le_zero_iff.1 (ge_of_tendsto' (by simpa using (polynomial_rings_eq_lem_2166 (ℓ := ℓ)).mul_const ((ℓ : ℝ) ^ (c : ℤ) * B)) fun t : ℕ => ?_)
  obtain ⟨a1, a2⟩ := h.artinGaloisDef_260 (zpow_ne_zero (t : ℤ) convexMeasureDef_642)
  have := ((hc k (Finset.mem_insert_self _ _)).suppCoeffDef _).trans (mul_le_mul_of_nonneg_left (b _ ⟨IsUnit.of_mul_eq_one _ a1, a2⟩ (fun g u d => by
    rw [inv_eq_right_inv a1, ← add_sub_cancel 1 g, mul_add, add_mul, mul_one, a1, Finset.mul_sum, Finset.sum_mul]
    refine CoreArithmeticNs1746.add (matrix_eq_lem_1458 (ℓ := ℓ) ▸ matrix_linear_iff_lem_1088 1) (CoreArithmeticNs1746.core_arithmetic_prop_lem_8 fun i core_arithmetic_le_lem_4728 => ?_)
    rw [Finset.sum_mul]
    refine CoreArithmeticNs1746.core_arithmetic_prop_lem_8 fun l l1 => ?_
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← _root_.zpow_mul, ← _root_.zpow_mul, ← zpow_add₀ convexMeasureDef_642]
    rcases lt_or_ge l i with o | o
    · rw [mul_sub, sub_mul, f g u i l o, mul_one, h.matrix_linear_eq_lem_5210 l i o.ne, sub_zero, smul_zero]
      exact fun _ _ => norm_zero.trans_le (by positivity)
    · refine ((((hc l (Finset.mem_insert_of_mem l1)).mul d).mul (hc i (Finset.mem_insert_of_mem core_arithmetic_le_lem_4728))).smul _).mono ?_
      have := mul_nonneg (Int.natCast_nonneg t) (sub_nonneg.2 o)
      push_cast
      linarith) A (j ▸ Submodule.smul_mem _ _ w)) (by positivity))
  rw [mulVec_mulVec, (h.left _ k).1, smul_mulVec, norm_smul, ← _root_.zpow_mul, Padic.norm_p_zpow, neg_neg] at this
  rw [le_inv_mul_iff₀ (pow_pos (one_pos.trans sum_le_lem_8) t), ← zpow_natCast, ← zpow_natCast]
  exact (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ sum_le_lem_8.le (by nlinarith [Int.natCast_nonneg t])) (norm_nonneg _)).trans this
theorem core_arithmetic_eq_lem_60 : IsLinearRecurrenceEqPred88 := fun IsMvpolyPolyCoeffNeZeroPred discrDef_16 matrixLinearDef_666 mvpoly_poly_le_lem_86 S matrixLinearDef_1292 p0 D ℓ _ y m j e s T P h f => by
  classical
  obtain ⟨F, θ, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360⟩ := IsMvpolyPolyCoeffNeZeroPred ℓ j e (insert 0 ((T ×ˢ Finset.univ).image fun q : _ × _ × _ => P q.1 q.2.1 q.2.2))
  obtain ⟨D₁, ι, Ω, b⟩ := discrDef_16 D F f1 (linear_recurrence_eq_lem_836.natDegree_pos.trans_le Polynomial.natDegree_map_le) f2
  obtain ⟨P₁, h1, h2, h3⟩ := matrixLinearDef_666 ℓ j D D₁ F ι Ω θ T P b linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 h fun k x z => linear_recurrence_eq_lem_360 _ (by
    by_cases u : k ∈ T
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mk_mem_product u (Finset.mem_univ (x, z))))
    · rw [h.off k u]; exact Finset.mem_insert_self _ _)
  obtain ⟨g1, g2, -⟩ := matrixLinearDef_1292 D ℓ y m
  obtain ⟨s', d⟩ := g2 _ (artinGaloisDef (ℓ := ℓ) 2)
  have m' := matrix_linear_eq_lem_13516 (b.hom.2 y m)
  have k : D.submoduleDef_14 y ≤ (D₁.submoduleDef_14 (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 ι) *ᵥ y)).comap (matrixMatrixDef_106 ι).mulVecLin := MatrixLinearNs44.matrix_linear_le_lem_1848 ⟨m, fun x u z w => Submodule.mem_comap.2
    ((congrArg (· ∈ D₁.submoduleDef_14 _) ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ z) (b.hom.1 x)).trans (mulVec_mulVec _ _ _).symm))).mpr
      (m'.2.1 _ u _ w)), matrix_linear_iff_lem_1258.2 fun φ => Submodule.mem_comap.2 ((congrArg (· ∈ D₁.submoduleDef_14 _) (matrix_iff_lem_134 φ _ y)).mp (matrix_linear_iff_lem_1258.1 m'.2.2 φ))⟩
  refine h2 _ fun x w => p0 D₁ ℓ _ m'.1 (s ∪ s') T P₁ h1 (fun g₁ ⟨σ, v, a, v1, v2⟩ => ?_) x (Submodule.map_le_iff_le_comap.2 k w)
  · obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := d σ fun z w => a z (Finset.mem_union_right _ w)
    obtain ⟨g, l, -⟩ := (g1 σ u u1).1
    have c := mvpoly_poly_le_lem_86 D D₁ _ _ F ι Ω σ y u v b u1 v1
    exact h3 g g₁ (artin_galois_eventually_lem_6 l v2 fun N q => (c N q).1) (artin_galois_eventually_lem_6 v2 v2 fun N q => (c N q).2)
      (f g ⟨σ, u, fun z w => a z (Finset.mem_union_left _ w), u1, l⟩ (matrix_linear_eq_lem_11254 l core_arithmetic_eq_lem_20322))

end PureShimura.MatrixLinearNs1090
