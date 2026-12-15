import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module

theorem matrix_linear_mem_lem_48 {n : ℕ} {L L' : MatrixMatrixSumStruct n} {g g' : CoreArithmeticNs1920 n ℝ} (e : g * g' = 1) (h : ∀ x, g * ad L ℝ x = ad L' ℝ (g *ᵥ x) * g)
    {x : IsPolynomialRingsEqPred490 n ℝ} (a : g *ᵥ x ∈ matrix_linear_nonempty_lem_12 L') : x ∈ matrix_linear_nonempty_lem_12 L := by
  have e' := mul_eq_one_comm.1 e
  have k : gᵀ * matrix_linear_mem_lem_2370 L' ℝ * g = matrix_linear_mem_lem_2370 L ℝ := mvpoly_poly_coeff_eq_lem_76 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, ← mul_one (_ * _), ← e,
      ← mul_assoc, trace_mul_comm, mul_assoc, ← h, ← mul_assoc _ g, ← h, mul_assoc g, ← mul_assoc g', e', one_mul]
  have p := fun m => (SemiconjBy.pow_right (h x) m).eq
  have u : IsUnit g := ⟨⟨g, g', e, e'⟩, rfl⟩
  refine ⟨u.mul_left_cancel (by rw [p, a.1, mul_neg, h, neg_mul]), ?_⟩
  convert a.2.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 u) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← k]
  simp only [mul_neg, neg_mul, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, p, mul_one, one_mul]

variable {D D' : PolynomialRingsNs280} {α : Matrix (Fin D'.n) (Fin D.n) ℚ}
theorem submodule_abs_mem_lem_16 (h : D.Hom D' α) (x : IsPolynomialRingsEqPred490 D.n ℝ) : submoduleMatrixMatrixDef_2 α * ad D.L ℝ x = ad D'.L ℝ (submoduleMatrixMatrixDef_2 α *ᵥ x) * submoduleMatrixMatrixDef_2 α := by
  induction (matrix_linear_mem_lem_2534 : x ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    rw [matrix_eq_lem_1592, matrix_eq_lem_2154, matrix_eq_lem_2154, ← matrix_eq_lem_2850, h.1, matrix_eq_lem_2850]
  | zero => simp [sum_eq_zero_lem_176]
  | add x z _ _ a b => rw [mulVec_add, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => rw [mulVec_smul, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, Matrix.mul_smul, Matrix.smul_mul, a]
theorem bij_subset_lem (h : D.MatrixLinearNs62 D' α) : Function.Bijective (submoduleMatrixMatrixDef_2 α).mulVec ∧ D'.X ⊆ (submoduleMatrixMatrixDef_2 α).mulVec '' D.X := by
  have k := submodule_abs_mem_lem_16 h.2.2
  obtain ⟨⟨n, L, y, hy⟩, n', L', y', hy'⟩ := D, D'
  obtain ⟨h1, rfl : n = n', -, h2⟩ := h
  obtain ⟨u, hu⟩ := (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h1.trans (finrank_fin_fun ℚ).symm)))).map (Rat.castHom ℝ).mapMatrix
  replace hu : submoduleMatrixMatrixDef_2 α = u.1 := hu.symm
  replace h2 : submoduleMatrixMatrixDef_2 α *ᵥ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L' y' := h2 y (mem_connectedComponentIn hy)
  rw [hu] at k h2 ⊢
  have e : ∀ x, u.1 *ᵥ u⁻¹.1 *ᵥ x = x := fun x => by rw [mulVec_mulVec, u.mul_inv, one_mulVec]
  exact ⟨⟨mulVec_injective_iff_isUnit.2 u.isUnit, mulVec_surjective_iff_isUnit.2 u.isUnit⟩, fun x a =>
    ⟨_, (isPreconnected_connectedComponentIn.image (u⁻¹.1 *ᵥ ·) (continuous_const.matrix_mulVec
      continuous_id).continuousOn).subset_connectedComponentIn (F := matrix_linear_nonempty_lem_12 L) ⟨_, h2, (mulVec_mulVec _ _ _).trans (by
        rw [u.inv_mul, one_mulVec])⟩ (Set.image_subset_iff.2 fun z b => matrix_linear_mem_lem_48 u.mul_inv k
          ((e z).symm ▸ connectedComponentIn_subset _ _ b :)) ⟨x, a, rfl⟩, e x⟩⟩

theorem matrix_linear_eq_lem_10740 : F.PolynomialRingsNs2336 := by
  intro D D' α U y h hU
  obtain ⟨⟨inj, artin_galois_eq_of_matrix_lem⟩, on⟩ := bij_subset_lem h
  have k : ∀ x z, submoduleMatrixMatrixDef_2 α *ᵥ ad D.L ℝ x *ᵥ z = ad D'.L ℝ (submoduleMatrixMatrixDef_2 α *ᵥ x) *ᵥ submoduleMatrixMatrixDef_2 α *ᵥ z := fun x z => by
    rw [mulVec_mulVec, submodule_abs_mem_lem_16 h.2.2, mulVec_mulVec]
  have k' : ∀ x z, α *ᵥ ad D.L ℚ x *ᵥ z = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ z := fun x z => by
    rw [mulVec_mulVec, h.2.2.1, mulVec_mulVec]
  have s1 : ∀ U, D.Sub U → D'.Sub (U.map α.mulVecLin) := by
    rintro U a _ ⟨x, b, rfl⟩ _ ⟨z, c, rfl⟩
    exact ⟨_, a x b z c, k' x z⟩
  have s2 : ∀ U, D'.Sub U → D.Sub (U.comap α.mulVecLin) := fun U a x b z c =>
    (congrArg (· ∈ U) (k' x z)).mpr (a _ b _ c)
  have m : ∀ U x, submoduleMatrixMatrixDef_2 α *ᵥ x ∈ matrixLinearDef_666 (Submodule.map α.mulVecLin U) ↔ x ∈ matrixLinearDef_666 U := fun U x => by
    rw [submodule_mem_lem_98]
    exact ⟨fun ⟨z, a, b⟩ => inj b ▸ a, fun a => ⟨x, a, rfl⟩⟩
  have p : matrixLinearDef_666 (U.map α.mulVecLin) ⊓ D'.pp (submoduleMatrixMatrixDef_2 α *ᵥ y) = (matrixLinearDef_666 U ⊓ D.pp y).map (submoduleMatrixMatrixDef_2 α).mulVecLin := by
    rw [Submodule.map_inf _ inj, submodule_mem_lem_98]
    refine congrArg _ (le_antisymm ?_ ?_)
    · rintro _ ⟨z, rfl⟩
      obtain ⟨z, rfl⟩ := artin_galois_eq_of_matrix_lem z
      exact ⟨_, ⟨z, rfl⟩, k y z⟩
    · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨_, (k y z).symm⟩
  have N : D'.ArtinGaloisNs1668 (U.map α.mulVecLin) (submoduleMatrixMatrixDef_2 α *ᵥ y) := ⟨h.2.2.2 y hU.1, s1 U hU.2.1, by
    rintro _ ⟨x, a, rfl⟩
    rw [mulVecLin_apply, ← matrix_eq_lem_1592, ← k, m]
    exact hU.2.2 x a⟩
  refine ⟨N, Set.Subset.antisymm ?_ fun x a => ?_, by
    rw [PolynomialRingsNs280.finrankDef_12, p, ← (Submodule.equivMapOfInjective (submoduleMatrixMatrixDef_2 α).mulVecLin inj _).finrank_eq, PolynomialRingsNs280.finrankDef_12],
    le_antisymm (sInf_le ⟨s1 _ (matrix_linear_eq_lem_13516 hU.1).2.1, (m _ _).2 (matrix_linear_eq_lem_13516 hU.1).2.2⟩) (Submodule.map_le_iff_le_comap.2
      (sInf_le ⟨s2 _ (matrix_linear_eq_lem_13516 N.1).2.1, submodule_matrix_iff_lem_6.2 (matrix_linear_eq_lem_13516 N.1).2.2⟩)), fun t => ⟨N, fun U' a b =>
        Submodule.map_le_iff_le_comap.2 (t.2 _ (s2 _ a) fun x c => submodule_matrix_iff_lem_6.2 (b (p.ge ⟨x, c, rfl⟩)))⟩⟩
  · rintro _ ⟨x, a, rfl⟩
    exact ⟨h.2.2.2 x a.1, mulVec_sub (submoduleMatrixMatrixDef_2 α) x y ▸ (m _ _).2 a.2⟩
  · obtain ⟨x, b, rfl⟩ := on a.1
    exact ⟨x, ⟨b, (m _ _).1 ((mulVec_sub (submoduleMatrixMatrixDef_2 α) x y).symm ▸ a.2)⟩, rfl⟩

end PureShimura.L
