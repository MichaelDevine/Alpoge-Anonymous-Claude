import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.L
open Matrix Module

theorem aux_mem_lem_57 {n : ℕ} {L L' : MatrixSumStruct n} {g g' : aux_sym_5046 n ℝ} (e : g * g' = 1) (h : ∀ x, g * ad L ℝ x = ad L' ℝ (g *ᵥ x) * g)
    {x : aux_sym_3583 n ℝ} (a : g *ᵥ x ∈ aux_sym_8060 L') : x ∈ aux_sym_8060 L := by
  have e' := mul_eq_one_comm.1 e
  have k : gᵀ * aux_sym_9261 L' ℝ * g = aux_sym_9261 L ℝ := aux_lem_10768 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82, ← mul_one (_ * _), ← e,
      ← mul_assoc, trace_mul_comm, mul_assoc, ← h, ← mul_assoc _ g, ← h, mul_assoc g, ← mul_assoc g', e', one_mul]
  have p := fun m => (SemiconjBy.pow_right (h x) m).eq
  have u : IsUnit g := ⟨⟨g, g', e, e'⟩, rfl⟩
  refine ⟨u.mul_left_cancel (by rw [p, a.1, mul_neg, h, neg_mul]), ?_⟩
  convert a.2.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 u) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← k]
  simp only [mul_neg, neg_mul, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, p, mul_one, one_mul]

variable {D D' : AuxStruct54} {α : Matrix (Fin D'.n) (Fin D.n) ℚ}
theorem aux_eq_lem_6556 (h : D.Hom D' α) (x : aux_sym_3583 D.n ℝ) : aux_sym_4062 α * ad D.L ℝ x = ad D'.L ℝ (aux_sym_4062 α *ᵥ x) * aux_sym_4062 α := by
  induction (aux_lem_29828 : x ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    rw [eq_of_matrix_lem_481, aux_eq_lem_11692, aux_eq_lem_11692, ← aux_eq_lem_15563, h.1, aux_eq_lem_15563]
  | zero => simp [aux_eq_zero_lem_1359]
  | add x z _ _ a b => rw [mulVec_add, aux_sym_5935, aux_sym_5935, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => rw [mulVec_smul, aux_sym_8511, aux_sym_8511, Matrix.mul_smul, Matrix.smul_mul, a]
theorem matrix_subset_lem (h : D.AuxNs199 D' α) : Function.Bijective (aux_sym_4062 α).mulVec ∧ D'.X ⊆ (aux_sym_4062 α).mulVec '' D.X := by
  have k := aux_eq_lem_6556 h.2.2
  obtain ⟨⟨n, L, y, hy⟩, n', L', y', hy'⟩ := D, D'
  obtain ⟨h1, rfl : n = n', -, h2⟩ := h
  obtain ⟨u, hu⟩ := (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h1.trans (finrank_fin_fun ℚ).symm)))).map (Rat.castHom ℝ).mapMatrix
  replace hu : aux_sym_4062 α = u.1 := hu.symm
  replace h2 : aux_sym_4062 α *ᵥ y ∈ aux_sym_94 L' y' := h2 y (mem_connectedComponentIn hy)
  rw [hu] at k h2 ⊢
  have e : ∀ x, u.1 *ᵥ u⁻¹.1 *ᵥ x = x := fun x => by rw [mulVec_mulVec, u.mul_inv, one_mulVec]
  exact ⟨⟨mulVec_injective_iff_isUnit.2 u.isUnit, mulVec_surjective_iff_isUnit.2 u.isUnit⟩, fun x a =>
    ⟨_, (isPreconnected_connectedComponentIn.image (u⁻¹.1 *ᵥ ·) (continuous_const.matrix_mulVec
      continuous_id).continuousOn).subset_connectedComponentIn (F := aux_sym_8060 L) ⟨_, h2, (mulVec_mulVec _ _ _).trans (by
        rw [u.inv_mul, one_mulVec])⟩ (Set.image_subset_iff.2 fun z b => aux_mem_lem_57 u.mul_inv k
          ((e z).symm ▸ connectedComponentIn_subset _ _ b :)) ⟨x, a, rfl⟩, e x⟩⟩

theorem aux_lem_25332 : F.aux_sym_11004 := by
  intro D D' α U y h hU
  obtain ⟨⟨inj, aux_sym_625⟩, on⟩ := matrix_subset_lem h
  have k : ∀ x z, aux_sym_4062 α *ᵥ ad D.L ℝ x *ᵥ z = ad D'.L ℝ (aux_sym_4062 α *ᵥ x) *ᵥ aux_sym_4062 α *ᵥ z := fun x z => by
    rw [mulVec_mulVec, aux_eq_lem_6556 h.2.2, mulVec_mulVec]
  have k' : ∀ x z, α *ᵥ ad D.L ℚ x *ᵥ z = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ z := fun x z => by
    rw [mulVec_mulVec, h.2.2.1, mulVec_mulVec]
  have s1 : ∀ U, D.Sub U → D'.Sub (U.map α.mulVecLin) := by
    rintro U a _ ⟨x, b, rfl⟩ _ ⟨z, c, rfl⟩
    exact ⟨_, a x b z c, k' x z⟩
  have s2 : ∀ U, D'.Sub U → D.Sub (U.comap α.mulVecLin) := fun U a x b z c =>
    (congrArg (· ∈ U) (k' x z)).mpr (a _ b _ c)
  have m : ∀ U x, aux_sym_4062 α *ᵥ x ∈ aux_sym_4713 (Submodule.map α.mulVecLin U) ↔ x ∈ aux_sym_4713 U := fun U x => by
    rw [aux_lem_7492]
    exact ⟨fun ⟨z, a, b⟩ => inj b ▸ a, fun a => ⟨x, a, rfl⟩⟩
  have p : aux_sym_4713 (U.map α.mulVecLin) ⊓ D'.pp (aux_sym_4062 α *ᵥ y) = (aux_sym_4713 U ⊓ D.pp y).map (aux_sym_4062 α).mulVecLin := by
    rw [Submodule.map_inf _ inj, aux_lem_7492]
    refine congrArg _ (le_antisymm ?_ ?_)
    · rintro _ ⟨z, rfl⟩
      obtain ⟨z, rfl⟩ := aux_sym_625 z
      exact ⟨_, ⟨z, rfl⟩, k y z⟩
    · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨_, (k y z).symm⟩
  have N : D'.aux_sym_5787 (U.map α.mulVecLin) (aux_sym_4062 α *ᵥ y) := ⟨h.2.2.2 y hU.1, s1 U hU.2.1, by
    rintro _ ⟨x, a, rfl⟩
    rw [mulVecLin_apply, ← eq_of_matrix_lem_481, ← k, m]
    exact hU.2.2 x a⟩
  refine ⟨N, Set.Subset.antisymm ?_ fun x a => ?_, by
    rw [AuxStruct54.aux_sym_5355, p, ← (Submodule.equivMapOfInjective (aux_sym_4062 α).mulVecLin inj _).finrank_eq, AuxStruct54.aux_sym_5355],
    le_antisymm (sInf_le ⟨s1 _ (aux_lem_32166 hU.1).2.1, (m _ _).2 (aux_lem_32166 hU.1).2.2⟩) (Submodule.map_le_iff_le_comap.2
      (sInf_le ⟨s2 _ (aux_lem_32166 N.1).2.1, comap_iff_of_matrix_lem.2 (aux_lem_32166 N.1).2.2⟩)), fun t => ⟨N, fun U' a b =>
        Submodule.map_le_iff_le_comap.2 (t.2 _ (s2 _ a) fun x c => comap_iff_of_matrix_lem.2 (b (p.ge ⟨x, c, rfl⟩)))⟩⟩
  · rintro _ ⟨x, a, rfl⟩
    exact ⟨h.2.2.2 x a.1, mulVec_sub (aux_sym_4062 α) x y ▸ (m _ _).2 a.2⟩
  · obtain ⟨x, b, rfl⟩ := on a.1
    exact ⟨x, ⟨b, (m _ _).1 ((mulVec_sub (aux_sym_4062 α) x y).symm ▸ a.2)⟩, rfl⟩

end aux_sym_6671.L
