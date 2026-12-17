import Proofs.Padic.PadicMatrixPrime
import Proofs.Matrix.MatrixRingHomAlgHom9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs3605.X
open Matrix Filter Topology
theorem aux_sym_7739 {A : Type} [NormedCommRing A] {κ : Type} [DecidableEq κ] {r : ℝ} (aux_sym_6612 : 0 ≤ r) {X Y Z : Matrix κ κ A} (x : AuxStruct196 r (X - 1))
    (y : AuxStruct196 r Y) (z : AuxStruct196 r (Z - 1)) : AuxStruct196 r (fromBlocks X Y 0 Z - 1) := by
  rw [← fromBlocks_one]
  rintro (i | i) (j | j)
  · exact x i j
  · simpa using y i j
  · simpa using aux_sym_6612
  · exact z i j
theorem aux_sym_281 : auxDef_2835 := by
  intro HE aux_sym_10033 p _ S ζ A c T κ _ _ ρ N hN Θ ε hc hm hS e
  have q0 := aux_lt_lem_13 (p := p)
  obtain ⟨aux_sym_696, ha, ha'⟩ := hc ((p : ℝ)⁻¹ ^ 20) (by positivity)
  obtain ⟨M, hM, aux_sym_2908⟩ := (T.aux_sym_9307 N hN).2.2.1 aux_sym_696 ha
  obtain ⟨C, hC⟩ := HE p S ζ A c T M hM
  have m0 : 0 < max C 1 := one_pos.trans_le (le_max_right _ _)
  obtain ⟨d, d0, d1⟩ := NormedField.exists_norm_lt ℚ_[p] (r := min 1 (ε / max C 1)) (by positivity)
  have aux_sym_9054 : d ≠ 0 := norm_pos_iff.1 d0
  have d2 : ‖d‖ ≤ 1 := d1.le.trans (min_le_left _ _)
  refine ⟨‖d‖ * (p : ℝ)⁻¹ ^ 20, by positivity, fun ρ' aux_sym_2771 hc' hm' hS' h => ?_⟩
  have key : ∀ (g : S.G) (r : ℝ), 0 ≤ r → AuxStruct196 r (ρ g - 1) → AuxStruct196 (‖d‖ * r) (ρ' g - ρ g) →
      AuxStruct196 r (fromBlocks (ρ g) (d⁻¹ • (ρ' g - ρ g)) 0 (ρ' g) - 1) := fun g r aux_sym_6612 a b => by
    refine aux_sym_7739 aux_sym_6612 a (mono (aux_lem_420 (norm_inv d).le b) (le_of_eq (by field_simp))) ?_
    simpa using add (mono b (mul_le_of_le_one_left aux_sym_6612 d2)) a
  obtain ⟨h_step_52831, s2, aux_sym_6544⟩ := hC (κ ⊕ κ) (fun g => fromBlocks (ρ g) (d⁻¹ • (ρ' g - ρ g)) 0 (ρ' g)) (fun η aux_sym_5940 => by
      obtain ⟨N₁, h1, a1⟩ := hc (‖d‖ * η) (by positivity)
      obtain ⟨N₂, h2, a2⟩ := hc' (‖d‖ * η) (by positivity)
      obtain ⟨N₃, h3, aux_sym_2187⟩ := (T.aux_sym_9307 N₁ h1).2.2.1 N₂ h2
      refine ⟨N₃, h3, fun g hg => key g η aux_sym_5940.le (mono (a1 g (aux_sym_2187 hg).1) (mul_le_of_le_one_left aux_sym_5940.le d2)) ?_⟩
      simpa using aux_sym_60 (a2 g (aux_sym_2187 hg).2) (a1 g (aux_sym_2187 hg).1))
    ⟨by simp [hm.1, hm'.1], fun g hg k hk => by
      simp only [fromBlocks_multiply, hm.2 g (aux_sym_2908 hg).1 k (aux_sym_2908 hk).1, hm'.2 g (aux_sym_2908 hg).1 k (aux_sym_2908 hk).1, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_sub, Matrix.sub_mul,
        sub_self, smul_zero, sub_add_sub_cancel']⟩
    fun g hg => key g _ (by positivity) (ha' g (aux_sym_2908 hg).2) (h g (aux_sym_2908 hg).1)
  have x := aux_sym_10033 p S ζ A c T κ ρ (κ ⊕ κ) _ (fromRows 1 0) Θ h_step_52831 hS s2 ⟨M, hM, fun g _ => by
    simp [fromBlocks_mul_fromRows, fromRows_mul]⟩
  have y := aux_sym_10033 p S ζ A c T κ ρ' (κ ⊕ κ) _ (fromRows 1 (d • 1)) aux_sym_2771 h_step_52831 hS' s2 ⟨M, hM, fun g _ => by
    simp [fromBlocks_mul_fromRows, fromRows_mul, smul_smul, aux_sym_9054]⟩
  intro i j
  have x' := congrFun (congrFun x (.inl i)) j
  have y' := congrFun (congrFun y (.inl i)) j
  simp [AuxNs2746.up, Matrix.mul_apply, Matrix.one_apply, apply_ite (algebraMap ℚ_[p] S.Λ)] at x' y'
  rw [Matrix.sub_apply, x', y', add_sub_cancel_left]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_algebraMap', mul_comm]
  exact (mul_le_mul_of_nonneg_left ((aux_sym_6544 _ _).trans (le_max_left C 1)) d0.le).trans
    ((le_div_iff₀ m0).1 (d1.le.trans (min_le_right _ _)))
end aux_sym_6671.AuxNs3605.X
