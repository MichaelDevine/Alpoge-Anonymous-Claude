import Proofs.Matrix.MatrixComplexFilter16
import Proofs.MvPolynomial.MvpolyMatrixDet220
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_6867
open Matrix Filter Topology Metric aux_sym_6671.H
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_10665 (aux_sym_4497)

theorem lt_of_complex_lem_21 {D : AuxStruct54} {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯 M y} (b : D.Base M θ 𝒯) (h : y ∈ D.X) :
    0 < complexNormFinsetDef_15 D θ 𝒯 y := by
  obtain ⟨T, m, n⟩ := b.model.aux_sym_4076 y h
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨T, m, Finset.prod_pos fun i a => div_pos
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 n i a)) (norm_pos_iff.2 (b.model.ne y h))⟩
theorem aux_sym_7230 (dep : auxDef_5346) (aux_sym_5457 : auxDef_9166) : aux_sym_8091 := fun D κ _ θ 𝒯 k b f c v₁ h i m => by
  obtain ⟨ε, e, ε0, aux_sym_5457⟩ := aux_sym_5457 D κ θ 𝒯 k b f c v₁ h
  obtain ⟨n, aux_sym_6384⟩ := aux_lem_24069 i c.N
  obtain ⟨q, a, q0, a0, dep⟩ := dep D κ θ 𝒯 b (e * (n * m))
  refine ⟨q, n * m, a⁻¹ * (2 * 3 / ε) ^ (n * m), q0, fun t ht => ?_⟩
  have y := ht.2 _ (c.bij.1 _ h).1
  obtain ⟨α, d, l⟩ := dep _ y
  have aux_sym_5026 : aux_sym_4497 D (α.map (Rat.cast : ℚ → ℝ)) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.matrix_subset_lem d.1).1.1),
    L.aux_eq_lem_6556 d.1.2.2⟩, d.1.2.2.2⟩
  obtain ⟨i₀, I, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := aux_sym_5457 _ _ (aux_sym_4567.aux_sym_6450 aux_sym_5026 ht) rfl
  have E := lt_of_complex_lem_21 b (aux_sym_5026.2 _ y)
  simp only [← mulVec_mulVec] at p1 p2 aux_sym_838 aux_sym_2364 aux_sym_7726
  refine ⟨α, i₀, d, p2, fun s A v w x hA aux_sym_6589 e0 x1 hj => ?_⟩
  subst e0
  refine ⟨_, one_le_pow₀ ((one_le_div (by positivity)).2 (by linarith)), (aux_sym_6384 s A w v _ 3 x hA aux_sym_6589 (by positivity) p1 (by norm_num)
    x1).2 _ aux_sym_838 (fun u z => (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => (aux_sym_2364 u z).trans' (norm_le_pi_norm _ (I j))) aux_sym_7726
      fun j => hj (I j), (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ a0).2 l) (by positivity)).trans_eq ?_⟩
  rw [← pow_mul, pow_mul _ e, mul_assoc, mul_assoc a⁻¹, ← mul_pow, ← mul_pow, aux_sym_192]
  congr 2
  field_simp

end aux_sym_6671.Z.aux_sym_6867
