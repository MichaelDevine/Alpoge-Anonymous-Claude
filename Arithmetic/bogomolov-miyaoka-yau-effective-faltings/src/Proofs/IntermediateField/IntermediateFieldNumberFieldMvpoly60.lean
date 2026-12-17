import Proofs.General.AuxLemmas779
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldNeZero2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly74
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly86
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe11

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial AuxNs3019.AuxNs3294

open AuxNs5806 AuxNs5287 AuxNs5687 in
theorem aux_lem_24288 : AuxNs5687 := by
  classical
  intro aux_sym_3527 cut presentation aux_sym_7210 h_step_4512 α h K _ A r c X hX
  obtain ⟨n', σ, h_step_47735, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := mvpoly_iff_lem_5 aux_sym_3527 presentation c
  obtain ⟨g, θ, h_step_15124, h_step_53332, h_step_41868⟩ := aux_lem_14694 ω G σ
  have hirr := aux_lem_18445 aux_sym_7210 hρ hΛ hf
  obtain ⟨aux_sym_9700, _, _, o, ξ, h_step_52872, h_step_6532, hadj, hξ⟩ := aux_lem_9777 (E := aux_sym_335) hρ hirr
  have hgen := aux_lem_33333 (ω := ω) hρ hΛ h_step_52872 h_step_6532 hadj fun q m hq =>
    aeval_iff_of_mvpoly_lem_18 hρ hirr h_step_52872 hξ hq
  refine ⟨g, fun d => (h_step_4512 K r (Fin n) ρ ω G (α (g + d)) aux_sym_335).toFinset.image (aux_decl_258 f),
    fun F _ h_step_19436 P m z hP hm hz => ?_⟩
  let : Algebra K F := (IntermediateField.inclusion h_step_19436).toRingHom.toAlgebra
  have : IsScalarTower K F aux_sym_335 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure F aux_sym_335 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  have h_step_44034 : (m • f (.ofMul P)).AuxNs346 fun l => algebraMap F aux_sym_335 (z l) := by
    rw [← map_nsmul, ← ofMul_pow]
    exact (hf _ _).2 hz
  obtain ⟨H, Q, F', _, y, hH, hQ, hPQ, h_step_26224, aux_sym_8921, h_step_43670⟩ := h g K θ r (Fin n) (Fin n') ρ hρ ω G span closed hΛ
    h_step_15124 h_step_53332 aux_sym_9700 o ξ hgen σ h_step_47735 h_step_41868 F aux_sym_335 (f (.ofMul P)) m z ((aux_sym_7477 hf hσ P).2 hP) hm h_step_44034
  obtain ⟨F'', _, y'', h_step_3909, h_step_23510, hrank, h_step_13691⟩ := number_field_finrank_le_of_intermediate_field_lem F' y
  have h_step_34161 : f (.ofMul (f.symm Q).toMul) = Q := f.apply_symm_apply Q
  refine ⟨aux_decl_258 f H, Finset.mem_image.2 ⟨H, by simpa using hH, rfl⟩, (f.symm Q).toMul, F'', ‹_›, y'',
    h_step_3909, (hf _ _).1 ?_, ?_, fun b hb => ?_, ?_, ?_⟩
  · rw [h_step_34161]
    simpa only [h_step_23510] using hQ
  · rw [aux_iff_lem_1904, ofMul_mul, map_add, ofMul_inv, map_neg, h_step_34161, neg_add_eq_sub]
    exact hPQ
  · rw [← aux_sym_7477 hf hσ, ofMul_mul, map_add, h_step_34161]
    exact h_step_26224 _ ((aux_iff_lem_1904 f H b).1 hb)
  · rw [hrank, mul_comm]
    exact Nat.mul_le_mul_right _ aux_sym_8921
  · rw [h_step_13691]
    exact h_step_43670

end AuxNs4536
