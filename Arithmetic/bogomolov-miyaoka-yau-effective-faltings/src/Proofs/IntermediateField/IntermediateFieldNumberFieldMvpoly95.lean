import Proofs.NumberField.NumberFieldMvpolyAlgHomEq4
import Proofs.General.AuxLemmas795
import Proofs.NumberField.NumberFieldMvpolyFinrankLe26

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial AuxNs3019.AuxNs3294
  aux_sym_5167.V.aux_sym_7037

open NumberFieldMvpolyNs36 in
theorem aux_lem_16477 : auxDef_8699 := by
  intro aux_sym_3527 presentation aux_sym_7210 G G' aux_sym_5952 resize approx g K _ θ A r c hc n σ e hn h_step_47735 h_step_34880 F _ h P z hz aux_sym_8036 V
  obtain ⟨m, ρ, ω, G₁, f, L, _, _, o, ζ, hρ, span, closed, hΛ, h_step_15124, h_step_53332, hgen, hf⟩ :=
    aux_lem_27 aux_sym_3527 presentation aux_sym_7210 resize hc
  letI : Algebra K F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower K F aux_sym_335 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_3908 := (hf P _).2 hz
  have h_step_18726 : z ≠ 0 := fun h0 => h_step_3908.aux_sym_356 (funext fun l => by simp [h0])
  have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have h1 := h_step_3908.aeval_lem_2 hρ i
    rw [show (fun l => (z l : aux_sym_335)) = algebraMap F aux_sym_335 ∘ z from rfl, aeval_algebraMap_apply] at h1
    exact (algebraMap F aux_sym_335).injective (h1.trans (map_zero _).symm)
  have hg := aux_le_lem_22 aux_sym_5952 g
  have hA := approx (G g) K θ r (Fin m) ρ hρ ω G₁ span closed hΛ h_step_15124 (of_mvpoly_lem_123 hg h_step_53332) L o ζ hgen
    (Fin n) σ e h_step_47735 (by rw [Fintype.card_fin]; omega) (fun i => aux_lem_20031 hg (h_step_34880 i)) F z h_step_18726 hzρ aux_sym_8036 V
  refine hA.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ?_ (logHeight_nonneg z))
    (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _)))
    (mul_le_mul_of_nonneg_right ?_ (by linarith [aux_sym_5167.V.AuxNs417.log_le_lem_384 F])))
  · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hg 1)
  · exact_mod_cast aux_le_lem_8629 aux_sym_5952 g
  · exact_mod_cast aux_le_lem_939 aux_sym_5952 g _

end AuxNs4536
