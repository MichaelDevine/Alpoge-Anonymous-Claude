import Proofs.Matrix.MatrixSubmoduleLinearMapEq44
import Proofs.NumberField.NumberFieldMvpolyMatrix135
import Proofs.MvPolynomial.MvpolyMatrixFinrankMem4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.aux_sym_3900
open Matrix aux_sym_6671.aux_sym_298 aux_sym_6671.L

theorem aux_lem_3326 (lv : F.aux_sym_3085) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6753 : auxDef_11976) (aux_sym_1932 : mvpolyComplexFinsetDef_11) (aux_sym_1338 : auxDef_6274) : mvpolyComplexDef_25 := by
  intro D g P d e _ _ h S Γ j hcov hconn
  obtain ⟨-, R, r1, r2⟩ := aux_sym_6671.aux_sym_4730.MatrixSubmoduleNs2.aux_sym_4682 aux_sym_6753 aux_sym_1338 P j
  have hX : ∀ x ∈ S, x.2.1 ∈ g.X := fun x hx => (hcov.mem x hx).2 1 (one_mem _)
  refine aux_sym_6948.exists_of_finset_sum_lem aux_sym_5655 D (fun γ : aux_sym_5458 g => (P.ρ j γ).1) (hconn.1.image _)
    (Set.image_subset_iff.2 fun x hx => (P.mem j _ (hX x hx)).1) ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨(((lv D 3).1 _).1 (P.ρ j γ).2).1, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact ⟨γ * δ, mul_mem hγ hδ, congrArg Subtype.val (map_mul (P.ρ j) γ δ)⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hcov.aux_sym_940 γ hγ x hx, (P.mem j _ (hX x hx)).2 γ⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨s, t, aux_sym_8407, aux_sym_6691⟩ := aux_sym_1932 _ d e h S Γ hcov hconn _ R x hx x' hx'
    refine ⟨s, fun i => 2⁻¹ * t i, fun i hi => ⟨i, aux_sym_8407 i hi, rfl⟩, fun b => ?_⟩
    have := congrArg ((2 : ℝ)⁻¹ • ·) (aux_sym_6691 b)
    simp only [r1, r2 _ (hX x hx), r2 _ (hX x' hx'), ← smul_sub, ← aux_sym_6328, smul_mul_assoc, mul_smul_comm,
      inv_smul_smul₀ (two_ne_zero' ℝ), Finset.smul_sum, map_inv (P.ρ j)] at this
    exact this.trans (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)

end aux_sym_6671.H.aux_sym_3900
