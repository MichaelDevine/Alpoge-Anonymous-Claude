import Proofs.NumberField.NumberFieldMatrixFinrank7
import Proofs.NumberField.NumberFieldPlaceFinrankEq3

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open NumberField Module Height

namespace AuxNs773

theorem eq_of_ring_hom_complex_lem_59 {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] (j : K →+* ℂ)
    {u v : ι → K} (hu : u ≠ 0) {l : ℂ} (h : ∀ a, j (u a) = l * j (v a)) : logHeight u = logHeight v := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
  have hva : v a ≠ 0 := by
    intro h0
    apply ha
    apply j.injective
    rw [h a, h0]
    simp
  have h_step_6138 : j (v a) ≠ 0 := (map_ne_zero j).mpr hva
  have hc : u a / v a ≠ 0 := div_ne_zero ha hva
  have hu' : u = (u a / v a) • v := by
    funext b
    apply j.injective
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, h]
    field_simp
  rw [hu', logHeight_smul_eq_logHeight v hc]

theorem finrank_alg_hom_eq_of_number_field_lem_4 {ι L F : Type} [Finite ι] [Field L] [NumberField L] [Field F] [NumberField F]
    [Algebra L F] (x : ι → L) : logHeight (algebraMap L F ∘ x) / finrank ℚ F = logHeight x / finrank ℚ L := by
  have hL : (0 : ℝ) < finrank L F := Nat.cast_pos.2 finrank_pos
  rw [aux_sym_5167.AuxStruct51.finrank_alg_hom_eq_lem_5, ← Module.finrank_mul_finrank ℚ L F, Nat.cast_mul,
    mul_comm (finrank ℚ L : ℝ), mul_div_mul_left _ _ hL.ne']

end AuxNs773

open AuxNs773 in
theorem aux_lem_7578 : AuxNs773 := by
  intro g R W L _ _ i y aux_sym_8036 ⟨κ, hκ⟩ L' _ _ i' y' ⟨κ', hκ'⟩
  let f : L →ₐ[ℚ] ℂ := i.toRatAlgHom
  let f' : L' →ₐ[ℚ] ℂ := i'.toRatAlgHom
  haveI : FiniteDimensional ℚ f.fieldRange := LinearEquiv.finiteDimensional f.equivFieldRange.toLinearEquiv
  haveI : FiniteDimensional ℚ f'.fieldRange := LinearEquiv.finiteDimensional f'.equivFieldRange.toLinearEquiv
  let F : IntermediateField ℚ ℂ := f.fieldRange ⊔ f'.fieldRange
  haveI : NumberField F := ⟨⟩
  let ρ : L →ₐ[ℚ] F := (IntermediateField.inclusion le_sup_left).comp f.equivFieldRange.toAlgHom
  let ρ' : L' →ₐ[ℚ] F := (IntermediateField.inclusion le_sup_right).comp f'.equivFieldRange.toAlgHom
  letI : Algebra L F := ρ.toRingHom.toAlgebra
  letI : Algebra L' F := ρ'.toRingHom.toAlgebra
  have hρ : ∀ x, (algebraMap L F x : ℂ) = i x := fun x => rfl
  have h_step_39170 : ∀ x, (algebraMap L' F x : ℂ) = i' x := fun x => rfl
  have h_step_18868 : κ ≠ 0 := by
    rintro rfl
    exact aux_sym_8036 (by simpa using hκ)
  have hy : algebraMap L' F ∘ y' ≠ 0 := by
    intro h0
    apply aux_sym_8036
    rw [hκ']
    funext c
    have := congrArg (fun v : _ → F => (v c : ℂ)) h0
    simp only [Function.comp_apply, Pi.zero_apply, h_step_39170] at this
    simp [this]
  have key : ∀ c, ((algebraMap L' F ∘ y') c : ℂ) = κ / κ' * ((algebraMap L F ∘ y) c : ℂ) := by
    intro c
    have e := congrFun (hκ.symm.trans hκ') c
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at e
    have h_step_14009 : κ' ≠ 0 := by
      rintro rfl
      exact aux_sym_8036 (by simpa using hκ')
    simp only [Function.comp_apply, hρ, h_step_39170]
    rw [div_mul_eq_mul_div, eq_div_iff h_step_14009]
    linear_combination -e
  have eq := eq_of_ring_hom_complex_lem_59 F.val.toRingHom (v := algebraMap L F ∘ y) (l := κ / κ') hy key
  refine le_of_eq ?_
  rw [mul_div_assoc, mul_div_assoc, ← finrank_alg_hom_eq_of_number_field_lem_4 (F := F) y', ← finrank_alg_hom_eq_of_number_field_lem_4 (F := F) y, eq]

end aux_sym_5167.aux_sym_6953.Dual
