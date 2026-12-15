import Proofs.AbelianHeights.DualMatrixSumIff
import Proofs.WittSubspace.PolynomialRingsNs260WittSubspaceInf

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open NumberField Module Height

namespace ArtinGaloisNs236

theorem log_height_eq_lem_28 {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] (j : K →+* ℂ)
    {u v : ι → K} (hu : u ≠ 0) {l : ℂ} (h : ∀ a, j (u a) = l * j (v a)) : logHeight u = logHeight v := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
  have hva : v a ≠ 0 := by
    intro h0
    apply ha
    apply j.injective
    rw [h a, h0]
    simp
  have h_ne_hyp_46 : j (v a) ≠ 0 := (map_ne_zero j).mpr hva
  have hc : u a / v a ≠ 0 := div_ne_zero ha hva
  have hu' : u = (u a / v a) • v := by
    funext b
    apply j.injective
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, h]
    field_simp
  rw [hu', logHeight_smul_eq_logHeight v hc]

theorem log_height_finrank_eq_lem_22 {ι L F : Type} [Finite ι] [Field L] [NumberField L] [Field F] [NumberField F]
    [Algebra L F] (x : ι → L) : logHeight (algebraMap L F ∘ x) / finrank ℚ F = logHeight x / finrank ℚ L := by
  have hL : (0 : ℝ) < finrank L F := Nat.cast_pos.2 finrank_pos
  rw [Arithmetic2.PolynomialRingsNs260.log_height_finrank_eq_lem_34, ← Module.finrank_mul_finrank ℚ L F, Nat.cast_mul,
    mul_comm (finrank ℚ L : ℝ), mul_div_mul_left _ _ hL.ne']

end ArtinGaloisNs236

open ArtinGaloisNs236 in
theorem artin_galois_eq_lem_2344 : ArtinGaloisNs236 := by
  intro g R W L _ _ i y coeff_ne_zero_of_val_lem ⟨κ, hκ⟩ L' _ _ i' y' ⟨κ', hκ'⟩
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
  have h_le_hyp_10960 : ∀ x, (algebraMap L' F x : ℂ) = i' x := fun x => rfl
  have h_le_hyp_5262 : κ ≠ 0 := by
    rintro rfl
    exact coeff_ne_zero_of_val_lem (by simpa using hκ)
  have hy : algebraMap L' F ∘ y' ≠ 0 := by
    intro h0
    apply coeff_ne_zero_of_val_lem
    rw [hκ']
    funext c
    have := congrArg (fun v : _ → F => (v c : ℂ)) h0
    simp only [Function.comp_apply, Pi.zero_apply, h_le_hyp_10960] at this
    simp [this]
  have key : ∀ c, ((algebraMap L' F ∘ y') c : ℂ) = κ / κ' * ((algebraMap L F ∘ y) c : ℂ) := by
    intro c
    have e := congrFun (hκ.symm.trans hκ') c
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at e
    have h_ne_zero_hyp_472 : κ' ≠ 0 := by
      rintro rfl
      exact coeff_ne_zero_of_val_lem (by simpa using hκ')
    simp only [Function.comp_apply, hρ, h_le_hyp_10960]
    rw [div_mul_eq_mul_div, eq_div_iff h_ne_zero_hyp_472]
    linear_combination -e
  have eq := log_height_eq_lem_28 F.val.toRingHom (v := algebraMap L F ∘ y) (l := κ / κ') hy key
  refine le_of_eq ?_
  rw [mul_div_assoc, mul_div_assoc, ← log_height_finrank_eq_lem_22 (F := F) y', ← log_height_finrank_eq_lem_22 (F := F) y, eq]

end Arithmetic2.AbelianHeights.Dual
