module
public import Proofs.PolynomialRings.PolynomialRingsNs518AbelianHeightsNs48

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open NumberField Height Module

namespace AbelianHeightsNs48

variable {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]

theorem deriv_coeff_eq_zero_lem_20 (v : ι → F) :
    ∃ w : ι → F, logHeight w = logHeight v ∧ ∀ q, logHeight₁ (w q) ≤ logHeight v := by
  by_cases core_arithmetic_eq_lem_15176 : v = 0
  · subst core_arithmetic_eq_lem_15176
    refine ⟨0, rfl, fun q => ?_⟩
    simp [logHeight_zero]
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp core_arithmetic_eq_lem_15176
    refine ⟨(v p)⁻¹ • v, logHeight_smul_eq_logHeight v (inv_ne_zero hp), fun q => ?_⟩
    have hcomp : ![v q, v p] = v ∘ ![q, p] := by
      funext i
      fin_cases i <;> rfl
    calc logHeight₁ (((v p)⁻¹ • v) q) = logHeight₁ (v q / v p) := by
          simp [div_eq_inv_mul]
      _ = logHeight ![v q, v p] := logHeight₁_div_eq_logHeight _ _
      _ ≤ logHeight v := hcomp ▸ logHeight_comp_le _ v

theorem log_height_abs_exists_lem_4 (B : ℝ) : {s : ℝ | s ≤ B ∧ ∃ v : ι → F, logHeight v = s}.Finite := by
  refine ((Set.Finite.pi' (t := fun _ : ι => {t : F | logHeight₁ t ≤ B})
    fun _ => finite_setOfPred_logHeight₁_le F B).image logHeight).subset ?_
  rintro s ⟨hs, v, rfl⟩
  obtain ⟨w, hw, hwq⟩ := deriv_coeff_eq_zero_lem_20 v
  exact ⟨w, fun q => (hwq q).trans hs, hw⟩

end AbelianHeightsNs48

theorem abelian_heights_eq_lem_668 : AbelianHeightsNs48 := by
  intro F _ _ δ X
  refine ((AbelianHeightsNs48.log_height_abs_exists_lem_4 (F := F) (ι := Fin 2 × Fin (δ + 1))
    (X - finrank ℚ F)).image (· + (finrank ℚ F : ℝ))).subset ?_
  rintro s ⟨hs, g, rfl⟩
  exact ⟨g.size - finrank ℚ F, ⟨by linarith, _, by unfold AbelianHeightsNs180.size; ring⟩, by ring⟩

end Arithmetic2.PolynomialRingsNs518
