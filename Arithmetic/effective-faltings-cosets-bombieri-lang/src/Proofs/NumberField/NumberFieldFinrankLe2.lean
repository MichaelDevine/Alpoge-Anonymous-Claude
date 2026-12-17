module
public import Proofs.NumberField.NumberFieldMvpoly6

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open NumberField Height Module

namespace AuxNs749

variable {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]

theorem aux_lem_29538 (v : ι → F) :
    ∃ w : ι → F, logHeight w = logHeight v ∧ ∀ q, logHeight₁ (w q) ≤ logHeight v := by
  by_cases aux_sym_6589 : v = 0
  · subst aux_sym_6589
    refine ⟨0, rfl, fun q => ?_⟩
    simp [logHeight_zero]
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp aux_sym_6589
    refine ⟨(v p)⁻¹ • v, logHeight_smul_eq_logHeight v (inv_ne_zero hp), fun q => ?_⟩
    have hcomp : ![v q, v p] = v ∘ ![q, p] := by
      funext i
      fin_cases i <;> rfl
    calc logHeight₁ (((v p)⁻¹ • v) q) = logHeight₁ (v q / v p) := by
          simp [div_eq_inv_mul]
      _ = logHeight ![v q, v p] := logHeight₁_div_eq_logHeight _ _
      _ ≤ logHeight v := hcomp ▸ logHeight_comp_le _ v

theorem aux_le_lem_8686 (B : ℝ) : {s : ℝ | s ≤ B ∧ ∃ v : ι → F, logHeight v = s}.Finite := by
  refine ((Set.Finite.pi' (t := fun _ : ι => {t : F | logHeight₁ t ≤ B})
    fun _ => finite_setOfPred_logHeight₁_le F B).image logHeight).subset ?_
  rintro s ⟨hs, v, rfl⟩
  obtain ⟨w, hw, hwq⟩ := aux_lem_29538 v
  exact ⟨w, fun q => (hwq q).trans hs, hw⟩

end AuxNs749

theorem aux_lem_6990 : AuxNs749 := by
  intro F _ _ δ X
  refine ((AuxNs749.aux_le_lem_8686 (F := F) (ι := Fin 2 × Fin (δ + 1))
    (X - finrank ℚ F)).image (· + (finrank ℚ F : ℝ))).subset ?_
  rintro s ⟨hs, g, rfl⟩
  exact ⟨g.size - finrank ℚ F, ⟨by linarith, _, by unfold AuxNs2124.size; ring⟩, by ring⟩

end aux_sym_5167.AuxNs1607
