import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace33
import Proofs.NumberField.NumberFieldPlacePolyLe8

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field
open AuxNs3968 AuxNs3968.AuxNs204

theorem aux_lem_25813 : auxDef_10313 := by
  classical
  intro aux_sym_8186 image aux_sym_8699 g r ε B hg h0 h1 form F E K _ _ _ _ _ _ _ j S hr aux_sym_2928 t good m hm
  obtain ⟨aux_sym_5632, reduce⟩ := aux_sym_8699 F K g j hg aux_sym_2928 t
  have hpos : 0 < small g := by unfold small; positivity
  have hT : {w : FinitePlace F | w (small g) ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) (Nat.cast_ne_zero.mpr hpos.ne')
  have key := image E m _ _ (form F E hr _ (S ∪ hT.toFinset) aux_sym_5632 (fun w hw => by
    rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hw
    exact reduce w (not_not.mp hw.2) (good w hw.1)) m hm)
  have hsum : primeSum_2 ((S ∪ hT.toFinset : Finset _) : Set (FinitePlace F)) ≤
      primeSum_2 (S : Set (FinitePlace F)) + r * small g := by
    have hu := finsum_mem_union_inter (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
      S.finite_toSet hT
    have hi := (aux_sym_8186.1 F (S ∩ {w : FinitePlace F | w (small g) ≠ 1}) ∅).1
    have hb := aux_sym_6479.AuxNs5635.place_finrank_le_lem_7 (small g) hpos hT
    have hl : (finrank ℚ F : ℝ) * Real.log (small g) ≤ r * small g :=
      mul_le_mul (Nat.cast_le.mpr hr) (Real.log_le_self (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
        (Nat.cast_nonneg _)
    rw [Finset.coe_union, Set.Finite.coe_toFinset]
    unfold primeSum_2 at hi hb ⊢
    linarith
  intro n η a b h₁ h₂ h₃ h₄ h₅
  refine (key n η a b h₁ h₂ h₃ h₄ h₅).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : (0 : ℝ) ≤ r * small g := by positivity
  nlinarith

end aux_sym_5167.aux_sym_7962.Field
