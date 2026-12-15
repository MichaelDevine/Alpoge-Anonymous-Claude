import Proofs.LinearRecurrence.LinearRecurrenceNs130MvpolyPolyExists
import Proofs.PolynomialRings.LinearRecurrenceNs130CardNormNe
import Proofs.LinearRecurrence.LinearRecurrenceNs130SeparableAbsMem
import Proofs.CoreArithmetic.LinearRecurrenceNs130NormLt96

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem linear_recurrence_eq_lem_746 : IsArtinGaloisEqPred690 := by
  intro hL hP hE hF hD hG B γ k d φ f u D β hB hk hφ hf he hN hdis
  obtain ⟨b, hb⟩ := (hF B γ k φ f hB hk hφ hf).1
  obtain ⟨Δ, x, H⟩ := mvpoly_poly_exists_lem_22 hL hF hG hB hk hφ hf he hN hb
  obtain ⟨c, hc, hg⟩ := (hD B γ k φ f hB hk hφ hf).2.2.1 D b hdis hb
  refine and_assoc.1 ⟨?_, fun p hp p' hp' coeff_ne_zero_of_val_lem h ε hε => H.toIsChart.norm_lt_lem_96 hp hp' coeff_ne_zero_of_val_lem h hε⟩
  by_cases hβ : (u.F β).Separable
  · have hn := H.toIsChart.card_ncard_eq_lem_10 hβ
    have hD0 : ¬ D.IsRoot β := fun h0 => hb.matrix_linear_ne_zero_of_ncard_lem hk hn (by rw [hg β hn, h0.eq_zero, mul_zero])
    rw [hn, rootMultiplicity_eq_zero hD0, zero_add]
    exact ⟨H.linear_recurrence_prop_of_separable_lem_6 hL hE hβ, rfl⟩
  · obtain ⟨ι, _, e, σ, r, hloc, h_step_hyp_47926⟩ := H.CardSeparableStruct hL hE hβ
    rw [hloc.card_ncard_eq_lem_10 H hL.matrix_linear_prop_of_norm_lem_16]
    exact ⟨h_step_hyp_47926, hloc.card_eq_of_ncard_lem H hL.matrix_linear_prop_of_norm_lem_16 hP.val_fld_738 hc hg⟩

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
