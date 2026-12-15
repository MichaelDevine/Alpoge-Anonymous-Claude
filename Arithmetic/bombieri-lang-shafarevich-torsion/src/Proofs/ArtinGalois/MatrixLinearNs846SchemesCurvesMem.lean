module
public import Proofs.AbelianHeights.NeronSchemesCurvesNs466
public import Proofs.MatrixLinear.MatrixLinearNs846NatDegLe
public import Proofs.ArtinGalois.MatrixLinearNs846ArtinGalois142
public import Proofs.LinearRecurrence.MatrixLinearNs846LinearRecurrenceEq
public import Proofs.MatrixLinear.MatrixLinearNs846LinIndep92

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.MatrixLinearNs846
open NumberField IsDedekindDomain Module
open scoped Nat

theorem schemes_curves_mem_lem_314 (h1 : PrimeSpectrumValStruct2) (h2 : IsPrimeSpectrumIdealFinrankLePred) (h3 : PolyFinrankDerivStruct)
    (h4 : IsFinrankLePred8) : MatrixLinearNs846 := by
  intro hG hC
  unfold IsAbelianHeightsLtPred42 ArtinGaloisNs88
  intro L K _ _ _ _ g δ l w u hl h_log_height_eq_hyp_10 h_step_hyp_62400 halg hind hfin IsPolyCoeffNatDegLePred6 zmodZmodDef_176
  obtain ⟨L', K', _, _, _, _, _, _, w', π, t, hcomp, h_step_hyp_28640, nat_deg_lt_fld_2, h_step_hyp_15080, h_step_hyp_25280, ht, hgen⟩ :=
    h1 L K w δ ! (Nat.factorial_pos δ) halg
  obtain ⟨h_inj_hyp_40, h_prod_hyp_16, h_finrank_le_hyp_42⟩ := h4 L K L' K' g δ u hcomp hind hfin IsPolyCoeffNatDegLePred6
  haveI := h_prod_hyp_16
  obtain ⟨O, h_step_hyp_13586, hres, hrank⟩ :=
    hG L' K' g (algebraMap K K' ∘ u) w' h_inj_hyp_40 (Algebra.IsAlgebraic.of_finite _ _)
  have zmodDef_48 := h2 L K L' K' g δ l w w' u π t O hl h_log_height_eq_hyp_10 h_step_hyp_62400 hfin IsPolyCoeffNatDegLePred6 hcomp h_step_hyp_28640 nat_deg_lt_fld_2 h_step_hyp_15080 h_step_hyp_25280 ht hgen
    h_step_hyp_13586 hres hrank
  have h_mem_hyp_4050 : O.valuation (l : K') < 1 := by
    have hw : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 h_log_height_eq_hyp_10
    have hw' : w'.valuation L' (l : L') < 1 := by
      simpa using (h_step_hyp_28640 (l : L)).2 hw
    have hmem : (l : K') ∈ O := by
      simpa using (hres (l : L')).2 hw'.le
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hmem) fun h1 => ?_
    have h_ne_zero_hyp_608 : (l : L') ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    have hinv : algebraMap L' K' (l : L')⁻¹ ∈ O := by
      rw [map_inv₀, ← O.valuation_le_one_iff, map_inv₀, map_natCast, h1, inv_one]
    have h2 := (hres _).1 hinv
    rw [map_inv₀] at h2
    have h3 :=
      one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 h_ne_zero_hyp_608, hw'⟩
    exact absurd h2 (not_le.2 h3)
  have hsep := h3 L' K' (IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))) O δ l hl h_step_hyp_62400 h_mem_hyp_4050 h_prod_hyp_16
    h_finrank_le_hyp_42
  obtain ⟨O', h_eq_hyp_4800, h_step_hyp_260⟩ := hC L' K' g w' O (algebraMap K K' ∘ u) h_inj_hyp_40 h_prod_hyp_16 h_step_hyp_13586 zmodDef_48 hsep
  refine zmodZmodDef_176 L' K' w' hcomp h_step_hyp_28640 ⟨0, O', fun _ => by simp, ?_⟩
  simp only [Pi.zero_apply, map_zero, sub_zero, Nat.cast_one, div_one]
  exact h_step_hyp_260

end Arithmetic2.AbelianHeights.Neron.MatrixLinearNs846

namespace Arithmetic2.AbelianHeights.Neron

public theorem artin_galois_eq_lem_2508 : MatrixLinearNs846 :=
  MatrixLinearNs846.schemes_curves_mem_lem_314 MatrixLinearNs846.matrix_linear_eq_lem_5236 MatrixLinearNs846.artin_galois_eq_lem_9102 MatrixLinearNs846.linear_recurrence_eq_lem_206
    MatrixLinearNs846.matrix_linear_eq_lem_5452

end Arithmetic2.AbelianHeights.Neron
