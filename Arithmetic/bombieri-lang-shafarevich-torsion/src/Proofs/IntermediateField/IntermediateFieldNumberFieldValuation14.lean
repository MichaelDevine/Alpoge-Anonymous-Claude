module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation11
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation18
public import Proofs.Polynomial.PolyLinIndepLocalRing
public import Proofs.IntermediateField.IntermediateFieldMvpolySubmodule6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs2128
open NumberField IsDedekindDomain Module
open scoped Nat

theorem aux_lem_24034 (h1 : intermediateFieldNumberFieldAlgHomDef_2) (h2 : intermediateFieldNumberFieldFinrankDef_33) (h3 : intermediateFieldPolyFinrankDef_4)
    (h4 : intermediateFieldFinrankAlgHomDef) : AuxNs2128 := by
  intro hG hC
  unfold auxDef_12518 AuxNs444
  intro L K _ _ _ _ g δ l w u hl h_step_45958 h_step_55247 halg hind hfin aux_sym_8921 aux_sym_6767
  obtain ⟨L', K', _, _, _, _, _, _, w', π, t, hcomp, h_step_25307, aux_sym_5293, h_step_13317, h_step_22368, ht, hgen⟩ :=
    h1 L K w δ ! (Nat.factorial_pos δ) halg
  obtain ⟨h_step_5858, h_step_30417, h_step_13311⟩ := h4 L K L' K' g δ u hcomp hind hfin aux_sym_8921
  haveI := h_step_30417
  obtain ⟨O, h_step_11989, hres, hrank⟩ :=
    hG L' K' g (algebraMap K K' ∘ u) w' h_step_5858 (Algebra.IsAlgebraic.of_finite _ _)
  have aux_sym_1515 := h2 L K L' K' g δ l w w' u π t O hl h_step_45958 h_step_55247 hfin aux_sym_8921 hcomp h_step_25307 aux_sym_5293 h_step_13317 h_step_22368 ht hgen
    h_step_11989 hres hrank
  have h_step_52099 : O.valuation (l : K') < 1 := by
    have hw : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 h_step_45958
    have hw' : w'.valuation L' (l : L') < 1 := by
      simpa using (h_step_25307 (l : L)).2 hw
    have hmem : (l : K') ∈ O := by
      simpa using (hres (l : L')).2 hw'.le
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hmem) fun h1 => ?_
    have h_step_17229 : (l : L') ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    have hinv : algebraMap L' K' (l : L')⁻¹ ∈ O := by
      rw [map_inv₀, ← O.valuation_le_one_iff, map_inv₀, map_natCast, h1, inv_one]
    have h2 := (hres _).1 hinv
    rw [map_inv₀] at h2
    have h3 :=
      one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 h_step_17229, hw'⟩
    exact absurd h2 (not_le.2 h3)
  have hsep := h3 L' K' (IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))) O δ l hl h_step_55247 h_step_52099 h_step_30417
    h_step_13311
  obtain ⟨O', h_step_27837, h_step_206⟩ := hC L' K' g w' O (algebraMap K K' ∘ u) h_step_5858 h_step_30417 h_step_11989 aux_sym_1515 hsep
  refine aux_sym_6767 L' K' w' hcomp h_step_25307 ⟨0, O', fun _ => by simp, ?_⟩
  simp only [Pi.zero_apply, map_zero, sub_zero, Nat.cast_one, div_one]
  exact h_step_206

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs2128

namespace aux_sym_5167.aux_sym_6953.AuxNs4886

public theorem aux_lem_8126 : AuxNs2128 :=
  AuxNs2128.aux_lem_24034 AuxNs2128.aux_lem_12457 AuxNs2128.aux_lem_28753 AuxNs2128.aux_lem_6939
    AuxNs2128.aux_lem_12962

end aux_sym_5167.aux_sym_6953.AuxNs4886
