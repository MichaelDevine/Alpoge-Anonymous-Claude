import Mathlib
import Proofs.NumberField.NumberFieldPlacePoly5
import Proofs.NumberField.NumberFieldPolyMatrix8
import Proofs.Polynomial.PolySubmoduleFinsetMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

open Polynomial Height

theorem C.aux_lem_2668 : AuxStruct23.aux_sym_8862 := by
  intro L ι κ _ _ _ row J c aux_sym_5952 hR hc h_step_54076
  obtain ⟨c', hc', hk, hh⟩ := aux_sym_8862 row J aux_sym_5952 hR ⟨c, hc, h_step_54076⟩
  refine ⟨c', hc', hk, hh.trans ?_⟩
  have h1 := C.AuxNs1421.log_le_lem_604 (Fintype.card κ)
  have h0 : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left h1 h0
  linarith

theorem C.aux_lem_25090 : AuxStruct23.aux_sym_11020 := by
  intro L _ _ m M U aux_sym_1797 Z h_step_10452 h_step_27293 hU aux_sym_5944 hcard
  obtain ⟨aux_sym_2678, h_step_9502, h⟩ := aux_sym_11020 h_step_10452 hU Z (fun z hz => (aux_sym_5944 z hz).1) (fun z hz => (aux_sym_5944 z hz).2) hcard
  exact ⟨aux_sym_2678, h_step_9502, fun z hz h_step_18620 => by simpa using h z hz h_step_18620⟩

theorem C.aux_lem_12177 : AuxStruct23.aux_sym_10324 := by
  intro L _ m E G B₀ B₁ h_step_53442 B₁' hG h0 h1 h_step_51736 h_step_48525
  obtain ⟨H, hH, aux_sym_398⟩ := aux_sym_10324 hG B₀ B₁ h_step_53442 B₁' h0 h1 h_step_51736 h_step_48525
  refine ⟨H, hH, fun x y hx hy => ?_⟩
  have aux_sym_8036 : B₁.eval x ^ m * B₁'.eval y ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
  show evalEval x y H = 0 ↔ evalEval (B₀.eval x / B₁.eval x) (h_step_53442.eval y / B₁'.eval y) G = 0
  rw [aux_sym_398 x y hx hy, mul_eq_zero, or_iff_right aux_sym_8036]

theorem C.aux_lem_10756 : AuxStruct23.aux_sym_6541 := by
  intro L _ m aux_sym_4578 h_step_6216 aux_sym_903
  obtain ⟨⟨F, hcard, hF, -, -, hcov, h_step_25907⟩, ⟨S, hS, h_step_15048⟩, -⟩ := aux_sym_6541 h_step_6216 aux_sym_903
  refine ⟨⟨F, hcard, fun z hz => ?_, fun aux_sym_1797 h_step_10452 => ⟨(hF aux_sym_1797 h_step_10452).2.1, fun Z aux_sym_5944 h1 h2 hc =>
    h_step_25907 aux_sym_1797 h_step_10452 Z (fun z hz => aux_sym_5944 z (Finset.mem_coe.mp hz)) h1 h2 hc⟩⟩, S, hS,
    fun x hx h0 => hx (h_step_15048 x h0)⟩
  obtain ⟨f, hf, hzf⟩ := Set.mem_iUnion₂.mp (hcov (show z ∈ auxDef_3113 aux_sym_4578 from hz))
  exact ⟨f, hf, hzf⟩

end AuxNs604
