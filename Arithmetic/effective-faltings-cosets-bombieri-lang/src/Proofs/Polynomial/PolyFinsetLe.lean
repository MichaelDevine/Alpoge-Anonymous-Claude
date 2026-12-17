module
public import Proofs.Polynomial.PolyPrimeComputable4

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset

private lemma aux_le_lem_8136 (K : ℕ → ℕ → ℕ → ℕ) (d H k : ℕ) :
    1 ≤ auxDef_2377 K d H k := by
  unfold auxDef_2377 auxDef_7861 auxDef_2961
  omega

private lemma aux_lt_lem_756 {T : ℝ} (hT : 0 < T) :
    1 / (4 * T + 1) < 1 / (2 * T) := by
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith

open scoped Classical in
theorem aux_lem_8637 : auxDef_5868 := by
  intro h_step_54498 h_step_51422 K hK f hf H hH k hk hloc N hN
  set T : ℝ := 4 ^ (k * auxDef_7246 f.natDegree H) with h_step_53689
  have hT : 0 < T := by positivity
  have hN1 : 1 ≤ N := (aux_le_lem_8136 K _ _ _).trans hN
  have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hbound := h_step_54498 K hK f hf H hH k hk 0 (4 * 4 ^ (k * auxDef_7246 f.natDegree H)) N N
    hN (by simp) le_rfl
  have hc : 1 / (2 * T) ≤ polyPrimeIInfDef f k := by
    have := h_step_51422 f hf H hH k hk hloc
    simpa [auxDef_1141, h_step_53689] using this
  have hb : ((4 * 4 ^ (k * auxDef_7246 f.natDegree H) : ℕ) : ℝ) + 1 = 4 * T + 1 := by
    push_cast [h_step_53689]; ring
  rw [hb] at hbound
  have aux_sym_8976 := (abs_le.mp hbound).1
  have aux_sym_3898 := aux_lt_lem_756 hT
  have hpos : (0 : ℝ) < polyEvalDef_12 f k N N := by
    have h1 : (N : ℝ) / (4 * T + 1) = N * (1 / (4 * T + 1)) := by ring
    rw [h1] at aux_sym_8976
    nlinarith
  have hcard : 0 < polyEvalDef_12 f k N N := by exact_mod_cast hpos
  unfold polyEvalDef_12 at hcard
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_filter, Finset.mem_Ioc] at hm
  exact ⟨m, hm.1.1, by linarith [hm.1.2], hm.2⟩

end AuxNs3019.AuxNs5030
