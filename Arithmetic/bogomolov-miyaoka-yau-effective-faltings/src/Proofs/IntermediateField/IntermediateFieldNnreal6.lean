import Proofs.IntermediateField.IntermediateFieldValuationSubmoduleLe
import Proofs.IntermediateField.IntermediateFieldFilterContinuousLt

noncomputable section

namespace aux_sym_5167.AuxNs727.AuxNs266

open AuxNs6291 IntermediateField Module Set
open scoped NNReal Classical

theorem aux_lem_4148 : auxDef_3936 := by
  intro G _ C aux_sym_4167 r l X w P hP N hN c hc he
  have co := w.toAuxStruct5
  let S : Set ℝ := {x | ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ aux_sym_4167 ∧ x = l A A / k ^ (r + 1)}
  have hb : BddAbove S := ⟨l P P, by
    rintro _ ⟨A, hA, k, hk, h, rfl⟩
    have h1 : k • P - A ∈ aux_sym_4167 := by convert co.aux_sym_898 _ h _ (co.aux_mem_lem_632 (co.sub hN) k) using 1; module
    have h2 := w.mono A hA _ (co.aux_mem_lem_30 hP hk) A hA _ (co.aux_mem_lem_30 hP hk) h1 h1
    rwa [w.hom P hP P hP k k hk hk, ← pow_succ, ← div_le_iff₀' (by positivity)] at h2⟩
  have hX : l X X / c ^ (r + 1) ∈ S := ⟨X, w.mem, c, hc, he, rfl⟩
  have h0 : 0 < sSup S := (div_pos (w.pos X w.mem X w.mem) (by positivity)).trans_le (le_csSup hb hX)
  refine ⟨sSup S, h0, fun η hη => ?_, fun A hA B hB k hk h => ?_⟩
  · obtain ⟨_, ⟨A, hA, k, hk, h, rfl⟩, h1⟩ := exists_lt_of_lt_csSup ⟨_, hX⟩ (sub_lt_self (sSup S) hη)
    exact ⟨A, hA, k, hk, h, (le_div_iff₀ (by positivity)).1 h1.le⟩
  by_contra! aux_sym_6589
  obtain ⟨θ, h1, h2⟩ := exists_between aux_sym_6589
  obtain ⟨n₀, h3⟩ := IntermediateFieldFilterNs.aux_decl_25 (f := fun x => sSup S * (k + c * x) ^ (r + 1)) (by fun_prop) (θ := θ) (by simpa)
  obtain ⟨n, hn, -, A', hA', h4, h5⟩ := w.aux_sym_10069 A hA B hB θ (le_trans (by positivity) h1.le) h2 n₀
  obtain ⟨aux_sym_10106, h7⟩ := h3 n hn
  have h_step_21241 := le_csSup hb ⟨A', hA', n * k + c, by omega,
    by convert co.aux_sym_898 _ (co.aux_sym_898 _ (co.aux_mem_lem_632 h n) _ he) _ h4 using 1; module, rfl⟩
  have h_step_256 : (k + c * (n : ℝ)⁻¹) = (n * k + c) / n := by field_simp
  rw [h_step_256, div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos aux_sym_10106 _)] at h7
  rw [div_le_iff₀ (by positivity)] at h_step_21241
  push_cast at h_step_21241
  linarith

end aux_sym_5167.AuxNs727.AuxNs266
