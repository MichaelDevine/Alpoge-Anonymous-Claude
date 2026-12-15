import Proofs.MatrixLinear.ArtinGaloisNs52PolynomialRingsLe
import Proofs.ArtinGalois.ArtinGaloisNs52ConvexMeasure2

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module Set
open scoped NNReal Classical

theorem artin_galois_eq_lem_1252 : IsCoreArithmeticEqPred828 := by
  intro G _ C IsPolynomialRingsExistsPred180 r l X w P hP N hN c hc he
  have co := w.toComplexAnalyticNs
  let S : Set ℝ := {x | ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ IsPolynomialRingsExistsPred180 ∧ x = l A A / k ^ (r + 1)}
  have hb : BddAbove S := ⟨l P P, by
    rintro _ ⟨A, hA, k, hk, h, rfl⟩
    have h1 : k • P - A ∈ IsPolynomialRingsExistsPred180 := by convert co.prop_fld_132 _ h _ (co.abs_mem_lem_84 (co.sub hN) k) using 1; module
    have h2 := w.mono A hA _ (co.core_arithmetic_mem_lem_36 hP hk) A hA _ (co.core_arithmetic_mem_lem_36 hP hk) h1 h1
    rwa [w.hom P hP P hP k k hk hk, ← pow_succ, ← div_le_iff₀' (by positivity)] at h2⟩
  have hX : l X X / c ^ (r + 1) ∈ S := ⟨X, w.mem, c, hc, he, rfl⟩
  have h0 : 0 < sSup S := (div_pos (w.pos X w.mem X w.mem) (by positivity)).trans_le (le_csSup hb hX)
  refine ⟨sSup S, h0, fun η hη => ?_, fun A hA B hB k hk h => ?_⟩
  · obtain ⟨_, ⟨A, hA, k, hk, h, rfl⟩, h1⟩ := exists_lt_of_lt_csSup ⟨_, hX⟩ (sub_lt_self (sSup S) hη)
    exact ⟨A, hA, k, hk, h, (le_div_iff₀ (by positivity)).1 h1.le⟩
  by_contra! core_arithmetic_eq_lem_15176
  obtain ⟨θ, h1, h2⟩ := exists_between core_arithmetic_eq_lem_15176
  obtain ⟨n₀, h3⟩ := ArtinGaloisNs2286.convexMeasureDef_2 (f := fun x => sSup S * (k + c * x) ^ (r + 1)) (by fun_prop) (θ := θ) (by simpa)
  obtain ⟨n, hn, -, A', hA', h4, h5⟩ := w.convex_measure_eq_lem_7024 A hA B hB θ (le_trans (by positivity) h1.le) h2 n₀
  obtain ⟨core_arithmetic_eq_lem_23628, h7⟩ := h3 n hn
  have h_dvd_hyp_98 := le_csSup hb ⟨A', hA', n * k + c, by omega,
    by convert co.prop_fld_132 _ (co.prop_fld_132 _ (co.abs_mem_lem_84 h n) _ he) _ h4 using 1; module, rfl⟩
  have h_eq_hyp_32 : (k + c * (n : ℝ)⁻¹) = (n * k + c) / n := by field_simp
  rw [h_eq_hyp_32, div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos core_arithmetic_eq_lem_23628 _)] at h7
  rw [div_le_iff₀ (by positivity)] at h_dvd_hyp_98
  push_cast at h_dvd_hyp_98
  linarith

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
