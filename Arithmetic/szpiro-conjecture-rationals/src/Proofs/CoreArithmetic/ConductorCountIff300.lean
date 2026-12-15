module
public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

variable {p : ℕ} [Fact p.Prime]

private lemma val_iff_lem_300 {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma val_iff_lem_290 {x : ℤ_[p]} (hx : x ≠ 0) :
    (p : ℤ_[p]) ∣ x ↔ 1 ≤ x.valuation := by
  rw [← val_iff_lem_300 hx, pow_one]

theorem core_arithmetic_eq_lem_19896 : IsWittSubspaceEqPred218 := by
  intro hAdd zmodZmodDef_14 h_step_hyp_44400 p _ hp W κ hΔ hW
  have hdvd := val_iff_lem_300 hΔ
  have h_dvd_hyp_230 := val_iff_lem_290 hΔ
  match κ, hW with
  | .val_fld_2236 n, ⟨hn, hn', hc⟩ =>
    have core_arithmetic_eq_lem_15176 : W.Δ.valuation = n := by
      rw [hdvd] at hn hn'
      omega
    refine ⟨fun ⟨h4, h12⟩ => ?_, fun h => ?_, fun h _ => ?_, fun h hc₄ => ?_⟩
    · rcases hc with rfl | hc
      · rw [hdvd] at h12
        omega
      · exact hc (dvd_trans (dvd_pow_self _ (by norm_num)) h4)
    · rw [h_dvd_hyp_230] at h
      simp only [AbelianHeightsNs354.IsPrimeAbsPropPred4]
      omega
    · rw [h_dvd_hyp_230] at h
      simp only [AbelianHeightsNs354.IsPrimeAbsPropPred4]
      omega
    · rw [h_dvd_hyp_230] at h
      rcases hc with rfl | hc
      · omega
      · exact absurd hc₄ hc
  | .val_fld_2836 (n + 1), ⟨h_eq_hyp_2228, h_computable_hyp_28⟩ =>
    obtain ⟨hc₄, core_arithmetic_eq_lem_15176⟩ := zmodZmodDef_14 p hp W (n + 1) (by omega) hΔ h_eq_hyp_2228 h_computable_hyp_28
    have h3 := (h_step_hyp_44400 p W (n + 1) (by omega) h_eq_hyp_2228).2.2 (by omega)
    refine ⟨fun ⟨h4, _⟩ => h3 (dvd_trans (pow_dvd_pow _ (by norm_num)) h4), fun h => ?_,
      fun _ h => absurd hc₄ h, fun _ _ => ?_⟩
    · rw [h_dvd_hyp_230] at h
      omega
    · simp only [AbelianHeightsNs354.IsPrimeAbsPropPred4]
      omega
  | .val_fld_2836 0, hW => ?_
  | .val_fld_5436, hW => ?_
  | .val_fld_5670, hW => ?_
  | .val_fld_2224, hW => ?_
  | .val_fld_1134, hW => ?_
  | .val_fld_1782, hW => ?_
  | .val_fld_6626, hW => ?_
  all_goals
    obtain ⟨hc₄, core_arithmetic_eq_lem_15176⟩ := hAdd p hp W _ (by simp) (by simp) hΔ hW
    simp only [AbelianHeightsNs354.IsPrimeAbsPropPred4] at core_arithmetic_eq_lem_15176 ⊢
    refine ⟨fun ⟨_, h12⟩ => ?_, fun h => ?_, fun _ h => absurd hc₄ h, fun _ _ => by omega⟩
    · rw [hdvd] at h12
      omega
    · rw [h_dvd_hyp_230] at h
      omega

end Corollaries.ConductorCount
