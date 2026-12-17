module
public import Proofs.Weierstrass.WeierstrassPrime3

@[expose] public section

namespace AuxNs3019.AuxNs531

variable {p : ℕ} [Fact p.Prime]

private lemma aux_iff_lem_1241 {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma aux_iff_lem_1192 {x : ℤ_[p]} (hx : x ≠ 0) :
    (p : ℤ_[p]) ∣ x ↔ 1 ≤ x.valuation := by
  rw [← aux_iff_lem_1241 hx, pow_one]

theorem aux_lem_25781 : auxDef_2071 := by
  intro hAdd aux_sym_477 h_step_39220 p _ hp W κ hΔ hW
  have hdvd := aux_iff_lem_1241 hΔ
  have h_step_48753 := aux_iff_lem_1192 hΔ
  match κ, hW with
  | .ctor_4 n, ⟨hn, hn', hc⟩ =>
    have aux_sym_6589 : W.Δ.valuation = n := by
      rw [hdvd] at hn hn'
      omega
    refine ⟨fun ⟨h4, h12⟩ => ?_, fun h => ?_, fun h _ => ?_, fun h hc₄ => ?_⟩
    · rcases hc with rfl | hc
      · rw [hdvd] at h12
        omega
      · exact hc (dvd_trans (dvd_pow_self _ (by norm_num)) h4)
    · rw [h_step_48753] at h
      simp only [KodairaSymbolInternal.auxDef_7558]
      omega
    · rw [h_step_48753] at h
      simp only [KodairaSymbolInternal.auxDef_7558]
      omega
    · rw [h_step_48753] at h
      rcases hc with rfl | hc
      · omega
      · exact absurd hc₄ hc
  | .ctor_5 (n + 1), ⟨h_step_12883, h_step_18491⟩ =>
    obtain ⟨hc₄, aux_sym_6589⟩ := aux_sym_477 p hp W (n + 1) (by omega) hΔ h_step_12883 h_step_18491
    have h3 := (h_step_39220 p W (n + 1) (by omega) h_step_12883).2.2 (by omega)
    refine ⟨fun ⟨h4, _⟩ => h3 (dvd_trans (pow_dvd_pow _ (by norm_num)) h4), fun h => ?_,
      fun _ h => absurd hc₄ h, fun _ _ => ?_⟩
    · rw [h_step_48753] at h
      omega
    · simp only [KodairaSymbolInternal.auxDef_7558]
      omega
  | .ctor_5 0, hW => ?_
  | .ctor_8, hW => ?_
  | .ctor_9, hW => ?_
  | .ctor_3, hW => ?_
  | .ctor, hW => ?_
  | .ctor_2, hW => ?_
  | .ctor_10, hW => ?_
  all_goals
    obtain ⟨hc₄, aux_sym_6589⟩ := hAdd p hp W _ (by simp) (by simp) hΔ hW
    simp only [KodairaSymbolInternal.auxDef_7558] at aux_sym_6589 ⊢
    refine ⟨fun ⟨_, h12⟩ => ?_, fun h => ?_, fun _ h => absurd hc₄ h, fun _ _ => by omega⟩
    · rw [hdvd] at h12
      omega
    · rw [h_step_48753] at h
      omega

end AuxNs3019.AuxNs531
