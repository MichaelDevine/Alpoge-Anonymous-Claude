module

public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureExpLog8
public import Proofs.Measure.MeasureZmodDistLe62
public import Proofs.Measure.MeasureZmodDistLe26
public import Proofs.Measure.MeasureZmodDistLe51

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem zmod_prime_ne_zero_lem (hS : expNnrealDef_4) :
    ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → AuxNs5949 m a → (∀ j μ, a j μ ≤ 1) → g.AuxNs4445 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.aux_sym_2084 i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
      ∃ ζ : aux_sym_10207.ZmodDistLogStruct2 w sc q a, ∀ X : aux_sym_1797 → ZMod q, AuxNs2909 X →
        |aux_sym_2804 (ζ.Y X) ^ 2 - integralNnrealFinsetDef sc.n a a| ≤ 1 / sc.T ∧
          |aux_sym_6129 (ζ.Y X) (aux_sym_9505 w.A.toAuxStruct53 X) - integralNnrealFinsetDef_3 sc.n a| ≤ 1 / sc.T ∧
          w.aux_sym_49 (ζ.Y X) sc.G sc.G (1 / sc.T) := by
  obtain ⟨cS, hSt⟩ := AuxNs4430.zmod_dist_le_lem_26 hS
  obtain ⟨aux_sym_519, h_step_24503⟩ := AuxNs4430.zmod_dist_le_lem_38 hS
  obtain ⟨cN, h_step_10881⟩ := AuxNs4430.zmod_log_le_lem_23 hS
  obtain ⟨aux_sym_2016, hIn⟩ := AuxNs4430.nnreal_le_lem_55 hS (aux_sym_519 + cN)
  refine ⟨cS + aux_sym_519 + aux_sym_2016, ?_⟩
  intro w sc g hR hG q₀ hq₀ h_step_26731 l L h_step_40477 hL a m hm hst hle hon h_step_3053 q _ hq h_step_7959
  have h_step_10179 : AuxNs4430.AuxNs1802 (cS + aux_sym_519 + aux_sym_2016) sc g q₀ l L m a q :=
    ⟨hR, hG, hq₀, h_step_26731, h_step_40477, hL, hm, hst, hle, hon, h_step_3053, hq, h_step_7959⟩
  obtain ⟨aux_sym_1374, h_step_51153, h_step_12575, h_step_46964, Q₀, _, h_step_38679, h_step_33536, h_step_52877, ⟨J₀⟩⟩ := hIn w sc g q₀ l L m a q (h_step_10179.mono (by omega))
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_2695 : ∀ X : aux_sym_1797 → ZMod q, AuxNs2909 X → ∃ B₀ : aux_sym_1797 → ZMod Q₀, AuxNs2909 (aux_sym_352 B₀ X) := by
    intro X hX
    obtain ⟨E, hE, hi⟩ := aux_lem_9289 (ZMod Q₀) hX.1
    exact ⟨E, aux_sym_3104.2 ⟨hE, hX, hi⟩⟩
  refine ⟨{ toAuxStruct302 := AuxStruct302.proj (AuxNs4430.aux_sym_5549 J₀ q), cell := ?_ }, ?_⟩
  · intro Q _ hQ h_step_6634 J B X hBX
    have h_step_39926 : AuxNs2909 (aux_sym_352 B X) := hBX
    obtain ⟨B₀, hB₀⟩ := aux_sym_2695 X (aux_sym_3104.1 h_step_39926).2.1
    show dist _ ((AuxStruct302.proj (AuxNs4430.aux_sym_5549 J₀ q)).Y X ⊞₂ _) ≤ _
    rw [AuxStruct302.aux_eq_lem_10801 _ B₀ X hB₀, AuxNs4430.eq_of_zmod_nnreal_lem_13]
    have h1 := hSt w sc g q₀ l L m a q (h_step_10179.mono (by omega)) Q hQ h_step_6634 J B X h_step_39926
    have h2 := h_step_24503 (aux_sym_519 + cN) (by omega) w sc g q₀ l L m a q (h_step_10179.mono (by omega)) aux_sym_1374 h_step_51153 h_step_12575 Q hQ h_step_6634
      Q₀ h_step_38679 h_step_52877 J J₀ B B₀ X h_step_39926 hB₀
    have h3 : dist (aux_decl_921 X (J.Y (aux_sym_76 B (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B)
        (aux_decl_921 X (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) ≤ 3 / (4 * sc.T) := by
      refine (dist_lem_19 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h2
    have h4 : (4 * sc.T)⁻¹ + 3 / (4 * sc.T) ≤ 1 / sc.T := by
      have aux_sym_4786 : 0 < sc.T := by linarith
      have : (4 * sc.T)⁻¹ + 3 / (4 * sc.T) = 1 / sc.T := by field_simp; ring
      exact this.le
    exact (dist_triangle _ _ _).trans ((add_le_add h1 h3).trans h4)
  · intro X hX
    obtain ⟨B₀, hB₀⟩ := aux_sym_2695 X hX
    show |aux_sym_2804 ((AuxStruct302.proj (AuxNs4430.aux_sym_5549 J₀ q)).Y X) ^ 2 - _| ≤ _ ∧
      |aux_sym_6129 ((AuxStruct302.proj (AuxNs4430.aux_sym_5549 J₀ q)).Y X) _ - _| ≤ _ ∧
      w.aux_sym_49 ((AuxStruct302.proj (AuxNs4430.aux_sym_5549 J₀ q)).Y X) _ _ _
    rw [AuxStruct302.aux_eq_lem_10801 _ B₀ X hB₀, AuxNs4430.eq_of_zmod_nnreal_lem_13]
    have hA1 : 1 ≤ (AuxNs4430.auxDef_3140 sc (aux_sym_519 + cN) aux_sym_1374 h_step_51153).T := by show (1 : ℝ) ≤ 4 * sc.T; linarith
    have h_step_17581 : (q : ℝ) * (AuxNs4430.auxDef_3140 sc (aux_sym_519 + cN) aux_sym_1374 h_step_51153).T ^ cN ≤ Q₀ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)).trans h_step_33536
    obtain ⟨hn, hip, y, hy, hd⟩ := h_step_10881 w _ g q₀ l L m a q (h_step_12575.mono (by omega)) Q₀ h_step_17581 h_step_52877 J₀ B₀ X hB₀
    have h_step_23329 : 1 / (AuxNs4430.auxDef_3140 sc (aux_sym_519 + cN) aux_sym_1374 h_step_51153).T ≤ 1 / sc.T := by
      show 1 / (4 * sc.T) ≤ 1 / sc.T
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have h_step_35702 : (AuxNs4430.auxDef_3140 sc (aux_sym_519 + cN) aux_sym_1374 h_step_51153).G ^ 10 ≤ sc.G := by
      show (max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))) ^ 10 ≤ sc.G
      rcases le_total (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) with h | h
      · rw [max_eq_right h, AuxNs4430.aux_eq_lem_9705 (by linarith [sc.aux_sym_10381])]
      · rw [max_eq_left h]; exact h_step_46964
    replace hy := hy.mono h_step_35702 h_step_35702
    exact ⟨hn.trans h_step_23329, hip.trans h_step_23329, y, hy, hd.trans h_step_23329⟩

theorem prime_exp_ne_zero_lem (hS : expNnrealDef_4) :
    ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → AuxNs5949 m a → (∀ j μ, a j μ ≤ 1) → g.AuxNs4445 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.aux_sym_2084 i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
      ∃ ζ : aux_sym_10207.ZmodDistLogStruct2 w sc q a, aux_sym_10207.aux_sym_7357.ZmodNnrealStruct ζ := by
  obtain ⟨c, hc⟩ := zmod_prime_ne_zero_lem hS
  refine ⟨c, ?_⟩
  intro w sc g hR hG q₀ hq₀ h_step_26731 l L h_step_40477 aux_sym_4200 a m hm ha aux_sym_4153 hon h_step_3053 q _ hq hlq
  obtain ⟨ζ, hζ⟩ := hc w sc g hR hG q₀ hq₀ h_step_26731 l L h_step_40477 aux_sym_4200 a m hm ha aux_sym_4153 hon h_step_3053 q hq hlq
  exact ⟨ζ, ⟨fun X hX => (hζ X hX).1, fun X hX => (hζ X hX).2.1, fun X hX => (hζ X hX).2.2⟩⟩

end aux_sym_10207.AuxNs204
