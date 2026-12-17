module

public import Proofs.Measure.MeasureZmodPrime83
public import Proofs.Measure.MeasureZmodPrimeNeZero6
public import Proofs.Measure.MeasureZmodDistLe53
public import Proofs.Measure.MeasureExpLog15
public import Proofs.General.LogSqrtNnrealLe10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4430

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem zmod_dist_le_lem_38 (hS : expNnrealDef_4) :
    ∃ c : ℕ, ∀ k : ℕ, c ≤ k →
      ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      AuxNs1802 c sc g q₀ l L m a q →
      ∀ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
      AuxNs1802 k (auxDef_3140 sc k hG he) g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 →
      ∀ (Q₀ : ℕ) [NeZero Q₀], (q : ℝ) * (auxDef_3140 sc k hG he).T ^ 10 ≤ Q₀ →
        Real.log Q₀ ≤ (auxDef_3140 sc k hG he).T / 2 →
      ∀ (J : w.AuxNs3805 sc Q a) (J₀ : w.AuxNs3805 (auxDef_3140 sc k hG he) Q₀ a) (B : aux_sym_1797 → ZMod Q) (B₀ : aux_sym_1797 → ZMod Q₀)
        (X : aux_sym_1797 → ZMod q), AuxNs2909 (aux_sym_352 B X) → AuxNs2909 (aux_sym_352 B₀ X) →
        dist (aux_decl_921 X (J.Y (aux_sym_76 B (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B))
          (aux_decl_921 X (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀)) ≤ 3 / (4 * sc.T) := by
  obtain ⟨cF, hF⟩ := aux_sym_10207.AuxNs204.zmod_prime_ne_zero_lem_5 hS 6
  obtain ⟨aux_sym_6769, hC⟩ := MeasureExpNs5.aux_lem_6477 hS
  refine ⟨cF + aux_sym_6769, fun k hk w sc g q₀ l L m a q _ h_step_10179 hG he h_step_12575 Q _ hQ h_step_6634 Q₀ _ h_step_38679 h_step_52877 J J₀ B B₀ X
    hBX h_step_47435 => ?_⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_2708 : (auxDef_3140 sc k hG he).T = 4 * sc.T := rfl
  have aux_sym_2439 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h_step_18664 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_20239 : (0 : ℝ) < Q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀)
  have hip : aux_sym_6129 (J.Y (aux_sym_76 B (aux_sym_1850 X))) (aux_sym_9505 w.A.toAuxStruct53 B) ≤ (sc.T ^ 6)⁻¹ := by
    obtain ⟨hR, h_step_32086, hq₀, h_step_26731, h_step_40477, hL, hm, hst, hle, hon, h_step_3053, hq, -⟩ :=
      h_step_10179.mono (show cF ≤ cF + aux_sym_6769 by omega)
    exact hF w sc g hR h_step_32086 q₀ hq₀ h_step_26731 l L h_step_40477 hL a m hm hst hle hon h_step_3053 q hq Q hQ h_step_6634 J B X hBX
  have h_step_44335 : aux_sym_6129 (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X))) (aux_sym_9505 w.A.toAuxStruct53 B₀) ≤ (sc.T ^ 6)⁻¹ := by
    obtain ⟨hR, h_step_32086, hq₀, h_step_26731, h_step_40477, hL, hm, hst, hle, hon, h_step_3053, hq, -⟩ :=
      h_step_12575.mono (show cF ≤ k by omega)
    refine (hF w _ g hR h_step_32086 q₀ hq₀ h_step_26731 l L h_step_40477 hL a m hm hst hle hon h_step_3053 q hq Q₀ h_step_38679 h_step_52877 J₀ B₀ X
      h_step_47435).trans ?_
    rw [aux_sym_2708]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ aux_sym_4786.le (by linarith) 6)
  obtain ⟨S, Q₂, h_step_31523, hST, h_step_35753, h_step_46322, h_step_46730, h_step_25562, h_step_51679, ⟨J₂⟩, ⟨J', hJ'⟩, ⟨J₀', h_step_40198⟩⟩ :=
    hC k (by omega) w sc g q₀ l L m a q (h_step_10179.mono (by omega)) hG he h_step_12575 Q h_step_6634 Q₀ h_step_52877 J J₀
  haveI := h_step_31523
  obtain ⟨D, hD, h_step_44711⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 (ZMod Q₂) hBX.1
  obtain ⟨D₀, h_step_19176, h_step_51311⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 (ZMod Q₂) h_step_47435.1
  have h_step_53901 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  have hQ' : (q : ℝ) * sc.T ^ 10 ≤ Q₀ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_4786.le (by rw [aux_sym_2708]; linarith) 10) aux_sym_2439) h_step_38679
  have h_step_3981 : 4 * (q : ℝ) ≤ Q := by nlinarith
  have h_step_40118 : 4 * (q : ℝ) ≤ Q₀ := by nlinarith
  have hr : (q : ℝ) / Q ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ h_step_18664, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQ
  have hr₀ : (q : ℝ) / Q₀ ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ h_step_20239, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQ'
  obtain ⟨hU, h_step_51285⟩ := MeasureZmodNs124.zmod_dist_le_of_exp_lem_2 J' J₂ hBX hD h_step_44711 h_step_46730 h_step_51679 h_step_3981 (o := (sc.T ^ 6)⁻¹)
    (by rw [hJ']; exact hip)
  obtain ⟨hU₀, h_step_46408⟩ := MeasureZmodNs124.zmod_dist_le_of_exp_lem_2 J₀' J₂ h_step_47435 h_step_19176 h_step_51311 h_step_25562 h_step_51679 h_step_40118 (o := (sc.T ^ 6)⁻¹)
    (by rw [h_step_40198]; exact h_step_44335)
  rw [hJ', hST] at h_step_51285
  rw [h_step_40198, hST] at h_step_46408
  have hn := LogSqrtNs3.sqrt_le_lem_55 hT S.aux_sym_1729.le h_step_35753 S.aux_sym_3445.le h_step_46322 (div_nonneg aux_sym_2439 h_step_18664.le) hr le_rfl
    (Real.log_natCast_nonneg Q) (by linarith)
  have hn₀ := LogSqrtNs3.sqrt_le_lem_55 hT S.aux_sym_1729.le h_step_35753 S.aux_sym_3445.le h_step_46322 (div_nonneg aux_sym_2439 h_step_20239.le) hr₀ le_rfl
    (Real.log_natCast_nonneg Q₀) (by rw [aux_sym_2708] at h_step_52877; linarith)
  have e1 := AuxStruct302.aux_eq_lem_9817 (aux_sym_5549 J₂ q) _ X hU
  have e2 := AuxStruct302.aux_eq_lem_9817 (aux_sym_5549 J₂ q) _ X hU₀
  rw [eq_of_zmod_nnreal_lem_13] at e1 e2
  have h1 := h_step_51285.trans hn
  have h2 := h_step_46408.trans hn₀
  rw [← e1] at h1
  rw [← e2] at h2
  have h3 := (dist_triangle_right _ _ _).trans (add_le_add h1 h2)
  have h4 : 3 / (8 * sc.T) + 3 / (8 * sc.T) = 3 / (4 * sc.T) := by
    rw [← add_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  linarith

end aux_sym_10207.AuxNs4430
