module
public import Proofs.Measure.MeasurableMeasureZmod62
public import Proofs.ZMod.ZmodSqrtNnrealLe2
public import Proofs.Measure.MeasureIntegralZmod20
public import Proofs.Measure.MeasureIntegrableIntegralEq76
public import Proofs.Measure.MeasureDistNnreal23
public import Proofs.ZMod.ZmodEq6
public import Proofs.Measure.MeasurableMeasureIntegralLe50
public import Proofs.Metric.DistLogNnrealLe27
public import Proofs.General.LogLe45
public import Proofs.General.LogLe41
public import Proofs.General.LogLe75
public import Proofs.Matrix.MatrixDetFinsetEq7
public import Proofs.Measure.MeasureRingHomEventually
public import Proofs.Measure.MeasureFilterDistLe14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

set_option maxHeartbeats 800000 in
theorem measurable_integral_ne_zero_lem_3 : ∃ c : ℕ, ∀ (w : AuxNs1686) (ω : AuxNs26) (S G L l B e R₀ : ℝ) (k q₀ q' Q : ℕ)
    [NeZero q₀] [NeZero q'] (f : ℝ → ℝ≥0) (X : aux_sym_1797 → ZMod q₀) (Y : aux_sym_1797 → ZMod q') (y : w.A.M.F)
    (f₀ : Nat.Primes → ℝ),
    AuxNs6363 ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 → 1 ≤ Q → Real.log Q ≤ S ^ (1 / 4 : ℝ) →
    B ≤ l * S → e ≤ 2 * S ^ (-(1 / 2) : ℝ) →
    AuxNs2909 (aux_sym_352 X Y) → IsRat w.d y R₀ B → R₀ ≤ 100 * L ^ 2 → (∀ P, 0 ≤ f₀ P) → ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e →
    (∀ P ∈ ω.S, ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ 1), AuxNs2068 (aux_sym_358 S) E (aux_sym_1850 X) →
      dist (w.A.auxDef_6224 P y) (w.aux_sym_2265 P (fun μ => f μ / l.toNNReal) (aux_sym_1611 (P : ℕ) 0 ∘ E)) ≤ f₀ P) →
    (∀ P ∈ ω.S, ∃ E E₀ : aux_sym_1797 → ZMod ((P : ℕ) ^ 1), AuxNs2909 (aux_sym_352 E E₀) ∧
      ∀ v : ℕ, v < k → AuxNs2068 (aux_sym_358 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (aux_sym_1850 (aux_sym_76 X fun o => -(v : ℤ) * aux_sym_1850 Y o))) →
    ∃ (u : w.A.M.F) (g : Nat.Primes → ℝ),
      IsRat w.d u (S ^ 7)
        (B + Real.log Q * (2 * (∫ μ, (nnreal_aux_2 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * L ^ c) ∧
      (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e + 7 / S ∧
      ω.AuxNs6603 (S ^ 9)⁻¹ fun P => ∀ E E₀ : aux_sym_1797 → ZMod ((P : ℕ) ^ 1), AuxNs2909 (aux_sym_352 E E₀) →
        (∀ v : ℕ, v < k → AuxNs2068 (aux_sym_358 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
          (aux_sym_1850 (aux_sym_76 X fun o => -(v : ℤ) * aux_sym_1850 Y o))) →
        dist (w.A.auxDef_6224 P u) (w.aux_sym_2265 P (fun μ => nnreal_aux_2 k f μ / l.toNNReal) (aux_sym_1611 (P : ℕ) 0 ∘ E) ⊞₂
          w.aux_sym_2265 P (fun μ => (f μ - nnreal_aux_2 k f μ) / l.toNNReal) (aux_sym_1611 (P : ℕ) 0 ∘ E₀)) ≤ g P + (S ^ 2)⁻¹ := by
  refine ⟨40, ?_⟩
  intro w ω S G L l B e R₀ k q₀ q' Q _ _ f X Y y f₀ hreg hL2 hLc h_step_39578 h_step_660 h_step_51715 aux_sym_7560 hfm hfl hfμ aux_sym_6822 hPl aux_sym_9068
    h_step_22207 h_step_8187 h_step_6634 hB he hXY hy hR₀ hf₀ h_step_31907 h_step_29904 h_step_16059
  have hS : 100 ≤ S := hreg.1
  have h_step_50900 : S ^ 50 ≤ G := hreg.2.1
  have hΛ : G ^ 1000 ≤ ω.Λ := hreg.2.2.2
  have aux_sym_8036 : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.aux_sym_7409
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := aux_sym_8036
  have aux_sym_2961 : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) h_step_51715
  have h_step_17229 : 0 < l := by linarith
  have h_step_44425 : Real.log l ≤ L := by
    have h1 := hPl P₀ hP₀
    have h2 := h_step_660 P₀ hP₀
    have h3 : l ≤ (P₀ : ℝ) := by nlinarith
    have := Real.log_le_log h_step_17229 h3
    linarith
  have aux_sym_6640 : 1 ≤ k := by omega
  have h_step_53081 : (3 : ℝ) ≤ k := by exact_mod_cast aux_sym_9068
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast h_step_8187
  obtain ⟨z, N, h_step_45221, hzint, hN, h_step_17109, h_step_11302, h_step_43703⟩ := dist_le_lem_293 w.aux_sym_8186 hy aux_sym_2961
  set R : ℕ := N + 1 with h_step_40938
  have h_step_27280 : aux_sym_10033.AuxNs2652 z R := by
    refine ⟨hzint.1, ?_, ?_⟩
    · apply top_unique
      rw [← hzint.2.1]
      exact z.anti (by simp only [h_step_40938]; push_cast; linarith)
    · apply le_antisymm _ bot_le
      rw [← hzint.2.2]
      exact z.anti (by simp only [h_step_40938]; push_cast; linarith)
  have hR1 : (1 : ℝ) ≤ R := by simp [h_step_40938]
  have h_step_31068 : (R : ℝ) ≤ 100 * l * L ^ 2 + 4 := by
    have : (R : ℝ) = N + 1 := by simp [h_step_40938]
    nlinarith
  choose g h_step_40088 h_step_5591 using fun v : Fin k => eq_of_zmod_lem_306 hXY ((v : ℕ) : ℤ)
  have hfin : ∀ v, w.A.AuxNs1526 (g v • z) := fun v => by
    rw [AuxStruct53.aux_eq_lem_22]; exact h_step_45221.aux_sym_192 _
  have hint : ∀ v, aux_sym_10033.AuxNs2652 (g v • z) R := fun v => by
    rw [AuxStruct53.aux_eq_lem_22]; exact aux_sym_4249.AuxNs1028.AuxNs2793.aux_lem_1490 h_step_27280 _
  set E := AuxNs284.aux_sym_2742 (fun v => g v • z) R hfin hint with h_step_41183
  have h_step_4522 : ∀ v, E.z v = g v • z := fun v => rfl
  have h_step_6029 : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : ℤ); 0, 1] := fun v => rfl
  have h_step_6700 : ∀ v, E.R v = R := fun v => rfl
  have hH : E.H = k := rfl
  have h_step_10213 : (E.aux_sym_5734 : ℝ) = k * R := by
    simp [aux_sym_10033.AuxStruct29.aux_sym_5734, h_step_6700]
  have hDz : ∀ v, w.d.D (E.z v) = w.d.D z := fun v => by
    rw [h_step_4522, AuxStruct53.aux_eq_lem_22, AuxNs273.aux_eq_lem_5493 _ _ h_step_45221]
  set M₀ : ℝ := 2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B) + ((k : ℝ) * R + 1) ^ 2 *
    (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) with h_step_7816
  have hnb : ∀ p : ℤ × ℤ, ht p ≤ Real.log Q + Real.log k → w.d.aux_sym_4591 2000 E p ≤ M₀ := by
    intro p hp
    unfold AuxNs273.aux_sym_4591
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, h_step_10213, hH]
    have h1 : (k : ℝ) * w.d.D z ≤ k * (l * B) := mul_le_mul_of_nonneg_left h_step_11302 (by positivity)
    have h3 : 0 ≤ ((k : ℝ) * R + 1) ^ 2 := by positivity
    have h4 : 0 ≤ 2000 * ((k : ℝ) * R + 1) ^ 2 := by positivity
    refine mul_le_mul_of_nonneg_left ?_ h4
    have := mul_le_mul_of_nonneg_left (show Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + ht p ≤
      Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k by linarith) h3
    linarith
  have h_step_50216 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have h_step_4010 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  have h_step_28511 : ht ((Q : ℤ), 1) ≤ Real.log Q + Real.log k := by
    have : ht ((Q : ℤ), 1) = Real.log Q := by
      simp [ht, Int.natAbs_natCast, max_eq_left h_step_8187]
    linarith
  have h_step_55482 : ∀ v : Fin k, ht (-((v : ℕ) : ℤ), 1) ≤ Real.log Q + Real.log k := by
    intro v
    have h1 : ht (-((v : ℕ) : ℤ), 1) = Real.log (max (v : ℕ) 1 : ℕ) := by simp [ht]
    have h2 : ((max (v : ℕ) 1 : ℕ) : ℝ) ≤ k := by
      exact_mod_cast max_le v.2.le aux_sym_6640
    have h3 : (0 : ℝ) < (max (v : ℕ) 1 : ℕ) := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_right _ _)
    have := Real.log_le_log h3 h2
    linarith
  have h_step_52168 := dist_le_lem_247 w ω E Q (hnb _ h_step_28511) fun v => hnb _ (h_step_55482 v)
  have h_step_29987 : ((k : ℝ) + 1) * (4 * ((E.aux_sym_5734 : ℝ) + 1) * M₀ / ω.Λ) ≤ (S ^ 9)⁻¹ := by
    rw [h_step_10213]
    exact log_le_lem_318 hS h_step_50900 hΛ hLc hL2 (by linarith) h_step_22207 hR1 h_step_31068 aux_sym_2961 aux_sym_7560 hB hQR h_step_6634
  have h_step_1348 : (S ^ 9)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) ≤ S ^ 9 := le_trans hS (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hf₀ P)) h_step_31907
  obtain ⟨P₁, hP₁, h_step_2956, h_step_6625⟩ := AuxNs26.AuxNs6603.le_of_sum_lem_14 ω h_step_52168 (by linarith) f₀ hf₀ h_step_31907
  have h_step_9478 : f₀ P₁ ≤ 2 * e := by
    refine le_trans h_step_6625 ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hX : Loc X := (aux_sym_3104.1 hXY).1.1
  have hY : Loc Y := (aux_sym_3104.1 hXY).2.1.1
  have h_step_25701 : ∀ P ∈ ω.S, (k : ℝ) ≤ (P : ℕ) ∧ 2 * l < (P : ℕ) ∧
      4 * k * l * √(Real.log (P : ℕ)) / (P : ℕ) ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * L ^ 2 + 6 ≤ S ^ 7 :=
    fun P hP => log_le_lem_50 hS hL2 hLc h_step_51715 (hPl P hP) (h_step_660 P hP) h_step_53081 h_step_22207
  have hprime : ∀ P ∈ ω.S, (∀ E' : aux_sym_10033.AuxStruct29 (w.A.res P).M k, E.AuxNs3959 P E' →
        dist (w.A.auxDef_6224 P ((E.h w.A.mass).aux_sym_347 (aux_sym_154 ((Q : ℤ), 1))))
            ((E'.h (w.A.res P).mass).aux_sym_347 (((Q : ℤ) : aux_sym_7243 P), ((1 : ℤ) : aux_sym_7243 P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.A.auxDef_6224 P ((E.h w.A.mass).aux_sym_347 (aux_sym_154 (-((v : ℕ) : ℤ), 1))))
            ((E'.h (w.A.res P).mass).aux_sym_347 (((-((v : ℕ) : ℤ) : ℤ) : aux_sym_7243 P), ((1 : ℤ) : aux_sym_7243 P))) ≤ 1) →
      ∀ {E₁ E₂ : aux_sym_1797 → ZMod ((P : ℕ) ^ 1)}, AuxNs2909 (aux_sym_352 E₁ E₂) →
      (∀ v : ℕ, v < k → AuxNs2068 (aux_sym_358 S) (fun o => E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
        (aux_sym_1850 (aux_sym_76 X fun o => -(v : ℤ) * aux_sym_1850 Y o))) →
      dist (w.A.auxDef_6224 P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.aux_sym_347 (aux_sym_154 ((Q : ℤ), 1))).aux_sym_2728))
          (w.aux_sym_2265 P (fun μ => nnreal_aux_2 k f μ / l.toNNReal) (aux_sym_1611 (P : ℕ) 0 ∘ E₁) ⊞₂
            w.aux_sym_2265 P (fun μ => (f μ - nnreal_aux_2 k f μ) / l.toNNReal) (aux_sym_1611 (P : ℕ) 0 ∘ E₂)) ≤ f₀ P + 4 / l ∧
        ∑ v, aux_sym_6129 (E.z v) (E.aux_sym_228.aux_sym_347 (aux_sym_154 (-((v : ℕ) : ℤ), 1))) - aux_sym_2804 (E.aux_sym_347 (aux_sym_154 ((Q : ℤ), 1))) ^ 2 ≤
          k * (2 * (∫ μ, (nnreal_aux_2 k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
            20 * (k : ℝ) ^ 2 * (l * f₀ P + 4) * (l + l * f₀ P + 4) := by
    intro P hP h_step_38128 E₁ E₂ hE h_step_24901
    have aux_sym_2965 := h_step_25701 P hP
    exact integral_dist_le_of_measurable_lem w aux_sym_9068 (by exact_mod_cast aux_sym_2965.1) hfm aux_sym_2961 hfl hfμ aux_sym_6822 aux_sym_2965.2.1 aux_sym_2965.2.2.1 hX hY (hf₀ P)
      (h_step_29904 P hP) h_step_43703 g h_step_40088 E h_step_4522 h_step_6029 h_step_6700 h_step_8187 h_step_38128 hE h_step_24901
  set F := E.aux_sym_347 (aux_sym_154 ((Q : ℤ), 1)) with h_step_29193
  have hoff := AuxNs284.aux_lem_29916 E h_step_6029 h_step_8187
  have h_step_30989 : w.A.AuxNs1526 F := aux_sym_279.aux_lem_29929 E.toAuxStruct29 E.fin _
  have h_step_41516 : aux_sym_740 F E.aux_sym_5734 := Lift.aux_lem_5951 (AuxNs4796.aux_lem_3719 E hoff)
  have h_step_9658 : ∀ v, (E.z v).aux_sym_181 = z.aux_sym_181 := fun v => by
    rw [h_step_4522, AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_14757]
  have h_step_6425 : |F.aux_sym_181| ≤ 2 * k := by
    rw [h_step_29193, AuxNs4796.sum_eq_lem_765 E hoff, Finset.sum_congr rfl (fun v _ => h_step_9658 v), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left h_step_17109 (Nat.cast_nonneg _)
  have aux_sym_8683 := IsRat.smul w.aux_sym_8186 (IsRat.aux_sym_2728 w.aux_sym_8186 h_step_30989 h_step_41516) (((k : ℝ≥0) * l.toNNReal)⁻¹)
  rw [← aux_sym_6440.eq_of_nnreal_lem_268] at aux_sym_8683
  have hc : ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) = 1 / ((k : ℝ) * l) := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ h_step_17229.le, one_div]
  rw [hc] at aux_sym_8683
  have aux_sym_8910 : (0 : ℝ) < k * l := by positivity
  obtain ⟨E₁, E₂, h_step_39701, h_step_25602⟩ := h_step_16059 P₁ hP₁
  have hp₁ := (hprime P₁ hP₁ h_step_2956 h_step_39701 h_step_25602).2
  have h_step_43446 := log_sum_le_lem_24 w.aux_sym_8186 E aux_sym_6640 (by omega : 1 ≤ R) h_step_8187 h_step_6700 hH h_step_6029
  have h_step_49687 : ∑ v, w.d.D (E.z v) ≤ k * (l * B) := by
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left h_step_11302 (by positivity)
  have ha : f₀ P₁ ≤ 4 * S ^ (-(1 / 2) : ℝ) := by linarith
  have h_step_1806 := log_le_lem_227 hS hL2 hLc h_step_51715 h_step_44425 (hf₀ P₁) ha h_step_4010 h_step_6634 h_step_53081 h_step_22207 hR1 h_step_31068
  rw [div_le_iff₀ aux_sym_8910] at h_step_1806
  have hsz₁ := h_step_25701 P₁ hP₁
  refine ⟨_, f₀, aux_sym_8683.mono ?_ ?_, hf₀, ?_, AuxNs26.AuxNs6603.mono ω h_step_52168 h_step_29987 fun P hP h_step_38128 E₁ E₂ hE h_step_24901 => ?_⟩
  · rw [h_step_10213, div_mul_eq_mul_div, one_mul, div_le_iff₀ aux_sym_8910]
    have h1 : (k : ℝ) * R + |F.aux_sym_181| ≤ k * (100 * l * L ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left h_step_31068 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      linarith
    have h2 : (k : ℝ) * (100 * l * L ^ 2 + 6) ≤ k * l * (100 * L ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left aux_sym_2961 (by positivity : (0 : ℝ) ≤ 6 * k)
      linarith
    have h3 : (k : ℝ) * l * (100 * L ^ 2 + 6) ≤ k * l * S ^ 7 :=
      mul_le_mul_of_nonneg_left hsz₁.2.2.2.2 aux_sym_8910.le
    linarith
  · generalize hI1 : (∫ μ, (nnreal_aux_2 k f μ : ℝ)) = aux_sym_8671 at hp₁ ⊢
    generalize hI2 : (∫ μ, (f μ : ℝ)) = aux_sym_10340 at hp₁ ⊢
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ aux_sym_8910]
    have hm := mul_le_mul_of_nonneg_left hp₁ h_step_4010
    have hmid : Real.log Q * (2 * aux_sym_8671 / l - aux_sym_10340 / l) * (k * l) = Real.log Q * (k * (2 * aux_sym_8671 - aux_sym_10340)) := by
      field_simp
    have aux_sym_4200 : (B + Real.log Q * (2 * aux_sym_8671 / l - aux_sym_10340 / l) + l * L ^ 40) * (k * l) =
        B * (k * l) + Real.log Q * (2 * aux_sym_8671 / l - aux_sym_10340 / l) * (k * l) + l * L ^ 40 * (k * l) := by ring
    rw [aux_sym_4200, hmid]
    try rw [← h_step_29193] at h_step_43446
    try rw [← h_step_29193] at hm
    linarith
  · have : 0 ≤ 7 / S := by positivity
    linarith
  · have := (hprime P hP h_step_38128 hE h_step_24901).1
    linarith [(h_step_25701 P hP).2.2.2.1]

end aux_sym_9833
