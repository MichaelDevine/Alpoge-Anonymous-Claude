module
public import Proofs.Measure.MeasurableMeasureGalois19
public import Proofs.Measure.MeasurableMeasureGaloisNe2
public import Proofs.Measure.MeasurableMeasureZmod62
public import Proofs.Measure.MeasureIntegralZmod20
public import Proofs.General.LogLe45
public import Proofs.General.LogLe41
public import Proofs.General.LogLe75
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberField379
public import Proofs.Measure.MeasurableMeasureIntegralEq49
public import Proofs.Galois.GaloisNumberFieldFinrankLt4
public import Proofs.General.LogLe42
public import Proofs.Galois.GaloisNumberFieldMatrixInjective2
public import Proofs.Measure.MeasureRingHomZmod3
public import Proofs.Measure.MeasureIntegrableIntegralLe81
public import Proofs.Measure.MeasureGaloisNumberField287
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasureMatrixDetNeZero2
public import Proofs.Measure.MeasureFilterDistLe14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

set_option maxHeartbeats 800000 in
theorem measurable_integral_ne_zero_lem_3 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (S G aux_sym_899 l B e R₀ : ℝ) (k q₀ q' Q : ℕ)
    [NeZero q₀] [NeZero q'] (f : ℝ → ℝ≥0) (X : aux_sym_1797 → aux_sym_8728 w.D q₀) (Y : aux_sym_1797 → aux_sym_8728 w.D q') (y : w.W.M.F)
    (f₀ : Nat.Primes → ℝ),
    w.AuxNs6363 ω S G → w.aux_sym_9065 ≤ aux_sym_899 → 2 ≤ aux_sym_899 → aux_sym_899 ^ c ≤ S → Real.log S ≤ aux_sym_899 → (∀ P ∈ ω.S, Real.log P ≤ aux_sym_899) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ aux_sym_899 ^ 2 → 1 ≤ Q → Real.log Q ≤ S ^ (1 / 4 : ℝ) →
    B ≤ l * S → e ≤ 2 * S ^ (-(1 / 2) : ℝ) →
    AuxNs2909 (aux_sym_352 X Y) → w.IsRat y R₀ B → R₀ ≤ 100 * aux_sym_899 ^ 2 → (∀ P, 0 ≤ f₀ P) → ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e →
    (∀ P ∈ ω.S, ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ 1), w.AuxNs4512 P 1 (aux_sym_358 S) E (w.algHomDef_175 β X) →
      dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_sym_2265 P (fun μ => f μ / l.toNNReal) (aux_sym_1611 (P : ℕ) 0 ∘ E)) ≤ f₀ P) →
    (∀ P ∈ ω.S, ∃ E E₀ : aux_sym_1797 → ZMod ((P : ℕ) ^ 1), AuxNs2909 (aux_sym_352 E E₀) ∧
      ∀ v : ℕ, v < k → w.AuxNs4512 P 1 (aux_sym_358 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (w.algHomDef_175 β (w.auxDef_6287 β X fun o => -(v : 𝓞 L) * w.algHomDef_175 β Y o))) →
    ∃ (u : w.W.M.F) (g : Nat.Primes → ℝ),
      w.IsRat u (S ^ 7)
        (B + Real.log Q * (2 * (∫ μ, (nnreal_aux_2 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * aux_sym_899 ^ c) ∧
      (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e + 7 / S ∧
      ω.AuxNs6603 (S ^ 9)⁻¹ fun P => ∀ E E₀ : aux_sym_1797 → ZMod ((P : ℕ) ^ 1), AuxNs2909 (aux_sym_352 E E₀) →
        (∀ v : ℕ, v < k → w.AuxNs4512 P 1 (aux_sym_358 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
          (w.algHomDef_175 β (w.auxDef_6287 β X fun o => -(v : 𝓞 L) * w.algHomDef_175 β Y o))) →
        dist (w.aux_sym_27 P u) (w.aux_sym_345.aux_sym_2265 P (fun μ => nnreal_aux_2 k f μ / l.toNNReal) (aux_sym_1611 (P : ℕ) 0 ∘ E) ⊞₂
          w.aux_sym_345.aux_sym_2265 P (fun μ => (f μ - nnreal_aux_2 k f μ) / l.toNNReal) (aux_sym_1611 (P : ℕ) 0 ∘ E₀)) ≤ g P + (S ^ 2)⁻¹ := by
  refine ⟨42, ?_⟩
  intro w ω β S G aux_sym_899 l B e R₀ k q₀ q' Q _ _ f X Y y f₀ hreg aux_sym_10160 hL2 hLc h_step_39578 h_step_660 h_step_51715 aux_sym_7560 hfm hfl hfμ aux_sym_6822 hPl
    aux_sym_9068 h_step_22207 h_step_8187 h_step_6634 hB he hXY hy hR₀ hf₀ h_step_31907 h_step_29904 h_step_16059
  have h_step_11378 : aux_sym_9833.AuxNs6363 ω S G := hreg.1
  have hω : w.AuxStruct101 ω := hreg.2.1
  have hS : 100 ≤ S := h_step_11378.1
  have h_step_50900 : S ^ 50 ≤ G := h_step_11378.2.1
  have hΛ : G ^ 1000 ≤ ω.Λ := h_step_11378.2.2.2
  have h_step_21683 : w.aux_sym_9065 ^ 10 ≤ S := hreg.2.2
  have h_step_31884 : aux_sym_899 ^ 40 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hLc
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have aux_sym_8036 : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.aux_sym_7409
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := aux_sym_8036
  have aux_sym_2961 : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) h_step_51715
  have h_step_17229 : 0 < l := by linarith
  have h_step_44425 : Real.log l ≤ aux_sym_899 := by
    have h1 := hPl P₀ hP₀
    have h2 := h_step_660 P₀ hP₀
    have h3 : l ≤ (P₀ : ℝ) := by nlinarith
    have := Real.log_le_log h_step_17229 h3
    linarith
  have aux_sym_6640 : 1 ≤ k := by omega
  have h_step_53081 : (3 : ℝ) ≤ k := by exact_mod_cast aux_sym_9068
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast h_step_8187
  obtain ⟨z, N, h_step_45221, hzint, hN, h_step_17109, h_step_11302, h_step_43703⟩ := dist_le_lem_293 w hy aux_sym_2961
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
  have h_step_31068 : (R : ℝ) ≤ 100 * l * aux_sym_899 ^ 2 + 4 := by
    have : (R : ℝ) = N + 1 := by simp [h_step_40938]
    nlinarith
  choose g h_step_40088 h_step_5591 using fun v : Fin k => aux_eq_lem_5411 (w.aux_decl_33 β) hXY ((v : ℕ) : 𝓞 L)
  have hfin : ∀ v, w.AuxNs1526 (g v • z) := fun v => by
    rw [AuxStruct53.aux_eq_lem_22]; exact w.aux_lem_31271 _ h_step_45221
  have hint : ∀ v, aux_sym_10033.AuxNs2652 (g v • z) R := fun v => by
    rw [AuxStruct53.aux_eq_lem_22]; exact aux_sym_4249.AuxNs1028.AuxNs2793.aux_lem_1490 h_step_27280 _
  obtain ⟨E, h_step_4522, h_step_6029, h_step_6700, hH⟩ : ∃ E : w.AuxNs4061 k, (∀ v, E.z v = g v • z) ∧
      (∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) ∧ (∀ v, E.R v = R) ∧ E.H = k :=
    ⟨GaloisNumberFieldNs98.numberFieldMatrixDef w aux_sym_6640 (fun v => g v • z) R hfin hint, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  have h_step_10213 : (E.aux_sym_5734 : ℝ) = k * R := by
    simp [aux_sym_10033.AuxStruct29.aux_sym_5734, h_step_6700]
  have hDz : ∀ v, w.aux_decl_136 (E.z v) = w.aux_decl_136 z := fun v => by
    rw [h_step_4522, AuxStruct53.aux_eq_lem_22, w.aux_eq_lem_13898 _ h_step_45221]
  set B' : ℝ := max B 0 with h_step_9051
  have h_step_1735 : 0 ≤ B' := le_max_right _ _
  have hBB' : B ≤ B' := le_max_left _ _
  have h_step_37342 : B' ≤ l * S := max_le hB (by positivity)
  set M₀ : ℝ := 2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
    (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) with h_step_7816
  have h_step_50216 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have h_step_4010 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  have hnb : w.logSumDef_4 w.aux_sym_9065 E (Q + k) ≤ w.aux_sym_9065 / 1000 * M₀ :=
    GaloisNumberFieldNs98.log_le_lem_159 w E aux_sym_6640 h_step_8187 h_step_10213 hH hDz (h_step_11302.trans (mul_le_mul_of_nonneg_left hBB' h_step_17229.le))
      (mul_nonneg h_step_17229.le h_step_1735) (by linarith)
  have h_step_52168 := dist_le_lem_247 w ω hω E Q hnb
  have h_step_29987 : ((k : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (4 * ((E.aux_sym_5734 : ℝ) + 1) * (w.aux_sym_9065 / 1000 * M₀)) / ω.Λ) ≤
      (S ^ 9)⁻¹ := by
    rw [h_step_10213]
    exact LogNs10.log_le_lem_797 hS h_step_50900 hΛ h_step_31884 hL2 (by linarith) h_step_22207 hR1 h_step_31068 aux_sym_2961 aux_sym_7560 h_step_37342 hQR h_step_6634
      (by linarith) hdc h_step_21683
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
      4 * k * l * √(Real.log (P : ℕ)) / (P : ℕ) ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * aux_sym_899 ^ 2 + 6 ≤ S ^ 7 :=
    fun P hP => log_le_lem_50 hS hL2 h_step_31884 h_step_51715 (hPl P hP) (h_step_660 P hP) h_step_53081 h_step_22207
  obtain ⟨h_step_30989, h_step_30909, h_step_10805⟩ := GaloisNumberFieldNs98.sum_eq_lem_103 w E h_step_6029 h_step_8187
  have h_step_41516 : aux_sym_740 (E.aux_sym_347 ((Q : L), 1)) E.aux_sym_5734 := aux_sym_9833.aux_lem_5951 h_step_30909
  have h_step_9658 : ∀ v, (E.z v).aux_sym_181 = z.aux_sym_181 := fun v => by
    rw [h_step_4522, AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_14757]
  have h_step_6425 : |(E.aux_sym_347 ((Q : L), 1)).aux_sym_181| ≤ 2 * k := by
    rw [h_step_10805, Finset.sum_congr rfl (fun v _ => h_step_9658 v),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left h_step_17109 (Nat.cast_nonneg _)
  have aux_sym_8683 := Ext.IsRat.smul (Ext.IsRat.aux_sym_2728 h_step_30989 h_step_41516) (((k : ℝ≥0) * l.toNNReal)⁻¹)
  rw [← aux_sym_6440.eq_of_nnreal_lem_268] at aux_sym_8683
  have hc : ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) = 1 / ((k : ℝ) * l) := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ h_step_17229.le, one_div]
  rw [hc] at aux_sym_8683
  have aux_sym_8910 : (0 : ℝ) < k * l := by positivity
  obtain ⟨E₁, E₂, h_step_39701, h_step_25602⟩ := h_step_16059 P₁ hP₁
  have h_step_29028 : P₁ ∈ w.aux_sym_5458 := hω hP₁
  have hsz₁ := h_step_25701 P₁ hP₁
  have h_step_12339 : ∀ v : Fin k, aux_decl_574 (g v) X = w.auxDef_6287 β X fun o => -((v : ℕ) : 𝓞 L) * w.algHomDef_175 β Y o := h_step_40088
  have h_step_32196 : ∀ E' : aux_sym_10033.AuxStruct29 (w.A.res P₁).M k, E.AuxNs3959 (w.auxDef_7721 P₁ h_step_29028) E' →
      dist (w.aux_sym_27 P₁ ((E.h w.W.mass).aux_sym_347 (((Q : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P₁).mass).aux_sym_347 (((Q : ℤ) : aux_sym_7243 P₁), ((1 : ℤ) : aux_sym_7243 P₁))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.aux_sym_27 P₁ ((E.h w.W.mass).aux_sym_347 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P₁).mass).aux_sym_347 (((-((v : ℕ) : ℤ) : ℤ) : aux_sym_7243 P₁), ((1 : ℤ) : aux_sym_7243 P₁))) ≤ 1 :=
    by
      intro E' h_step_42058
      obtain ⟨h1, h2⟩ := h_step_2956 h_step_29028 E' h_step_42058
      exact ⟨h1, fun v => by simpa only [Int.cast_neg] using h2 v⟩
  have hy₁ : ∀ E : aux_sym_1797 → ZMod ((P₁ : ℕ) ^ 1), w.AuxNs4512 P₁ 1 (aux_sym_358 S) E (w.algHomDef_175 β X) →
      dist (w.aux_sym_27 P₁ y) (w.aux_sym_345.aux_sym_2265 P₁ (fun μ => f μ / l.toNNReal) (aux_sym_1611 (P₁ : ℕ) 0 ∘ E)) ≤ f₀ P₁ := h_step_29904 P₁ hP₁
  have h_step_11158 : k ≤ (P₁ : ℕ) := by exact_mod_cast hsz₁.1
  have hp₁ := (integral_dist_le_of_measurable_lem w h_step_29028 aux_sym_9068 h_step_11158 hfm aux_sym_2961 hfl hfμ aux_sym_6822 hsz₁.2.1 hsz₁.2.2.1 hX hY
    (hf₀ P₁) hy₁ h_step_43703 g h_step_12339 E h_step_4522 h_step_6029 h_step_6700 h_step_8187 h_step_32196 h_step_39701 h_step_25602).2
  simp only [Int.cast_natCast, Int.cast_neg, Int.cast_one] at hp₁
  have h_step_43446 := w.fld_2853.fld_784 E aux_sym_6640 (by omega : 1 ≤ R) h_step_8187 h_step_6700 hH h_step_6029
  have h_step_49687 : ∑ v, w.aux_decl_136 (E.z v) ≤ k * (l * B) := by
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left h_step_11302 (by positivity)
  have ha : f₀ P₁ ≤ 4 * S ^ (-(1 / 2) : ℝ) := by linarith
  have h_step_1806 := LogNs10.log_le_lem_256 hS hL2 hLc h_step_51715 h_step_44425 (hf₀ P₁) ha h_step_4010 h_step_6634 h_step_53081 h_step_22207 hR1 h_step_31068 aux_sym_1538 hdc aux_sym_10160
  rw [div_le_iff₀ aux_sym_8910] at h_step_1806
  refine ⟨_, f₀, aux_sym_8683.mono ?_ ?_, hf₀, ?_, AuxNs26.AuxNs6603.mono ω h_step_52168 h_step_29987 fun P hP h_step_38128 E₁ E₂ hE h_step_24901 => ?_⟩
  · rw [h_step_10213, div_mul_eq_mul_div, one_mul, div_le_iff₀ aux_sym_8910]
    have h1 : (k : ℝ) * R + |(E.aux_sym_347 ((Q : L), 1)).aux_sym_181| ≤ k * (100 * l * aux_sym_899 ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left h_step_31068 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      linarith
    have h2 : (k : ℝ) * (100 * l * aux_sym_899 ^ 2 + 6) ≤ k * l * (100 * aux_sym_899 ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left aux_sym_2961 (by positivity : (0 : ℝ) ≤ 6 * k)
      linarith
    have h3 : (k : ℝ) * l * (100 * aux_sym_899 ^ 2 + 6) ≤ k * l * S ^ 7 :=
      mul_le_mul_of_nonneg_left hsz₁.2.2.2.2 aux_sym_8910.le
    linarith
  · generalize hI1 : (∫ μ, (nnreal_aux_2 k f μ : ℝ)) = aux_sym_8671 at hp₁ ⊢
    generalize hI2 : (∫ μ, (f μ : ℝ)) = aux_sym_10340 at hp₁ ⊢
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ aux_sym_8910]
    have hm := mul_le_mul_of_nonneg_left hp₁ h_step_4010
    have hmid : Real.log Q * (2 * aux_sym_8671 / l - aux_sym_10340 / l) * (k * l) = Real.log Q * (k * (2 * aux_sym_8671 - aux_sym_10340)) := by
      field_simp
    have aux_sym_4200 : (B + Real.log Q * (2 * aux_sym_8671 / l - aux_sym_10340 / l) + l * aux_sym_899 ^ 42) * (k * l) =
        B * (k * l) + Real.log Q * (2 * aux_sym_8671 / l - aux_sym_10340 / l) * (k * l) + l * aux_sym_899 ^ 42 * (k * l) := by ring
    rw [aux_sym_4200, hmid]
    linarith
  · have : 0 ≤ 7 / S := by positivity
    linarith
  · have h_step_32314 : P ∈ w.aux_sym_5458 := hω hP
    have aux_sym_2965 := h_step_25701 P hP
    have h_step_31220 : ∀ E' : aux_sym_10033.AuxStruct29 (w.A.res P).M k, E.AuxNs3959 (w.auxDef_7721 P h_step_32314) E' →
        dist (w.aux_sym_27 P ((E.h w.W.mass).aux_sym_347 (((Q : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).aux_sym_347 (((Q : ℤ) : aux_sym_7243 P), ((1 : ℤ) : aux_sym_7243 P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.aux_sym_27 P ((E.h w.W.mass).aux_sym_347 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).aux_sym_347 (((-((v : ℕ) : ℤ) : ℤ) : aux_sym_7243 P), ((1 : ℤ) : aux_sym_7243 P))) ≤ 1 := by
      intro E' h_step_42058
      obtain ⟨h1, h2⟩ := h_step_38128 h_step_32314 E' h_step_42058
      exact ⟨h1, fun v => by simpa only [Int.cast_neg] using h2 v⟩
    have h_step_49800 : ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ 1), w.AuxNs4512 P 1 (aux_sym_358 S) E (w.algHomDef_175 β X) →
        dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_sym_2265 P (fun μ => f μ / l.toNNReal) (aux_sym_1611 (P : ℕ) 0 ∘ E)) ≤ f₀ P := h_step_29904 P hP
    have aux_sym_10693 : k ≤ (P : ℕ) := by exact_mod_cast aux_sym_2965.1
    have := (integral_dist_le_of_measurable_lem w h_step_32314 aux_sym_9068 aux_sym_10693 hfm aux_sym_2961 hfl hfμ aux_sym_6822 aux_sym_2965.2.1 aux_sym_2965.2.2.1 hX hY
      (hf₀ P) h_step_49800 h_step_43703 g h_step_12339 E h_step_4522 h_step_6029 h_step_6700 h_step_8187 h_step_31220 hE h_step_24901).1
    simp only [Int.cast_natCast, Int.cast_one] at this
    linarith [aux_sym_2965.2.2.2.1]

end aux_sym_9833.Field.AuxNs305
