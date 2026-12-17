module

public import Proofs.Integration.IntegralZmodPrime3
public import Proofs.ZMod.ZmodPrimeNnreal47
public import Proofs.Matrix.MatrixNnreal
import Proofs.Metric.ZmodPrimeDist32
import Proofs.Measure.MeasureIntegralPrimeEq5
import Proofs.Prime.PrimeLogNnrealEq2
import Proofs.Measure.MeasureZmodNnrealEq11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.AuxNs4942
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable (w : AuxNs1686) {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 lo hi h_step_47293 τ h_step_25573 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ℤ) (c : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.A.M k)

private theorem le_of_log_nnreal_lem {n : ℕ} {σ : Type} [Fintype σ] {b : σ → ℕ → ℝ → ℝ≥0} {aux_sym_1872 T h_step_47293 : ℝ}
    (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_step_47293) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (h_step_53465 : 1 < h_step_47293 → n * Real.log h_step_47293 ≤ T) (hT : 0 ≤ T) (h_step_19939 : 0 ≤ aux_sym_1872) :
    0 ≤ nnrealSumDef_18 n b ∧ √(nnrealSumDef_18 n b) ≤ aux_sym_1872 * T := by
  classical
  have h_step_12338 : ∀ α m, 0 ≤ ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ := by
    intro α m
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hnn : 0 ≤ nnrealSumDef_18 n b := by
    unfold nnrealSumDef_18 integralNnrealFinsetDef
    exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => h_step_12338 α m
  refine ⟨hnn, ?_⟩
  have h_step_34827 : 0 ≤ aux_sym_1872 * T := mul_nonneg h_step_19939 hT
  rw [← Real.sqrt_sq h_step_34827]
  apply Real.sqrt_le_sqrt
  rcases le_or_gt h_step_47293 1 with hlo | hlo
  · have hz : ∀ α m μ, b α m μ = 0 := by
      intro α m μ
      by_contra h
      have := hsupp α m μ h
      linarith [this.1, this.2]
    have h0 : nnrealSumDef_18 n b = 0 := by
      unfold nnrealSumDef_18 integralNnrealFinsetDef
      simp [hz]
    rw [h0]
    positivity
  · have hL : 0 ≤ Real.log h_step_47293 := Real.log_nonneg hlo.le
    have h_step_9421 : MeasureTheory.IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo 1 h_step_47293) := by
      have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc 1 h_step_47293) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le one_pos hx.1)
      exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hgi : MeasureTheory.Integrable (fun μ : ℝ => aux_sym_1872 ^ 2 * (Set.Ioo 1 h_step_47293).indicator (fun x => x⁻¹) μ)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      (((MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 h_step_9421).restrict).const_mul _
    have h_step_34777 : ∫ μ in Set.Ioi (0 : ℝ), aux_sym_1872 ^ 2 * (Set.Ioo 1 h_step_47293).indicator (fun x => x⁻¹) μ =
        aux_sym_1872 ^ 2 * Real.log h_step_47293 := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator measurableSet_Ioo,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.2 (show Set.Ioo (1 : ℝ) h_step_47293 ⊆ Set.Ioi 0 from fun x hx => lt_trans one_pos hx.1),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlo.le,
        integral_inv_of_pos one_pos (lt_trans one_pos hlo), div_one]
    have hint : ∀ α m, ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ ≤ aux_sym_1872 ^ 2 * Real.log h_step_47293 := by
      intro α m
      rw [← h_step_34777]
      refine MeasureTheory.integral_mono_of_nonneg ?_ hgi ?_
      · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ =>
          div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
      · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => ?_
        by_cases hm : μ ∈ Set.Ioo 1 h_step_47293
        · simp only [Set.indicator, hm, ite_true]
          have h0 : (0 : ℝ) ≤ b α m μ := NNReal.coe_nonneg _
          have h1 := aux_sym_6184 α m μ
          have hinv : 0 ≤ μ⁻¹ := inv_nonneg.2 (le_of_lt hμ)
          have hsq : (b α m μ : ℝ) * b α m μ ≤ aux_sym_1872 ^ 2 := by nlinarith
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hsq hinv
        · have aux_sym_989 : b α m μ = 0 := by
            by_contra h
            exact hm (hsupp α m μ h)
          simp [Set.indicator, hm, aux_sym_989]
    have aux_sym_6924 : 0 ≤ (n : ℝ) * Real.log h_step_47293 := mul_nonneg (Nat.cast_nonneg _) hL
    calc nnrealSumDef_18 n b ≤ ∑ _α : σ, ∑ _m ∈ Finset.range n, aux_sym_1872 ^ 2 * Real.log h_step_47293 := by
          unfold nnrealSumDef_18 integralNnrealFinsetDef
          exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun m _ => hint α m
      _ = (Fintype.card σ : ℝ) * (aux_sym_1872 ^ 2 * ((n : ℝ) * Real.log h_step_47293)) := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ T * (aux_sym_1872 ^ 2 * T) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left (h_step_53465 hlo) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) aux_sym_6924) hT
      _ = (aux_sym_1872 * T) ^ 2 := by ring

theorem le_of_zmod_dist_lem_13 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, AuxNs5949 n (b α))
    (aux_sym_4053 : 100 ≤ aux_sym_1872) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872) (he₁ : e₁ ≤ aux_sym_1872)
    (aux_sym_1093 : aux_sym_1872 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_step_47293)
    (aux_sym_9839 : ∀ P ∈ ω.S, h_step_47293 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (aux_sym_3898 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ aux_sym_1872) (hV : ∀ α, Loc (V α))
    (aux_sym_1020 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V)
    (hτ : 0 ≤ τ) (aux_sym_8195 : τ ≤ h_step_25573) (aux_sym_959 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_step_25573 ≤ 1 / 2)
    (hc : Function.Injective c) (aux_sym_5417 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (aux_sym_10702 : ω.AuxNs6603 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = aux_sym_3825 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.AuxNs1526 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (aux_sym_9320 : ∀ v, ω.AuxNs6603 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V →
      dist (w.A.auxDef_6224 P (D.z v)) (w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    0 ≤ nnrealSumDef_18 n b ∧ √(nnrealSumDef_18 n b) ≤ aux_sym_1872 * T ∧ (∀ v, aux_sym_2804 (D.z v) ≤ √(nnrealSumDef_18 n b) + e₁) := by
  obtain ⟨P₀, h_step_40813, -⟩ := AuxNs26.AuxNs6603.exists ω
    (AuxNs26.aux_lem_2689 ω (Q := fun _ => True) fun _ _ => trivial) (by norm_num)
  have hnb := le_of_log_nnreal_lem aux_sym_6184 hsupp hcard (fun h1 => le_trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [h1]) (aux_sym_9839 P₀ h_step_40813)) (Nat.cast_nonneg n))
    (hn P₀ h_step_40813)) (by linarith only [hT]) (by linarith only [aux_sym_4053])
  refine ⟨hnb.1, hnb.2, ?_⟩
  intro v
  have aux_sym_3785 : ε + ε < 1 := by
    rcases le_or_gt ε 0 with h0 | h0
    · linarith only [h0]
    · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have h5 : 5 * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [hk']) h0.le
      linarith only [h5, hε]
  obtain ⟨P, h_step_32314, h_step_26430, h_step_29130⟩ := AuxNs26.AuxNs6603.exists ω (AuxNs26.AuxNs6603.aux_decl_400 ω (aux_sym_9320 v) aux_sym_10702) aux_sym_3785
  obtain ⟨E, hE⟩ := aux_sym_1020 P h_step_32314
  have hd := h_step_26430 E hE
  have hr : aux_sym_2804 (w.A.auxDef_6224 P (D.z v)) = aux_sym_2804 (D.z v) := aux_sym_279.aux_eq_lem_7953 P _
  set L := w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) with hL
  have h_step_25519 : aux_sym_2804 L ≤ √(nnrealSumDef_18 n b) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · classical
      have h_step_34820 : Fact (P : ℕ).Prime := ⟨P.2⟩
      set N : Finset (OnePoint (ZMod (P : ℕ))) :=
        Finset.univ.image fun u : Fin k => ((c u : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_step_50861
      have h_step_16341 : N.card = k := by
        rw [h_step_50861, Finset.card_image_of_injective _ (fun x y h => h_step_29130 (OnePoint.coe_injective h)),
          Finset.card_univ, Fintype.card_fin]
      have h_step_45899 : OnePoint.infty ∉ N := by
        simp [h_step_50861]
      have h_step_10331 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ) := fun α m μ h =>
        ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (aux_sym_9839 P h_step_32314)⟩
      have hwb := of_zmod_log_lem_2 (w.sys P h7) j b N w.aux_sym_545 (by linarith only [hT]) (hn P h_step_32314) hcard hb aux_sym_6184 h_step_10331 hint h_step_45899
        (by rw [h_step_16341]; exact hk) (by rw [h_step_16341]; exact aux_sym_3898) hlo hlh hhi E hE.1
      have h2 := hwb.2.1 (c v)
      rw [(eq_of_prime_nnreal_lem_6 w.aux_sym_545 b hb h_step_10331).1] at h2
      have h_step_5667 : L = (w.core P).aux_decl_62 (zmodNnrealDef_33 (w.sys P h7) n b E none (some (.inr j)) (c v)) := by
        rw [hL, AuxNs1686.eq_of_zmod_nnreal_lem_21 w P h7]
        rfl
      rw [h_step_5667, ((w.core P).aux_eq_lem_14581 _ 0).2, ← h2, Real.sqrt_sq (aux_sym_6881 _)]
    · have h0 : L = 0 := by
        rw [hL]
        unfold AuxNs1686.aux_decl_413
        exact aux_eq_zero_lem_1626 fun α _ => by simp [AuxNs1686.aux_decl_194, h7]
      rw [h0]
      have : aux_sym_2804 (0 : (w.A.res P).M.F) = 0 := dist_self _
      rw [this]
      exact Real.sqrt_nonneg _
  calc aux_sym_2804 (D.z v) = aux_sym_2804 (w.A.auxDef_6224 P (D.z v)) := hr.symm
    _ ≤ dist (w.A.auxDef_6224 P (D.z v)) L + aux_sym_2804 L := dist_triangle _ _ _
    _ ≤ e₁ + √(nnrealSumDef_18 n b) := add_le_add hd h_step_25519
    _ = √(nnrealSumDef_18 n b) + e₁ := add_comm _ _

end aux_sym_9833.AuxNs4942
