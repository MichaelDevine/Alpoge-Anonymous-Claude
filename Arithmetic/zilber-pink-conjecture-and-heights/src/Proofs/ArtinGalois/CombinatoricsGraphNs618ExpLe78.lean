module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNePart5
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart13
import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart11
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMemPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1934
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem exp_le_lem_78 (sc : CoreArithmeticNs3364) {X : ℝ} (h_step_hyp_61424 : 0 ≤ X) (hX : X ≤ 1728 * sc.G ^ 6) :
    X / (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have hep := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by
    rw [div_le_iff₀ (by linarith)]; linarith)
  have hG : (100 : ℝ) ≤ sc.G := hT.trans h_step_hyp_47444
  have hΛ := sc.prop_fld_1558
  rw [div_pow] at hΛ
  refine le_trans ?_ hΛ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h_le_hyp_5776 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le he1
  have h_le_hyp_8830 : (1728 * 216 : ℝ) ≤ sc.G ^ 14 :=
    calc (1728 * 216 : ℝ) ≤ 100 ^ 14 := by norm_num
      _ ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
  have h1 : X * sc.e ^ 17 ≤ 1728 * sc.G ^ 6 := (mul_le_of_le_one_right h_step_hyp_61424 h_le_hyp_5776).trans hX
  have val_fld_5570 : 0 ≤ sc.G ^ 6 := by positivity
  have h2 : X * sc.e ^ 17 * 216 ≤ sc.G ^ 6 * sc.G ^ 14 := by nlinarith
  have h_eq_hyp_1590 : 0 ≤ sc.e ^ 3 / 216 := by positivity
  calc X * sc.e ^ 20 = (X * sc.e ^ 17 * 216) * (sc.e ^ 3 / 216) := by ring
    _ ≤ (sc.G ^ 6 * sc.G ^ 14) * (sc.e ^ 3 / 216) := mul_le_mul_of_nonneg_right h2 h_eq_hyp_1590
    _ = sc.G ^ 20 * (sc.e / 6) ^ 3 := by ring

set_option maxHeartbeats 800000 in
theorem artin_galois_prop_of_card_lem_78 (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} {ν : Type} [Fintype ν] [DecidableEq ν] {ι₁ ι₂ : Type}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) {N : ℕ} (hs : s₁.card + s₂.card ≤ N) (hN : 1 ≤ N)
    (e₁ : ι₁ → ν × (L ≃ₐ[ℚ] L)) (e₂ : ι₂ → ν × (L ≃ₐ[ℚ] L))
    (he₁ : ∀ i ∈ s₁, ∀ j ∈ s₁, e₁ i = e₁ j → i = j) (he₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, e₂ i = e₂ j → i = j)
    (h_mem_hyp_3316 : ∀ i ∈ s₁, ∀ j ∈ s₂, e₁ i ≠ e₂ j) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha0 : ∀ α, (∀ i ∈ s₁, e₁ i ≠ α) → (∀ j ∈ s₂, e₂ j ≠ α) → a α = 0) (ha : ∀ α, ConvexMeasureNs1910 sc.n (a α))
    {q₁ : ι₁ → ℕ} [∀ i, NeZero (q₁ i)] {q₂ : ι₂ → ℕ} [∀ i, NeZero (q₂ i)] {G₀ e₀ ε₀ : ℝ}
    (J₁ : ∀ i, w.ArtinGaloisNs814 sc.ω (e₁ i).2 (q₁ i) sc.n (a (e₁ i)) G₀ G₀ e₀ sc.τ ε₀)
    (J₂ : ∀ j, w.ArtinGaloisNs814 sc.ω (e₂ j).2 (q₂ j) sc.n (a (e₂ j)) G₀ G₀ e₀ sc.τ ε₀) (hω : w.ArtinGaloisNs846 sc.ω)
    (hε₀ : 0 ≤ ε₀) (Z₁ : ∀ i, towerBound → convexMeasureDef_696 w.D (q₁ i)) (h_step_hyp_40950 : ∀ i ∈ s₁, MatrixLinearNs1134 (Z₁ i))
    (Z₂ : ∀ j, towerBound → convexMeasureDef_696 w.D (q₂ j)) (h_step_hyp_23534 : ∀ j ∈ s₂, MatrixLinearNs1134 (Z₂ j)) (V : ν → towerBound → 𝓞 L)
    (hV₁ : ∀ i ∈ s₁, V (e₁ i).1 = w.artinGaloisDef_1058 1 (Z₁ i)) (hV₂ : ∀ j ∈ s₂, V (e₂ j).1 = w.artinGaloisDef_1058 1 (Z₂ j))
    (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10) (matrix_linear_eq_zero_lem_1192 : 3600 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (h_log_hyp_136 : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.artinGaloisDef_1328 * ((N : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G) :
    w.ArtinGaloisNs2986 sc a V ((core_arithmetic_prop_lem_1546 s₁ fun i => (J₁ i).Y (Z₁ i)) ⊞₂ core_arithmetic_prop_lem_1546 s₂ fun j => (J₂ j).Y (Z₂ j)) := by
  rename_i h_exists_hyp_268 _ _
  clear h_exists_hyp_268
  classical
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have hep := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 / 100 := sc.tot_deg_le_lem_36.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hc1 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans hdc
  have hc0 : 0 ≤ w.artinGaloisDef_1328 := by linarith
  have log_le_fld_16 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_hyp_1950 : (0 : ℝ) < N := by linarith
  have h_lt_hyp_460 : (0 : ℝ) < G₀ := by linarith
  have hs₁ : s₁.card ≤ N := le_trans (Nat.le_add_right _ _) hs
  have hs₂ : s₂.card ≤ N := le_trans (Nat.le_add_left _ _) hs
  obtain ⟨K, h_step_hyp_26958⟩ : ∃ K : ℝ, K = w.artinGaloisDef_1328 * (N : ℝ) ^ 2 * sc.T * G₀ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [h_step_hyp_26958]; positivity
  have h_step_hyp_44056 : (1 : ℝ) ≤ N * sc.T := one_le_mul_of_one_le_of_one_le log_le_fld_16 (by linarith)
  have val_fld_532 : (N : ℝ) * G₀ ≤ K := by
    have h1 : (N : ℝ) ≤ N ^ 2 * sc.T :=
      calc (N : ℝ) = N * 1 := (mul_one _).symm
        _ ≤ N * (N * sc.T) := mul_le_mul_of_nonneg_left h_step_hyp_44056 h_le_hyp_1950.le
        _ = N ^ 2 * sc.T := by ring
    have h2 : (N : ℝ) ^ 2 * sc.T ≤ w.artinGaloisDef_1328 * (N ^ 2 * sc.T) := le_mul_of_one_le_left (by positivity) hc1
    calc (N : ℝ) * G₀ ≤ (N ^ 2 * sc.T) * G₀ := mul_le_mul_of_nonneg_right h1 h_lt_hyp_460.le
      _ ≤ (w.artinGaloisDef_1328 * (N ^ 2 * sc.T)) * G₀ := mul_le_mul_of_nonneg_right h2 h_lt_hyp_460.le
      _ = K := by rw [h_step_hyp_26958]; ring
  have h_eq_hyp_6070 : 100 * K ≤ sc.G := by
    obtain ⟨Y, h_step_hyp_54166⟩ : ∃ Y : ℝ, Y = w.artinGaloisDef_1328 * ((N : ℝ) + 2) ^ 2 * sc.T := ⟨_, rfl⟩
    have h_le_hyp_11368 : 1 ≤ Y := by
      rw [h_step_hyp_54166]
      have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 h1) (by linarith)
    have h_step_hyp_18352 : K ≤ Y * G₀ := by
      rw [h_step_hyp_26958, h_step_hyp_54166]
      have h1 : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : w.artinGaloisDef_1328 * (N : ℝ) ^ 2 * sc.T ≤ w.artinGaloisDef_1328 * ((N : ℝ) + 2) ^ 2 * sc.T := by gcongr
      exact mul_le_mul_of_nonneg_right h2 h_lt_hyp_460.le
    have e2 : (50 * w.artinGaloisDef_1328 * ((N : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ = 2500 * Y ^ 2 * G₀ := by rw [h_step_hyp_54166]; ring
    rw [e2] at hG
    have h_step_hyp_18690 : Y ≤ Y ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) h_le_hyp_11368
    have h3 := mul_le_mul_of_nonneg_right h_step_hyp_18690 h_lt_hyp_460.le
    have h4 : 0 ≤ Y * G₀ := by positivity
    linarith
  have h_ne_zero_hyp_72 : 50 * w.artinGaloisDef_1328 * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    have e : 50 * w.artinGaloisDef_1328 * (N : ℝ) ^ 2 * sc.T * G₀ = 50 * K := by rw [h_step_hyp_26958]; ring
    rw [e]; linarith
  have hNe : (0 : ℝ) ≤ N * e₀ := by positivity
  have h_le_hyp_6306 : e₀ ≤ N * e₀ := le_mul_of_one_le_left he₀.le log_le_fld_16
  have h_le_hyp_3900 : e₀ ≤ 1 := by linarith
  obtain ⟨S, h_step_hyp_43226⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [h_step_hyp_43226]; positivity
  have val_fld_3972 : S ≤ 3 * N * G₀ := by
    have h := mul_le_mul_of_nonneg_left hG₀ (by positivity : (0 : ℝ) ≤ 2 * N)
    rw [h_step_hyp_43226]
    linarith
  have hS1 : 3 ≤ S := by
    have h := mul_le_mul log_le_fld_16 (by linarith : (3 : ℝ) ≤ G₀ + 2) (by norm_num) h_le_hyp_1950.le
    rw [h_step_hyp_43226]; linarith
  have h_step_hyp_6958 : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by positivity
  have h_le_hyp_4022 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by rw [le_div_iff₀ he₀]; linarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have h_log_ne_zero_hyp : Real.log N ≤ sc.T := by
      calc Real.log N ≤ Real.log (Real.exp sc.T) := Real.log_le_log h_le_hyp_1950 hN'
        _ = sc.T := Real.log_exp _
    have core_arithmetic_eq_lem_23628 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos h_step_hyp_6958
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (mul_pos (by norm_num) h_le_hyp_1950).ne' (div_pos h_lt_hyp_460 he₀).ne',
            Real.log_mul (by norm_num) h_le_hyp_1950.ne']
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨MatrixLinearNs1324, h_log_abs_hyp_20⟩ : ∃ MatrixLinearNs1324 : ℝ, MatrixLinearNs1324 = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← h_log_abs_hyp_20] at h_le_hyp_4022 hL
  obtain ⟨AbelianHeightsNs252, h_step_hyp_19364⟩ : ∃ AbelianHeightsNs252 : ℝ, AbelianHeightsNs252 = N * G₀ + w.artinGaloisDef_1328 * N * S * MatrixLinearNs1324 := ⟨_, rfl⟩
  have val_fld_5846 : S * MatrixLinearNs1324 ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul val_fld_3972 hL h_le_hyp_4022 (by positivity)
  have h_le_hyp_5972 : 0 ≤ w.artinGaloisDef_1328 * N * (S * MatrixLinearNs1324) := mul_nonneg (by positivity) (mul_nonneg hS0 h_le_hyp_4022)
  have h_le_hyp_5970 : 0 ≤ AbelianHeightsNs252 := by
    rw [h_step_hyp_19364]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have e : w.artinGaloisDef_1328 * N * S * MatrixLinearNs1324 = w.artinGaloisDef_1328 * N * (S * MatrixLinearNs1324) := by ring
    linarith
  have h_le_hyp_12358 : AbelianHeightsNs252 ≤ 10 * K := by
    have h1 : w.artinGaloisDef_1328 * (N : ℝ) * (S * MatrixLinearNs1324) ≤ w.artinGaloisDef_1328 * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left val_fld_5846 (by positivity)
    have h5 : w.artinGaloisDef_1328 * N * ((3 * N * G₀) * (3 * sc.T)) = 9 * K := by rw [h_step_hyp_26958]; ring
    have core_arithmetic_eq_lem_23628 : w.artinGaloisDef_1328 * N * S * MatrixLinearNs1324 = w.artinGaloisDef_1328 * N * (S * MatrixLinearNs1324) := by ring
    rw [h_step_hyp_19364, core_arithmetic_eq_lem_23628]
    linarith
  have h_lt_hyp_2122 : 0 ≤ sc.G := by linarith
  have h_le_hyp_12484 : AbelianHeightsNs252 ≤ sc.G := by linarith
  have h_step_hyp_57512 : S ≤ sc.G := by linarith
  have h_dvd_hyp_186 : (N : ℝ) ≤ sc.G := by
    have h := le_mul_of_one_le_right h_le_hyp_1950.le hG₀
    linarith
  have h_le_hyp_15204 : w.artinGaloisDef_1328 ≤ K := by
    have h1 : (1 : ℝ) ≤ N ^ 2 * sc.T * G₀ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ log_le_fld_16) (by linarith)) hG₀
    have e : K = w.artinGaloisDef_1328 * (N ^ 2 * sc.T * G₀) := by rw [h_step_hyp_26958]; ring
    rw [e]; exact le_mul_of_one_le_right hc0 h1
  have h_le_hyp_6002 : (Fintype.card w.D : ℝ) ≤ sc.G := by linarith
  have h_step_hyp_27026 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * G₀ + w.artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀))) /
      (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
    rw [← h_log_abs_hyp_20, ← h_step_hyp_19364]
    refine exp_le_lem_78 sc (by positivity) ?_
    have prop_fld_854 : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) h_dvd_hyp_186 3
    have h_le_hyp_3572 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul h_step_hyp_57512 prop_fld_854 (by positivity) h_lt_hyp_2122
    have h_le_hyp_748 : S * N ^ 3 * AbelianHeightsNs252 ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul h_le_hyp_3572 h_le_hyp_12484 h_le_hyp_5970 (by positivity)
    have hX : (Fintype.card w.D : ℝ) * (S * N ^ 3 * AbelianHeightsNs252) ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) :=
      mul_le_mul h_le_hyp_6002 h_le_hyp_748 (by positivity) h_lt_hyp_2122
    have val_fld_5570 : 0 ≤ sc.G ^ 6 := by positivity
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * AbelianHeightsNs252) = 8 * ((Fintype.card w.D : ℝ) * (S * N ^ 3 * AbelianHeightsNs252)) := by
      ring
    have e2 : sc.G * (sc.G * sc.G ^ 3 * sc.G) = sc.G ^ 6 := by ring
    rw [e1]; rw [e2] at hX
    linarith
  obtain ⟨h_step_hyp_26726, h_step_hyp_12930⟩ := w.convex_measure_eq_of_log_card_lem_10 s₁ hs₁ hN (fun i => (J₁ i).Y (Z₁ i)) (fun _ => 1) sc.ω hω
    (fun i hi => ((J₁ i).coreArithmeticDef_824 _ (h_step_hyp_40950 i hi)).integrable_integral_eq_of_tendsto_lem) (fun i hi => (J₁ i).approx _ (h_step_hyp_40950 i hi)) (fun _ _ => le_rfl)
    hG₀ (by linarith) he₀ h_le_hyp_3900 (by positivity) h_step_hyp_43226 h_step_hyp_27026
  obtain ⟨h_step_hyp_11752, h_step_hyp_38380⟩ := w.convex_measure_eq_of_log_card_lem_10 s₂ hs₂ hN (fun j => (J₂ j).Y (Z₂ j)) (fun _ => 1) sc.ω hω
    (fun j hj => ((J₂ j).coreArithmeticDef_824 _ (h_step_hyp_23534 j hj)).integrable_integral_eq_of_tendsto_lem) (fun j hj => (J₂ j).approx _ (h_step_hyp_23534 j hj)) (fun _ _ => le_rfl)
    hG₀ (by linarith) he₀ h_le_hyp_3900 (by positivity) h_step_hyp_43226 h_step_hyp_27026
  simp only [one_smul] at h_step_hyp_26726 h_step_hyp_12930 h_step_hyp_11752 h_step_hyp_38380
  rw [← h_log_abs_hyp_20, ← h_step_hyp_19364] at h_step_hyp_26726 h_step_hyp_11752
  have hm₁ := w.convex_measure_eq_zero_lem_772 s₁ _ fun i hi => ((J₁ i).coreArithmeticDef_824 _ (h_step_hyp_40950 i hi)).integrable_integral_eq_of_tendsto_lem
  have hm₂ := w.convex_measure_eq_zero_lem_772 s₂ _ fun j hj => ((J₂ j).coreArithmeticDef_824 _ (h_step_hyp_23534 j hj)).integrable_integral_eq_of_tendsto_lem
  set x₁ := core_arithmetic_prop_lem_1546 s₁ fun i => (J₁ i).Y (Z₁ i) with hx₁
  set x₂ := core_arithmetic_prop_lem_1546 s₂ fun j => (J₂ j).Y (Z₂ j) with hx₂
  have h_le_hyp_11598 : 20 * (N : ℝ) * e₀ ≤ 1 := by linarith
  have h_lt_hyp_1498 : 0 < 20 * (N : ℝ) * e₀ := by positivity
  obtain ⟨CoreArithmeticNs2740, h_step_hyp_54950⟩ : ∃ CoreArithmeticNs2740 : ℝ, CoreArithmeticNs2740 = 2 * (2 * S + 2) := ⟨_, rfl⟩
  have h_le_hyp_4716 : (1 : ℝ) ≤ N * G₀ := one_le_mul_of_one_le_of_one_le log_le_fld_16 hG₀
  have h_le_hyp_3460 : CoreArithmeticNs2740 ≤ 16 * (N * G₀) := by rw [h_step_hyp_54950]; linarith
  have h_lt_hyp_928 : 0 < CoreArithmeticNs2740 := by rw [h_step_hyp_54950]; linarith
  obtain ⟨h_step_hyp_29416, h_step_hyp_34798⟩ : ∃ h_step_hyp_29416 : ℝ, h_step_hyp_29416 = Real.log (2 * CoreArithmeticNs2740 / (20 * N * e₀)) := ⟨_, rfl⟩
  have h_le_hyp_6460 : 0 ≤ h_step_hyp_29416 := by
    rw [h_step_hyp_34798]
    exact Real.log_nonneg (by rw [le_div_iff₀ h_lt_hyp_1498]; linarith)
  have h_le_hyp_588 : h_step_hyp_29416 ≤ 2 * sc.T := by
    have h_step_hyp_24144 : 2 * CoreArithmeticNs2740 / (20 * N * e₀) ≤ 2 * (G₀ / e₀) := by
      rw [div_le_iff₀ h_lt_hyp_1498]
      have e : 2 * (G₀ / e₀) * (20 * N * e₀) = 40 * (N * G₀) := by field_simp; ring
      rw [e]; linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hl : Real.log (2 * CoreArithmeticNs2740 / (20 * N * e₀)) ≤ Real.log (2 * (G₀ / e₀)) :=
      Real.log_le_log (by positivity) h_step_hyp_24144
    rw [Real.log_mul (by norm_num) (div_pos h_lt_hyp_460 he₀).ne'] at hl
    rw [h_step_hyp_34798]; linarith
  obtain ⟨SchemesCurvesNs650, h_step_hyp_58098⟩ : ∃ SchemesCurvesNs650 : ℝ, SchemesCurvesNs650 = 2 * AbelianHeightsNs252 + w.artinGaloisDef_1328 * 2 * CoreArithmeticNs2740 * h_step_hyp_29416 := ⟨_, rfl⟩
  have h_le_hyp_2486 : w.artinGaloisDef_1328 * N * sc.T * G₀ ≤ K := by
    have h1 : (N : ℝ) ≤ N ^ 2 := by rw [sq]; exact le_mul_of_one_le_right h_le_hyp_1950.le log_le_fld_16
    rw [h_step_hyp_26958]
    have h2 : w.artinGaloisDef_1328 * N * sc.T * G₀ = (N : ℝ) * (w.artinGaloisDef_1328 * sc.T * G₀) := by ring
    have h3 : w.artinGaloisDef_1328 * (N : ℝ) ^ 2 * sc.T * G₀ = (N : ℝ) ^ 2 * (w.artinGaloisDef_1328 * sc.T * G₀) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h_le_hyp_7676 : 0 ≤ SchemesCurvesNs650 := by rw [h_step_hyp_58098]; positivity
  have h_le_hyp_4860 : SchemesCurvesNs650 ≤ sc.G := by
    have h1 : w.artinGaloisDef_1328 * 2 * CoreArithmeticNs2740 * h_step_hyp_29416 ≤ w.artinGaloisDef_1328 * 2 * (16 * (N * G₀)) * (2 * sc.T) := by
      have norm_le_lem_26 : 0 ≤ w.artinGaloisDef_1328 * 2 := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left h_le_hyp_3460 norm_le_lem_26) h_le_hyp_588 h_le_hyp_6460 (by positivity)
    have e : w.artinGaloisDef_1328 * 2 * (16 * (N * G₀)) * (2 * sc.T) = 64 * (w.artinGaloisDef_1328 * N * sc.T * G₀) := by ring
    rw [h_step_hyp_58098]; linarith
  have h_le_hyp_5748 : 2 * CoreArithmeticNs2740 ≤ sc.G := by linarith
  have h_step_hyp_48482 : (Fintype.card w.D : ℝ) * (8 * CoreArithmeticNs2740 * ((2 : ℕ) : ℝ) ^ 3 * (((2 : ℕ) : ℝ) * AbelianHeightsNs252 +
      w.artinGaloisDef_1328 * ((2 : ℕ) : ℝ) * CoreArithmeticNs2740 * Real.log (2 * CoreArithmeticNs2740 / (20 * N * e₀)))) / (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
    push_cast
    rw [← h_step_hyp_34798, ← h_step_hyp_58098]
    refine exp_le_lem_78 sc (by positivity) ?_
    have hSB : CoreArithmeticNs2740 * SchemesCurvesNs650 ≤ sc.G * sc.G := mul_le_mul (by linarith) h_le_hyp_4860 h_le_hyp_7676 h_lt_hyp_2122
    have hX : (Fintype.card w.D : ℝ) * (CoreArithmeticNs2740 * SchemesCurvesNs650) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul h_le_hyp_6002 hSB (by positivity) h_lt_hyp_2122
    have val_fld_4290 : sc.G * (sc.G * sc.G) ≤ sc.G ^ 6 := by
      have h1 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
      have e : sc.G ^ 6 = sc.G ^ 3 * sc.G ^ 3 := by ring
      rw [e, show sc.G * (sc.G * sc.G) = sc.G ^ 3 by ring]
      exact le_mul_of_one_le_right (by positivity) h1
    have e1 : (Fintype.card w.D : ℝ) * (8 * CoreArithmeticNs2740 * 2 ^ 3 * SchemesCurvesNs650) = 64 * ((Fintype.card w.D : ℝ) * (CoreArithmeticNs2740 * SchemesCurvesNs650)) := by ring
    rw [e1]
    have val_fld_5570 : 0 ≤ sc.G ^ 6 := by positivity
    linarith
  have h_eq_hyp_2300 : CoreArithmeticNs2740 = ((2 : ℕ) : ℝ) * (2 * S + 2) := by rw [h_step_hyp_54950]; norm_num
  obtain ⟨h_eq_hyp_6110, h_step_hyp_568⟩ := w.convex_measure_eq_of_log_card_lem_10 (Finset.univ : Finset (Fin 2)) (N := 2) (by simp) (by norm_num)
    ![x₁, x₂] (fun _ => 1) sc.ω hω (R₀ := 2 * S) (B₀ := AbelianHeightsNs252) (e₀ := 20 * N * e₀) (e₁ := sc.e / 6)
    (fun k _ => by fin_cases k; exacts [hm₁, hm₂]) (fun k _ => by fin_cases k; exacts [h_step_hyp_26726, h_step_hyp_11752])
    (fun _ _ => le_rfl) (by linarith) h_le_hyp_5970 h_lt_hyp_1498 h_le_hyp_11598 (by positivity) h_eq_hyp_2300 h_step_hyp_48482
  simp only [one_smul] at h_eq_hyp_6110 h_step_hyp_568
  have prod_prop_lem : (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin 2 => ![x₁, x₂] k) = x₁ ⊞₂ x₂ := by
    rw [ConvexMeasureNs878.convex_measure_eq_lem_4176]; rfl
  rw [prod_prop_lem] at h_eq_hyp_6110
  refine ⟨?_, CombinatoricsGraphNs232.ConvexMeasureNs14.mono w h_eq_hyp_6110 h_le_hyp_5748 (by push_cast; rw [← h_step_hyp_34798]; linarith) (by push_cast; linarith), ?_⟩
  · have h := w.convex_measure_eq_zero_lem_772 (Finset.univ : Finset (Fin 2)) ![x₁, x₂]
      (fun k _ => by fin_cases k; exacts [hm₁, hm₂])
    rwa [prod_prop_lem] at h
  have h_eq_hyp_7620 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 (ω := sc.ω) s₁ (fun _ => ε₀)
    (fun i P => ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), w.ConvexMeasureNs1418 P sc.n sc.τ E (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem (e₁ i).2) (Z₁ i o)) →
      dist (w.zmodZmodDef P ((J₁ i).Y (Z₁ i))) (w.combinatoricsGraphDef_32.cone_2 P sc.n (a (e₁ i)) E) ≤ e₀)
    fun i hi => (J₁ i).names (Z₁ i) (h_step_hyp_40950 i hi)
  have h_eq_hyp_5404 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 (ω := sc.ω) s₂ (fun _ => ε₀)
    (fun j P => ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), w.ConvexMeasureNs1418 P sc.n sc.τ E (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem (e₂ j).2) (Z₂ j o)) →
      dist (w.zmodZmodDef P ((J₂ j).Y (Z₂ j))) (w.combinatoricsGraphDef_32.cone_2 P sc.n (a (e₂ j)) E) ≤ e₀)
    fun j hj => (J₂ j).names (Z₂ j) (h_step_hyp_23534 j hj)
  simp only [Finset.sum_const, nsmul_eq_mul] at h_eq_hyp_7620 h_eq_hyp_5404
  have hc₁ : (s₁.card : ℝ) * ε₀ + (s₂.card : ℝ) * ε₀ ≤ N * ε₀ := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hε₀
  have h_step_hyp_34028 : ((s₁.card : ℝ) * ε₀ + s₂.card * ε₀) + ((sc.e / 6 + sc.e / 6) + sc.e / 6) ≤ 1 / 10 := by
    linarith only [hc₁, hε]
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := sc.ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := sc.ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := sc.ω) h_eq_hyp_7620 h_eq_hyp_5404)
    (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := sc.ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := sc.ω) h_step_hyp_12930 h_step_hyp_38380) h_step_hyp_568)) h_step_hyp_34028 ?_
  rintro P _ ⟨⟨hn₁, hn₂⟩, ⟨hp₁, hp₂⟩, hp⟩ E hE
  have h_eq_hyp_4118 : ∀ i, MatrixLinearNs1134 (E i) := fun i => AnalyticZeroFree.convex_measure_prop_of_zmod_lem_218 hE.1 i
  have h_mem_hyp_1106 : ∀ i ∈ s₁, card_abs_prod_le_lem (fun o => E (e₁ i) o ≠ w.matrix_linear_exists_lem_470 P sc.n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem (e₁ i).2) (Z₁ i o))) ≤ sc.τ := by
    intro i hi
    have h1 := hE.2 (e₁ i).1 (e₁ i).2
    rw [hV₁ i hi] at h1
    convert h1 using 4 with o
    exact congrArg (w.matrix_linear_exists_lem_470 P sc.n) (w.artin_galois_eq_lem_4820 (e₁ i).2 (Z₁ i) o)
  have h_mem_hyp_1540 : ∀ j ∈ s₂, card_abs_prod_le_lem (fun o => E (e₂ j) o ≠ w.matrix_linear_exists_lem_470 P sc.n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem (e₂ j).2) (Z₂ j o))) ≤ sc.τ := by
    intro j hj
    have h1 := hE.2 (e₂ j).1 (e₂ j).2
    rw [hV₂ j hj] at h1
    convert h1 using 4 with o
    exact congrArg (w.matrix_linear_exists_lem_470 P sc.n) (w.artin_galois_eq_lem_4820 (e₂ j).2 (Z₂ j) o)
  let a₁ : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun α => if ∃ i ∈ s₁, e₁ i = α then a α else 0
  let a₂ : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun α => if ∃ j ∈ s₂, e₂ j = α then a α else 0
  have ha₁ : ∀ α, ConvexMeasureNs1910 sc.n (a₁ α) := fun α => by
    by_cases h : ∃ i ∈ s₁, e₁ i = α
    · rw [show a₁ α = a α from if_pos h]; exact ha α
    · rw [show a₁ α = 0 from if_neg h]; exact AnalyticZeroFree.Cone.ConvexMeasureNs448.convex_measure_mem_lem_426 sc.n
  have ha₂ : ∀ α, ConvexMeasureNs1910 sc.n (a₂ α) := fun α => by
    by_cases h : ∃ j ∈ s₂, e₂ j = α
    · rw [show a₂ α = a α from if_pos h]; exact ha α
    · rw [show a₂ α = 0 from if_neg h]; exact AnalyticZeroFree.Cone.ConvexMeasureNs448.convex_measure_mem_lem_426 sc.n
  have hsplit : a = a₁ + a₂ := by
    funext α
    rw [Pi.add_apply]
    by_cases h1 : ∃ i ∈ s₁, e₁ i = α
    · have h2 : ¬ ∃ j ∈ s₂, e₂ j = α := by
        rintro ⟨j, hj, hj'⟩
        obtain ⟨i, hi, hi'⟩ := h1
        exact h_mem_hyp_3316 i hi j hj (hi'.trans hj'.symm)
      rw [show a₁ α = a α from if_pos h1, show a₂ α = 0 from if_neg h2, add_zero]
    · rw [show a₁ α = 0 from if_neg h1, zero_add]
      by_cases h2 : ∃ j ∈ s₂, e₂ j = α
      · rw [show a₂ α = a α from if_pos h2]
      · rw [show a₂ α = 0 from if_neg h2]
        exact ha0 α (fun i hi h => h1 ⟨i, hi, h⟩) (fun j hj h => h2 ⟨j, hj, h⟩)
  have h_step_hyp_6784 : (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E i)) =
      (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a₁ i) (E i)) ⊞₂
        core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a₂ i) (E i) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · have h := AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_lem_3290 w.combinatoricsGraphDef_32 P h7 ha₁ ha₂ hE.1
      rw [hsplit]; exact h
    · have hz : ∀ b : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0,
          (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (b i) (E i)) = 0 := fun b =>
        ConvexMeasureNs878.convex_measure_eq_zero_lem_176 fun i _ => by simp [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, h7]
      rw [hz, hz, hz, convex_measure_eq_lem_2852]
  have hT₁ : (core_arithmetic_prop_lem_1546 s₁ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a (e₁ i)) (E (e₁ i))) =
      core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a₁ i) (E i) :=
    (ConvexMeasureNs878.convex_measure_eq_lem_5068 fun i hi => by rw [show a₁ (e₁ i) = a (e₁ i) from if_pos ⟨i, hi, rfl⟩]).trans
      (w.convex_measure_eq_of_prime_zmod_lem_46 P sc.n a₁ ha₁ E hE.1 s₁ e₁ he₁ fun α hα =>
        if_neg (by rintro ⟨i, hi, h⟩; exact hα i hi h))
  have hT₂ : (core_arithmetic_prop_lem_1546 s₂ fun j => w.combinatoricsGraphDef_32.cone_2 P sc.n (a (e₂ j)) (E (e₂ j))) =
      core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a₂ i) (E i) :=
    (ConvexMeasureNs878.convex_measure_eq_lem_5068 fun j hj => by rw [show a₂ (e₂ j) = a (e₂ j) from if_pos ⟨j, hj, rfl⟩]).trans
      (w.convex_measure_eq_of_prime_zmod_lem_46 P sc.n a₂ ha₂ E hE.1 s₂ e₂ he₂ fun α hα =>
        if_neg (by rintro ⟨j, hj, h⟩; exact hα j hj h))
  set T₁ := core_arithmetic_prop_lem_1546 s₁ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a (e₁ i)) (E (e₁ i)) with h_step_hyp_25650
  set T₂ := core_arithmetic_prop_lem_1546 s₂ fun j => w.combinatoricsGraphDef_32.cone_2 P sc.n (a (e₂ j)) (E (e₂ j)) with h_step_hyp_28908
  have hfin : (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E i)) = T₁ ⊞₂ T₂ := by
    rw [h_step_hyp_6784, ← hT₁, ← hT₂]
  have hd₁ : dist (w.zmodZmodDef P x₁) T₁ ≤ 20 * N * e₀ + sc.e / 6 + s₁.card * e₀ := by
    calc dist (w.zmodZmodDef P x₁) T₁ ≤ dist (w.zmodZmodDef P x₁) (core_arithmetic_prop_lem_1546 s₁ fun i => w.zmodZmodDef P ((J₁ i).Y (Z₁ i))) +
          dist (core_arithmetic_prop_lem_1546 s₁ fun i => w.zmodZmodDef P ((J₁ i).Y (Z₁ i))) T₁ := dist_triangle _ _ _
      _ ≤ (20 * N * e₀ + sc.e / 6) +
          ∑ i ∈ s₁, dist (w.zmodZmodDef P ((J₁ i).Y (Z₁ i))) (w.combinatoricsGraphDef_32.cone_2 P sc.n (a (e₁ i)) (E (e₁ i))) :=
        add_le_add hp₁ (sum_le_lem_206 _ _ _)
      _ ≤ (20 * N * e₀ + sc.e / 6) + ∑ i ∈ s₁, e₀ := by
        gcongr with i hi
        exact hn₁ i hi (E (e₁ i)) ⟨h_eq_hyp_4118 (e₁ i), h_mem_hyp_1106 i hi⟩
      _ = 20 * N * e₀ + sc.e / 6 + s₁.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hd₂ : dist (w.zmodZmodDef P x₂) T₂ ≤ 20 * N * e₀ + sc.e / 6 + s₂.card * e₀ := by
    calc dist (w.zmodZmodDef P x₂) T₂ ≤ dist (w.zmodZmodDef P x₂) (core_arithmetic_prop_lem_1546 s₂ fun j => w.zmodZmodDef P ((J₂ j).Y (Z₂ j))) +
          dist (core_arithmetic_prop_lem_1546 s₂ fun j => w.zmodZmodDef P ((J₂ j).Y (Z₂ j))) T₂ := dist_triangle _ _ _
      _ ≤ (20 * N * e₀ + sc.e / 6) +
          ∑ j ∈ s₂, dist (w.zmodZmodDef P ((J₂ j).Y (Z₂ j))) (w.combinatoricsGraphDef_32.cone_2 P sc.n (a (e₂ j)) (E (e₂ j))) :=
        add_le_add hp₂ (sum_le_lem_206 _ _ _)
      _ ≤ (20 * N * e₀ + sc.e / 6) + ∑ j ∈ s₂, e₀ := by
        gcongr with j hj
        exact hn₂ j hj (E (e₂ j)) ⟨h_eq_hyp_4118 (e₂ j), h_mem_hyp_1540 j hj⟩
      _ = 20 * N * e₀ + sc.e / 6 + s₂.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_step_hyp_18170 : dist (w.zmodZmodDef P (x₁ ⊞₂ x₂)) (w.zmodZmodDef P x₁ ⊞₂ w.zmodZmodDef P x₂) ≤ 20 * 2 * (20 * N * e₀) + sc.e / 6 := by
    have h := hp
    rw [prod_prop_lem, ConvexMeasureNs878.convex_measure_eq_lem_4176] at h
    push_cast at h
    exact h
  have hcard : (s₁.card : ℝ) * e₀ + s₂.card * e₀ ≤ N * e₀ := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) he₀.le
  have h3 := convex_measure_eq_lem_7224 (w.zmodZmodDef P x₁) (w.zmodZmodDef P x₂) T₁ T₂
  have h4 := dist_triangle (w.zmodZmodDef P (x₁ ⊞₂ x₂)) (w.zmodZmodDef P x₁ ⊞₂ w.zmodZmodDef P x₂) (T₁ ⊞₂ T₂)
  have h5 : dist (w.zmodZmodDef P (x₁ ⊞₂ x₂)) (T₁ ⊞₂ T₂) ≤ sc.e := by
    linarith only [h_step_hyp_18170, hd₁, hd₂, h3, h4, hcard, matrix_linear_eq_zero_lem_1192, hNe]
  calc _ = dist (w.zmodZmodDef P (x₁ ⊞₂ x₂)) (T₁ ⊞₂ T₂) := congrArg (dist (w.zmodZmodDef P (x₁ ⊞₂ x₂))) hfin
    _ ≤ sc.e := h5

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1934
