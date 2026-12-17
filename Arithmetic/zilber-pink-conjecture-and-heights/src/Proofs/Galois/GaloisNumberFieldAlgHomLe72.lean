module
public import Proofs.Measure.MeasureGaloisNumberFieldLe358
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.Galois.GaloisNumberFieldFinrankLt3
import Proofs.Measure.MeasureGaloisNumberField263
import Proofs.Measure.MeasureGaloisNumberFieldEqZero64
import Proofs.Measure.MeasureZmodNnrealEq11
import Proofs.Measure.MeasureGaloisNumberField273
import Proofs.Measure.MeasureZmodPrime185

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs79
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aux_le_lem_1274 (sc : AuxStruct286) {X : ℝ} (h_step_54353 : 0 ≤ X) (hX : X ≤ 1728 * sc.G ^ 6) :
    X / (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have hep := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by
    rw [div_le_iff₀ (by linarith)]; linarith)
  have hG : (100 : ℝ) ≤ sc.G := hT.trans h_step_41943
  have hΛ := sc.fld_1990
  rw [div_pow] at hΛ
  refine le_trans ?_ hΛ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h_step_20782 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le he1
  have h_step_31608 : (1728 * 216 : ℝ) ≤ sc.G ^ 14 :=
    calc (1728 * 216 : ℝ) ≤ 100 ^ 14 := by norm_num
      _ ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
  have h1 : X * sc.e ^ 17 ≤ 1728 * sc.G ^ 6 := (mul_le_of_le_one_right h_step_54353 h_step_20782).trans hX
  have aux_sym_9153 : 0 ≤ sc.G ^ 6 := by positivity
  have h2 : X * sc.e ^ 17 * 216 ≤ sc.G ^ 6 * sc.G ^ 14 := by nlinarith
  have h_step_9279 : 0 ≤ sc.e ^ 3 / 216 := by positivity
  calc X * sc.e ^ 20 = (X * sc.e ^ 17 * 216) * (sc.e ^ 3 / 216) := by ring
    _ ≤ (sc.G ^ 6 * sc.G ^ 14) * (sc.e ^ 3 / 216) := mul_le_mul_of_nonneg_right h2 h_step_9279
    _ = sc.G ^ 20 * (sc.e / 6) ^ 3 := by ring

set_option maxHeartbeats 800000 in
theorem of_alg_hom_exp_lem (w : AuxNs1686 L) {sc : AuxStruct286} {ν : Type} [Fintype ν] [DecidableEq ν] {ι₁ ι₂ : Type}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) {N : ℕ} (hs : s₁.card + s₂.card ≤ N) (hN : 1 ≤ N)
    (e₁ : ι₁ → ν × (L ≃ₐ[ℚ] L)) (e₂ : ι₂ → ν × (L ≃ₐ[ℚ] L))
    (he₁ : ∀ i ∈ s₁, ∀ j ∈ s₁, e₁ i = e₁ j → i = j) (he₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, e₂ i = e₂ j → i = j)
    (h_step_43119 : ∀ i ∈ s₁, ∀ j ∈ s₂, e₁ i ≠ e₂ j) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha0 : ∀ α, (∀ i ∈ s₁, e₁ i ≠ α) → (∀ j ∈ s₂, e₂ j ≠ α) → a α = 0) (ha : ∀ α, AuxNs5949 sc.n (a α))
    {q₁ : ι₁ → ℕ} [∀ i, NeZero (q₁ i)] {q₂ : ι₂ → ℕ} [∀ i, NeZero (q₂ i)] {G₀ e₀ ε₀ : ℝ}
    (J₁ : ∀ i, w.AuxStruct96 sc.ω (e₁ i).2 (q₁ i) sc.n (a (e₁ i)) G₀ G₀ e₀ sc.τ ε₀)
    (J₂ : ∀ j, w.AuxStruct96 sc.ω (e₂ j).2 (q₂ j) sc.n (a (e₂ j)) G₀ G₀ e₀ sc.τ ε₀) (hω : w.AuxStruct101 sc.ω)
    (hε₀ : 0 ≤ ε₀) (Z₁ : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q₁ i)) (h_step_36164 : ∀ i ∈ s₁, AuxNs2909 (Z₁ i))
    (Z₂ : ∀ j, aux_sym_1797 → aux_sym_8728 w.D (q₂ j)) (h_step_20845 : ∀ j ∈ s₂, AuxNs2909 (Z₂ j)) (V : ν → aux_sym_1797 → 𝓞 L)
    (hV₁ : ∀ i ∈ s₁, V (e₁ i).1 = w.algHomDef_175 1 (Z₁ i)) (hV₂ : ∀ j ∈ s₂, V (e₂ j).1 = w.algHomDef_175 1 (Z₂ j))
    (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10) (aux_sym_7719 : 3600 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (h_step_13977 : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.aux_sym_9065 * ((N : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G) :
    w.AuxNs6522 sc a V ((aux_sym_4518 s₁ fun i => (J₁ i).Y (Z₁ i)) ⊞₂ aux_sym_4518 s₂ fun j => (J₂ j).Y (Z₂ j)) := by
  rename_i h_step_31253 _ _
  clear h_step_31253
  classical
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have hep := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 / 100 := sc.aux_sym_2272.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hc1 : (1 : ℝ) ≤ w.aux_sym_9065 := aux_sym_1538.trans hdc
  have hc0 : 0 ≤ w.aux_sym_9065 := by linarith
  have aux_sym_3331 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_7190 : (0 : ℝ) < N := by linarith
  have h_step_12095 : (0 : ℝ) < G₀ := by linarith
  have hs₁ : s₁.card ≤ N := le_trans (Nat.le_add_right _ _) hs
  have hs₂ : s₂.card ≤ N := le_trans (Nat.le_add_left _ _) hs
  obtain ⟨K, h_step_23840⟩ : ∃ K : ℝ, K = w.aux_sym_9065 * (N : ℝ) ^ 2 * sc.T * G₀ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [h_step_23840]; positivity
  have h_step_38920 : (1 : ℝ) ≤ N * sc.T := one_le_mul_of_one_le_of_one_le aux_sym_3331 (by linarith)
  have aux_sym_1206 : (N : ℝ) * G₀ ≤ K := by
    have h1 : (N : ℝ) ≤ N ^ 2 * sc.T :=
      calc (N : ℝ) = N * 1 := (mul_one _).symm
        _ ≤ N * (N * sc.T) := mul_le_mul_of_nonneg_left h_step_38920 h_step_7190.le
        _ = N ^ 2 * sc.T := by ring
    have h2 : (N : ℝ) ^ 2 * sc.T ≤ w.aux_sym_9065 * (N ^ 2 * sc.T) := le_mul_of_one_le_left (by positivity) hc1
    calc (N : ℝ) * G₀ ≤ (N ^ 2 * sc.T) * G₀ := mul_le_mul_of_nonneg_right h1 h_step_12095.le
      _ ≤ (w.aux_sym_9065 * (N ^ 2 * sc.T)) * G₀ := mul_le_mul_of_nonneg_right h2 h_step_12095.le
      _ = K := by rw [h_step_23840]; ring
  have h_step_34892 : 100 * K ≤ sc.G := by
    obtain ⟨Y, h_step_47949⟩ : ∃ Y : ℝ, Y = w.aux_sym_9065 * ((N : ℝ) + 2) ^ 2 * sc.T := ⟨_, rfl⟩
    have h_step_40752 : 1 ≤ Y := by
      rw [h_step_47949]
      have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 h1) (by linarith)
    have h_step_16222 : K ≤ Y * G₀ := by
      rw [h_step_23840, h_step_47949]
      have h1 : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : w.aux_sym_9065 * (N : ℝ) ^ 2 * sc.T ≤ w.aux_sym_9065 * ((N : ℝ) + 2) ^ 2 * sc.T := by gcongr
      exact mul_le_mul_of_nonneg_right h2 h_step_12095.le
    have e2 : (50 * w.aux_sym_9065 * ((N : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ = 2500 * Y ^ 2 * G₀ := by rw [h_step_47949]; ring
    rw [e2] at hG
    have h_step_16517 : Y ≤ Y ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) h_step_40752
    have h3 := mul_le_mul_of_nonneg_right h_step_16517 h_step_12095.le
    have h4 : 0 ≤ Y * G₀ := by positivity
    linarith
  have h_step_2180 : 50 * w.aux_sym_9065 * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    have e : 50 * w.aux_sym_9065 * (N : ℝ) ^ 2 * sc.T * G₀ = 50 * K := by rw [h_step_23840]; ring
    rw [e]; linarith
  have hNe : (0 : ℝ) ≤ N * e₀ := by positivity
  have h_step_22700 : e₀ ≤ N * e₀ := le_mul_of_one_le_left he₀.le aux_sym_3331
  have h_step_14258 : e₀ ≤ 1 := by linarith
  obtain ⟨S, h_step_38171⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [h_step_38171]; positivity
  have aux_sym_6639 : S ≤ 3 * N * G₀ := by
    have h := mul_le_mul_of_nonneg_left hG₀ (by positivity : (0 : ℝ) ≤ 2 * N)
    rw [h_step_38171]
    linarith
  have hS1 : 3 ≤ S := by
    have h := mul_le_mul aux_sym_3331 (by linarith : (3 : ℝ) ≤ G₀ + 2) (by norm_num) h_step_7190.le
    rw [h_step_38171]; linarith
  have h_step_6083 : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by positivity
  have h_step_14704 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by rw [le_div_iff₀ he₀]; linarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have h_step_8977 : Real.log N ≤ sc.T := by
      calc Real.log N ≤ Real.log (Real.exp sc.T) := Real.log_le_log h_step_7190 hN'
        _ = sc.T := Real.log_exp _
    have aux_sym_10106 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos h_step_6083
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (mul_pos (by norm_num) h_step_7190).ne' (div_pos h_step_12095 he₀).ne',
            Real.log_mul (by norm_num) h_step_7190.ne']
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨aux_sym_5128, h_step_47527⟩ : ∃ aux_sym_5128 : ℝ, aux_sym_5128 = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← h_step_47527] at h_step_14704 hL
  obtain ⟨aux_sym_4554, h_step_17132⟩ : ∃ aux_sym_4554 : ℝ, aux_sym_4554 = N * G₀ + w.aux_sym_9065 * N * S * aux_sym_5128 := ⟨_, rfl⟩
  have aux_sym_9614 : S * aux_sym_5128 ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul aux_sym_6639 hL h_step_14704 (by positivity)
  have h_step_21436 : 0 ≤ w.aux_sym_9065 * N * (S * aux_sym_5128) := mul_nonneg (by positivity) (mul_nonneg hS0 h_step_14704)
  have h_step_21425 : 0 ≤ aux_sym_4554 := by
    rw [h_step_17132]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have e : w.aux_sym_9065 * N * S * aux_sym_5128 = w.aux_sym_9065 * N * (S * aux_sym_5128) := by ring
    linarith
  have h_step_44360 : aux_sym_4554 ≤ 10 * K := by
    have h1 : w.aux_sym_9065 * (N : ℝ) * (S * aux_sym_5128) ≤ w.aux_sym_9065 * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left aux_sym_9614 (by positivity)
    have h5 : w.aux_sym_9065 * N * ((3 * N * G₀) * (3 * sc.T)) = 9 * K := by rw [h_step_23840]; ring
    have aux_sym_10106 : w.aux_sym_9065 * N * S * aux_sym_5128 = w.aux_sym_9065 * N * (S * aux_sym_5128) := by ring
    rw [h_step_17132, aux_sym_10106]
    linarith
  have h_step_51548 : 0 ≤ sc.G := by linarith
  have h_step_44795 : aux_sym_4554 ≤ sc.G := by linarith
  have h_step_50900 : S ≤ sc.G := by linarith
  have h_step_41074 : (N : ℝ) ≤ sc.G := by
    have h := le_mul_of_one_le_right h_step_7190.le hG₀
    linarith
  have h_step_55273 : w.aux_sym_9065 ≤ K := by
    have h1 : (1 : ℝ) ≤ N ^ 2 * sc.T * G₀ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ aux_sym_3331) (by linarith)) hG₀
    have e : K = w.aux_sym_9065 * (N ^ 2 * sc.T * G₀) := by rw [h_step_23840]; ring
    rw [e]; exact le_mul_of_one_le_right hc0 h1
  have h_step_21523 : (Fintype.card w.D : ℝ) ≤ sc.G := by linarith
  have h_step_23900 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * G₀ + w.aux_sym_9065 * N * S * Real.log (2 * S / e₀))) /
      (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
    rw [← h_step_47527, ← h_step_17132]
    refine aux_le_lem_1274 sc (by positivity) ?_
    have aux_sym_4271 : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) h_step_41074 3
    have h_step_12985 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul h_step_50900 aux_sym_4271 (by positivity) h_step_51548
    have h_step_2763 : S * N ^ 3 * aux_sym_4554 ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul h_step_12985 h_step_44795 h_step_21425 (by positivity)
    have hX : (Fintype.card w.D : ℝ) * (S * N ^ 3 * aux_sym_4554) ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) :=
      mul_le_mul h_step_21523 h_step_2763 (by positivity) h_step_51548
    have aux_sym_9153 : 0 ≤ sc.G ^ 6 := by positivity
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * aux_sym_4554) = 8 * ((Fintype.card w.D : ℝ) * (S * N ^ 3 * aux_sym_4554)) := by
      ring
    have e2 : sc.G * (sc.G * sc.G ^ 3 * sc.G) = sc.G ^ 6 := by ring
    rw [e1]; rw [e2] at hX
    linarith
  obtain ⟨h_step_23639, h_step_11411⟩ := w.dist_log_le_of_nnreal_lem_2 s₁ hs₁ hN (fun i => (J₁ i).Y (Z₁ i)) (fun _ => 1) sc.ω hω
    (fun i hi => ((J₁ i).aux_sym_3123 _ (h_step_36164 i hi)).aux_sym_181) (fun i hi => (J₁ i).approx _ (h_step_36164 i hi)) (fun _ _ => le_rfl)
    hG₀ (by linarith) he₀ h_step_14258 (by positivity) h_step_38171 h_step_23900
  obtain ⟨h_step_10343, h_step_33888⟩ := w.dist_log_le_of_nnreal_lem_2 s₂ hs₂ hN (fun j => (J₂ j).Y (Z₂ j)) (fun _ => 1) sc.ω hω
    (fun j hj => ((J₂ j).aux_sym_3123 _ (h_step_20845 j hj)).aux_sym_181) (fun j hj => (J₂ j).approx _ (h_step_20845 j hj)) (fun _ _ => le_rfl)
    hG₀ (by linarith) he₀ h_step_14258 (by positivity) h_step_38171 h_step_23900
  simp only [one_smul] at h_step_23639 h_step_11411 h_step_10343 h_step_33888
  rw [← h_step_47527, ← h_step_17132] at h_step_23639 h_step_10343
  have hm₁ := w.eq_zero_of_finset_lem_37 s₁ _ fun i hi => ((J₁ i).aux_sym_3123 _ (h_step_36164 i hi)).aux_sym_181
  have hm₂ := w.eq_zero_of_finset_lem_37 s₂ _ fun j hj => ((J₂ j).aux_sym_3123 _ (h_step_20845 j hj)).aux_sym_181
  set x₁ := aux_sym_4518 s₁ fun i => (J₁ i).Y (Z₁ i) with hx₁
  set x₂ := aux_sym_4518 s₂ fun j => (J₂ j).Y (Z₂ j) with hx₂
  have h_step_41701 : 20 * (N : ℝ) * e₀ ≤ 1 := by linarith
  have h_step_36120 : 0 < 20 * (N : ℝ) * e₀ := by positivity
  obtain ⟨aux_sym_7370, h_step_48650⟩ : ∃ aux_sym_7370 : ℝ, aux_sym_7370 = 2 * (2 * S + 2) := ⟨_, rfl⟩
  have h_step_17101 : (1 : ℝ) ≤ N * G₀ := one_le_mul_of_one_le_of_one_le aux_sym_3331 hG₀
  have h_step_12598 : aux_sym_7370 ≤ 16 * (N * G₀) := by rw [h_step_48650]; linarith
  have h_step_23442 : 0 < aux_sym_7370 := by rw [h_step_48650]; linarith
  obtain ⟨h_step_25983, h_step_30668⟩ : ∃ h_step_25983 : ℝ, h_step_25983 = Real.log (2 * aux_sym_7370 / (20 * N * e₀)) := ⟨_, rfl⟩
  have h_step_23175 : 0 ≤ h_step_25983 := by
    rw [h_step_30668]
    exact Real.log_nonneg (by rw [le_div_iff₀ h_step_36120]; linarith)
  have h_step_2119 : h_step_25983 ≤ 2 * sc.T := by
    have h_step_21392 : 2 * aux_sym_7370 / (20 * N * e₀) ≤ 2 * (G₀ / e₀) := by
      rw [div_le_iff₀ h_step_36120]
      have e : 2 * (G₀ / e₀) * (20 * N * e₀) = 40 * (N * G₀) := by field_simp; ring
      rw [e]; linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hl : Real.log (2 * aux_sym_7370 / (20 * N * e₀)) ≤ Real.log (2 * (G₀ / e₀)) :=
      Real.log_le_log (by positivity) h_step_21392
    rw [Real.log_mul (by norm_num) (div_pos h_step_12095 he₀).ne'] at hl
    rw [h_step_30668]; linarith
  obtain ⟨aux_sym_7296, h_step_51399⟩ : ∃ aux_sym_7296 : ℝ, aux_sym_7296 = 2 * aux_sym_4554 + w.aux_sym_9065 * 2 * aux_sym_7370 * h_step_25983 := ⟨_, rfl⟩
  have h_step_9101 : w.aux_sym_9065 * N * sc.T * G₀ ≤ K := by
    have h1 : (N : ℝ) ≤ N ^ 2 := by rw [sq]; exact le_mul_of_one_le_right h_step_7190.le aux_sym_3331
    rw [h_step_23840]
    have h2 : w.aux_sym_9065 * N * sc.T * G₀ = (N : ℝ) * (w.aux_sym_9065 * sc.T * G₀) := by ring
    have h3 : w.aux_sym_9065 * (N : ℝ) ^ 2 * sc.T * G₀ = (N : ℝ) ^ 2 * (w.aux_sym_9065 * sc.T * G₀) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h_step_27479 : 0 ≤ aux_sym_7296 := by rw [h_step_51399]; positivity
  have h_step_17532 : aux_sym_7296 ≤ sc.G := by
    have h1 : w.aux_sym_9065 * 2 * aux_sym_7370 * h_step_25983 ≤ w.aux_sym_9065 * 2 * (16 * (N * G₀)) * (2 * sc.T) := by
      have aux_sym_514 : 0 ≤ w.aux_sym_9065 * 2 := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left h_step_12598 aux_sym_514) h_step_2119 h_step_23175 (by positivity)
    have e : w.aux_sym_9065 * 2 * (16 * (N * G₀)) * (2 * sc.T) = 64 * (w.aux_sym_9065 * N * sc.T * G₀) := by ring
    rw [h_step_51399]; linarith
  have h_step_20658 : 2 * aux_sym_7370 ≤ sc.G := by linarith
  have h_step_42910 : (Fintype.card w.D : ℝ) * (8 * aux_sym_7370 * ((2 : ℕ) : ℝ) ^ 3 * (((2 : ℕ) : ℝ) * aux_sym_4554 +
      w.aux_sym_9065 * ((2 : ℕ) : ℝ) * aux_sym_7370 * Real.log (2 * aux_sym_7370 / (20 * N * e₀)))) / (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
    push_cast
    rw [← h_step_30668, ← h_step_51399]
    refine aux_le_lem_1274 sc (by positivity) ?_
    have hSB : aux_sym_7370 * aux_sym_7296 ≤ sc.G * sc.G := mul_le_mul (by linarith) h_step_17532 h_step_27479 h_step_51548
    have hX : (Fintype.card w.D : ℝ) * (aux_sym_7370 * aux_sym_7296) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul h_step_21523 hSB (by positivity) h_step_51548
    have aux_sym_7114 : sc.G * (sc.G * sc.G) ≤ sc.G ^ 6 := by
      have h1 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
      have e : sc.G ^ 6 = sc.G ^ 3 * sc.G ^ 3 := by ring
      rw [e, show sc.G * (sc.G * sc.G) = sc.G ^ 3 by ring]
      exact le_mul_of_one_le_right (by positivity) h1
    have e1 : (Fintype.card w.D : ℝ) * (8 * aux_sym_7370 * 2 ^ 3 * aux_sym_7296) = 64 * ((Fintype.card w.D : ℝ) * (aux_sym_7370 * aux_sym_7296)) := by ring
    rw [e1]
    have aux_sym_9153 : 0 ≤ sc.G ^ 6 := by positivity
    linarith
  have h_step_13222 : aux_sym_7370 = ((2 : ℕ) : ℝ) * (2 * S + 2) := by rw [h_step_48650]; norm_num
  obtain ⟨h_step_35244, h_step_455⟩ := w.dist_log_le_of_nnreal_lem_2 (Finset.univ : Finset (Fin 2)) (N := 2) (by simp) (by norm_num)
    ![x₁, x₂] (fun _ => 1) sc.ω hω (R₀ := 2 * S) (B₀ := aux_sym_4554) (e₀ := 20 * N * e₀) (e₁ := sc.e / 6)
    (fun k _ => by fin_cases k; exacts [hm₁, hm₂]) (fun k _ => by fin_cases k; exacts [h_step_23639, h_step_10343])
    (fun _ _ => le_rfl) (by linarith) h_step_21425 h_step_36120 h_step_41701 (by positivity) h_step_13222 h_step_42910
  simp only [one_smul] at h_step_35244 h_step_455
  have aux_sym_903 : (aux_sym_4518 Finset.univ fun k : Fin 2 => ![x₁, x₂] k) = x₁ ⊞₂ x₂ := by
    rw [AuxNs2796.finset_eq_lem_94]; rfl
  rw [aux_sym_903] at h_step_35244
  refine ⟨?_, AuxNs1686.aux_sym_49.mono w h_step_35244 h_step_20658 (by push_cast; rw [← h_step_30668]; linarith) (by push_cast; linarith), ?_⟩
  · have h := w.eq_zero_of_finset_lem_37 (Finset.univ : Finset (Fin 2)) ![x₁, x₂]
      (fun k _ => by fin_cases k; exacts [hm₁, hm₂])
    rwa [aux_sym_903] at h
  have h_step_43664 := AuxNs26.mem_of_finset_lem_74 (ω := sc.ω) s₁ (fun _ => ε₀)
    (fun i P => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), w.AuxNs4512 P sc.n sc.τ E (fun o => aux_sym_1850 (w.aux_decl_33 (e₁ i).2) (Z₁ i o)) →
      dist (w.aux_sym_27 P ((J₁ i).Y (Z₁ i))) (w.aux_sym_345.aux_decl_194 P sc.n (a (e₁ i)) E) ≤ e₀)
    fun i hi => (J₁ i).names (Z₁ i) (h_step_36164 i hi)
  have h_step_31140 := AuxNs26.mem_of_finset_lem_74 (ω := sc.ω) s₂ (fun _ => ε₀)
    (fun j P => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), w.AuxNs4512 P sc.n sc.τ E (fun o => aux_sym_1850 (w.aux_decl_33 (e₂ j).2) (Z₂ j o)) →
      dist (w.aux_sym_27 P ((J₂ j).Y (Z₂ j))) (w.aux_sym_345.aux_decl_194 P sc.n (a (e₂ j)) E) ≤ e₀)
    fun j hj => (J₂ j).names (Z₂ j) (h_step_20845 j hj)
  simp only [Finset.sum_const, nsmul_eq_mul] at h_step_43664 h_step_31140
  have hc₁ : (s₁.card : ℝ) * ε₀ + (s₂.card : ℝ) * ε₀ ≤ N * ε₀ := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hε₀
  have h_step_29987 : ((s₁.card : ℝ) * ε₀ + s₂.card * ε₀) + ((sc.e / 6 + sc.e / 6) + sc.e / 6) ≤ 1 / 10 := by
    linarith only [hc₁, hε]
  refine AuxNs26.AuxNs6603.mono (ω := sc.ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := sc.ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := sc.ω) h_step_43664 h_step_31140)
    (AuxNs26.AuxNs6603.aux_decl_400 (ω := sc.ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := sc.ω) h_step_11411 h_step_33888) h_step_455)) h_step_29987 ?_
  rintro P _ ⟨⟨hn₁, hn₂⟩, ⟨hp₁, hp₂⟩, hp⟩ E hE
  have h_step_23314 : ∀ i, AuxNs2909 (E i) := fun i => aux_sym_9833.aux_lem_23252 hE.1 i
  have h_step_13842 : ∀ i ∈ s₁, aux_sym_297 (fun o => E (e₁ i) o ≠ w.aux_sym_3555 P sc.n (aux_sym_1850 (w.aux_decl_33 (e₁ i).2) (Z₁ i o))) ≤ sc.τ := by
    intro i hi
    have h1 := hE.2 (e₁ i).1 (e₁ i).2
    rw [hV₁ i hi] at h1
    convert h1 using 4 with o
    exact congrArg (w.aux_sym_3555 P sc.n) (w.eq_of_alg_hom_lem_149 (e₁ i).2 (Z₁ i) o)
  have h_step_19114 : ∀ j ∈ s₂, aux_sym_297 (fun o => E (e₂ j) o ≠ w.aux_sym_3555 P sc.n (aux_sym_1850 (w.aux_decl_33 (e₂ j).2) (Z₂ j o))) ≤ sc.τ := by
    intro j hj
    have h1 := hE.2 (e₂ j).1 (e₂ j).2
    rw [hV₂ j hj] at h1
    convert h1 using 4 with o
    exact congrArg (w.aux_sym_3555 P sc.n) (w.eq_of_alg_hom_lem_149 (e₂ j).2 (Z₂ j) o)
  let a₁ : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun α => if ∃ i ∈ s₁, e₁ i = α then a α else 0
  let a₂ : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun α => if ∃ j ∈ s₂, e₂ j = α then a α else 0
  have ha₁ : ∀ α, AuxNs5949 sc.n (a₁ α) := fun α => by
    by_cases h : ∃ i ∈ s₁, e₁ i = α
    · rw [show a₁ α = a α from if_pos h]; exact ha α
    · rw [show a₁ α = 0 from if_neg h]; exact aux_sym_9833.Cone.AuxNs1555.aux_lem_26925 sc.n
  have ha₂ : ∀ α, AuxNs5949 sc.n (a₂ α) := fun α => by
    by_cases h : ∃ j ∈ s₂, e₂ j = α
    · rw [show a₂ α = a α from if_pos h]; exact ha α
    · rw [show a₂ α = 0 from if_neg h]; exact aux_sym_9833.Cone.AuxNs1555.aux_lem_26925 sc.n
  have hsplit : a = a₁ + a₂ := by
    funext α
    rw [Pi.add_apply]
    by_cases h1 : ∃ i ∈ s₁, e₁ i = α
    · have h2 : ¬ ∃ j ∈ s₂, e₂ j = α := by
        rintro ⟨j, hj, hj'⟩
        obtain ⟨i, hi, hi'⟩ := h1
        exact h_step_43119 i hi j hj (hi'.trans hj'.symm)
      rw [show a₁ α = a α from if_pos h1, show a₂ α = 0 from if_neg h2, add_zero]
    · rw [show a₁ α = 0 from if_neg h1, zero_add]
      by_cases h2 : ∃ j ∈ s₂, e₂ j = α
      · rw [show a₂ α = a α from if_pos h2]
      · rw [show a₂ α = 0 from if_neg h2]
        exact ha0 α (fun i hi h => h1 ⟨i, hi, h⟩) (fun j hj h => h2 ⟨j, hj, h⟩)
  have h_step_5933 : (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a i) (E i)) =
      (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a₁ i) (E i)) ⊞₂
        aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a₂ i) (E i) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · have h := aux_sym_9833.AuxNs1686.aux_eq_lem_7198 w.aux_sym_345 P h7 ha₁ ha₂ hE.1
      rw [hsplit]; exact h
    · have hz : ∀ b : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0,
          (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (b i) (E i)) = 0 := fun b =>
        AuxNs2796.eq_zero_of_finset_lem_6 fun i _ => by simp [aux_sym_9833.AuxNs1686.aux_decl_194, h7]
      rw [hz, hz, hz, aux_sym_4274]
  have hT₁ : (aux_sym_4518 s₁ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a (e₁ i)) (E (e₁ i))) =
      aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a₁ i) (E i) :=
    (AuxNs2796.aux_eq_lem_11186 fun i hi => by rw [show a₁ (e₁ i) = a (e₁ i) from if_pos ⟨i, hi, rfl⟩]).trans
      (w.finset_of_zmod_nnreal_lem_9 P sc.n a₁ ha₁ E hE.1 s₁ e₁ he₁ fun α hα =>
        if_neg (by rintro ⟨i, hi, h⟩; exact hα i hi h))
  have hT₂ : (aux_sym_4518 s₂ fun j => w.aux_sym_345.aux_decl_194 P sc.n (a (e₂ j)) (E (e₂ j))) =
      aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a₂ i) (E i) :=
    (AuxNs2796.aux_eq_lem_11186 fun j hj => by rw [show a₂ (e₂ j) = a (e₂ j) from if_pos ⟨j, hj, rfl⟩]).trans
      (w.finset_of_zmod_nnreal_lem_9 P sc.n a₂ ha₂ E hE.1 s₂ e₂ he₂ fun α hα =>
        if_neg (by rintro ⟨j, hj, h⟩; exact hα j hj h))
  set T₁ := aux_sym_4518 s₁ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a (e₁ i)) (E (e₁ i)) with h_step_22667
  set T₂ := aux_sym_4518 s₂ fun j => w.aux_sym_345.aux_decl_194 P sc.n (a (e₂ j)) (E (e₂ j)) with h_step_25546
  have hfin : (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a i) (E i)) = T₁ ⊞₂ T₂ := by
    rw [h_step_5933, ← hT₁, ← hT₂]
  have hd₁ : dist (w.aux_sym_27 P x₁) T₁ ≤ 20 * N * e₀ + sc.e / 6 + s₁.card * e₀ := by
    calc dist (w.aux_sym_27 P x₁) T₁ ≤ dist (w.aux_sym_27 P x₁) (aux_sym_4518 s₁ fun i => w.aux_sym_27 P ((J₁ i).Y (Z₁ i))) +
          dist (aux_sym_4518 s₁ fun i => w.aux_sym_27 P ((J₁ i).Y (Z₁ i))) T₁ := dist_triangle _ _ _
      _ ≤ (20 * N * e₀ + sc.e / 6) +
          ∑ i ∈ s₁, dist (w.aux_sym_27 P ((J₁ i).Y (Z₁ i))) (w.aux_sym_345.aux_decl_194 P sc.n (a (e₁ i)) (E (e₁ i))) :=
        add_le_add hp₁ (dist_sum_le_of_finset_lem_2 _ _ _)
      _ ≤ (20 * N * e₀ + sc.e / 6) + ∑ i ∈ s₁, e₀ := by
        gcongr with i hi
        exact hn₁ i hi (E (e₁ i)) ⟨h_step_23314 (e₁ i), h_step_13842 i hi⟩
      _ = 20 * N * e₀ + sc.e / 6 + s₁.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hd₂ : dist (w.aux_sym_27 P x₂) T₂ ≤ 20 * N * e₀ + sc.e / 6 + s₂.card * e₀ := by
    calc dist (w.aux_sym_27 P x₂) T₂ ≤ dist (w.aux_sym_27 P x₂) (aux_sym_4518 s₂ fun j => w.aux_sym_27 P ((J₂ j).Y (Z₂ j))) +
          dist (aux_sym_4518 s₂ fun j => w.aux_sym_27 P ((J₂ j).Y (Z₂ j))) T₂ := dist_triangle _ _ _
      _ ≤ (20 * N * e₀ + sc.e / 6) +
          ∑ j ∈ s₂, dist (w.aux_sym_27 P ((J₂ j).Y (Z₂ j))) (w.aux_sym_345.aux_decl_194 P sc.n (a (e₂ j)) (E (e₂ j))) :=
        add_le_add hp₂ (dist_sum_le_of_finset_lem_2 _ _ _)
      _ ≤ (20 * N * e₀ + sc.e / 6) + ∑ j ∈ s₂, e₀ := by
        gcongr with j hj
        exact hn₂ j hj (E (e₂ j)) ⟨h_step_23314 (e₂ j), h_step_19114 j hj⟩
      _ = 20 * N * e₀ + sc.e / 6 + s₂.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_step_16059 : dist (w.aux_sym_27 P (x₁ ⊞₂ x₂)) (w.aux_sym_27 P x₁ ⊞₂ w.aux_sym_27 P x₂) ≤ 20 * 2 * (20 * N * e₀) + sc.e / 6 := by
    have h := hp
    rw [aux_sym_903, AuxNs2796.finset_eq_lem_94] at h
    push_cast at h
    exact h
  have hcard : (s₁.card : ℝ) * e₀ + s₂.card * e₀ ≤ N * e₀ := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) he₀.le
  have h3 := dist_lem_19 (w.aux_sym_27 P x₁) (w.aux_sym_27 P x₂) T₁ T₂
  have h4 := dist_triangle (w.aux_sym_27 P (x₁ ⊞₂ x₂)) (w.aux_sym_27 P x₁ ⊞₂ w.aux_sym_27 P x₂) (T₁ ⊞₂ T₂)
  have h5 : dist (w.aux_sym_27 P (x₁ ⊞₂ x₂)) (T₁ ⊞₂ T₂) ≤ sc.e := by
    linarith only [h_step_16059, hd₁, hd₂, h3, h4, hcard, aux_sym_7719, hNe]
  calc _ = dist (w.aux_sym_27 P (x₁ ⊞₂ x₂)) (T₁ ⊞₂ T₂) := congrArg (dist (w.aux_sym_27 P (x₁ ⊞₂ x₂))) hfin
    _ ≤ sc.e := h5

end aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs79
