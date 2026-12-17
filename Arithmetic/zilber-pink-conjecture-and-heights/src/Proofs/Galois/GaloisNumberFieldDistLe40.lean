module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Galois.GaloisNumberFieldDistLe47
public import Proofs.Metric.DistLogNnrealLe25

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

private theorem aux_le_lem_8599 {t c H K Λ : ℝ} (ht : 10 ^ 4 ≤ t) (hc : c ≤ 10 ^ 16) (hH : H ≤ c * t ^ 5)
    (hK : 1 ≤ K * t ^ 4) (hΛ : t ^ 20 ≤ Λ) : H / (K * Λ) ≤ 1 / 10 := by
  have aux_sym_9449 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hK0 : 0 < K := by
    by_contra hk
    push_neg at hk
    have : K * t ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk (pow_nonneg aux_sym_9449.le 4)
    linarith
  have h_step_17156 : t ^ 16 ≤ K * Λ := by
    calc t ^ 16 = 1 * t ^ 16 := by ring
      _ ≤ (K * t ^ 4) * t ^ 16 := mul_le_mul_of_nonneg_right hK (pow_nonneg aux_sym_9449.le 16)
      _ = K * t ^ 20 := by ring
      _ ≤ K * Λ := mul_le_mul_of_nonneg_left hΛ hK0.le
  have h_step_11541 : (10 : ℝ) ^ 17 ≤ t ^ 11 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 11)
  have h_step_21260 : c * t ^ 5 ≤ 10 ^ 16 * t ^ 5 := mul_le_mul_of_nonneg_right hc (pow_nonneg aux_sym_9449.le 5)
  have h_step_416 : 0 < K * Λ := lt_of_lt_of_le (pow_pos aux_sym_9449 16) h_step_17156
  rw [div_le_iff₀ h_step_416]
  have : 10 ^ 16 * t ^ 5 * 10 ≤ t ^ 16 := by
    calc 10 ^ 16 * t ^ 5 * 10 = 10 ^ 17 * t ^ 5 := by ring
      _ ≤ t ^ 11 * t ^ 5 := mul_le_mul_of_nonneg_right h_step_11541 (pow_nonneg aux_sym_9449.le 5)
      _ = t ^ 16 := by ring
  nlinarith

theorem AuxNs1686.dist_le_lem_82 (P : Nat.Primes) {x f y z : w.W.M.F} {a b c : ℝ} (hy : dist y x ≤ a)
    (hz : dist z f ≤ b) (hd : dist (w.aux_sym_27 P (y ⊞₂ z)) (w.aux_sym_27 P y ⊞₂ w.aux_sym_27 P z) ≤ c) :
    dist (w.aux_sym_27 P (x ⊞₂ f)) (w.aux_sym_27 P x ⊞₂ w.aux_sym_27 P f) ≤ 2 * (a + b) + c := by
  have h1 : dist (w.aux_sym_27 P (x ⊞₂ f)) (w.aux_sym_27 P (y ⊞₂ z)) ≤ a + b := by
    refine le_trans (w.dist_le_lem_156 P _ _) (le_trans (dist_lem_19 _ _ _ _) ?_)
    rw [dist_comm x, dist_comm f]
    exact add_le_add hy hz
  have h3 : dist (w.aux_sym_27 P y ⊞₂ w.aux_sym_27 P z) (w.aux_sym_27 P x ⊞₂ w.aux_sym_27 P f) ≤ a + b :=
    le_trans (dist_lem_19 _ _ _ _)
      (add_le_add (le_trans (w.dist_le_lem_156 P _ _) hy) (le_trans (w.dist_le_lem_156 P _ _) hz))
  calc dist (w.aux_sym_27 P (x ⊞₂ f)) (w.aux_sym_27 P x ⊞₂ w.aux_sym_27 P f)
      ≤ dist (w.aux_sym_27 P (x ⊞₂ f)) (w.aux_sym_27 P (y ⊞₂ z)) +
          dist (w.aux_sym_27 P (y ⊞₂ z)) (w.aux_sym_27 P y ⊞₂ w.aux_sym_27 P z) +
          dist (w.aux_sym_27 P y ⊞₂ w.aux_sym_27 P z) (w.aux_sym_27 P x ⊞₂ w.aux_sym_27 P f) := dist_triangle4 _ _ _ _
    _ ≤ (a + b) + c + (a + b) := by gcongr
    _ = 2 * (a + b) + c := by ring

theorem AuxNs1686.dist_le_lem_228 (sc : aux_sym_9833.AuxStruct286) (hω : w.AuxStruct101 sc.ω) (hc : w.aux_sym_9065 ≤ sc.T) {x x' f : w.W.M.F}
    {aux_sym_4259 aux_sym_5171 h_step_565 : ℝ} (hx : w.aux_sym_49 x sc.G sc.G sc.e) (hx' : w.aux_sym_49 x' sc.G sc.G sc.e) (aux_sym_706 : f.aux_sym_181 = 0)
    (hf : w.aux_sym_49 f aux_sym_4259 aux_sym_5171 sc.e) (h_step_15829 : 1 ≤ aux_sym_4259) (h_step_50592 : aux_sym_4259 ≤ 10 * (sc.G / sc.e)) (h_step_11595 : 0 ≤ aux_sym_5171)
    (hBf : aux_sym_5171 ≤ 3000 * w.aux_sym_9065 * sc.G)
    (h : sc.ω.AuxNs6603 (1 / 2) fun P =>
      dist (w.aux_sym_27 P x ⊞₂ w.aux_sym_27 P f) (w.aux_sym_27 P x' ⊞₂ w.aux_sym_27 P f) ≤ h_step_565) :
    dist (x ⊞₂ f) (x' ⊞₂ f) ≤ h_step_565 + 20 * sc.e := by
  have he : 0 < sc.e := sc.aux_sym_1729
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have h_step_14050 : sc.e ≤ 1 / sc.T := sc.aux_sym_2272
  have he1 : sc.e ≤ 1 / 100 :=
    le_trans h_step_14050 (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hG : 100 ≤ sc.G := le_trans hT h_step_41943
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.fld_1990
  obtain ⟨t, h_step_26333⟩ : ∃ t, t = sc.G / sc.e := ⟨_, rfl⟩
  rw [← h_step_26333] at hΛ
  have h_step_33264 : aux_sym_4259 ≤ 10 * t := by rw [h_step_26333]; exact h_step_50592
  have h_step_25335 : t * sc.e = sc.G := by rw [h_step_26333, div_mul_cancel₀ _ he.ne']
  have ht : 10 ^ 4 ≤ t := by rw [h_step_26333, le_div_iff₀ he]; nlinarith
  have h_step_6257 : sc.G ≤ t := by rw [h_step_26333, le_div_iff₀ he]; nlinarith
  have aux_sym_799 : 1 ≤ t * sc.e := by rw [h_step_25335]; linarith
  have aux_sym_9449 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  obtain ⟨D, h_step_29743⟩ : ∃ D : ℝ, D = (Fintype.card w.D : ℝ) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [h_step_29743]; positivity
  have h_step_3241 : D ≤ w.aux_sym_9065 := by rw [h_step_29743]; exact w.card_le_lem_138
  have hc0 : 0 ≤ w.aux_sym_9065 := le_trans hD0 h_step_3241
  have hct : w.aux_sym_9065 ≤ t := by linarith
  have h_step_21322 : D ≤ t := le_trans h_step_3241 hct
  have aux_sym_393 : t ≤ t ^ 3 := by
    have h1 : (1 : ℝ) ≤ t := by linarith
    nlinarith [mul_nonneg (mul_nonneg aux_sym_9449.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ t + 1)]
  have aux_sym_4785 : t ≤ t ^ 4 := by
    have h1 : (1 : ℝ) ≤ t ^ 3 := one_le_pow₀ (by linarith)
    calc t = t * 1 := by ring
      _ ≤ t * t ^ 3 := mul_le_mul_of_nonneg_left h1 aux_sym_9449.le
      _ = t ^ 4 := by ring
  have h_step_41336 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_4459 : aux_sym_5171 ≤ 3000 * t ^ 2 := by
    have : w.aux_sym_9065 * sc.G ≤ t * t := mul_le_mul hct h_step_6257 (by linarith) aux_sym_9449.le
    nlinarith only [this, hBf]
  obtain ⟨δ, h_step_15496⟩ : ∃ δ, δ = sc.e / 100 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_step_15496]; positivity
  have hδ1 : δ ≤ 1 := by rw [h_step_15496]; linarith
  have hS1 : sc.G + 2 * δ ≤ 11 * t := by rw [h_step_15496]; linarith
  have h_step_24237 : aux_sym_4259 + 2 * δ ≤ 11 * t := by rw [h_step_15496]; linarith [h_step_33264]
  obtain ⟨y₁, z₁, hy₁, hz₁, -, -, -, hm₁⟩ := w.dist_le_lem_28 hx hf hδ hS1 h_step_24237
  obtain ⟨y₂, z₂, hy₂, hz₂, -, -, -, hm₂⟩ := w.dist_le_lem_28 hx' hf hδ hS1 h_step_24237
  obtain ⟨K₁, h_step_46645⟩ : ∃ K, K = δ ^ 2 / (8 * (11 * t)) := ⟨_, rfl⟩
  have hK₁ : 0 < K₁ := by rw [h_step_46645]; exact div_pos (pow_pos hδ 2) (by linarith)
  have h_step_27564 : 8 * (11 * t) * K₁ = δ ^ 2 := by rw [h_step_46645]; field_simp
  have hq : 2 * (11 * t) / δ ≤ 2200 * t ^ 2 := by
    rw [div_le_iff₀ hδ, h_step_15496]; nlinarith
  have h_step_24774 : 0 ≤ sc.G + aux_sym_5171 + w.aux_sym_9065 * (11 * t) * (2 * (11 * t) / δ) := by
    have : 0 ≤ w.aux_sym_9065 * (11 * t) * (2 * (11 * t) / δ) := by positivity
    linarith
  have hH₁ : D * (sc.G + aux_sym_5171 + w.aux_sym_9065 * (11 * t) * (2 * (11 * t) / δ)) ≤ 10 ^ 5 * t ^ 5 := by
    have h1 : w.aux_sym_9065 * (11 * t) * (2 * (11 * t) / δ) ≤ t * (11 * t) * (2200 * t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hct (by linarith)) hq (by positivity) (by positivity)
    have h2 : sc.G + aux_sym_5171 + w.aux_sym_9065 * (11 * t) * (2 * (11 * t) / δ) ≤ 10 ^ 5 * t ^ 4 := by
      nlinarith only [h1, h_step_6257, aux_sym_4785, h_step_4459, h_step_41336, aux_sym_9449]
    calc D * (sc.G + aux_sym_5171 + w.aux_sym_9065 * (11 * t) * (2 * (11 * t) / δ)) ≤ t * (10 ^ 5 * t ^ 4) :=
          mul_le_mul h_step_21322 h2 h_step_24774 aux_sym_9449.le
      _ = 10 ^ 5 * t ^ 5 := by ring
  have h_step_8856 : 1 ≤ K₁ * t ^ 4 := by
    have : K₁ * t ^ 4 = sc.G ^ 2 * t / 880000 := by
      rw [h_step_46645, h_step_15496, ← h_step_25335]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    have h_step_7246 : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
      norm_num at this ⊢; linarith
    linarith only [mul_le_mul h_step_7246 ht (by norm_num) (by positivity)]
  have hs₁ := aux_le_lem_8599 ht (by norm_num) hH₁ h_step_8856 hΛ
  have h_step_50292 : sc.ω.AuxNs6603 (1 / 2 + D * (sc.G + aux_sym_5171 + w.aux_sym_9065 * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ) +
      D * (sc.G + aux_sym_5171 + w.aux_sym_9065 * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ)) fun P =>
        dist (w.aux_sym_27 P (x ⊞₂ f)) (w.aux_sym_27 P (x' ⊞₂ f)) ≤ h_step_565 + 8 * sc.e + 18 * δ := by
    have m₁ := hm₁ sc.ω hω K₁ hK₁
    have m₂ := hm₂ sc.ω hω K₁ hK₁
    rw [← h_step_29743] at m₁ m₂
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω h m₁) m₂)
      (le_of_eq (by ring)) ?_
    rintro P - ⟨⟨hP, hP₁, -⟩, hP₂, -⟩
    rw [h_step_27564] at hP₁ hP₂
    have d₁ := w.dist_le_lem_82 P hy₁ hz₁ (c := δ)
      (by have := Real.sqrt_le_sqrt hP₁; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
    have d₂ := w.dist_le_lem_82 P hy₂ hz₂ (c := δ)
      (by have := Real.sqrt_le_sqrt hP₂; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
    calc dist (w.aux_sym_27 P (x ⊞₂ f)) (w.aux_sym_27 P (x' ⊞₂ f))
        ≤ dist (w.aux_sym_27 P (x ⊞₂ f)) (w.aux_sym_27 P x ⊞₂ w.aux_sym_27 P f) +
            dist (w.aux_sym_27 P x ⊞₂ w.aux_sym_27 P f) (w.aux_sym_27 P x' ⊞₂ w.aux_sym_27 P f) +
            dist (w.aux_sym_27 P x' ⊞₂ w.aux_sym_27 P f) (w.aux_sym_27 P (x' ⊞₂ f)) := dist_triangle4 _ _ _ _
      _ ≤ (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) + h_step_565 +
            (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) := by
          rw [dist_comm (w.aux_sym_27 P x' ⊞₂ w.aux_sym_27 P f)]
          exact add_le_add (add_le_add d₁ hP) d₂
      _ = h_step_565 + 8 * sc.e + 18 * δ := by ring
  obtain ⟨yx, h_step_8358, hyx⟩ := id hx
  obtain ⟨yx', h_step_38208, hyx'⟩ := id hx'
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨u, hu, hud, -⟩ := dist_log_le_lem_46 w h_step_8358 aux_sym_706 hf hδ hδ1 aux_sym_4939 h_step_15829 rfl rfl
  obtain ⟨u', hu', h_step_9097, -⟩ := dist_log_le_lem_46 w h_step_38208 aux_sym_706 hf hδ hδ1 aux_sym_4939 h_step_15829 rfl rfl
  have hA : w.aux_sym_49 (x ⊞₂ f) (2 * (sc.G + aux_sym_4259 + 4))
      (sc.G + aux_sym_5171 + w.aux_sym_9065 * (sc.G + aux_sym_4259 + 4) * Real.log (2 * (sc.G + aux_sym_4259 + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u, hu, ?_⟩
    calc dist u (x ⊞₂ f) ≤ dist u (yx ⊞₂ f) + dist (yx ⊞₂ f) (x ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx x + dist f f) := add_le_add hud (dist_lem_19 _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hA' : w.aux_sym_49 (x' ⊞₂ f) (2 * (sc.G + aux_sym_4259 + 4))
      (sc.G + aux_sym_5171 + w.aux_sym_9065 * (sc.G + aux_sym_4259 + 4) * Real.log (2 * (sc.G + aux_sym_4259 + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u', hu', ?_⟩
    calc dist u' (x' ⊞₂ f) ≤ dist u' (yx' ⊞₂ f) + dist (yx' ⊞₂ f) (x' ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx' x' + dist f f) := add_le_add h_step_9097 (dist_lem_19 _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hS₂ : sc.G + aux_sym_4259 + 4 ≤ 12 * t := by linarith [h_step_33264]
  have h_step_36891 : t * 1 ≤ t * (t * sc.e) := mul_le_mul_of_nonneg_left aux_sym_799 aux_sym_9449.le
  have h_step_46413 : 0 ≤ Real.log (2 * (sc.G + aux_sym_4259 + 4) / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ, h_step_15496]; linarith)
  have aux_sym_5417 : Real.log (2 * (sc.G + aux_sym_4259 + 4) / δ) ≤ 2400 * t ^ 2 :=
    le_trans (Real.log_le_sub_one_of_pos (div_pos (by linarith) hδ))
      (by rw [sub_le_iff_le_add, div_le_iff₀ hδ, h_step_15496]; nlinarith only [h_step_36891, hS₂, aux_sym_9449, he])
  have h_step_53716 : sc.G + aux_sym_5171 + w.aux_sym_9065 * (sc.G + aux_sym_4259 + 4) * Real.log (2 * (sc.G + aux_sym_4259 + 4) / δ) ≤ 10 ^ 5 * t ^ 4 := by
    have h1 : w.aux_sym_9065 * (sc.G + aux_sym_4259 + 4) * Real.log (2 * (sc.G + aux_sym_4259 + 4) / δ) ≤ t * (12 * t) * (2400 * t ^ 2) :=
      mul_le_mul (mul_le_mul hct hS₂ (by linarith) aux_sym_9449.le) aux_sym_5417 h_step_46413 (by positivity)
    nlinarith only [h1, h_step_6257, aux_sym_4785, h_step_4459, h_step_41336, aux_sym_9449]
  have h_step_40384 : 2 * (sc.G + aux_sym_4259 + 4) + 2 * δ ≤ 25 * t := by rw [h_step_15496]; linarith
  obtain ⟨K₃, h_step_31547⟩ : ∃ K, K = δ ^ 2 / (8 * (25 * t)) := ⟨_, rfl⟩
  have hK₃ : 0 < K₃ := by rw [h_step_31547]; exact div_pos (pow_pos hδ 2) (by linarith)
  have h_step_19162 : 8 * (25 * t) * K₃ = δ ^ 2 := by rw [h_step_31547]; field_simp
  have h_step_19041 : 2 * (25 * t) / δ ≤ 5000 * t ^ 2 := by
    rw [div_le_iff₀ hδ, h_step_15496]; linarith only [h_step_36891]
  have h_step_53631 : 0 ≤ (sc.G + aux_sym_5171 + w.aux_sym_9065 * (sc.G + aux_sym_4259 + 4) * Real.log (2 * (sc.G + aux_sym_4259 + 4) / δ)) +
      (sc.G + aux_sym_5171 + w.aux_sym_9065 * (sc.G + aux_sym_4259 + 4) * Real.log (2 * (sc.G + aux_sym_4259 + 4) / δ)) +
      w.aux_sym_9065 * (25 * t) * (2 * (25 * t) / δ) := by
    have h1 : 0 ≤ w.aux_sym_9065 * (sc.G + aux_sym_4259 + 4) * Real.log (2 * (sc.G + aux_sym_4259 + 4) / δ) :=
      mul_nonneg (mul_nonneg hc0 (by linarith)) h_step_46413
    have h2 : 0 ≤ w.aux_sym_9065 * (25 * t) * (2 * (25 * t) / δ) := by positivity
    linarith
  have h_step_21115 : D * ((sc.G + aux_sym_5171 + w.aux_sym_9065 * (sc.G + aux_sym_4259 + 4) * Real.log (2 * (sc.G + aux_sym_4259 + 4) / δ)) +
      (sc.G + aux_sym_5171 + w.aux_sym_9065 * (sc.G + aux_sym_4259 + 4) * Real.log (2 * (sc.G + aux_sym_4259 + 4) / δ)) +
      w.aux_sym_9065 * (25 * t) * (2 * (25 * t) / δ)) ≤ 10 ^ 6 * t ^ 5 := by
    have h1 : w.aux_sym_9065 * (25 * t) * (2 * (25 * t) / δ) ≤ t * (25 * t) * (5000 * t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hct (by linarith)) h_step_19041 (by positivity) (by positivity)
    have h2 : (sc.G + aux_sym_5171 + w.aux_sym_9065 * (sc.G + aux_sym_4259 + 4) * Real.log (2 * (sc.G + aux_sym_4259 + 4) / δ)) +
        (sc.G + aux_sym_5171 + w.aux_sym_9065 * (sc.G + aux_sym_4259 + 4) * Real.log (2 * (sc.G + aux_sym_4259 + 4) / δ)) +
        w.aux_sym_9065 * (25 * t) * (2 * (25 * t) / δ) ≤ 10 ^ 6 * t ^ 4 := by
      nlinarith only [h1, h_step_53716, aux_sym_9449]
    calc _ ≤ t * (10 ^ 6 * t ^ 4) := mul_le_mul h_step_21322 h2 h_step_53631 aux_sym_9449.le
      _ = 10 ^ 6 * t ^ 5 := by ring
  have aux_sym_7803 : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
    norm_num at this ⊢; linarith
  have h_step_24231 : 1 ≤ K₃ * t ^ 4 := by
    have : K₃ * t ^ 4 = sc.G ^ 2 * t / 2000000 := by
      rw [h_step_31547, h_step_15496, ← h_step_25335]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    linarith only [mul_le_mul aux_sym_7803 ht (by norm_num) (by positivity)]
  have hs₃ := aux_le_lem_8599 ht (by norm_num) h_step_21115 h_step_24231 hΛ
  have key := w.dist_sqrt_le_lem_4 hA hA' hδ h_step_40384 h_step_40384 hK₃ sc.ω hω h_step_50292
    (by rw [← h_step_29743]; linarith)
  rw [h_step_19162, Real.sqrt_sq hδ.le] at key
  rw [h_step_15496] at key
  linarith

end aux_sym_9833.Field.AuxNs305
