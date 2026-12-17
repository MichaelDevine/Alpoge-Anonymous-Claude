module

public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Metric.DistSqrtNnrealLe
public import Proofs.Measure.MeasurableMeasureZmod22
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Metric.DistNnrealFinset18
public import Proofs.Measure.MeasureZmodDistLe2
public import Proofs.ZMod.ZmodLogSqrtLe
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.General.LogSqrtLe6
public import Proofs.Measure.MeasureZmodDistLe25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204.AuxNs4919

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable (w : aux_sym_9833.AuxNs1686) {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem card_le_of_zmod_nnreal_lem_8 {sc : AuxStruct286} {q : σ → ℕ} [∀ α, NeZero (q α)] {s : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AuxNs3805 sc (q α) (s α)) {B : ∀ α, aux_sym_1797 → ZMod (q α)} (hB : AuxNs2909 fun ω α => B α ω)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) {Γ : Type} {V : aux_sym_1797 → Γ}
    (hV : Loc V) (aux_sym_8532 : H V ≤ sc.T) (x : w.A.M.F) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hP : sc.ω.AuxNs6603 (1 / 4) fun P =>
      ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun ω α => E α ω) →
        (∀ α, aux_sym_297 (fun ω => E α ω ≠ aux_sym_4713 _ (aux_sym_1850 (B α)) ω) ≤ sc.τ) →
        aux_sym_6129 (w.A.auxDef_6224 P x) (aux_sym_9505 (w.A.res P) V) ≤
          A * aux_sym_6129 (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (s α) (E α)) (aux_sym_9505 (w.A.res P) V) + δ) :
    aux_sym_6129 x (aux_sym_9505 w.A.toAuxStruct53 V) ≤
      A * aux_sym_6129 (w.nnrealFinsetDef J B) (aux_sym_9505 w.A.toAuxStruct53 V) + δ + 100 * A * sc.e * sc.T * Fintype.card σ := by
  classical
  set N := Fintype.card σ with h_step_11421
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have he : 0 < sc.e := sc.aux_sym_1729
  have h_step_14050 : sc.e ≤ 1 / sc.T := sc.aux_sym_2272
  have he1 : sc.e ≤ 1 / 100 := h_step_14050.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hG : 100 ≤ sc.G := hT.trans h_step_41943
  have h_step_3028 : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have h_step_13103 : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have h_step_53037 : 1 ≤ √sc.T := by nlinarith only [h_step_3028, h_step_13103, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [h_step_53037, h_step_13103, h_step_3028]
  set f := aux_sym_9505 w.A.toAuxStruct53 V with h_step_3303
  have h_step_39838 : aux_sym_2804 f ^ 2 = H V := aux_eq_lem_12804 hV
  have aux_sym_9988 : 0 ≤ aux_sym_2804 f := aux_sym_6881 f
  have aux_sym_6672 : aux_sym_2804 f ≤ √sc.T := by nlinarith only [h_step_39838, aux_sym_8532, h_step_3028, aux_sym_9988, h_step_13103]
  have h_step_7145 : ∀ (P : Nat.Primes) (a b : w.A.M.F), aux_sym_6129 a b ≤ aux_sym_6129 (w.A.auxDef_6224 P a) (w.A.auxDef_6224 P b) := by
    intro P a b
    have h1 := dist_lem a b
    have h2 := dist_lem (w.A.auxDef_6224 P a) (w.A.auxDef_6224 P b)
    rw [aux_sym_279.aux_eq_lem_7953, aux_sym_279.aux_eq_lem_7953] at h2
    have h3 := w.dist_le_lem_162 P a b
    have h4 := dist_nonneg (x := w.A.auxDef_6224 P a) (y := w.A.auxDef_6224 P b)
    nlinarith
  have aux_sym_1041 : ∀ P ∈ sc.ω.S, ∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun ω α => E α ω) ∧
      ∀ α, aux_sym_297 (fun ω => E α ω ≠ aux_sym_4713 _ (aux_sym_1850 (B α)) ω) ≤ sc.τ := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have hP0 : (0 : ℝ) ≤ P := by positivity
    have h_step_43576 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 h_step_43370 _
    have h_step_33655 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_step_43576
    have hle : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * q α := fun α => by
      have := (J α).hat
      linarith
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h1 := hle α
      have aux_sym_2439 : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
      have h_step_31128 := sc.aux_sym_3445
      have hτ1 : sc.τ ≤ 1 := by
        have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith)
        have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        exact sc.fld_2523.trans (pow_le_one₀ h0 h1)
      have h2 : sc.τ * q α ≤ q α := by nlinarith
      have h3 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ q α := h1.trans h2
      exact_mod_cast h3
    obtain ⟨E, h_step_50981, h_step_42209⟩ := zmod_le_lem_6 hB hm
    refine ⟨E, h_step_50981, fun α => (h_step_42209 α).trans ?_⟩
    have aux_sym_2439 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [div_le_iff₀ aux_sym_2439]
    exact hle α
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have h_step_40577 : w.nnrealFinsetDef J B = 0 := by
      unfold AuxNs1686.nnrealFinsetDef aux_sym_4518
      simp [Finset.univ_eq_empty]
    obtain ⟨P, h_step_32314, h_step_40482⟩ := AuxNs26.AuxNs6603.exists sc.ω hP (by norm_num)
    obtain ⟨E, h_step_50981, h_step_42209⟩ := aux_sym_1041 P h_step_32314
    have aux_sym_9176 : (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (s α) (E α)) = 0 := by
      unfold aux_sym_4518
      simp [Finset.univ_eq_empty]
    have h1 := h_step_40482 E h_step_50981 h_step_42209
    rw [aux_sym_9176] at h1
    have h2 : aux_sym_6129 (0 : (w.A.res P).M.F) (aux_sym_9505 (w.A.res P) V) = 0 := by simp
    have h3 : aux_sym_6129 (0 : w.A.M.F) f = 0 := by simp
    have h4 : aux_sym_6129 x f ≤ aux_sym_6129 (w.A.auxDef_6224 P x) (aux_sym_9505 (w.A.res P) V) := by
      rw [← aux_eq_lem_6944 P hV]
      exact h_step_7145 P x f
    have aux_sym_6804 : (N : ℝ) = 0 := by simp [h_step_11421, Fintype.card_eq_zero]
    rw [h_step_40577, h3, aux_sym_6804]
    rw [h2] at h1
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  have h_step_47568 : sc.e ≤ N * sc.e := le_mul_of_one_le_left he.le hN1
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left h_step_14050 (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have h_step_41074 : 10 * (N : ℝ) ≤ sc.G := hN.trans h_step_41943
  have h_step_8147 : ∀ α, AuxNs2909 (B α) := of_zmod_lem_169 hB
  obtain ⟨h_step_33555, hcomm⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := N) le_rfl Fintype.card_pos
    (fun α => (J α).Y (B α)) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (h_step_8147 α)) (fun α _ => (J α).approx _ (h_step_8147 α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he (by linarith) (by positivity) rfl
    (log_le_lem_64 hG he he1 hN1 h_step_41074 sc.fld_1990)
  simp only [one_smul] at h_step_33555 hcomm
  obtain ⟨aux_sym_10112, h_step_44554⟩ : ∃ b : ℝ, b = (N : ℝ) * sc.G + 2000 * N * (N * (sc.G + 2)) *
      Real.log (2 * (N * (sc.G + 2)) / sc.e) := ⟨_, rfl⟩
  have h_step_20499 : w.aux_sym_49 (w.nnrealFinsetDef J B) (2 * (N * (sc.G + 2))) aux_sym_10112 (20 * N * sc.e) := by
    rw [h_step_44554]
    exact h_step_33555
  obtain ⟨aux_sym_5171, hBf⟩ : ∃ b : ℝ, b = 2000 * (√sc.T + 1) := ⟨_, rfl⟩
  have hf : w.aux_sym_49 f (10 * √sc.T ^ 2 / sc.e) aux_sym_5171 sc.e := by
    rw [hBf]
    exact aux_lem_15272 w hV h_step_53037 he (by linarith) (by rw [h_step_3028]; exact aux_sym_8532)
  have h_step_36496 : aux_sym_2804 (w.nnrealFinsetDef J B) ≤ 2 * N * √sc.T := by
    have h1 := aux_sym_9833.AuxNs1673.le_of_finset_lem_146 Finset.univ fun α => (J α).Y (B α)
    have h2 : ∑ α ∈ Finset.univ, aux_sym_2804 ((J α).Y (B α)) ≤ ∑ _α ∈ Finset.univ, 2 * √sc.T :=
      Finset.sum_le_sum fun α _ => (J α).aux_sym_9458 w (h_step_8147 α)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_11421] at h2
    have h3 : aux_sym_2804 (w.nnrealFinsetDef J B) = aux_sym_2804 (aux_sym_4518 Finset.univ fun α => (J α).Y (B α)) := rfl
    linarith
  obtain ⟨u, h_step_24134⟩ : ∃ u, u = sc.G / sc.e := ⟨_, rfl⟩
  have h_step_12282 : u * sc.e = sc.G := by rw [h_step_24134, div_mul_cancel₀ _ he.ne']
  have hu : 10 ^ 4 ≤ u := by rw [h_step_24134, le_div_iff₀ he]; linarith only [he1, hG]
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hΛ : u ^ 20 ≤ sc.ω.Λ := by rw [h_step_24134]; exact sc.fld_1990
  have h_step_38913 : 100 * sc.G ≤ u := by nlinarith [h_step_12282, he1, hu0]
  have hu2 : 10 ^ 8 ≤ u ^ 2 := by nlinarith [hu]
  have h_step_23088 : (N : ℝ) * (sc.G + 2) ≤ sc.G * sc.G := by
    have h1 := mul_le_mul (show (N : ℝ) ≤ sc.G / 10 by linarith) (show sc.G + 2 ≤ 2 * sc.G by linarith)
      (by linarith) (by linarith)
    have h2 := mul_self_nonneg sc.G
    linarith
  have h_step_39136 : sc.G * sc.G ≤ u ^ 2 := by
    have h_step_20053 : sc.G ≤ u := by linarith
    have h1 := mul_le_mul h_step_20053 h_step_20053 (by linarith) (by linarith)
    nlinarith only [h1]
  have h_step_34918 : (N : ℝ) * (sc.G + 2) ≤ u ^ 2 := h_step_23088.trans h_step_39136
  obtain ⟨aux_sym_5458, hSp⟩ : ∃ S : ℝ, S = 3 * u ^ 2 := ⟨_, rfl⟩
  obtain ⟨h_step_43142, h_step_39298⟩ : ∃ d : ℝ, d = sc.e / 100 := ⟨_, rfl⟩
  have h_step_41902 : 0 < h_step_43142 := by rw [h_step_39298]; positivity
  have hS1 : 2 * (N * (sc.G + 2)) + 2 * h_step_43142 ≤ aux_sym_5458 := by rw [hSp, h_step_39298]; linarith
  have h_step_50592 : 10 * √sc.T ^ 2 / sc.e ≤ 10 * u := by
    rw [h_step_3028, h_step_24134, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_step_41943 he.le) (by norm_num)
  have hS2 : 10 * √sc.T ^ 2 / sc.e + 2 * h_step_43142 ≤ aux_sym_5458 := by
    have h1 := mul_le_mul_of_nonneg_left hu hu0.le
    have h2 : u * u = u ^ 2 := by ring
    rw [hSp, h_step_39298]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, hrp⟩ := w.dist_le_lem_28 h_step_20499 hf h_step_41902 hS1 hS2
  obtain ⟨K, h_step_19517⟩ : ∃ K : ℝ, K = sc.e / (8 * aux_sym_5458) := ⟨_, rfl⟩
  have h_step_18929 : 0 < aux_sym_5458 := by rw [hSp]; positivity
  have hK : 0 < K := by rw [h_step_19517]; positivity
  have h_step_20382 : 8 * aux_sym_5458 * K = sc.e := by rw [h_step_19517]; field_simp
  have h_step_29987 : (aux_sym_10112 + aux_sym_5171 + 2000 * aux_sym_5458 * (2 * aux_sym_5458 / h_step_43142)) / (K * sc.ω.Λ) ≤ 1 / 10 := by
    have hpos : 0 < 2 * (N * (sc.G + 2)) / sc.e := by positivity
    have aux_sym_5417 := Real.log_le_sub_one_of_pos hpos
    have h_step_46413 : 0 ≤ Real.log (2 * (N * (sc.G + 2)) / sc.e) :=
      Real.log_nonneg (by
        have h1 := mul_le_mul hN1 hG (by norm_num) (by linarith)
        rw [le_div_iff₀ he]; linarith)
    have h_step_873 : u ^ 3 * sc.e = u ^ 2 * sc.G := by rw [← h_step_12282]; ring
    have hA : 2 * (N * (sc.G + 2)) / sc.e ≤ 2 * u ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hG (sq_nonneg u)
      rw [div_le_iff₀ he]; linarith
    have h_step_3933 : (N : ℝ) ≤ u := by linarith
    have hB1 : 2000 * N * (N * (sc.G + 2)) * Real.log (2 * (N * (sc.G + 2)) / sc.e) ≤
        2000 * u * u ^ 2 * (2 * u ^ 3) := by
      have a1 : 2000 * (N : ℝ) ≤ 2000 * u := by linarith
      have a2 : 2000 * (N : ℝ) * (N * (sc.G + 2)) ≤ 2000 * u * u ^ 2 :=
        mul_le_mul a1 h_step_34918 (by positivity) (by positivity)
      exact mul_le_mul a2 (by linarith) h_step_46413 (by positivity)
    have aux_sym_4104 : (N : ℝ) * sc.G ≤ u ^ 2 := by
      have h0 : (0 : ℝ) ≤ N := by positivity
      linarith
    have h_step_35095 : aux_sym_10112 ≤ u ^ 2 + 4000 * u ^ 6 := by
      rw [h_step_44554]
      have : 2000 * u * u ^ 2 * (2 * u ^ 3) = 4000 * u ^ 6 := by ring
      linarith
    have h_step_4459 : aux_sym_5171 ≤ 4000 * u := by rw [hBf]; linarith
    have hq3 : 2 * aux_sym_5458 / h_step_43142 ≤ 600 * u ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hG (sq_nonneg u)
      rw [div_le_iff₀ h_step_41902, hSp, h_step_39298]; linarith
    have aux_sym_6639 : 2000 * aux_sym_5458 * (2 * aux_sym_5458 / h_step_43142) ≤ 3600000 * u ^ 5 := by
      have := mul_le_mul_of_nonneg_left hq3 (by positivity : (0 : ℝ) ≤ 2000 * aux_sym_5458)
      have aux_sym_6595 : 2000 * (3 * u ^ 2) * (600 * u ^ 3) = 3600000 * u ^ 5 := by ring
      rw [hSp] at this ⊢
      linarith
    have hp2 : u ^ 2 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hp1 : u ^ 1 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have aux_sym_8215 : u ^ 5 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [pow_one] at hp1
    have hHs : aux_sym_10112 + aux_sym_5171 + 2000 * aux_sym_5458 * (2 * aux_sym_5458 / h_step_43142) ≤ 10 ^ 7 * u ^ 6 := by linarith
    have h_step_416 : K * u ^ 20 ≤ K * sc.ω.Λ := mul_le_mul_of_nonneg_left hΛ hK.le
    have h_step_25677 : K * u ^ 20 = sc.G * u ^ 17 / 24 := by
      rw [h_step_19517, hSp, ← h_step_12282]; field_simp; ring
    have h_step_3543 : 10 ^ 8 ≤ u ^ 11 := by
      have := pow_le_pow_left₀ (by norm_num) hu 11
      norm_num at this
      linarith
    have aux_sym_10106 : 0 ≤ u ^ 6 := by positivity
    have h_step_16774 : u ^ 6 * 10 ^ 8 ≤ u ^ 17 := by
      have := mul_le_mul_of_nonneg_left h_step_3543 aux_sym_10106
      have h_step_37892 : u ^ 6 * u ^ 11 = u ^ 17 := by ring
      linarith
    have h_step_42603 : 100 * u ^ 17 ≤ sc.G * u ^ 17 := mul_le_mul_of_nonneg_right hG (by positivity)
    rw [div_le_iff₀ (mul_pos hK (lt_of_lt_of_le (by positivity) hΛ))]
    linarith
  have h_step_33781 : sc.ω.AuxNs6603 (∑ _α ∈ Finset.univ, sc.e) fun P => ∀ α ∈ Finset.univ,
      ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 sc.τ E (aux_sym_1850 (B α)) →
        dist (w.A.auxDef_6224 P ((J α).Y (B α))) (w.aux_decl_194 P sc.n (s α) E) ≤ sc.e :=
    AuxNs26.mem_of_finset_lem_74 sc.ω Finset.univ (fun _ => sc.e)
      (fun α P => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 sc.τ E (aux_sym_1850 (B α)) →
        dist (w.A.auxDef_6224 P ((J α).Y (B α))) (w.aux_decl_194 P sc.n (s α) E) ≤ sc.e)
      fun α _ => (J α).names (B α) (h_step_8147 α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_11421] at h_step_33781
  have aux_sym_3246 := AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω hP h_step_33781) hcomm)
    (AuxNs26.AuxNs6603.mono sc.ω (hrp sc.ω K hK) h_step_29987 fun _ _ h => h)
  obtain ⟨P, h_step_32314, ⟨⟨h_step_40482, h_step_43576⟩, hPc⟩, h_step_28935⟩ := AuxNs26.AuxNs6603.exists sc.ω aux_sym_3246 (by linarith)
  obtain ⟨E, h_step_50981, h_step_42209⟩ := aux_sym_1041 P h_step_32314
  set aux_sym_6520 := aux_sym_9505 (w.A.res P) V with h_step_32472
  have hrf : w.A.auxDef_6224 P f = aux_sym_6520 := aux_eq_lem_6944 P hV
  have h_step_43878 : aux_sym_2804 aux_sym_6520 = aux_sym_2804 f := by rw [← hrf, aux_sym_279.aux_eq_lem_7953]
  set pop := w.nnrealFinsetDef J B with h_step_6030
  set C := aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (s α) (E α) with h_step_18410
  set aux_sym_7489 := aux_sym_4518 Finset.univ fun α => w.A.auxDef_6224 P ((J α).Y (B α)) with h_step_7769
  have s1 : aux_sym_6129 x f ≤ aux_sym_6129 (w.A.auxDef_6224 P x) aux_sym_6520 := by rw [← hrf]; exact h_step_7145 P x f
  have s2 : aux_sym_6129 (w.A.auxDef_6224 P x) aux_sym_6520 ≤ A * aux_sym_6129 C aux_sym_6520 + δ := h_step_40482 E h_step_50981 h_step_42209
  have aux_sym_8794 : dist C aux_sym_7489 ≤ N * sc.e := by
    have h1 := aux_sym_10207.AuxNs4150.dist_sum_le_of_finset_lem_3 Finset.univ
      (fun α => w.aux_decl_194 P sc.n (s α) (E α)) (fun α => w.A.auxDef_6224 P ((J α).Y (B α)))
    have h2 : ∑ α ∈ Finset.univ, dist (w.aux_decl_194 P sc.n (s α) (E α)) (w.A.auxDef_6224 P ((J α).Y (B α))) ≤
        ∑ _α ∈ Finset.univ, sc.e := Finset.sum_le_sum fun α hα => by
      rw [dist_comm]
      exact h_step_43576 α hα (E α) ⟨of_zmod_lem_169 h_step_50981 α, h_step_42209 α⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_11421] at h2
    linarith only [h1, h2]
  have h_step_26370 : dist aux_sym_7489 (w.A.auxDef_6224 P pop) ≤ 20 * N * sc.e + sc.e / 4 := by
    rw [dist_comm]; exact hPc
  have h_step_21744 : dist C (w.A.auxDef_6224 P pop) ≤ 22 * (N * sc.e) := by
    refine (dist_triangle C aux_sym_7489 (w.A.auxDef_6224 P pop)).trans ((add_le_add aux_sym_8794 h_step_26370).trans ?_)
    linarith only [h_step_47568, he]
  have aux_sym_7098 : aux_sym_6129 C aux_sym_6520 ≤ aux_sym_6129 (w.A.auxDef_6224 P pop) aux_sym_6520 + aux_sym_2804 aux_sym_6520 * dist C (w.A.auxDef_6224 P pop) := by
    have h1 := dist_le_lem_5 aux_sym_6520 C (w.A.auxDef_6224 P pop)
    rw [aux_sym_876 aux_sym_6520, aux_sym_876 aux_sym_6520] at h1
    exact sub_le_iff_le_add'.mp h1
  have hd := h_step_28935.2
  rw [h_step_20382] at hd
  have u1 : aux_sym_6129 (w.A.auxDef_6224 P pop) aux_sym_6520 ≤
      aux_sym_6129 (w.A.auxDef_6224 P y) aux_sym_6520 + aux_sym_2804 aux_sym_6520 * dist (w.A.auxDef_6224 P pop) (w.A.auxDef_6224 P y) := by
    have h1 := dist_le_lem_5 aux_sym_6520 (w.A.auxDef_6224 P pop) (w.A.auxDef_6224 P y)
    rw [aux_sym_876 aux_sym_6520, aux_sym_876 aux_sym_6520] at h1
    exact sub_le_iff_le_add'.mp h1
  have aux_sym_8753 : aux_sym_6129 (w.A.auxDef_6224 P y) aux_sym_6520 ≤
      aux_sym_6129 (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P z) + aux_sym_2804 (w.A.auxDef_6224 P y) * dist aux_sym_6520 (w.A.auxDef_6224 P z) := by
    have h1 := dist_le_lem_5 (w.A.auxDef_6224 P y) aux_sym_6520 (w.A.auxDef_6224 P z)
    exact sub_le_iff_le_add'.mp h1
  have aux_sym_10939 : aux_sym_6129 (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P z) ≤ aux_sym_6129 y z + sc.e / 2 := by
    have h1 := dist_lem y z
    have h2 := dist_lem (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P z)
    rw [aux_sym_279.aux_eq_lem_7953, aux_sym_279.aux_eq_lem_7953] at h2
    linarith only [h1, h2, hd]
  have u4 : aux_sym_6129 y z ≤ aux_sym_6129 pop z + aux_sym_2804 z * dist y pop := by
    have h1 := dist_le_lem_5 z y pop
    rw [aux_sym_876 z, aux_sym_876 z] at h1
    exact sub_le_iff_le_add'.mp h1
  have h_step_45198 : aux_sym_6129 pop z ≤ aux_sym_6129 pop f + aux_sym_2804 pop * dist z f := by
    have h1 := dist_le_lem_5 pop z f
    exact sub_le_iff_le_add'.mp h1
  have h_step_38920 : (N : ℝ) ≤ N * sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_step_13439 : (N : ℝ) * sc.e ≤ N / 100 := by
    have := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ N)
    linarith only [this]
  have aux_sym_3785 : dist y pop ≤ 21 * (N * sc.e) := by rw [h_step_39298] at hy; exact hy.trans (by linarith only [h_step_47568, he])
  have hε2 : dist z f ≤ 2 * sc.e := by rw [h_step_39298] at hz; exact hz.trans (by linarith only [he])
  have hb1 : dist (w.A.auxDef_6224 P pop) (w.A.auxDef_6224 P y) ≤ 21 * (N * sc.e) := by
    rw [dist_comm]; exact (w.dist_le_lem_162 P y pop).trans aux_sym_3785
  have hb2 : dist aux_sym_6520 (w.A.auxDef_6224 P z) ≤ 2 * sc.e := by
    rw [← hrf]; exact (w.dist_le_lem_162 P f z).trans (by rw [dist_comm]; exact hε2)
  have h_step_37459 : aux_sym_2804 pop ≤ 2 * N * sc.T := by
    have : 2 * (N : ℝ) * √sc.T ≤ 2 * N * sc.T := mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith only [this, h_step_36496]
  have hny : aux_sym_2804 (w.A.auxDef_6224 P y) ≤ 3 * N * sc.T := by
    rw [aux_sym_279.aux_eq_lem_7953]
    have h1 := dist_triangle y pop 0
    have h2 : aux_sym_2804 y = dist y 0 := rfl
    have h3 : aux_sym_2804 pop = dist pop 0 := rfl
    linarith only [h1, h2, h3, h_step_37459, aux_sym_3785, h_step_13439, h_step_38920, hN1]
  have hnz : aux_sym_2804 z ≤ 2 * sc.T := by
    have h1 := dist_triangle z f 0
    have h2 : aux_sym_2804 z = dist z 0 := rfl
    have h3 : aux_sym_2804 f = dist f 0 := rfl
    linarith only [h1, h2, h3, aux_sym_6672, hε2, hsq, he1, hT]
  have h_step_4246 : aux_sym_2804 aux_sym_6520 ≤ sc.T := by rw [h_step_43878]; linarith only [aux_sym_6672, hsq]
  have aux_sym_4786 : 0 ≤ sc.T := by linarith only [hT]
  have aux_sym_918 : aux_sym_2804 aux_sym_6520 * dist C (w.A.auxDef_6224 P pop) ≤ 22 * (N * sc.e * sc.T) := by
    have := mul_le_mul h_step_4246 h_step_21744 dist_nonneg aux_sym_4786
    linarith only [this]
  have aux_sym_3199 : aux_sym_2804 aux_sym_6520 * dist (w.A.auxDef_6224 P pop) (w.A.auxDef_6224 P y) ≤ 21 * (N * sc.e * sc.T) := by
    have := mul_le_mul h_step_4246 hb1 dist_nonneg aux_sym_4786
    linarith only [this]
  have aux_sym_7320 : aux_sym_2804 (w.A.auxDef_6224 P y) * dist aux_sym_6520 (w.A.auxDef_6224 P z) ≤ 6 * (N * sc.e * sc.T) := by
    have := mul_le_mul hny hb2 dist_nonneg (by positivity)
    linarith only [this]
  have aux_sym_2948 : aux_sym_2804 z * dist y pop ≤ 42 * (N * sc.e * sc.T) := by
    have := mul_le_mul hnz aux_sym_3785 dist_nonneg (by positivity)
    linarith only [this]
  have aux_sym_2651 : aux_sym_2804 pop * dist z f ≤ 4 * (N * sc.e * sc.T) := by
    have := mul_le_mul h_step_37459 hε2 dist_nonneg (by positivity)
    linarith only [this]
  have aux_sym_9809 : sc.e / 2 ≤ N * sc.e * sc.T := by
    have : N * sc.e ≤ N * sc.e * sc.T := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith only [this, h_step_47568, he]
  have hchain : aux_sym_6129 C aux_sym_6520 ≤ aux_sym_6129 pop f + 100 * (N * sc.e * sc.T) := by
    have h0 : 0 ≤ N * sc.e * sc.T := by positivity
    linarith only [aux_sym_7098, u1, aux_sym_8753, aux_sym_10939, u4, h_step_45198, aux_sym_918, aux_sym_3199, aux_sym_7320, aux_sym_2948, aux_sym_2651, aux_sym_9809, h0]
  have hA' := mul_le_mul_of_nonneg_left hchain hA
  linarith only [s1, s2, hA']

end aux_sym_10207.AuxNs204.AuxNs4919
