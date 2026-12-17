module
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDist40
public import Proofs.Metric.DistNnrealFinset13
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.Metric.DistNnrealFinsetEq11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_1917

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem card_of_log_nnreal_lem_9 {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (q α) (st α)) {S K : ℝ}
    (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ sc.ω.Λ) (hK0 : 0 ≤ K)
    (hRS : (Fintype.card σ : ℝ) * (sc.G + 1) ≤ S) (hBS : (Fintype.card σ : ℝ) * (sc.G + K) ≤ S)
    (hK : 10 ^ 4 * ((Fintype.card σ : ℝ) * (sc.G + 1) + 1) * Real.log S ≤ K) :
    AuxNs243 (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (Fintype.card σ * (sc.G + 1))
      (Fintype.card σ * (sc.G + K)) (Fintype.card σ * (sc.e + 1 / S)) := by
  intro X hX
  have h_step_6166 : ∀ α, AuxNs2909 fun o => X o α := aux_sym_9833.of_zmod_lem_169 (X := fun α o => X o α) hX
  have hS0 : 0 < S := by linarith
  have h_step_41509 : 0 ≤ sc.G := by linarith [sc.aux_sym_5686, sc.aux_sym_10381]
  have he0 : 0 ≤ sc.e := sc.aux_sym_1729.le
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hinv : ∀ n : ℝ, 0 ≤ n → n / S ≤ n := fun n hn => div_le_self hn (by linarith)
  let N := Fintype.card σ
  let rel : w.A.M.F → ℕ → Prop := fun x n => (n = 0 → x = 0) ∧ (1 ≤ n → n ≤ N →
    w.aux_sym_49 x (n * sc.G + ((n : ℝ) - 1) / S) (n * sc.G + ((n : ℝ) - 1) * K) (n * sc.e + ((n : ℝ) - 1) / S))
  have hbase : rel 0 0 := ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩
  have aux_sym_5024 : ∀ (x : w.A.M.F) (a : ℕ) (y : w.A.M.F) (b : ℕ), rel x a → rel y b → rel (box x y) (a + b) := by
    intro x a y b hx hy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    refine ⟨fun hab => ?_, fun h1 hN => ?_⟩
    · rw [hx0 (by omega), hy0 (by omega), aux_sym_3680]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [hx0 rfl, aux_sym_3680]
      simpa using hy1 (by omega) (by omega)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rw [hy0 rfl, aux_sym_4274]
      simpa using hx1 ha (by omega)
    have hxa := hx1 ha (by omega)
    have hyb := hy1 hb (by omega)
    have aux_sym_4153 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have h_step_5100 : (a : ℝ) + b ≤ N := by exact_mod_cast hN
    have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hra := hinv ((a : ℝ) - 1) (by linarith)
    have aux_sym_9763 := hinv ((b : ℝ) - 1) (by linarith)
    have h_step_51060 : 0 ≤ ((a : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have h_step_46674 : 0 ≤ ((b : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have h_step_30107 : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S ≤ S := by nlinarith
    have hRb : (b : ℝ) * sc.G + ((b : ℝ) - 1) / S ≤ S := by nlinarith
    have h_step_37978 : (a : ℝ) * sc.G + ((a : ℝ) - 1) * K ≤ S := by nlinarith
    have h_step_16121 : (b : ℝ) * sc.G + ((b : ℝ) - 1) * K ≤ S := by nlinarith
    have hA := aux_sym_10207.aux_sym_5838.AuxNs4733.log_lem_25 (w := w) sc.ω hS h_step_30107 hRb h_step_37978 h_step_16121 hΛ hxa hyb
    refine aux_sym_9833.AuxNs1686.aux_sym_49.mono _ hA (le_of_eq ?_) ?_ (le_of_eq ?_)
    · push_cast; ring
    · have hsum : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1 ≤
          (N : ℝ) * (sc.G + 1) + 1 := by nlinarith
      have h_step_48209 : 10 ^ 4 * ((a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1) *
          Real.log S ≤ K := le_trans (by gcongr) hK
      push_cast
      nlinarith
    · push_cast; ring
  have hrel := sum_mem_of_finset_lem_15 (r := rel) hbase aux_sym_5024 (s := Finset.univ) (u := fun α => (J α).Y fun o => X o α)
    (c := fun _ => 1) (fun α _ => ⟨by simp, fun _ _ => by
      have := (J α).toAuxStruct96.approx _ (h_step_6166 α)
      simpa using this⟩)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrel
  show w.aux_sym_49 (aux_sym_4518 Finset.univ fun α => (J α).Y fun o => X o α) _ _ _
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hrel.1 hN]
    have hN' : (Fintype.card σ : ℝ) = 0 := by exact_mod_cast hN
    rw [hN']
    exact ⟨0, by simpa using IsRat.aux_sym_256 w.aux_sym_8186, by simp⟩
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hr := hinv ((N : ℝ) - 1) (by linarith)
    refine aux_sym_9833.AuxNs1686.aux_sym_49.mono _ (hrel.2 hN le_rfl) ?_ ?_ ?_
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) / S ≤ N * (sc.G + 1)
      nlinarith
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) * K ≤ N * (sc.G + K)
      nlinarith
    · show (N : ℝ) * sc.e + ((N : ℝ) - 1) / S ≤ N * (sc.e + 1 / S)
      have : ((N : ℝ) - 1) / S ≤ N * (1 / S) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hS0.le
      linarith

theorem aux_le_lem_6696 {T G h : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (h_step_6216 : T ^ 4000 ≤ h)
    (hG : (h * T) ^ 4000 ≤ G) : (10 : ℝ) ^ 9 ≤ T ∧ T ^ 2 ≤ h ∧ T ≤ h ∧ 10 ^ 6 * T ^ 3 ≤ G := by
  have h_step_5649 : (10 : ℝ) ^ 9 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  clear hT
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (by norm_num) h_step_5649
  have aux_sym_4786 : (0 : ℝ) < T := by linarith only [aux_sym_9572]
  refine ⟨h_step_5649, le_trans (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) h_step_6216,
    le_trans (le_self_pow₀ aux_sym_9572 (by norm_num)) h_step_6216, ?_⟩
  have h1 : T ^ 10 ≤ h * T :=
    calc T ^ 10 ≤ T ^ 4000 * T := by rw [← pow_succ]; exact pow_le_pow_right₀ aux_sym_9572 (by norm_num)
      _ ≤ h * T := mul_le_mul_of_nonneg_right h_step_6216 aux_sym_4786.le
  have h2 : (1 : ℝ) ≤ h * T := le_trans (one_le_pow₀ aux_sym_9572) h1
  have h_step_46964 : T ^ 10 ≤ G := le_trans h1 (le_trans (le_self_pow₀ h2 (by norm_num)) hG)
  have h7 : (10 : ℝ) ^ 6 ≤ T ^ 7 :=
    le_trans (by norm_num) (le_trans h_step_5649 (le_self_pow₀ aux_sym_9572 (by norm_num)))
  calc 10 ^ 6 * T ^ 3 ≤ T ^ 7 * T ^ 3 := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = T ^ 10 := by ring
    _ ≤ G := h_step_46964

theorem aux_le_lem_702 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    0 ≤ T ^ (1 / 1000 : ℝ) ∧ T ^ (1 / 100 : ℝ) = (T ^ (1 / 1000 : ℝ)) ^ 10 ∧ T ^ (1 / 1000 : ℝ) ≤ T ∧
      2 * (T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤ (T ^ (1 / 1000 : ℝ)) ^ 10 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have aux_sym_4786 : (0 : ℝ) < T := by linarith only [aux_sym_9572]
  have hu0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
  have hu2 : (2 : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have aux_sym_5406 : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
    have h1 : (T ^ (1 / 1000 : ℝ)) ^ 1000 < (2 : ℝ) ^ 1000 := pow_lt_pow_left₀ hlt hu0 (by norm_num)
    have h2 : (2 : ℝ) ^ 1000 ≤ 10 ^ 5000 :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 1000)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h3 : T < 2 ^ 1000 := aux_sym_5406 ▸ h1
    exact absurd (h2.trans hT) (not_le.mpr h3)
  refine ⟨hu0, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  · calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = T := Real.rpow_one _
  · set u := T ^ (1 / 1000 : ℝ)
    have h_step_21241 : (2 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) hu2 8
    have h_step_42554 : u ^ 10 = (u * u) * u ^ 8 := by ring
    have h0 : 0 ≤ u * u := mul_nonneg hu0 hu0
    rw [h_step_42554]
    nlinarith only [h_step_21241, h0]


theorem aux_le_lem_8993 {T G M ρ L : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (h_step_41943 : T ≤ G) (aux_sym_7333 : 0 ≤ M) (h_step_26114 : M ≤ T) (h_step_36804 : 1 ≤ ρ) (h_step_17569 : ρ ≤ T) (h_step_14704 : 0 ≤ L)
    (hL : L ≤ 3 * G) :
    M * (G + 1) ≤ G ^ 2 ∧ M * (G + 1) ≤ G ^ 3 ∧
    ρ * (M * (G + 1)) + 20 * (ρ + 1) * T * (1 + L) + ρ + 3 ≤ G ^ 2 ∧
    M * (G + 1) + 40 * T * (1 + L) + 4 ≤ G ^ 2 ∧ 20 * T * (1 + L) + 1 ≤ G ^ 2 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ G := by linarith
  have h_step_41509 : (0 : ℝ) < G := by linarith
  have aux_sym_9278 : T ≤ T ^ 3 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_23329 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have aux_sym_10464 : T ≤ T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_11767 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have h_step_55436 : 163 * T ^ 2 ≤ G := by linarith
  have h_step_56194 : 2 * T ≤ G := by linarith
  have h_step_35702 : G ≤ G ^ 2 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have h_step_30173 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have h_step_12230 : T ≤ T * G := le_mul_of_one_le_right aux_sym_4786.le aux_sym_4939
  have h_step_1695 : M * (G + 1) ≤ 2 * T * G := by
    have := mul_le_mul_of_nonneg_right h_step_26114 (show (0 : ℝ) ≤ G + 1 by linarith)
    linarith
  have hM2 : M * (G + 1) ≤ G ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_step_56194 h_step_41509.le
    linarith
  have aux_sym_6438 : 163 * T ^ 2 * G ≤ G ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_step_55436 h_step_41509.le
    linarith
  have aux_sym_6135 : T * G ≤ T ^ 2 * G := mul_le_mul_of_nonneg_right aux_sym_10464 h_step_41509.le
  have h_step_157 : T ≤ T * G := le_mul_of_one_le_right aux_sym_4786.le aux_sym_4939
  have a3 : 4 * T ≤ T ^ 2 * G := by
    have : 4 ≤ T := by linarith
    have h4 := mul_le_mul_of_nonneg_right this aux_sym_4786.le
    have h5 : T * T = T ^ 2 := by ring
    have aux_sym_10106 : T ^ 2 ≤ T ^ 2 * G := le_mul_of_one_le_right (by positivity) aux_sym_4939
    linarith
  refine ⟨hM2, hM2.trans h_step_30173, ?_, ?_, ?_⟩
  · have a1 : ρ * (M * (G + 1)) ≤ T * (2 * T * G) :=
      mul_le_mul h_step_17569 h_step_1695 (by positivity) aux_sym_4786.le
    have a2 : 20 * (ρ + 1) * T * (1 + L) ≤ 20 * (2 * T) * T * (4 * G) := by
      apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
      apply mul_le_mul_of_nonneg_right _ aux_sym_4786.le
      linarith
    have e1 : T * (2 * T * G) = 2 * (T ^ 2 * G) := by ring
    have e2 : 20 * (2 * T) * T * (4 * G) = 160 * (T ^ 2 * G) := by ring
    linarith
  · have a2 : 40 * T * (1 + L) ≤ 40 * T * (4 * G) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : 40 * T * (4 * G) = 160 * (T * G) := by ring
    linarith
  · have a2 : 20 * T * (1 + L) ≤ 20 * T * (4 * G) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : 20 * T * (4 * G) = 80 * (T * G) := by ring
    linarith

theorem log_le_lem_154 {T G M ρ K : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (h_step_41943 : T ≤ G) (aux_sym_7333 : 0 ≤ M) (h_step_26114 : M ≤ T) (h_step_36804 : 1 ≤ ρ) (h_step_17569 : ρ ≤ T)
    (hK : K = 10 ^ 4 * (M * (G + 1) + 1) * Real.log (G ^ 3)) :
    0 ≤ K ∧ M * (G + K) ≤ G ^ 3 ∧
    ρ * (M * (G + K)) + (ρ + 3) * (G ^ 2) ^ 6 * Real.log (G ^ 20) ≤ G ^ 20 / 10 ^ 9 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ G := by linarith
  have h_step_41509 : (0 : ℝ) < G := by linarith
  have aux_sym_9278 : T ≤ T ^ 3 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_23329 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have aux_sym_10464 : T ≤ T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_11767 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have h_step_55436 : 163 * T ^ 2 ≤ G := by linarith
  have h_step_56194 : 2 * T ≤ G := by linarith
  have h_step_35702 : G ≤ G ^ 2 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have h_step_30173 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have h_step_46111 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos h_step_41509).trans (by linarith)
  have h_step_52386 : Real.log (G ^ 3) ≤ 3 * G := by rw [Real.log_pow]; push_cast; linarith
  have h_step_10075 : 0 ≤ Real.log (G ^ 3) := Real.log_nonneg (one_le_pow₀ aux_sym_4939)
  have h_step_157 : T ≤ T * G := le_mul_of_one_le_right aux_sym_4786.le aux_sym_4939
  have h_step_1695 : M * (G + 1) ≤ 2 * T * G := by
    have := mul_le_mul_of_nonneg_right h_step_26114 (show (0 : ℝ) ≤ G + 1 by linarith)
    linarith
  have hK0 : 0 ≤ K := by
    rw [hK]; exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) h_step_10075
  have h_step_10229 : K ≤ 9 * 10 ^ 4 * T * G ^ 2 := by
    have h1 : M * (G + 1) + 1 ≤ 3 * T * G := by linarith
    rw [hK]
    calc 10 ^ 4 * (M * (G + 1) + 1) * Real.log (G ^ 3) ≤ 10 ^ 4 * (3 * T * G) * (3 * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h_step_52386 h_step_10075 (by positivity)
      _ = 9 * 10 ^ 4 * T * G ^ 2 := by ring
  have h_step_37269 : T * G ≤ T ^ 2 * G ^ 2 := by
    have := mul_le_mul aux_sym_10464 h_step_35702 (by positivity) (by positivity)
    have e : T ^ 2 * G ^ 2 = T ^ 2 * G ^ 2 := rfl
    linarith
  have h_step_23835 : M * (G + K) ≤ 10 ^ 5 * T ^ 2 * G ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h_step_26114 (show (0 : ℝ) ≤ G + K by linarith)
    have h2 : T * K ≤ T * (9 * 10 ^ 4 * T * G ^ 2) := mul_le_mul_of_nonneg_left h_step_10229 aux_sym_4786.le
    have e1 : T * (G + K) = T * G + T * K := by ring
    have e2 : T * (9 * 10 ^ 4 * T * G ^ 2) = 9 * 10 ^ 4 * (T ^ 2 * G ^ 2) := by ring
    have aux_sym_7858 : 10 ^ 5 * T ^ 2 * G ^ 2 = 10 ^ 5 * (T ^ 2 * G ^ 2) := by ring
    linarith
  have h_step_37125 : 10 ^ 5 * T ^ 2 ≤ G := by linarith
  refine ⟨hK0, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right h_step_37125 (show (0 : ℝ) ≤ G ^ 2 by positivity)
    have h3 : G * G ^ 2 = G ^ 3 := by ring
    linarith
  · have aux_sym_8407 : ρ * (M * (G + K)) ≤ G ^ 3 := by
      have h1 := mul_le_mul h_step_17569 h_step_23835 (by positivity) aux_sym_4786.le
      have h2 := mul_le_mul_of_nonneg_right h_step_11767 (show (0 : ℝ) ≤ G ^ 2 by positivity)
      have h3 : T * (10 ^ 5 * T ^ 2 * G ^ 2) = 10 ^ 5 * T ^ 3 * G ^ 2 := by ring
      have h4 : G * G ^ 2 = G ^ 3 := by ring
      linarith
    have h_step_27933 : Real.log (G ^ 20) ≤ 20 * G := by rw [Real.log_pow]; push_cast; linarith
    have h_step_41173 : 0 ≤ Real.log (G ^ 20) := Real.log_nonneg (one_le_pow₀ aux_sym_4939)
    have aux_sym_6691 : (ρ + 3) * (G ^ 2) ^ 6 * Real.log (G ^ 20) ≤ (4 * G) * G ^ 12 * (20 * G) := by
      rw [← pow_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h_step_27933 h_step_41173
        (by positivity)
    have aux_sym_5404 : (4 * G) * G ^ 12 * (20 * G) = 80 * G ^ 14 := by ring
    have aux_sym_9087 : G ^ 3 ≤ G ^ 14 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    have aux_sym_7089 : 81 * 10 ^ 9 ≤ G ^ 6 := by
      have h_step_8262 : (10 : ℝ) ^ 15 ≤ G := by linarith
      have := le_self_pow₀ aux_sym_4939 (show 6 ≠ 0 by norm_num)
      linarith
    have aux_sym_4226 : 81 * 10 ^ 9 * G ^ 14 ≤ G ^ 20 := by
      have h_step_41701 : G ^ 20 = G ^ 6 * G ^ 14 := by ring
      rw [h_step_41701]
      exact mul_le_mul_of_nonneg_right aux_sym_7089 (by positivity)
    rw [le_div_iff₀ (by norm_num)]
    linarith

theorem aux_le_lem_9022 {T G M e : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (h_step_41943 : T ≤ G) (h_step_26114 : M ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ 2)⁻¹) :
    M * (e + 1 / G ^ 3) + 6 * (1 / G ^ 2) ≤ 3 * (1 / T) ∧ 3 * (1 / G ^ 2) ≤ 3 * (1 / T) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ G := by linarith
  have h_step_41509 : (0 : ℝ) < G := by linarith
  have aux_sym_9278 : T ≤ T ^ 3 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_23329 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have aux_sym_10464 : T ≤ T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_11767 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have h_step_55436 : 163 * T ^ 2 ≤ G := by linarith
  have h_step_56194 : 2 * T ≤ G := by linarith
  have h_step_35702 : G ≤ G ^ 2 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have h_step_30173 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have d1 : M * e ≤ 1 / T := by
    have h2 : T * (T ^ 2)⁻¹ = 1 / T := by field_simp
    calc M * e ≤ T * e := mul_le_mul_of_nonneg_right h_step_26114 he0
      _ ≤ T * (T ^ 2)⁻¹ := mul_le_mul_of_nonneg_left he aux_sym_4786.le
      _ = 1 / T := h2
  have d2 : M * (1 / G ^ 3) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) aux_sym_4786]
    have h1 := mul_le_mul_of_nonneg_right h_step_26114 aux_sym_4786.le
    have h2 : T * T = T ^ 2 := by ring
    have h3 : G ≤ G ^ 3 := le_self_pow₀ aux_sym_4939 (by norm_num)
    linarith
  have d3 : 6 * (1 / G ^ 2) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) aux_sym_4786]
    linarith
  have aux_sym_5663 : 1 / G ^ 2 ≤ 1 / T := one_div_le_one_div_of_le aux_sym_4786 (h_step_41943.trans h_step_35702)
  have e1 : M * (e + 1 / G ^ 3) = M * e + M * (1 / G ^ 3) := by ring
  constructor <;> linarith

end aux_sym_10207.aux_sym_1917
