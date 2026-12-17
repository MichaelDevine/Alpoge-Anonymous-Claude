module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs305.LogNs11

theorem aux_lem_33159 {M a c : ℕ} (hM : 1 ≤ M) (hc : 1000 * (a + 2) * M ≤ c) :
    (M + 1) * (21 * a + 132) ≤ c := by
  nlinarith [Nat.mul_le_mul_left a hM]

set_option maxHeartbeats 800000 in
theorem log_le_lem_835 {T β N R G' aux_sym_5292 AuxStruct50 B₁ B₂ aux_sym_9065 : ℝ} {c c₁ aux_sym_6769 k : ℕ}
    (hT : 2 ≤ T) (aux_sym_10160 : 1 ≤ aux_sym_9065) (h_step_45000 : aux_sym_9065 ^ 10 ≤ T) (hβ : T ^ c ≤ β) (hR : 1 ≤ R) (h_step_28626 : R ^ c ≤ β)
    (hN1 : 1 ≤ N) (hN : N ≤ (T ^ 20) ^ c₁ + 1) (h_step_41258 : 1 ≤ G') (hG' : Real.log (β * G') ≤ T ^ 20)
    (h_step_43568 : aux_sym_6769 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) (hc : 1000 * (aux_sym_6769 + 2) * (k + 2) * (c₁ + 2) ≤ c) (hc₁ : 100 ≤ c₁)
    (h_step_47988 : 0 ≤ B₁) (hB₁ : B₁ ≤ (N * T ^ k) ^ (c₁ + 2)) (h_step_11226 : 0 ≤ B₂) (hB₂ : B₂ ≤ (N * T ^ k) ^ (c₁ + 2))
    (h_step_49307 : 1 ≤ aux_sym_5292) (hRs : aux_sym_5292 ≤ (N * R * T ^ 20) ^ aux_sym_6769 + (T ^ k) ^ (c₁ + 110)) (h_step_27672 : 0 ≤ AuxStruct50)
    (hBs : AuxStruct50 ≤ N * G' + (N * R * T ^ 20) ^ aux_sym_6769 + β * (T ^ k) ^ c₁) :
    2 * (N * R * T ^ 20 * Real.log (β * G')) ^ aux_sym_6769 + 2 * B₁ + B₂ +
        100 * aux_sym_9065 * aux_sym_5292 * Real.log (100 * aux_sym_5292 / ((T ^ k) ^ 20)⁻¹) +
        100 * aux_sym_9065 ^ 3 * (22 * aux_sym_5292 + 56) * Real.log (100 * aux_sym_9065 * (22 * aux_sym_5292 + 56) *
          (2 * AuxStruct50 + 2 * B₁ + 100 * aux_sym_9065 * aux_sym_5292 * Real.log (100 * aux_sym_5292 / ((T ^ k) ^ 20)⁻¹) + B₂ + 3) / ((T ^ k) ^ 20)⁻¹) ^ 2 ≤
      N * β := by
  simp only [div_inv_eq_mul]
  have aux_sym_9572 : (1:ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0:ℝ) ≤ T := by linarith
  have h_step_10953 : (1:ℝ) ≤ β := le_trans (one_le_pow₀ aux_sym_9572) hβ
  have h_step_45916 : (0:ℝ) ≤ β := by linarith
  have h_step_12408 : (0:ℝ) ≤ R := by linarith
  have aux_sym_6804 : (0:ℝ) ≤ N := by linarith
  have h_step_35407 : (0:ℝ) ≤ aux_sym_9065 := by linarith
  have h_step_22905 : (0:ℝ) ≤ aux_sym_5292 := by linarith
  have h_step_20820 : (0:ℝ) ≤ G' := by linarith
  obtain ⟨M0, aux_sym_7333⟩ : ∃ M0 : ℕ, M0 = (k + 2) * (c₁ + 2) := ⟨_, rfl⟩
  have h_step_50105 : k + 2 ≤ M0 := by rw [aux_sym_7333]; nlinarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = T ^ M0 * R := ⟨_, rfl⟩
  have h_step_9608 : 1 ≤ T ^ M0 := one_le_pow₀ aux_sym_9572
  have hg1 : 1 ≤ g := by rw [hg]; exact one_le_mul_of_one_le_of_one_le h_step_9608 hR
  have hg0 : 0 ≤ g := by linarith
  have h_step_7668 : ∀ j, j ≤ M0 → T ^ j ≤ g := fun j hj => by
    rw [hg]
    calc T ^ j ≤ T ^ M0 := pow_le_pow_right₀ aux_sym_9572 hj
      _ ≤ T ^ M0 * R := le_mul_of_one_le_right (by linarith) hR
  have h_step_4125 : R ≤ g := by rw [hg]; exact le_mul_of_one_le_left h_step_12408 h_step_9608
  have h_step_47130 : T ≤ g := by simpa using h_step_7668 1 (by omega)
  have h_step_8646 : (100:ℝ) ≤ g := by
    have h2 : (2:ℝ) ^ 7 ≤ T ^ 7 := pow_le_pow_left₀ (by norm_num) hT 7
    have := h_step_7668 7 (by omega)
    norm_num at h2; linarith
  have hgp : ∀ a b : ℕ, a ≤ b → g ^ a ≤ g ^ b := fun a b h => pow_le_pow_right₀ hg1 h
  have h_step_5376 : ∀ a : ℕ, 1 ≤ g ^ a := fun a => one_le_pow₀ hg1
  have hgn : ∀ n : ℕ, (n:ℝ) ≤ g ^ n := fun n => by
    have h1 := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) n
    have h2 : (2:ℝ) ^ n ≤ g ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    norm_num at h1; linarith
  have hN' : N ≤ T ^ (20 * c₁ + 1) := by
    have e1 : (T ^ 20) ^ c₁ = T ^ (20 * c₁) := by rw [← pow_mul]
    have e2 : T ^ (20 * c₁ + 1) = T ^ (20 * c₁) * T := pow_succ _ _
    have h1 : (1:ℝ) ≤ T ^ (20 * c₁) := one_le_pow₀ aux_sym_9572
    have h2 := mul_le_mul_of_nonneg_left hT (by linarith : (0:ℝ) ≤ T ^ (20 * c₁))
    rw [e2]; rw [e1] at hN; linarith
  have h_step_43032 : N ≤ g := hN'.trans (h_step_7668 _ (by omega))
  have h_step_44386 : T ^ 20 ≤ g := h_step_7668 20 (by omega)
  have aux_sym_1266 : 1 ≤ β * G' := one_le_mul_of_one_le_of_one_le h_step_10953 h_step_41258
  have h_step_14704 : 0 ≤ Real.log (β * G') := Real.log_nonneg aux_sym_1266
  have h_step_48459 : Real.log (β * G') ≤ g := hG'.trans h_step_44386
  have h_step_54862 : N * R * T ^ 20 ≤ g ^ 3 := by
    calc N * R * T ^ 20 ≤ g * g * g := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ 3 := by ring
  have hA : 2 * (N * R * T ^ 20 * Real.log (β * G')) ^ aux_sym_6769 ≤ g ^ (21 * aux_sym_6769 + 131) := by
    have h1 : N * R * T ^ 20 * Real.log (β * G') ≤ g ^ 4 := by
      calc N * R * T ^ 20 * Real.log (β * G') ≤ g ^ 3 * g := by
            gcongr
            all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
        _ = g ^ 4 := by ring
    have h2 : (N * R * T ^ 20 * Real.log (β * G')) ^ aux_sym_6769 ≤ g ^ (4 * aux_sym_6769) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 aux_sym_6769
    have h3 : g ^ (4 * aux_sym_6769 + 1) = g ^ (4 * aux_sym_6769) * g := pow_succ _ _
    have h4 := hgp (4 * aux_sym_6769 + 1) (21 * aux_sym_6769 + 131) (by omega)
    have h5 := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (pow_nonneg hg0 (4 * aux_sym_6769))
    linarith
  have aux_sym_8842 : 2 * B₁ + B₂ ≤ g ^ 3 := by
    have h_step_38920 : N * T ^ k ≤ (T ^ (k + 2)) ^ 2 := by
      calc N * T ^ k ≤ T ^ (20 * c₁ + 1) * T ^ k := mul_le_mul_of_nonneg_right hN' (by positivity)
        _ = T ^ (20 * c₁ + 1 + k) := (pow_add T (20 * c₁ + 1) k).symm
        _ ≤ T ^ ((k + 2) * 2) := pow_le_pow_right₀ aux_sym_9572 (by omega)
        _ = (T ^ (k + 2)) ^ 2 := by rw [pow_mul]
    have hP : (N * T ^ k) ^ (c₁ + 2) ≤ g ^ 2 := by
      calc (N * T ^ k) ^ (c₁ + 2) ≤ ((T ^ (k + 2)) ^ 2) ^ (c₁ + 2) :=
            pow_le_pow_left₀ (by positivity) h_step_38920 _
        _ = (T ^ M0) ^ 2 := by rw [aux_sym_7333]; ring
        _ ≤ g ^ 2 := pow_le_pow_left₀ (by positivity) (h_step_7668 M0 le_rfl) 2
    have h3 : g ^ 3 = g ^ 2 * g := pow_succ _ _
    have h5 := mul_le_mul_of_nonneg_left (by linarith : (3:ℝ) ≤ g) (pow_nonneg hg0 2)
    linarith
  have hB : 2 * B₁ + B₂ ≤ g ^ (21 * aux_sym_6769 + 131) := aux_sym_8842.trans (hgp _ _ (by omega))
  have h_step_9506 : (N * R * T ^ 20) ^ aux_sym_6769 ≤ g ^ (3 * aux_sym_6769) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h_step_54862 aux_sym_6769
  have h_step_30359 : aux_sym_5292 ≤ g ^ (3 * aux_sym_6769 + 4) := by
    have h2 : (T ^ k) ^ (c₁ + 110) ≤ g ^ 3 := by
      calc (T ^ k) ^ (c₁ + 110) = T ^ (k * (c₁ + 110)) := by rw [← pow_mul]
        _ ≤ T ^ (M0 * 3) := pow_le_pow_right₀ aux_sym_9572 (by rw [aux_sym_7333]; nlinarith [Nat.mul_le_mul_left k hc₁])
        _ = (T ^ M0) ^ 3 := by rw [pow_mul]
        _ ≤ g ^ 3 := pow_le_pow_left₀ (by positivity) (h_step_7668 M0 le_rfl) 3
    have h3 := hgp (3 * aux_sym_6769) (3 * aux_sym_6769 + 3) (by omega)
    have h4 := hgp 3 (3 * aux_sym_6769 + 3) (by omega)
    have h5 : g ^ (3 * aux_sym_6769 + 4) = g ^ (3 * aux_sym_6769 + 3) * g := pow_succ _ _
    have aux_sym_10106 := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (pow_nonneg hg0 (3 * aux_sym_6769 + 3))
    linarith
  have h_step_8255 : (T ^ k) ^ 20 ≤ g ^ 20 := pow_le_pow_left₀ (by positivity) (h_step_7668 k (by omega)) 20
  have h_step_19533 : (1:ℝ) ≤ (T ^ k) ^ 20 := one_le_pow₀ (one_le_pow₀ aux_sym_9572)
  have h_step_27852 : aux_sym_9065 ≤ g := (le_self_pow₀ aux_sym_10160 (by norm_num : (10:ℕ) ≠ 0)).trans (h_step_45000.trans h_step_47130)
  set aux_sym_8729 := 100 * aux_sym_5292 * (T ^ k) ^ 20 with hX1
  have h_step_37661 : 1 ≤ aux_sym_8729 := by
    rw [hX1]; exact one_le_mul_of_one_le_of_one_le (by linarith) h_step_19533
  have aux_sym_9303 : Real.log aux_sym_8729 ≤ g ^ (3 * aux_sym_6769 + 25) := by
    calc Real.log aux_sym_8729 ≤ aux_sym_8729 := Real.log_le_self (by linarith)
      _ ≤ g * g ^ (3 * aux_sym_6769 + 4) * g ^ 20 := by
          rw [hX1]; gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (3 * aux_sym_6769 + 25) := by ring
  have aux_sym_6765 : 0 ≤ Real.log aux_sym_8729 := Real.log_nonneg h_step_37661
  have aux_sym_9176 : 0 ≤ 100 * aux_sym_9065 * aux_sym_5292 * Real.log aux_sym_8729 := by positivity
  have hC : 100 * aux_sym_9065 * aux_sym_5292 * Real.log aux_sym_8729 ≤ g ^ (6 * aux_sym_6769 + 31) := by
    calc 100 * aux_sym_9065 * aux_sym_5292 * Real.log aux_sym_8729 ≤ g * g * g ^ (3 * aux_sym_6769 + 4) * g ^ (3 * aux_sym_6769 + 25) := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (6 * aux_sym_6769 + 31) := by ring
  have hC' : 100 * aux_sym_9065 * aux_sym_5292 * Real.log aux_sym_8729 ≤ g ^ (21 * aux_sym_6769 + 131) := hC.trans (hgp _ _ (by omega))
  have h_step_12305 : AuxStruct50 ≤ g * G' + g ^ (3 * aux_sym_6769) + β * g := by
    have h1 : (T ^ k) ^ c₁ ≤ g := by rw [← pow_mul]; exact h_step_7668 _ (by rw [aux_sym_7333]; nlinarith)
    linarith [mul_le_mul_of_nonneg_right h_step_43032 h_step_20820, mul_le_mul_of_nonneg_left h1 h_step_45916]
  set Z := β * G' with aux_sym_5944
  set w := g ^ (6 * aux_sym_6769 + 31) with hw
  have hw1 : 1 ≤ w := h_step_5376 _
  have h_step_41195 : g ≤ w := by simpa using hgp 1 (6 * aux_sym_6769 + 31) (by omega)
  have h_step_31996 : G' ≤ Z := by
    have := mul_le_mul_of_nonneg_right h_step_10953 h_step_20820; rw [one_mul] at this; rw [aux_sym_5944]; exact this
  have h_step_4118 : β ≤ Z := by rw [aux_sym_5944]; exact le_mul_of_one_le_right h_step_45916 h_step_41258
  set I := 2 * AuxStruct50 + 2 * B₁ + 100 * aux_sym_9065 * aux_sym_5292 * Real.log aux_sym_8729 + B₂ + 3 with hI
  have aux_sym_6526 : 3 ≤ I := by rw [hI]; linarith
  have hI' : I ≤ 11 * (w * Z) := by
    have e1 : g * G' ≤ w * Z := mul_le_mul h_step_41195 h_step_31996 h_step_20820 (by linarith)
    have e2 : β * g ≤ w * Z := by
      have := mul_le_mul h_step_4118 h_step_41195 hg0 (by linarith : 0 ≤ Z); linarith [mul_comm Z w]
    have aux_sym_7858 : g ^ (3 * aux_sym_6769) ≤ w := hgp _ _ (by omega)
    have aux_sym_755 : g ^ 3 ≤ w := hgp _ _ (by omega)
    have aux_sym_6595 : w ≤ w * Z := le_mul_of_one_le_right (by linarith) aux_sym_1266
    have aux_sym_8197 : 1 ≤ w * Z := one_le_mul_of_one_le_of_one_le hw1 aux_sym_1266
    rw [hI]; linarith
  set Y := 100 * aux_sym_9065 * (22 * aux_sym_5292 + 56) * I * (T ^ k) ^ 20 with hY
  have h_step_40752 : 1 ≤ Y := by
    rw [hY]
    have a1 : 1 ≤ 100 * aux_sym_9065 := by linarith
    have a2 : 1 ≤ 22 * aux_sym_5292 + 56 := by linarith
    have a3 : 1 ≤ I := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le a1 a2) a3) h_step_19533
  have h_step_5484 : Y ≤ g ^ (9 * aux_sym_6769 + 59) * Z := by
    have a1 : 100 * aux_sym_9065 ≤ g * g := mul_le_mul h_step_8646 h_step_27852 h_step_35407 hg0
    have a2 : 22 * aux_sym_5292 + 56 ≤ 78 * g ^ (3 * aux_sym_6769 + 4) := by linarith
    calc Y ≤ (g * g) * (78 * g ^ (3 * aux_sym_6769 + 4)) * (11 * (w * Z)) * g ^ 20 := by
          rw [hY]; gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = 858 * ((g * g) * g ^ (3 * aux_sym_6769 + 4) * w * g ^ 20 * Z) := by ring
      _ ≤ (g * g) * ((g * g) * g ^ (3 * aux_sym_6769 + 4) * w * g ^ 20 * Z) := by
          apply mul_le_mul_of_nonneg_right (by linarith [mul_le_mul h_step_8646 h_step_8646 (by norm_num) hg0] : (858:ℝ) ≤ g * g)
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (9 * aux_sym_6769 + 59) * Z := by rw [hw]; ring
  have h_step_8188 : Real.log Y ≤ g ^ (9 * aux_sym_6769 + 61) := by
    have hgl : Real.log g ≤ g := Real.log_le_self hg0
    have h_step_44838 : 0 ≤ Real.log g := Real.log_nonneg hg1
    have hn := hgn (9 * aux_sym_6769 + 59)
    calc Real.log Y ≤ Real.log (g ^ (9 * aux_sym_6769 + 59) * Z) := Real.log_le_log (by linarith) h_step_5484
      _ = ((9 * aux_sym_6769 + 59 : ℕ) : ℝ) * Real.log g + Real.log Z := by
          rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
      _ ≤ g ^ (9 * aux_sym_6769 + 59) * g + g := by
          gcongr
      _ ≤ g ^ (9 * aux_sym_6769 + 61) := by
          have e1 : g ^ (9 * aux_sym_6769 + 61) = g ^ (9 * aux_sym_6769 + 59) * g * g := by ring
          have u1 : g ≤ g ^ (9 * aux_sym_6769 + 59) * g := le_mul_of_one_le_left hg0 (h_step_5376 _)
          have aux_sym_8753 := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (by linarith : 0 ≤ g ^ (9 * aux_sym_6769 + 59) * g)
          linarith
  have h_step_39010 : 0 ≤ Real.log Y := Real.log_nonneg h_step_40752
  have hD : 100 * aux_sym_9065 ^ 3 * (22 * aux_sym_5292 + 56) * Real.log Y ^ 2 ≤ g ^ (21 * aux_sym_6769 + 131) := by
    have a1 : aux_sym_9065 ^ 3 ≤ g ^ 3 := pow_le_pow_left₀ h_step_35407 h_step_27852 3
    have a2 : 22 * aux_sym_5292 + 56 ≤ 78 * g ^ (3 * aux_sym_6769 + 4) := by linarith
    have a3 : Real.log Y ^ 2 ≤ (g ^ (9 * aux_sym_6769 + 61)) ^ 2 := pow_le_pow_left₀ h_step_39010 h_step_8188 2
    calc 100 * aux_sym_9065 ^ 3 * (22 * aux_sym_5292 + 56) * Real.log Y ^ 2
        ≤ g * g ^ 3 * (78 * g ^ (3 * aux_sym_6769 + 4)) * (g ^ (9 * aux_sym_6769 + 61)) ^ 2 := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = 78 * g ^ (21 * aux_sym_6769 + 130) := by ring
      _ ≤ g * g ^ (21 * aux_sym_6769 + 130) :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hg0 _)
      _ = g ^ (21 * aux_sym_6769 + 131) := by ring
  have hc0 : c ≠ 0 := by
    intro h; rw [h] at hc
    have : 0 < 1000 * (aux_sym_6769 + 2) * (k + 2) * (c₁ + 2) := by positivity
    omega
  have h_step_17304 : 1 ≤ M0 := by omega
  have aux_sym_4200 : (M0 + 1) * (21 * aux_sym_6769 + 132) ≤ c := by
    have e : 1000 * (aux_sym_6769 + 2) * (k + 2) * (c₁ + 2) = 1000 * (aux_sym_6769 + 2) * M0 := by rw [aux_sym_7333]; ring
    rw [e] at hc
    exact aux_lem_33159 h_step_17304 hc
  have hfin : g ^ (21 * aux_sym_6769 + 132) ≤ β := by
    have h : (g ^ (21 * aux_sym_6769 + 132)) ^ c ≤ β ^ c := by
      calc (g ^ (21 * aux_sym_6769 + 132)) ^ c
          = (T ^ c) ^ (M0 * (21 * aux_sym_6769 + 132)) * (R ^ c) ^ (21 * aux_sym_6769 + 132) := by rw [hg]; ring
        _ ≤ β ^ (M0 * (21 * aux_sym_6769 + 132)) * β ^ (21 * aux_sym_6769 + 132) := by
          gcongr
        _ = β ^ ((M0 + 1) * (21 * aux_sym_6769 + 132)) := by ring
        _ ≤ β ^ c := pow_le_pow_right₀ h_step_10953 aux_sym_4200
    exact (pow_le_pow_iff_left₀ (by positivity) h_step_45916 hc0).1 h
  have h4 : 4 * g ^ (21 * aux_sym_6769 + 131) ≤ g ^ (21 * aux_sym_6769 + 132) := by
    have e : g ^ (21 * aux_sym_6769 + 132) = g ^ (21 * aux_sym_6769 + 131) * g := pow_succ _ _
    have := mul_le_mul_of_nonneg_left (by linarith : (4:ℝ) ≤ g) (pow_nonneg hg0 (21 * aux_sym_6769 + 131))
    linarith
  have h_step_11470 : β ≤ N * β := le_mul_of_one_le_left h_step_45916 hN1
  linarith

end aux_sym_9833.Field.AuxNs305.LogNs11
