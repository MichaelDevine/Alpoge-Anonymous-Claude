import Mathlib
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.G.AuxNs6778

noncomputable section

def aux_sym_2730 (A : ℝ) (B m : ℕ) : ℝ := 1024 * A * (6 * (m : ℝ)) ^ (B + 4) + 1

theorem aux_le_lem_10401 (A : ℝ) (hA : 0 ≤ A) (B m : ℕ) : 0 ≤ aux_sym_2730 A B m := by
  unfold aux_sym_2730
  positivity

theorem aux_le_lem_4556 (A : ℝ) (hA : 0 ≤ A) (B m d : ℕ) (hd : 1 ≤ d) :
    (aux_sym_8266.aux_sym_2312 A B (m * d) : ℝ) ≤ aux_sym_2730 A B m * (d : ℝ) ^ (B + 4) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_step_13365 : (1 : ℝ) ≤ (d : ℝ) ^ (B + 4) := one_le_pow₀ hD
  have h0 : 0 ≤ 1024 * A * (6 * ((m * d : ℕ) : ℝ)) ^ (B + 4) := by positivity
  have h1 := (Nat.ceil_lt_add_one h0).le
  have h2 : 1024 * A * (6 * ((m * d : ℕ) : ℝ)) ^ (B + 4) =
      1024 * A * (6 * (m : ℝ)) ^ (B + 4) * (d : ℝ) ^ (B + 4) := by
    push_cast
    ring
  unfold aux_sym_8266.aux_sym_2312 aux_sym_2730
  rw [h2] at h1 ⊢
  rw [add_mul, one_mul]
  linarith

def aux_sym_10288 (B : ℕ) : ℕ := (B + 4) * (aux_sym_8266.aux_sym_5336 + 2) * 360

def aux_sym_173 (A : ℝ) (B : ℕ) : ℝ := 6 * aux_sym_8266.auxDef_1228 ^ 2 * (360 * aux_sym_2730 A B 6 ^ (aux_sym_8266.aux_sym_5336 + 2)) ^ 360

def aux_decl_363 (A : ℝ) (B : ℕ) (C : ℝ) : ℝ := (576 * aux_sym_2730 A B 72 ^ aux_sym_8266.aux_sym_5336 + C) ^ 4

theorem aux_le_lem_2792 (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (k : ℕ) (c : ℝ) :
    6 * c ^ 2 * (360 * (aux_sym_8266.aux_sym_2312 A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
      6 * c ^ 2 * (360 * aux_sym_2730 A B 6 ^ (k + 2)) ^ 360 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
  have hk := aux_le_lem_4556 A hA B 6 d hd
  have hK0 : (0 : ℝ) ≤ (aux_sym_8266.aux_sym_2312 A B (6 * d) : ℝ) := Nat.cast_nonneg _
  have h_step_3248 := aux_le_lem_10401 A hA B 6
  have s1 : (aux_sym_8266.aux_sym_2312 A B (6 * d) : ℝ) ^ (k + 2) ≤
      aux_sym_2730 A B 6 ^ (k + 2) * (d : ℝ) ^ ((B + 4) * (k + 2)) := by
    calc (aux_sym_8266.aux_sym_2312 A B (6 * d) : ℝ) ^ (k + 2) ≤ (aux_sym_2730 A B 6 * (d : ℝ) ^ (B + 4)) ^ (k + 2) :=
          pow_le_pow_left₀ hK0 hk _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have s2 : (360 * (aux_sym_8266.aux_sym_2312 A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
      (360 * aux_sym_2730 A B 6 ^ (k + 2)) ^ 360 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
    calc (360 * (aux_sym_8266.aux_sym_2312 A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
          (360 * (aux_sym_2730 A B 6 ^ (k + 2) * (d : ℝ) ^ ((B + 4) * (k + 2)))) ^ 360 := by
          apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hK0 _))
          linarith
      _ = _ := by rw [← mul_assoc, mul_pow, ← pow_mul]
  have aux_sym_10106 : (0 : ℝ) ≤ 6 * c ^ 2 := by positivity
  calc 6 * c ^ 2 * (360 * (aux_sym_8266.aux_sym_2312 A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
        6 * c ^ 2 * ((360 * aux_sym_2730 A B 6 ^ (k + 2)) ^ 360 *
          (d : ℝ) ^ ((B + 4) * (k + 2) * 360)) := mul_le_mul_of_nonneg_left s2 aux_sym_10106
    _ = _ := (mul_assoc _ _ _).symm

theorem aux_le_lem_2717 (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) :
    aux_sym_8729 A B d ≤ aux_sym_173 A B * (d : ℝ) ^ aux_sym_10288 B := by
  unfold aux_sym_8729 aux_sym_173 aux_sym_10288
  have e : (2 * aux_sym_8266.auxDef_8749) = ((360 : ℕ) : ℝ) := by norm_num [aux_sym_8266.auxDef_8749]
  rw [e, Real.rpow_natCast]
  have e2 : ((360 : ℕ) : ℝ) = 360 := by norm_num
  rw [e2]
  exact aux_le_lem_2792 A hA B d hd aux_sym_8266.aux_sym_5336 aux_sym_8266.auxDef_1228

theorem aux_le_lem_4782 (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    (8 * (72 * (d : ℝ)) * (aux_sym_8266.aux_sym_2312 A B (72 * d) : ℝ) ^ k + C) ^ 4 ≤
      (576 * aux_sym_2730 A B 72 ^ k + C) ^ 4 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk := aux_le_lem_4556 A hA B 72 d hd
  have hK0 : (0 : ℝ) ≤ (aux_sym_8266.aux_sym_2312 A B (72 * d) : ℝ) := Nat.cast_nonneg _
  have h_step_3248 := aux_le_lem_10401 A hA B 72
  set P : ℕ := 1 + (B + 4) * k with hP
  have h_step_42762 : (1 : ℝ) ≤ (d : ℝ) ^ P := one_le_pow₀ hD
  have s1 : (aux_sym_8266.aux_sym_2312 A B (72 * d) : ℝ) ^ k ≤
      aux_sym_2730 A B 72 ^ k * (d : ℝ) ^ ((B + 4) * k) := by
    calc (aux_sym_8266.aux_sym_2312 A B (72 * d) : ℝ) ^ k ≤ (aux_sym_2730 A B 72 * (d : ℝ) ^ (B + 4)) ^ k :=
          pow_le_pow_left₀ hK0 hk _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hPe : (d : ℝ) ^ P = (d : ℝ) * (d : ℝ) ^ ((B + 4) * k) := by
    rw [hP, pow_add, pow_one]
  have hkp : 0 ≤ aux_sym_2730 A B 72 ^ k := pow_nonneg h_step_3248 _
  have aux_sym_6653 : (0 : ℝ) ≤ d := by linarith
  have s2 : 8 * (72 * (d : ℝ)) * (aux_sym_8266.aux_sym_2312 A B (72 * d) : ℝ) ^ k + C ≤
      (576 * aux_sym_2730 A B 72 ^ k + C) * (d : ℝ) ^ P := by
    have t1 : 8 * (72 * (d : ℝ)) * (aux_sym_8266.aux_sym_2312 A B (72 * d) : ℝ) ^ k ≤
        576 * (d : ℝ) * (aux_sym_2730 A B 72 ^ k * (d : ℝ) ^ ((B + 4) * k)) := by
      have := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 576 * (d : ℝ))
      linarith
    have t2 : C ≤ C * (d : ℝ) ^ P := le_mul_of_one_le_right hC h_step_42762
    rw [add_mul, hPe]
    rw [hPe] at t2
    nlinarith
  have s0 : 0 ≤ 8 * (72 * (d : ℝ)) * (aux_sym_8266.aux_sym_2312 A B (72 * d) : ℝ) ^ k + C := by positivity
  have hle : P * 4 ≤ (B + 4) * (k + 2) * 360 := by
    rw [hP]
    nlinarith [Nat.zero_le ((B + 4) * k)]
  calc (8 * (72 * (d : ℝ)) * (aux_sym_8266.aux_sym_2312 A B (72 * d) : ℝ) ^ k + C) ^ 4 ≤
        ((576 * aux_sym_2730 A B 72 ^ k + C) * (d : ℝ) ^ P) ^ 4 := pow_le_pow_left₀ s0 s2 _
    _ = (576 * aux_sym_2730 A B 72 ^ k + C) ^ 4 * (d : ℝ) ^ (P * 4) := by rw [mul_pow, ← pow_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hle)
      positivity

theorem aux_le_lem_3313 (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 ≤ C) :
    aux_sym_5471 A B d C ≤ aux_decl_363 A B C * (d : ℝ) ^ aux_sym_10288 B := by
  unfold aux_sym_5471 aux_decl_363 aux_sym_10288
  exact aux_le_lem_4782 A hA B d hd C hC aux_sym_8266.aux_sym_5336

theorem aux_le_lem_8281 (A : ℝ) (hA : 0 ≤ A) (B : ℕ) : 0 ≤ aux_sym_173 A B := by
  unfold aux_sym_173
  have := aux_le_lem_10401 A hA B 6
  have : 0 ≤ 360 * aux_sym_2730 A B 6 ^ (aux_sym_8266.aux_sym_5336 + 2) := by positivity
  positivity

theorem aux_le_lem_10316 (A : ℝ) (B : ℕ) (C : ℝ) : 0 ≤ aux_decl_363 A B C := by
  unfold aux_decl_363
  positivity

theorem aux_lem_24762 : aux_sym_1422.G.auxDef_4431 := by
  intro aux_sym_7114 aux_sym_4670
  obtain ⟨C, aux_sym_9176, hC⟩ := aux_sym_4670
  intro B
  have aux_sym_6142 : 0 < aux_sym_10288 B := by
    unfold aux_sym_10288
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by norm_num)
  refine ⟨(aux_sym_10288 B : ℝ), by exact_mod_cast aux_sym_6142, fun A hA hU => ?_⟩
  have h_step_37854 : 0 ≤ A := by linarith
  have h1 := aux_le_lem_8281 A h_step_37854 B
  have h2 := aux_le_lem_10316 A B C
  refine ⟨1 + aux_sym_173 A B + aux_decl_363 A B C, by linarith, fun F hF => ?_⟩
  have hd : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have h_step_41247 : (0 : ℝ) ≤ (Module.finrank ℚ F : ℝ) ^ aux_sym_10288 B := by positivity
  rw [Real.rpow_natCast]
  refine ⟨fun x y N hx hy aux_sym_7610 hr => ?_, fun x hx aux_sym_7610 => ?_⟩
  · have := aux_sym_7114 A B hA hU F hF x y N hx hy aux_sym_7610 hr
    have := aux_le_lem_2717 A h_step_37854 B _ hd
    nlinarith
  · obtain ⟨N, hN2, hN, hr⟩ := hC A B hA hU F hF x hx aux_sym_7610
    refine ⟨N, hN2, ?_, hr⟩
    have := aux_le_lem_3313 A h_step_37854 B _ hd C aux_sym_9176
    nlinarith

end

end aux_sym_1422.G.AuxNs6778

namespace aux_sym_1422.G

theorem aux_lem_2844 : aux_sym_1422.G.auxDef_4431 := aux_sym_1422.G.AuxNs6778.aux_lem_24762

end aux_sym_1422.G
