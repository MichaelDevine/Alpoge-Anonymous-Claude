import Proofs.Metric.TraceDistExpDefs

noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249

namespace AuxNs3387
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (K : AuxNs3387 d n)

theorem aux_eq_lem_1283 (i : ℕ) : K.auxDef_10380 i = K.auxDef_482 / (K.Q : ℝ) ^ i := rfl

theorem aux_eq_lem_5984 : K.auxDef_10380 0 = K.auxDef_482 := by
  rw [aux_eq_lem_1283, pow_zero, div_one]

theorem aux_eq_lem_9291 (i j : ℕ) :
    K.auxDef_10380 i * K.auxDef_10380 j = K.auxDef_10380 (i + j) * K.auxDef_482 := by
  simp only [aux_eq_lem_1283, pow_add]
  ring

theorem aux_eq_lem_12789 (i : ℕ) :
    K.auxDef_12364 * K.auxDef_10380 i = K.auxDef_10380 (i + 13) * K.J := by
  simp only [aux_eq_lem_1283, auxDef_12364, pow_add]
  ring

end AuxNs3387

namespace AuxNs3387.AuxNs6394
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {K : AuxNs3387 d n} (h : K.AuxNs6394)
include h

theorem aux_le_lem_8344 : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.fld_374
theorem aux_le_lem_5674 : (1 : ℝ) ≤ K.Q := by linarith [h.aux_le_lem_8344]
theorem aux_lt_lem_1298 : (0 : ℝ) < K.Q := by linarith [h.aux_le_lem_8344]
theorem aux_le_lem_6011 : (n : ℝ) ≤ K.Q := by exact_mod_cast h.aux_sym_9024
theorem aux_lt_lem_170 (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.aux_lt_lem_1298 i
theorem aux_le_lem_4665 (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.aux_le_lem_5674
theorem aux_le_lem_3917 {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ h.aux_le_lem_5674 hij
theorem aux_le_lem_5181 {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right h.aux_le_lem_8344 (h.aux_lt_lem_170 i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.aux_le_lem_3917 hij
theorem aux_le_lem_8804 {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by
  exact_mod_cast h.aux_le_lem_5181 hij
theorem aux_le_lem_542 (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.aux_le_lem_4665 i
theorem aux_le_lem_4201 : 1 ≤ K.J := (h.aux_le_lem_4665 60).trans h.aux_sym_1946
theorem aux_lt_lem_956 : 0 < K.J := one_pos.trans_le h.aux_le_lem_4201
theorem aux_le_lem_4513 : 1 ≤ K.auxDef_482 := (h.aux_le_lem_4665 60).trans h.fld_682
theorem aux_lt_lem_508 : 0 < K.auxDef_482 := one_pos.trans_le h.aux_le_lem_4513
theorem aux_le_lem_4366 {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) :
    100 * (x / (K.Q : ℝ) ^ j) ≤ x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.aux_lt_lem_170 j) (h.aux_lt_lem_170 i), mul_right_comm,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.aux_le_lem_5181 hij) hx |>.trans_eq' (by ring)
theorem aux_eq_lem_14878 (x : ℝ) {a i j : ℕ} (e : j = i + a) :
    (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) = x / (K.Q : ℝ) ^ i := by
  have := (h.aux_lt_lem_170 a).ne'
  have := (h.aux_lt_lem_170 i).ne'
  rw [e, pow_add]
  field_simp
theorem aux_lt_lem_1327 (i : ℕ) : 0 < K.auxDef_10380 i := div_pos h.aux_lt_lem_508 (h.aux_lt_lem_170 i)
theorem aux_le_lem_2386 {i j : ℕ} (hij : i ≤ j) : K.auxDef_10380 j ≤ K.auxDef_10380 i :=
  div_le_div_of_nonneg_left h.aux_lt_lem_508.le (h.aux_lt_lem_170 i) (h.aux_le_lem_3917 hij)
theorem aux_le_lem_731 {i j : ℕ} (hij : i < j) :
    100 * K.auxDef_10380 j ≤ K.auxDef_10380 i :=
  h.aux_le_lem_4366 h.aux_lt_lem_508.le hij
theorem aux_eq_lem_4604 {a i j : ℕ} (e : j = i + a) :
    (K.Q : ℝ) ^ a * K.auxDef_10380 j = K.auxDef_10380 i :=
  h.aux_eq_lem_14878 _ e
theorem aux_eq_lem_12089 (i : ℕ) : K.Q * K.auxDef_10380 (i + 1) = K.auxDef_10380 i := by
  simpa using h.aux_eq_lem_4604 (a := 1) (i := i) rfl
theorem aux_le_lem_8925 {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.auxDef_10380 i :=
  ((one_le_div (h.aux_lt_lem_170 60)).2 h.fld_682).trans (h.aux_le_lem_2386 hi)
theorem aux_lt_lem_59 : 0 < K.auxDef_12364 := div_pos h.aux_lt_lem_956 (h.aux_lt_lem_170 13)
theorem aux_eq_lem_8302 : (K.Q : ℝ) ^ 13 * K.auxDef_12364 = K.J :=
  mul_div_cancel₀ _ (h.aux_lt_lem_170 13).ne'
theorem aux_le_lem_8032 : K.level.auxDef_9810 ≤ 1 :=
  h.trace.1.trans ((div_le_one (h.aux_lt_lem_170 60)).2 (h.aux_le_lem_4665 60))
theorem aux_le_lem_2487 : K.level.η ≤ 1 :=
  h.trace.2.trans ((div_le_one (h.aux_lt_lem_170 60)).2 (h.aux_le_lem_4665 60))
theorem aux_lt_lem_780 : 0 < K.D₀ := h.aux_lt_lem_956.trans_le h.low.2.2.1
theorem aux_le_lem_9047 : 0 ≤ K.μ := h.aux_sym_5341.1.trans h.aux_sym_5341.2.1
theorem aux_le_lem_2877 : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.aux_lt_lem_170 20).le).trans h.aux_sym_5341.2.2).trans
    (mul_le_of_le_one_left h.aux_le_lem_9047 h.aux_le_lem_2487)
theorem aux_le_lem_3133 : 1 ≤ K.μ :=
  (one_le_mul_of_one_le_of_one_le (h.aux_le_lem_4665 20) h.aux_le_lem_4201).trans h.aux_le_lem_2877
theorem card_lt_lem_20 {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.level.aux_sym_5528.card :=
  hx.trans_lt h.aux_sym_7415
theorem aux_le_lem_9556 : 1 ≤ K.ρ := by exact_mod_cast h.aux_le_lem_4513.trans h.low.2.2.2
theorem aux_eq_lem_14688 : K.auxDef_5095 ^ 2 = K.level.κ' :=
  Real.sq_sqrt (K.level.fld_2906.trans h.aux_sym_406.2.1)
theorem aux_le_lem_8645 :
    57 / 100 * K.auxDef_482 ≤ K.auxDef_5095 ∧ K.auxDef_5095 ≤ 64 / 100 * K.auxDef_482 := by
  have := h.aux_lt_lem_508
  obtain ⟨h₁, h₂, h₃⟩ := h.aux_sym_406
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem aux_lt_lem_815 : 0 < K.auxDef_5095 :=
  lt_of_lt_of_le (by linarith [h.aux_lt_lem_508]) h.aux_le_lem_8645.1
theorem aux_le_lem_2998 : n * K.level.κ ≤ 2 / 5 * K.Q * K.auxDef_482 ^ 2 :=
  calc n * K.level.κ ≤ K.Q * (2 / 5 * K.auxDef_482 ^ 2) :=
        mul_le_mul h.aux_le_lem_6011 (h.aux_sym_406.2.1.trans h.aux_sym_406.2.2) K.level.fld_2906 h.aux_lt_lem_1298.le
    _ = _ := by ring
theorem aux_le_lem_1149 :
    K.auxDef_10380 4 ≤ (⌈K.auxDef_10380 4⌉₊ : ℝ) ∧ (⌈K.auxDef_10380 4⌉₊ : ℝ) ≤ 2 * K.auxDef_10380 4 ∧
      0 < ⌈K.auxDef_10380 4⌉₊ ∧ ⌈K.auxDef_10380 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.aux_lt_lem_1327 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.aux_lt_lem_1327 4).le, h.aux_le_lem_8925 (i := 4) (by norm_num)]
  · exact ((h.aux_le_lem_2386 (Nat.zero_le 4)).trans_eq K.aux_eq_lem_5984).trans h.low.2.2.2

end AuxNs3387.AuxNs6394

end aux_sym_4781.AuxStruct286
