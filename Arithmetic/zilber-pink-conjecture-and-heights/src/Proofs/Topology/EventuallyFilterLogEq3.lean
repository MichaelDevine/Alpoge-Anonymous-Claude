module

public import Proofs.Measure.MeasureZmodPrime191

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_4191 aux_decl_282 eventually_le_lem_51 eventually_le_lem_14 eventually_lem_7 aux_lem_28924)
export _root_.aux_sym_4249.aux_sym_1256 (eventually_le_lem_19)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
export _root_.aux_sym_4249.aux_sym_1256.Sc (t aux_sym_1530)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs57
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

theorem aux_eq_lem_5459 {s : Sc} (h : 0 ≤ s.lam) (c : ℕ) : (s.aux_sym_5344 c : ℝ) = s.aux_sym_1530 c :=
  Real.coe_toNNReal _ (pow_nonneg (inv_nonneg.2 h) c)

theorem aux_eq_lem_10631 {s : Sc} (h : 0 < s.lam) (a b : ℕ) :
    s.aux_sym_1530 (a + b) * s.lam ^ b = s.aux_sym_1530 a := by
  rw [Sc.aux_sym_1530, Sc.aux_sym_1530, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow, mul_one]

theorem aux_le_lem_5672 {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ s.t) :
    (aux_sym_11024 s.aux_sym_36 s.lam : ℝ) ≤ 2 * s.lam := by
  have e : s.aux_sym_36 ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by unfold Sc.t at ht; linarith))
    (inv_le_one_of_one_le₀ ht)
  rw [aux_sym_11024, Real.coe_toNNReal', aux_sym_231]
  exact max_le (by nlinarith) (by linarith)

theorem eventually_le_lem_17 {C₀ : ℕ} (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in aux_decl_282, ∀ r : ℕ, (r : ℝ) * s.aux_sym_5344 16 ≤ s.lam ^ 4 →
      (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.aux_sym_3125 C₀ + 1) * (2 * r)) ≤ s.lam ∧
      80 * (r : ℝ) ^ 3 ≤ s.aux_sym_3125 C₀ + 1 ∧
      ∀ p : aux_sym_4191 C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧
        4 * (p.1 : ℕ) ≤ s.aux_sym_3125 C₀ + 1 := by
  filter_upwards [eventually_le_lem_19 1, eventually_le_lem_14 8, eventually_lem_7 60, eventually_le_lem_51 80 60, eventually_le_lem_51 16 52,
    aux_lem_28924 (3 * C₀ + 2) 1] with s hl aux_sym_5952 hA h80 h_step_17156 aux_sym_5417 r hr
  have lp : 0 < s.lam := one_pos.trans_le hl
  have e : s.aux_sym_1530 16 * s.lam ^ 16 = 1 := aux_eq_lem_10631 lp 0 16
  rw [aux_eq_lem_5459 lp.le] at hr
  have h_step_27329 : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg lp.le 16)
    rwa [mul_assoc, e, mul_one, ← pow_add] at this
  have h_step_24330 : s.lam ^ 20 ≤ s.J := (pow_le_pow_right₀ hl (by norm_num)).trans hA.2.2
  have aux_sym_3215 : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have aux_sym_8014 : s.J ^ C₀ * 8 ≤ s.J ^ (3 * C₀) := by
    rw [show 3 * C₀ = C₀ + 2 * C₀ by ring, pow_add]
    exact mul_le_mul_of_nonneg_left (aux_sym_5952.trans (le_self_pow₀ (by linarith) (by omega)))
      (by positivity)
  have S1 : (s.aux_sym_3125 C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have aux_sym_7370 : s.J ^ (3 * C₀) < s.aux_sym_3125 C₀ + 1 := Nat.lt_floor_add_one _
  refine ⟨h_step_27329, ?_, ?_, fun p => ⟨by linarith [p.2.1], ?_⟩⟩
  · rcases r.eq_zero_or_pos with rfl | aux_sym_5381
    · simpa using lp.le
    have x : 2 * ((s.aux_sym_3125 C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 2) := by
      have aux_sym_2679 : 0 ≤ s.J ^ (3 * C₀) := by positivity
      rw [pow_add, pow_two]
      calc _ ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.J) := by gcongr <;> linarith
        _ ≤ _ := by
          nlinarith [mul_nonneg (mul_nonneg aux_sym_2679 (by linarith : (0 : ℝ) ≤ s.J)) (sub_nonneg.2 aux_sym_5952)]
    refine (Real.log_le_log (by positivity) x).trans ?_
    rw [Real.log_pow]; push_cast; simpa [Sc.t] using aux_sym_5417
  · nlinarith [pow_le_pow_left₀ r.cast_nonneg h_step_27329 3]
  · refine Nat.le_succ_of_le (Nat.le_floor ?_)
    push_cast; linarith [p.2.2]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs57
