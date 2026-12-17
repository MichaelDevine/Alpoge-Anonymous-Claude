module

public import Proofs.Measure.MeasureZmodPrime21

@[expose] public section

open Filter
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs57

theorem aux_eq_lem_5459 {s : Sc} (h : 0 ≤ s.lam) (c : ℕ) : (s.aux_sym_5344 c : ℝ) = s.aux_sym_1530 c :=
  Real.coe_toNNReal _ (by unfold Sc.aux_sym_1530; positivity)

theorem aux_eq_lem_10631 {s : Sc} (h : 0 < s.lam) (a b : ℕ) : s.aux_sym_1530 (a + b) * s.lam ^ b = s.aux_sym_1530 a := by
  rw [Sc.aux_sym_1530, Sc.aux_sym_1530, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow, mul_one]

theorem aux_le_lem_5672 {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ s.t) : (aux_sym_11024 s.aux_sym_36 s.lam : ℝ) ≤ 2 * s.lam := by
  have η₁ : s.aux_sym_36 ≤ 1 := pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans ht)) (inv_le_one_of_one_le₀ ht)
  rw [aux_sym_11024, Real.coe_toNNReal', max_le_iff, aux_sym_231]
  exact ⟨by nlinarith, by positivity⟩

theorem eventually_le_lem_17 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ r : ℕ, (r : ℝ) * s.aux_sym_5344 16 ≤ s.lam ^ 4 →
    (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.aux_sym_3125 C₀ + 1) * (2 * r)) ≤ s.lam ∧ 80 * (r : ℝ) ^ 3 ≤ s.aux_sym_3125 C₀ + 1 ∧
      ∀ p : aux_sym_4191 C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧ 4 * (p.1 : ℕ) ≤ s.aux_sym_3125 C₀ + 1 := by
  filter_upwards [eventually_le_lem_19 1, eventually_le_lem_51 80 60, eventually_le_lem_51 16 52, eventually_le_lem_51 8 20, eventually_le_lem_14 8, aux_lem_28924 (3 * C₀ + 1) 1]
    with s hl h₁ h₂ h₃ aux_sym_5952 aux_sym_5417 r hr
  have pos : 0 < s.lam := one_pos.trans_le hl
  have J₁ : 1 ≤ s.J := by linarith
  have count : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg pos.le 16)
    rwa [aux_eq_lem_5459 pos.le, mul_assoc, aux_eq_lem_10631 pos 0 16, Sc.aux_sym_1530, pow_zero, mul_one, ← pow_add] at this
  have low : s.J ^ (3 * C₀) ≤ s.aux_sym_3125 C₀ + 1 := (Nat.lt_floor_add_one _).le
  have high : (s.aux_sym_3125 C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have one : 1 ≤ s.J ^ (3 * C₀) := one_le_pow₀ J₁
  have self : ∀ k, k ≠ 0 → s.J ≤ s.J ^ k := fun k hk => le_self_pow₀ J₁ hk
  refine ⟨count, ?_, ?_, fun p => ⟨h₂.trans ((self C₀ (by omega)).trans p.2.1), ?_⟩⟩
  · have le : 2 * ((s.aux_sym_3125 C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 1) :=
      calc 2 * ((s.aux_sym_3125 C₀ : ℝ) + 1) * (2 * r) ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.lam ^ 20) := by gcongr; linarith
        _ = s.J ^ (3 * C₀) * (8 * s.lam ^ 20) := by ring
        _ ≤ s.J ^ (3 * C₀) * s.J := by gcongr
        _ = s.J ^ (3 * C₀ + 1) := (pow_succ _ _).symm
    rcases r.eq_zero_or_pos with rfl | hr₀
    · simpa using pos.le
    refine (Real.log_le_log (by positivity) le).trans ?_
    rw [Real.log_pow]
    simpa [Sc.t] using aux_sym_5417
  · calc 80 * (r : ℝ) ^ 3 ≤ 80 * (s.lam ^ 20) ^ 3 := by gcongr
      _ = 80 * s.lam ^ 60 := by ring
      _ ≤ s.aux_sym_3125 C₀ + 1 := h₁.trans ((self _ (by omega)).trans low)
  · have : 4 * ((p.1 : ℕ) : ℝ) ≤ s.aux_sym_3125 C₀ + 1 :=
      calc 4 * ((p.1 : ℕ) : ℝ) ≤ 8 * s.J ^ C₀ := by linarith [p.2.2]
        _ ≤ s.J ^ (2 * C₀) * s.J ^ C₀ := by gcongr; exact aux_sym_5952.trans (self _ (by omega))
        _ = s.J ^ (3 * C₀) := by ring
        _ ≤ s.aux_sym_3125 C₀ + 1 := low
    exact_mod_cast this

end aux_sym_4249.aux_sym_1256.AuxNs57
