module
public import Proofs.MatrixLinear.SharpFormCoreArithmeticNs3768

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Arithmetic2.One Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

namespace WittSubspaceNs450

theorem padic_norm_padic_val_iff_of_prime_lem {q : ℕ} [Fact q.Prime] (z : ℚ) : padicNorm q z ≤ 1 ↔ 0 ≤ padicValRat q z := by
  by_cases hz : z = 0
  · simp [hz]
  have hq : (1 : ℚ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  rw [padicNorm.eq_zpow_of_nonzero hz, zpow_le_one_iff_right₀ hq]
  omega

theorem padic_norm_prime_abs_iff_lem (z c : ℚ) : padicNormAbsPrimeDef none z ≤ c ↔ |z| ≤ c := by
  simp only [padicNormAbsPrimeDef, Option.elim]
  constructor <;> intro h <;> exact_mod_cast h

theorem padic_norm_abs_iff_of_prime_lem (q : Nat.Primes) (z c : ℚ) : padicNormAbsPrimeDef (some q) z ≤ c ↔ padicNorm q z ≤ c := by
  simp only [padicNormAbsPrimeDef, Option.elim]
  constructor <;> intro h <;> exact_mod_cast h

theorem tensor_liouville_prop_lem_2 {ι κ : Type} [Fintype κ] {R : ℕ} (hR : 0 < R) {x u u' : ι → ℚ} {g y y' : κ → ℚ}
    (h : ∀ e : κ → ℤ, (∀ i, |e i| ≤ R) → (∑ i, e i * y i = 0 ∧ ∑ i, e i * y' i = 0) ∨
      ∃ l, x l = ∑ i, e i * g i ∧ u l = ∑ i, e i * y i ∧ u' l = ∑ i, e i * y' i) (i : κ) :
    (y i = 0 ∧ y' i = 0) ∨ ∃ l, x l = g i ∧ u l = y i ∧ u' l = y' i := by
  classical
  have he : ∀ j, |(Pi.single i 1 : κ → ℤ) j| ≤ R := by
    intro j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj]
  simpa [Pi.single_apply] using h _ he

theorem core_arithmetic_eq_lem_8512 {a b : ℚ} (ha : a ≤ 1) (polynomial_rings_eq_lem_496 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

end WittSubspaceNs450

open WittSubspaceNs450 in
theorem witt_subspace_eq_lem_2086 : WittSubspaceNs450 := by
  intro _ ball ι κ _ _ w R x u u' I g y y' hR hx hu hu' hg hk hk' hc
  classical
  obtain ⟨-, hball⟩ := ball ι x hx
  have one : (w.elim (1 : ℝ) fun _ => (1 : ℝ)) = 1 := by cases w <;> rfl
  have hy : ∀ i, padicNormAbsPrimeDef w (y i) ≤ 1 ∧ padicNormAbsPrimeDef w (y' i) ≤ 1 := by
    intro i
    rcases tensor_liouville_prop_lem_2 hR hc i with ⟨h0, h_deriv_hyp_28⟩ | ⟨l, hxl, hul, h_step_hyp_4996⟩
    · rw [h0, h_deriv_hyp_28]
      cases w <;> simp [padicNormAbsPrimeDef]
    · have a := (((hball w 1 u).1 hu l).1 (hxl ▸ hg i))
      have a' := (((hball w 1 u').1 hu' l).1 (hxl ▸ hg i))
      rw [one] at a a'
      exact ⟨hul ▸ a, h_step_hyp_4996 ▸ a'⟩
  rcases w with _ | q
  ·
    have hr : ∀ (v : ι → ℚ), WittSubspaceNs514 none 1 x v → ∀ l, |v l / x l| ≤ 1 := fun v core_arithmetic_eq_lem_15176 l =>
      (padic_norm_prime_abs_iff_lem _ 1).1 (by exact_mod_cast core_arithmetic_eq_lem_15176 l)
    have polynomial_rings_eq_lem_3176 : ∀ i, |y i| ≤ 1 ∧ |y' i| ≤ 1 := fun i =>
      ⟨(padic_norm_prime_abs_iff_lem _ 1).1 (by exact_mod_cast (hy i).1),
        (padic_norm_prime_abs_iff_lem _ 1).1 (by exact_mod_cast (hy i).2)⟩
    have key : |∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))| ≤ 2 * card κ := by
      calc |∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))|
          ≤ ∑ i, |y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : κ, (2 : ℚ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc |y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i))|
              ≤ |y' i * (u (I i) / x (I i))| + |y i * (u' (I i) / x (I i))| := abs_sub _ _
            _ = |y' i| * |u (I i) / x (I i)| + |y i| * |u' (I i) / x (I i)| := by rw [abs_mul, abs_mul]
            _ ≤ 1 * 1 + 1 * 1 := by
              gcongr
              exacts [(polynomial_rings_eq_lem_3176 i).2, hr u hu _, (polynomial_rings_eq_lem_3176 i).1, hr u' hu' _]
            _ = 2 := by norm_num
        _ = 2 * card κ := by simp [mul_comm]
    have := (padic_norm_prime_abs_iff_lem _ (2 * card κ)).2 key
    simpa using this
  ·
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have polynomial_rings_eq_lem_3176 : ∀ i, padicNorm q (y i) ≤ 1 ∧ padicNorm q (y' i) ≤ 1 := fun i =>
      ⟨(padic_norm_abs_iff_of_prime_lem q _ 1).1 (by exact_mod_cast (hy i).1),
        (padic_norm_abs_iff_of_prime_lem q _ 1).1 (by exact_mod_cast (hy i).2)⟩
    have hgq : ∀ i, padicNorm q (g i) ≤ 1 := fun i => (padic_norm_abs_iff_of_prime_lem q _ 1).1 (by exact_mod_cast hg i)
    simp only [Option.elim]
    split_ifs with hR'
    ·
      have hl : ∀ v : ι → ℚ, WittSubspaceNs514 (some q) 1 x v → ∃ c : ℚ, ∀ l,
          padicNorm q (v l / x l - c * padicValRat q (x l)) ≤ 1 := by
        intro v core_arithmetic_eq_lem_15176
        obtain ⟨c, -, hc⟩ := core_arithmetic_eq_lem_15176
        exact ⟨c, fun l => (padic_norm_padic_val_iff_of_prime_lem _).2 (hc l)⟩
      obtain ⟨c, hα⟩ := hl u hu
      obtain ⟨c', hα'⟩ := hl u' hu'
      set e : κ → ℤ := fun i => padicValRat q (x (I i)) with he
      set α : κ → ℚ := fun i => u (I i) / x (I i) - c * e i with h_step_hyp_17980
      set α' : κ → ℚ := fun i => u' (I i) / x (I i) - c' * e i with h_step_hyp_39390
      have split : ∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i))) =
          ∑ i, (y' i * α i - y i * α' i) + (c * ∑ i, e i * y' i - c' * ∑ i, e i * y i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [h_step_hyp_17980, h_step_hyp_39390]
        ring
      have mvpoly_poly_sum_eq_zero_lem_14 : ∀ (v : ι → ℚ) (b : ℚ), ∑ i, g i * (v (I i) / x (I i)) = 0 →
          (∀ l, padicNorm q (v l / x l - b * padicValRat q (x l)) ≤ 1) →
          padicNorm q (b * ∑ i, e i * g i) ≤ 1 := by
        intro v b core_arithmetic_eq_lem_15176 hb
        have : b * ∑ i, e i * g i = -∑ i, g i * (v (I i) / x (I i) - b * e i) := by
          have h2 : ∑ i, g i * (v (I i) / x (I i) - b * e i) = ∑ i, g i * (v (I i) / x (I i)) -
              b * ∑ i, e i * g i := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [h2, core_arithmetic_eq_lem_15176]; ring
        rw [this, padicNorm.neg]
        refine padicNorm.sum_le' (fun i _ => ?_) zero_le_one
        rw [padicNorm.mul]
        simpa using core_arithmetic_eq_lem_8512 (hgq i) (padicNorm.nonneg _) (hb (I i))
      have hT : padicNorm q (∑ i, (y' i * α i - y i * α' i)) ≤ 1 := by
        refine padicNorm.sum_le' (fun i _ => ?_) zero_le_one
        refine padicNorm.sub.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
        · exact core_arithmetic_eq_lem_8512 (polynomial_rings_eq_lem_3176 i).2 (padicNorm.nonneg _) (hα (I i))
        · exact core_arithmetic_eq_lem_8512 (polynomial_rings_eq_lem_3176 i).1 (padicNorm.nonneg _) (hα' (I i))
      have hB : padicNorm q (c * ∑ i, e i * y' i - c' * ∑ i, e i * y i) ≤ 1 := by
        rcases hc e (fun i => hR' i) with ⟨h0, h_deriv_hyp_28⟩ | ⟨l, hxl, hul, h_step_hyp_4996⟩
        · simp [h0, h_deriv_hyp_28]
        · have hxu : ∀ v : ι → ℚ, v l = x l * (v l / x l - c * padicValRat q (x l) +
              c * padicValRat q (x l)) := fun v => by
            rw [sub_add_cancel, mul_div_cancel₀ _ (hx l)]
          have h_step_hyp_23062 : ∀ v : ι → ℚ, v l = x l * (v l / x l - c' * padicValRat q (x l) +
              c' * padicValRat q (x l)) := fun v => by
            rw [sub_add_cancel, mul_div_cancel₀ _ (hx l)]
          have eq : c * ∑ i, e i * y' i - c' * ∑ i, e i * y i =
              (c * x l) * (u' l / x l - c' * padicValRat q (x l)) -
                (c' * x l) * (u l / x l - c * padicValRat q (x l)) := by
            rw [← hul, ← h_step_hyp_4996]
            conv_lhs => rw [h_step_hyp_23062 u', hxu u]
            ring
          have hcx : padicNorm q (c * x l) ≤ 1 := by rw [hxl]; exact mvpoly_poly_sum_eq_zero_lem_14 u c hk hα
          have h_eq_hyp_8606 : padicNorm q (c' * x l) ≤ 1 := by rw [hxl]; exact mvpoly_poly_sum_eq_zero_lem_14 u' c' hk' hα'
          rw [eq]
          refine padicNorm.sub.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
          · exact core_arithmetic_eq_lem_8512 hcx (padicNorm.nonneg _) (hα' l)
          · exact core_arithmetic_eq_lem_8512 h_eq_hyp_8606 (padicNorm.nonneg _) (hα l)
      have hS : padicNorm q (∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))) ≤ 1 := by
        rw [split]; exact padicNorm.nonarchimedean.trans (max_le hT hB)
      exact_mod_cast (padic_norm_abs_iff_of_prime_lem q _ 1).2 hS
    ·
      have hr : ∀ (v : ι → ℚ), WittSubspaceNs514 (some q) 1 x v → ∀ l, padicNorm q (v l / x l) ≤ (q : ℕ) := fun v core_arithmetic_eq_lem_15176 l =>
        (padic_norm_abs_iff_of_prime_lem q _ _).1 (by exact_mod_cast ((hball (some q) 1 v).1 core_arithmetic_eq_lem_15176 l).2)
      have hq : (0 : ℚ) ≤ (q : ℕ) := Nat.cast_nonneg _
      have key : padicNorm q (∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))) ≤ (q : ℕ) := by
        refine padicNorm.sum_le' (fun i _ => ?_) hq
        refine padicNorm.sub.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
        · simpa using mul_le_mul (polynomial_rings_eq_lem_3176 i).2 (hr u hu (I i)) (padicNorm.nonneg _) zero_le_one
        · simpa using mul_le_mul (polynomial_rings_eq_lem_3176 i).1 (hr u' hu' (I i)) (padicNorm.nonneg _) zero_le_one
      have := (padic_norm_abs_iff_of_prime_lem q _ _).2 key
      exact_mod_cast this

end Arithmetic2.V.SharpForm
