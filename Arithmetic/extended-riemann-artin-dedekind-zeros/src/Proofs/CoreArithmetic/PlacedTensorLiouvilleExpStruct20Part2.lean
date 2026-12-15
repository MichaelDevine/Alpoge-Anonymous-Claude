module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExp2Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open CoreArithmeticNs414

namespace Liouville

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]

abbrev ExpStruct20 (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) : Type :=
  Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊

noncomputable def IsCoreArithmeticPropPred86 (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ℓ : ∀ i, (∀ p, A i p) → ℚ)
    (a : ℕ) (ρ : ι → ℝ) : (∀ p, Σ i, (Fin a → A i p) × ExpStruct20 E len (ρ i)) → ℚ :=
  sum_eq_of_has_deriv_lem (X := fun i p => (Fin a → A i p) × ExpStruct20 E len (ρ i)) fun i =>
    tensorKronecker (tensorPower a (ℓ i)) (expDef_2 E len (ρ i))

variable {ℓ : ∀ i, (∀ p, A i p) → ℚ} {a : ℕ} {ρ : ι → ℝ}

theorem core_arithmetic_ne_zero_lem_626 (h : ∀ i, Integral (ℓ i)) : Integral (IsCoreArithmeticPropPred86 E len ℓ a ρ) :=
  Integral.sum_eq_of_has_deriv_lem fun i => ((h i).tensorPower a).tensorKronecker core_arithmetic_ne_zero_lem_584

theorem exp_abs_sum_ne_zero_lem [Nonempty Λ] (hE : E.Nonempty) {i : ι} (h : ℓ i ≠ 0) :
    IsCoreArithmeticPropPred86 E len ℓ a ρ ≠ 0 :=
  (CoreArithmeticNs1646.sum_eq_lem_510 _ i).tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 (core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_650 h a) (core_arithmetic_ne_zero_lem_422 hE))

theorem exp_abs_sum_eq_zero_lem [Nonempty Λ] (z) :
    |(IsCoreArithmeticPropPred86 E len ℓ a ρ z : ℝ)| ≤ Real.exp ((∑ i, sum_le_lem_8 (ℓ i)) * a) := by
  by_cases hz : IsCoreArithmeticPropPred86 E len ℓ a ρ z = 0
  · rw [hz, Rat.cast_zero, abs_zero]; positivity
  obtain ⟨i, x, rfl⟩ := core_arithmetic_exists_lem_468 hz
  rw [IsCoreArithmeticPropPred86, core_arithmetic_eq_lem_13054, tensorKronecker, Rat.cast_mul, abs_mul]
  calc _ ≤ sum_le_lem_8 (tensorPower a (ℓ i)) * 1 :=
        mul_le_mul (abs_le_lem_2458 _ _) (abs_eq_zero_lem_36 _) (abs_nonneg _) (abs_le_lem_658 _)
    _ ≤ _ := (mul_one _).trans_le ((exp_card_le_lem_20 a _).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (single_le_sum (fun j _ => abs_le_lem_658 (ℓ j)) (mem_univ i))
        a.cast_nonneg)))

omit [DecidableEq ι] in
theorem log_card_sum_le_lem_16 {l₀ Γ : ℝ} (hl₀ : 0 < l₀) (hlen : ∀ e ∈ E, l₀ ≤ len e) (hΓ : 0 ≤ Γ)
    (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ Γ) (p : Λ) :
    Real.log (Fintype.card (Σ i, (Fin a → A i p) × ExpStruct20 E len (ρ i))) ≤
      Fintype.card ι + ((∑ i, (Fintype.card (A i p) : ℝ)) * a + (Real.log #E + Γ / l₀ + 1)) := by
  have hK : 0 ≤ Real.log #E + Γ / l₀ + 1 := by have := div_nonneg hΓ hl₀.le; positivity
  rcases (Nat.cast_nonneg (α := ℝ)
    (Fintype.card (Σ i, (Fin a → A i p) × ExpStruct20 E len (ρ i)))).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]; positivity
  rw [Real.log_le_iff_le_exp h0, Real.exp_add, Fintype.card_sigma, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (Real.exp ((∑ i, (Fintype.card (A i p) : ℝ)) * a +
    (Real.log #E + Γ / l₀ + 1))) fun i _ => ?_).trans ?_
  · have hG : (Fintype.card (ExpStruct20 E len (ρ i)) : ℝ) ≤
        Real.exp (Real.log #E + Γ / l₀ + 1) := by
      rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (ExpStruct20 E len (ρ i)))).eq_or_lt
        with h1 | h1
      · rw [← h1]; positivity
      rw [← Real.log_le_iff_le_exp h1]
      refine (log_exp_card_le_lem_24 (hρ i).1 hl₀ hlen).trans ?_
      gcongr
      exact (hρ i).2
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    rw [Real.exp_add]
    refine mul_le_mul ((exp_le_of_log_prime_lem (Nat.cast_nonneg _) a).trans (Real.exp_le_exp.2 ?_)) hG
      (Nat.cast_nonneg _) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun j => (Fintype.card (A j p) : ℝ))
      (fun j _ => Nat.cast_nonneg _) (mem_univ i))
      a.cast_nonneg
  · rw [card_univ, nsmul_eq_mul]
    gcongr
    exact exp_le_lem_420 _

theorem log_card_le_lem_220 (F : LogPlacedTensorCost Λ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    (hE : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e)
    (hρ : ∀ i, 0 ≤ ρ i ∧ a * F.val (core_arithmetic_eq_lem_4396 (ℓ i) id) + ρ i ≤ Γ) :
    F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticPropPred86 E len ℓ a ρ) id) ≤
      Γ + (L + F.g (id : Λ → Λ) * Real.log #E + F.g (id : Λ → Λ) * Real.log (Fintype.card ι)) := by
  have hg := mul_nonneg (F.log_le_lem_16 (id : Λ → Λ)) (Real.log_natCast_nonneg #E)
  refine (F.log_card_le_lem_12 _ id (s := Γ + L + F.g id * Real.log #E) (by linarith)
    fun i => (F.tensor_liouville_le_lem_8 _ _ id).trans ?_).trans_eq (by ring)
  rw [F.pow]
  linarith [F.log_le_lem_6 (hρ i).1 hL hE, (hρ i).2]

theorem core_arithmetic_le_lem_2962 (f : LogPlacedTensorCost Λ) (hE : E.Nonempty) {i : ι} (h : ℓ i ≠ 0) :
    a * f.val (core_arithmetic_eq_lem_4396 (ℓ i) id) + f.val (core_arithmetic_eq_lem_4396 (expDef_2 E len (ρ i)) id) ≤
      f.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticPropPred86 E len ℓ a ρ) id) := by
  rw [← f.pow, ← f.mul _ _ id (core_arithmetic_ne_zero_lem_650 h a) (core_arithmetic_ne_zero_lem_422 hE)]
  exact f.tensor_liouville_le_lem_38 (fun i => tensorKronecker (tensorPower a (ℓ i)) (expDef_2 E len (ρ i))) id i

theorem log_exp_card_exists_lem_6 [Nonempty Λ] (F : LogPlacedTensorCost Λ) (hE : E.Nonempty) (hlen : ∀ e ∈ E, 0 < len e)
    (hF : ∀ e ∈ E, F.d e.1 e.2 ≤ len e) (hℓ : ∀ i, Integral (ℓ i)) {i₀ : ι} (h₀ : ℓ i₀ ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (a : ℕ) (Γ : ℝ), (∀ i, a * F.val (core_arithmetic_eq_lem_4396 (ℓ i) id) ≤ Γ) →
      ∃ (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), Integral b ∧ b ≠ 0 ∧
        ∑ p, Real.log (Fintype.card (Y p)) ≤ c * (Γ + a + 1) ∧
        (∀ z, |(b z : ℝ)| ≤ Real.exp (c * (Γ + a + 1))) ∧
        F.val (core_arithmetic_eq_lem_4396 b id) ≤ Γ + c ∧
        ∀ f : LogPlacedTensorCost Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ e ∈ E, f.d e.1 e.2 ≤ s * len e) ∧
          ∀ i, ℓ i ≠ 0 → a * f.val (core_arithmetic_eq_lem_4396 (ℓ i) id) + (Γ - a * F.val (core_arithmetic_eq_lem_4396 (ℓ i) id)) * s ≤
            f.val (core_arithmetic_eq_lem_4396 b id) := by
  obtain ⟨e₀, he₀, artin_galois_exists_of_submodule_matrix_lem⟩ := E.exists_min_image len hE
  have hl₀ := hlen e₀ he₀
  have hL : 0 ≤ ∑ e ∈ E, len e := sum_nonneg fun e he => (hlen e he).le
  have hg := F.log_le_lem_16 (id : Λ → Λ)
  have hc₀ : 0 ≤ ∑ e ∈ E, len e + F.g (id : Λ → Λ) * Real.log #E +
      F.g (id : Λ → Λ) * Real.log (Fintype.card ι) := by positivity
  have hc₁ : 0 ≤ ∑ i, sum_le_lem_8 (ℓ i) := sum_nonneg fun i _ => abs_le_lem_658 (ℓ i)
  have hc₂ : 0 ≤ ∑ p, ∑ i, (Fintype.card (A i p) : ℝ) := by positivity
  have hc₃ : 0 ≤ Fintype.card Λ / len e₀ := div_nonneg (Nat.cast_nonneg _) hl₀.le
  have hc₄ : 0 ≤ Fintype.card Λ * (Fintype.card ι + Real.log #E + 1 : ℝ) := by positivity
  refine ⟨_, add_nonneg (add_nonneg (add_nonneg (add_nonneg hc₀ hc₁) hc₂) hc₃) hc₄,
    fun a Γ h_step_hyp_63162 => ?_⟩
  have hΓ : 0 ≤ Γ := (mul_nonneg a.cast_nonneg (F.tensor_liouville_le_lem_6 _)).trans (h_step_hyp_63162 i₀)
  have hρ : ∀ i, 0 ≤ Γ - a * F.val (core_arithmetic_eq_lem_4396 (ℓ i) id) ∧ Γ - a * F.val (core_arithmetic_eq_lem_4396 (ℓ i) id) ≤ Γ := fun i =>
    ⟨by linarith [h_step_hyp_63162 i], by linarith [mul_nonneg a.cast_nonneg (F.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 (ℓ i) id))]⟩
  have ha := a.cast_nonneg (α := ℝ)
  refine ⟨_, fun _ => inferInstance, IsCoreArithmeticPropPred86 E len ℓ a fun i => Γ - a * F.val (core_arithmetic_eq_lem_4396 (ℓ i) id),
    core_arithmetic_ne_zero_lem_626 hℓ, exp_abs_sum_ne_zero_lem hE h₀, ?_, fun z => (exp_abs_sum_eq_zero_lem z).trans ?_, ?_,
    fun f => ?_⟩
  · refine (sum_le_sum fun p _ => log_card_sum_le_lem_16 hl₀ (fun e he => artin_galois_exists_of_submodule_matrix_lem e he) hΓ hρ p).trans ?_
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
    rw [mul_add, mul_add, ← mul_div_assoc, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    nlinarith
  · exact Real.exp_le_exp.2 (by nlinarith)
  · refine (log_card_le_lem_220 F hL hΓ (fun e he =>
      ⟨hlen e he, single_le_sum (fun e he => (hlen e he).le) he, hF e he⟩)
      fun i => ⟨(hρ i).1, by linarith⟩).trans ?_
    linarith
  · obtain ⟨s, hs, hd, core_arithmetic_eq_lem_15176⟩ := f.core_arithmetic_lt_of_matrix_lem hlen
    exact ⟨s, hs, hd, fun i hi => by
      linarith [core_arithmetic_eq_lem_15176 _ (hρ i).1,
        core_arithmetic_le_lem_2962 (len := len) (a := a) (ρ := fun i => Γ - a * F.val (core_arithmetic_eq_lem_4396 (ℓ i) id)) f hE hi]⟩

end Liouville

end PlacedTensorLiouville
