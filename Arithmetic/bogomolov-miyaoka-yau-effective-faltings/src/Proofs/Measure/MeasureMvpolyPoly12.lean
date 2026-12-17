import Proofs.Measure.MeasureMvpolyComplex12

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {n : ℕ}

def aux_sym_177 (Δ : MvPolynomial (Fin n) ℂ) (ξ : AuxStruct22 n) : ℝ :=
  ‖MvPolynomial.eval ξ Δ‖ / (1 + aux_sym_1914 ξ) ^ (Δ.totalDegree + 1)

section Polynomial
variable (Δ : MvPolynomial (Fin n) ℂ) (ξ : AuxStruct22 n)

theorem aux_le_lem_6781 : 0 ≤ aux_sym_177 Δ ξ :=
  div_nonneg (norm_nonneg _) (pow_pos (lt_of_complex_lem_25 ξ) _).le

theorem mvpoly_eval_iff_lem_2 : 0 < aux_sym_177 Δ ξ ↔ MvPolynomial.eval ξ Δ ≠ 0 := by
  rw [aux_sym_177, div_pos_iff_of_pos_right (pow_pos (lt_of_complex_lem_25 ξ) _), norm_pos_iff]

theorem mvpoly_norm_le_lem_4 : aux_sym_177 Δ ξ ≤ ‖MvPolynomial.eval ξ Δ‖ :=
  div_le_self (norm_nonneg _) (one_le_pow₀ (aux_le_lem_1620 ξ))

theorem mvpoly_norm_eq_lem : ‖MvPolynomial.eval ξ Δ‖ = aux_sym_177 Δ ξ * (1 + aux_sym_1914 ξ) ^ (Δ.totalDegree + 1) :=
  (div_mul_cancel₀ _ (pow_pos (lt_of_complex_lem_25 ξ) _).ne').symm

theorem mvpoly_norm_iff_lem (a : ℕ) (t C : ℝ) : aux_sym_177 Δ ξ ^ a * t ≤ C ↔
    ‖MvPolynomial.eval ξ Δ‖ ^ a * t ≤ C * (1 + aux_sym_1914 ξ) ^ (a * (Δ.totalDegree + 1)) := by
  rw [aux_sym_177, div_pow, div_mul_eq_mul_div, ← pow_mul', div_le_iff₀ (pow_pos (lt_of_complex_lem_25 ξ) _)]

theorem aux_le_lem_1830 : ∃ K ≥ (1 : ℝ), ∀ ξ, aux_sym_177 Δ ξ * (1 + aux_sym_1914 ξ) ≤ K := by
  obtain ⟨C, -, hC⟩ := norm_eval_le_of_complex_lem Δ
  refine ⟨max C 1, le_max_right _ _, fun ξ => le_trans ?_ (le_max_left _ _)⟩
  have h := hC ξ
  rw [mvpoly_norm_eq_lem, pow_succ', ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (pow_pos (lt_of_complex_lem_25 ξ) _)

theorem aux_le_lem_8120 : ∃ K ≥ (1 : ℝ), ∀ ξ, aux_sym_177 Δ ξ ≤ K := by
  obtain ⟨K, hK, h⟩ := aux_le_lem_1830 Δ
  exact ⟨K, hK, fun ξ => (le_mul_of_one_le_right (aux_le_lem_6781 Δ ξ) (aux_le_lem_1620 ξ)).trans (h ξ)⟩

theorem aux_le_lem_6205 {a b : ℕ} (hab : a ≤ b) : ∃ K ≥ (1 : ℝ), ∀ ξ, aux_sym_177 Δ ξ ^ b ≤ K * aux_sym_177 Δ ξ ^ a := by
  obtain ⟨K, hK, h⟩ := aux_le_lem_8120 Δ
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hab
  refine ⟨K ^ c, one_le_pow₀ hK, fun ξ => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (aux_le_lem_6781 Δ ξ) (h ξ) c) (pow_nonneg (aux_le_lem_6781 Δ ξ) a)

end Polynomial

variable {X : Type} {U : aux_sym_2191 X n}

theorem mvpoly_norm_lem {x : X} (hx : MvPolynomial.eval (U.p x) U.Δ ≠ 0) : -Real.log (aux_sym_177 U.Δ (U.p x)) =
    (U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ := by
  rw [aux_sym_177, Real.log_div (norm_ne_zero_iff.2 hx) (pow_pos (lt_of_complex_lem_25 _) _).ne', Real.log_pow, aux_sym_2191.α]
  push_cast
  ring

variable [TopologicalSpace X]

theorem of_complex_norm_lem_16 {f : X → ℂ} (hf : U.aux_sym_8435 f) {a : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, aux_sym_177 U.Δ (U.p x) ^ a * ‖f x‖ ≤ C) : U.AuxNs3221 f :=
  ⟨hf, a, C, fun x hx => (mvpoly_norm_iff_lem _ _ _ _ _).1 (h x hx)⟩

theorem norm_le_of_complex_lem_51 {ι : Type*} [Finite ι] {F : ι → X → ℂ} (h : ∀ i, U.AuxNs3221 (F i)) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ U.Ω, aux_sym_177 U.Δ (U.p x) ^ a * ‖F i x‖ ≤ C := by
  obtain ⟨a, C, hC, hb⟩ := mvpoly_norm_le_of_complex_lem_6 h
  exact ⟨a, C, hC, fun i x hx => (mvpoly_norm_iff_lem _ _ _ _ _).2 (hb i x hx)⟩

theorem le_of_complex_lem_78 (fl : mvpolyComplexNormDef_6) (hU : U.mvpolyEvalDef_9) {r : ℕ} {W : Fin r → X → ℂ}
    (hW : ∀ i, U.AuxNs3221 (W i)) (h : ∀ x ∈ U.Ω, 0 < aux_sym_273 W x) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ U.Ω, aux_sym_177 U.Δ (U.p x) ^ a ≤ C * aux_sym_273 W x := by
  obtain ⟨a, C, hC⟩ := fl n X U r W hU hW h
  refine ⟨a, max C 1, lt_max_of_lt_right one_pos, fun x hx => ?_⟩
  have h₁ : aux_sym_177 U.Δ (U.p x) ^ a * 1 ≤ C * aux_sym_273 W x := by
    rw [mvpoly_norm_iff_lem, mul_one, mul_right_comm]
    exact hC x hx
  rw [mul_one] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h x hx).le)

end aux_sym_5167.aux_sym_7962.AuxNs362
