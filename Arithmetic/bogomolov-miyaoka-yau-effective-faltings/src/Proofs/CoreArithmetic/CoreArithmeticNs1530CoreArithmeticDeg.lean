import Proofs.CoreArithmetic.CoreArithmeticNs1530CoreArithmeticIff

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1530
open ArtinGaloisNs1868.V

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CoreArithmeticNs2252 k F]
variable {E : CoreArithmeticNs1746 k F} {y₀ y₁ : F}

theorem core_arithmetic_prop_of_deg_lem (sumDef_200 : y₀ ≠ 0) (matrix_linear_prop_lem_1800 : ∀ P, P.1 y₀ = WithZero.exp (E P) ∨ P.1 y₁ = WithZero.exp (E P))
    (hE : 0 < E.degree) : Transcendental k (y₁ / y₀) := by
  rw [artin_galois_iff_lem_116]
  rintro ⟨c, hc⟩
  have e : y₁ = algebraMap k F c * y₀ := by rw [hc, div_mul_cancel₀ _ sumDef_200]
  have h : ∀ P : CoreArithmeticNs226 k F, P.1 y₀ = WithZero.exp (E P) := fun P => by
    rcases matrix_linear_prop_lem_1800 P with h | h
    · exact h
    · rcases eq_or_ne c 0 with rfl | c0
      · simp only [e, map_zero, zero_mul] at h; exact absurd h.symm WithZero.exp_ne_zero
      · rwa [e, map_mul, P.2.2 c c0, one_mul] at h
  have d : val_iff_lem_160 k y₀ = -E := Finsupp.ext fun P => by rw [supp_eq_lem_4, artin_galois_ne_zero_of_val_lem (h P), Finsupp.neg_apply]
  have := deriv_deg_le_of_mvpoly_poly_lem (k := k) y₀
  rw [d, map_neg] at this
  omega

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem core_arithmetic_ne_lem_40 (sumDef_200 : y₀ ≠ 0) (a : k) : y₁ - a • y₀ = y₀ * (y₁ / y₀ - algebraMap k F a) := by
  rw [Algebra.smul_def]; field_simp

theorem core_arithmetic_eq_lem_4052 (hy₀ : y₀ ∈ matrixDef_200 E) {P : CoreArithmeticNs226 k F} (h : P.1 y₀ ≠ WithZero.exp (E P))
    (h1 : P.1 y₁ = WithZero.exp (E P)) (a : k) : P.1 (y₁ - a • y₀) = WithZero.exp (E P) := by
  rw [← h1]
  refine Valuation.map_eq_of_sub_lt _ ?_
  rw [sub_sub_cancel_left, Valuation.map_neg, Algebra.smul_def, map_mul, h1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (abs_le_lem_1042 P a)) (lt_of_le_of_ne (artin_galois_iff_lem_392.1 hy₀ P) h)

theorem core_arithmetic_le_lem_4808 (hy₀ : y₀ ∈ matrixDef_200 E) (sumDef_200 : y₀ ≠ 0)
    (matrix_linear_prop_lem_1800 : ∀ P, P.1 y₀ = WithZero.exp (E P) ∨ P.1 y₁ = WithZero.exp (E P)) (hg : Transcendental k (y₁ / y₀))
    {a : k} (polynomialRingsDef_692 : ∀ P : CoreArithmeticNs226 k F, P.1 (y₁ / y₀ - algebraMap k F a) < 1 → P.nat_deg_exists_lem (y₁ / y₀ - algebraMap k F a) = 1)
    (P : CoreArithmeticNs226 k F) : P.nat_deg_exists_lem (y₁ - a • y₀) + E P ≤ 1 := by
  have ga : y₁ / y₀ - algebraMap k F a ≠ 0 := fun h => hg (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  by_cases h : P.1 y₀ = WithZero.exp (E P)
  · rw [core_arithmetic_ne_lem_40 sumDef_200, P.artin_galois_ne_zero_lem_4 sumDef_200 ga, artin_galois_ne_zero_of_val_lem h]
    by_cases h' : P.1 (y₁ / y₀ - algebraMap k F a) < 1
    · rw [polynomialRingsDef_692 P h']; omega
    · have := (P.val_lt_lem_2 ga).not.2 h'; omega
  · rw [artin_galois_ne_zero_of_val_lem (core_arithmetic_eq_lem_4052 hy₀ h ((matrix_linear_prop_lem_1800 P).resolve_left h) a)]; omega

theorem core_arithmetic_eq_lem_4798 (hy₀ : y₀ ∈ matrixDef_200 E) (hy₁ : y₁ ∈ matrixDef_200 E) (sumDef_200 : y₀ ≠ 0)
    (matrix_linear_prop_lem_1800 : ∀ P, P.1 y₀ = WithZero.exp (E P) ∨ P.1 y₁ = WithZero.exp (E P)) {α β : k} (hαβ : α ≠ β)
    (P : CoreArithmeticNs226 k F) : P.1 (y₁ - α • y₀) = WithZero.exp (E P) ∨ P.1 (y₁ - β • y₀) = WithZero.exp (E P) := by
  by_cases h : P.1 y₀ = WithZero.exp (E P)
  · have g1 : P.1 (y₁ / y₀) ≤ 1 := by
      rw [map_div₀, h, div_le_one₀ WithZero.exp_pos]; exact artin_galois_iff_lem_392.1 hy₁ P
    have abelianHeightsDef_260 : ∀ a : k, P.1 (y₁ / y₀ - algebraMap k F a) ≤ 1 := fun a => Valuation.map_sub_le _ g1 (abs_le_lem_1042 P a)
    rw [core_arithmetic_ne_lem_40 sumDef_200, core_arithmetic_ne_lem_40 sumDef_200, map_mul, map_mul, h]
    by_contra c
    simp only [not_or] at c
    have l : ∀ a : k, P.1 (y₁ / y₀ - algebraMap k F a) ≠ 1 → P.1 (y₁ / y₀ - algebraMap k F a) < 1 :=
      fun a h' => lt_of_le_of_ne (abelianHeightsDef_260 a) h'
    have lα := l α fun e => c.1 (by rw [e, mul_one])
    have h_eq_hyp_9620 := l β fun e => c.2 (by rw [e, mul_one])
    have := Valuation.map_sub_lt _ h_eq_hyp_9620 lα
    rw [sub_sub_sub_cancel_left, ← map_sub, P.2.2 _ (sub_ne_zero.2 hαβ)] at this
    exact lt_irrefl _ this
  · exact .inl (core_arithmetic_eq_lem_4052 hy₀ h ((matrix_linear_prop_lem_1800 P).resolve_left h) α)

section IsAbsExistsPred204
variable {P : CoreArithmeticNs226 k F} {τ : F} (hτ : P.1 τ = WithZero.exp (E P))
  (j₀ : P.1 (y₀ - τ) ≤ WithZero.exp (E P - 2)) (j₁ : P.1 (y₁ - τ * (1 + P.u)) ≤ WithZero.exp (E P - 2))
include hτ j₀ j₁

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem core_arithmetic_le_lem_4820 (a : k) : P.1 (y₁ - a • y₀ - algebraMap k F (1 - a) * τ) ≤ WithZero.exp (E P - 1) := by
  have le : WithZero.exp (E P - 2) ≤ WithZero.exp (E P - 1) := WithZero.exp_le_exp.2 (by omega)
  rw [show y₁ - a • y₀ - algebraMap k F (1 - a) * τ = (y₁ - τ * (1 + P.u)) - a • (y₀ - τ) + τ * P.u by
    simp only [Algebra.smul_def, map_sub, map_one]; ring]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ (j₁.trans le) ?_) ?_
  · rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' (abs_le_lem_1042 P a)).trans (j₀.trans le)
  · rw [map_mul, hτ, P.artin_galois_ne_zero_lem_570.1, ← WithZero.exp_add]; exact le_of_eq (congrArg WithZero.exp (by omega))

theorem core_arithmetic_eq_lem_19480 {a : k} (ha : a ≠ 1) : P.1 (y₁ - a • y₀) = WithZero.exp (E P) := by
  have e : P.1 (algebraMap k F (1 - a) * τ) = WithZero.exp (E P) := by
    rw [map_mul, P.2.2 _ (sub_ne_zero.2 ha.symm), one_mul, hτ]
  rw [← e]
  exact Valuation.map_eq_of_sub_lt _ ((core_arithmetic_le_lem_4820 hτ j₀ j₁ a).trans_lt
    (by rw [e]; exact WithZero.exp_lt_exp.2 (by omega)))

omit [CoreArithmeticNs2252 k F] in
theorem core_arithmetic_ne_zero_lem_290 (a : k) : P.ev ((y₁ - a • y₀) / τ) = 1 - a := by
  have h_lt_hyp_930 : τ ≠ 0 := core_arithmetic_ne_zero_lem_280 hτ
  refine P.mvpoly_poly_eq_lem_994 ?_
  rw [show (y₁ - a • y₀) / τ - algebraMap k F (1 - a) = (y₁ - a • y₀ - algebraMap k F (1 - a) * τ) / τ by
    field_simp, map_div₀, hτ, div_lt_one₀ WithZero.exp_pos]
  exact (core_arithmetic_le_lem_4820 hτ j₀ j₁ a).trans_lt (WithZero.exp_lt_exp.2 (by omega))

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem core_arithmetic_eq_lem_18238 : P.1 (y₁ - y₀) = WithZero.exp (E P - 1) := by
  have e : P.1 (τ * P.u) = WithZero.exp (E P - 1) := by
    rw [map_mul, hτ, P.artin_galois_ne_zero_lem_570.1, ← WithZero.exp_add]; exact congrArg WithZero.exp (by omega)
  rw [← e]
  refine Valuation.map_eq_of_sub_lt _ ?_
  rw [show y₁ - y₀ - τ * P.u = (y₁ - τ * (1 + P.u)) - (y₀ - τ) by ring, e]
  exact (Valuation.map_sub_le _ j₁ j₀).trans_lt (WithZero.exp_lt_exp.2 (by omega))

theorem core_arithmetic_eq_lem_22534 {α β : k} (hα : α ≠ 1) (hαβ : α ≠ β) :
    P.nat_deg_exists_lem ((y₁ - β • y₀) / (y₁ - α • y₀) - algebraMap k F ((1 - β) / (1 - α))) = 1 := by
  have z0 : y₁ - α • y₀ ≠ 0 := core_arithmetic_ne_zero_lem_280 (core_arithmetic_eq_lem_19480 hτ j₀ j₁ hα)
  have hc : (1 - β) / (1 - α) * (1 - α) = 1 - β := div_mul_cancel₀ _ (sub_ne_zero.2 hα.symm)
  have hc' : algebraMap k F ((1 - β) / (1 - α)) * (1 - algebraMap k F α) = 1 - algebraMap k F β := by
    rw [← map_one (algebraMap k F), ← map_sub, ← map_sub, ← map_mul, hc]
  have c1 : (1 : k) - (1 - β) / (1 - α) ≠ 0 := by
    intro h
    rw [sub_eq_zero, eq_div_iff (sub_ne_zero.2 hα.symm), one_mul] at h
    exact hαβ (sub_right_injective h)
  rw [show (y₁ - β • y₀) / (y₁ - α • y₀) - algebraMap k F ((1 - β) / (1 - α)) =
      algebraMap k F (1 - (1 - β) / (1 - α)) * (y₁ - y₀) / (y₁ - α • y₀) by
    rw [eq_div_iff z0, sub_mul, div_mul_cancel₀ _ z0]
    simp only [Algebra.smul_def, map_sub, map_one]
    linear_combination (-y₀) * hc']
  have v : P.1 (algebraMap k F (1 - (1 - β) / (1 - α)) * (y₁ - y₀) / (y₁ - α • y₀)) = WithZero.exp (-1) := by
    rw [map_div₀, map_mul, P.2.2 _ c1, one_mul, core_arithmetic_eq_lem_18238 hτ j₀ j₁, core_arithmetic_eq_lem_19480 hτ j₀ j₁ hα, ← WithZero.exp_sub]
    exact congrArg WithZero.exp (by omega)
  rw [artin_galois_ne_zero_of_val_lem v, neg_neg]

end IsAbsExistsPred204

end Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1530
