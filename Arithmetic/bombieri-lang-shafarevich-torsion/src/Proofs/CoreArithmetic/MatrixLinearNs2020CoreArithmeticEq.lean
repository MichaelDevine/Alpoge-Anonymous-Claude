import Proofs.ComplexAnalytic.CoreArithmeticNs2522ComplexAnalyticEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs2522SubmoduleMatrixExists

namespace CoreArithmeticNs2522.AbelianHeightsNs4.MatrixLinearNs2020

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {e : V (Fin g) →ₗ[ℝ] V (Fin g)}

theorem core_arithmetic_eq_lem_1980 (he : ComplexAnalyticNs156 Ω e) (a b : V (Fin g)) :
    sym (a - e a) (b - e b) + sym (e a) (e b) = sym a b := by
  have h₁ : sym (e a) (e b) = sym a (e b) := by rw [he.adjoint, he.idempotent]
  have h₂ : sym (e a) b = sym a (e b) := he.adjoint a b
  simp only [sym, Prod.fst_sub, Prod.snd_sub, sub_dotProduct, dotProduct_sub] at h₁ h₂ ⊢
  linarith

theorem core_arithmetic_eq_lem_16162 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (he : ComplexAnalyticNs156 Ω e) {L : AddSubgroup (PolynomialRingsStruct384 (Fin g))}
    {F₁ F₂ : V (Fin g) → ℂ} (c : ℕ) (h₁ : MatrixLinearNs1424 Ω (MatrixLinearNs2444 (Fin g)) (2 ^ 2) F₁)
    (h₂ : MatrixLinearNs1424 Ω (MatrixLinearNs2444 (Fin g)) (2 ^ 2) F₂)
    (int : ∀ l ∈ L, (∃ m, (c : ℝ) • (linear_recurrence_eq_of_computable_lem l - e (linear_recurrence_eq_of_computable_lem l)) = polynomial_rings_ne_zero_of_matrix_abs_lem m) ∧ ∃ m, (c : ℝ) • e (linear_recurrence_eq_of_computable_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem m) :
    MatrixLinearNs1424 Ω L ((2 * c) ^ 2) fun x => F₁ ((c : ℝ) • (x - e x)) * F₂ ((c : ℝ) • e x) := by
  obtain ⟨N, hN⟩ := he.linear
  obtain ⟨N', hN'⟩ := he.complex_analytic_eq_lem_8.linear
  have scale (a b : V (Fin g)) : ((2 ^ 2 : ℕ) : ℝ) * sym ((c : ℝ) • (a - e a)) ((c : ℝ) • (b - e b)) +
      ((2 ^ 2 : ℕ) : ℝ) * sym ((c : ℝ) • e a) ((c : ℝ) • e b) = (((2 * c) ^ 2 : ℕ) : ℝ) * sym a b := by
    rw [PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_7888, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_7888, ← core_arithmetic_eq_lem_1980 he a b]
    push_cast
    ring
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · have := ComplexAnalyticNs154.sum_prod_mem_of_mvpoly_poly_lem h_step_hyp_61992 (α := Fin 2) (W := fun _ => Ω) (fun _ => h_step_hyp_61992) (l := fun _ => (c : ℝ) ^ 2 * ((2 ^ 2 : ℕ) : ℝ))
      (G := ![fun y => F₁ ((c : ℝ) • y), fun y => F₂ ((c : ℝ) • y)])
      (Fin.forall_fin_two.2 ⟨matrix_linear_eq_lem_756 h₁.1 _, matrix_linear_eq_lem_756 h₂.1 _⟩) ![LinearMap.id - e, e] ![N', N]
      (Fin.forall_fin_two.2 ⟨hN', hN⟩) (k := (((2 * c) ^ 2 : ℕ) : ℝ)) (fun a b => by
        rw [Fin.sum_univ_two, ← scale]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.sub_apply, LinearMap.id_apply,
          PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_7888]
        ring)
    convert this using 1
    funext x
    simp [Fin.prod_univ_two]
  · obtain ⟨⟨m₁, hm₁⟩, m₂, hm₂⟩ := int l hl
    have e₁ := congrFun (h₁.2 _ (inj_mem_lem_12 m₁)) ((c : ℝ) • (x - e x))
    have e₂ := congrFun (h₂.2 _ (inj_mem_lem_12 m₂)) ((c : ℝ) • e x)
    simp only [mvpoly_poly_eq_lem_4, core_arithmetic_iff_lem_200] at e₁ e₂ ⊢
    have s₁ : (c : ℝ) • (x + linear_recurrence_eq_of_computable_lem l - e (x + linear_recurrence_eq_of_computable_lem l)) = (c : ℝ) • (x - e x) + polynomial_rings_ne_zero_of_matrix_abs_lem m₁ := by
      rw [← hm₁, map_add, ← smul_add]
      congr 1
      abel
    have s₂ : (c : ℝ) • e (x + linear_recurrence_eq_of_computable_lem l) = (c : ℝ) • e x + polynomial_rings_ne_zero_of_matrix_abs_lem m₂ := by rw [← hm₂, map_add, smul_add]
    have hex : ex (((((2 * c) ^ 2 : ℕ) : ℝ) : ℂ) * (sym (linear_recurrence_eq_of_computable_lem l) x : ℂ)) =
        ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (sym (polynomial_rings_ne_zero_of_matrix_abs_lem m₁) ((c : ℝ) • (x - e x)) : ℂ)) *
          ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (sym (polynomial_rings_ne_zero_of_matrix_abs_lem m₂) ((c : ℝ) • e x) : ℂ)) := by
      rw [← PolynomialRingsNs1402.artin_galois_eq_lem_10166, ← hm₁, ← hm₂]
      congr 1
      exact_mod_cast (scale (linear_recurrence_eq_of_computable_lem l) x).symm
    rw [s₁, s₂, ← e₁, ← e₂, hex]
    ring

end CoreArithmeticNs2522.AbelianHeightsNs4.MatrixLinearNs2020
