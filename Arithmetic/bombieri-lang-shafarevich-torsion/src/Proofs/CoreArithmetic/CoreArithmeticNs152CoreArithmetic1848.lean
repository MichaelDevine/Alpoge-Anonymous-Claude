import Proofs.AbelianHeights.CoreArithmeticNs2522LogHeightExistsPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixIff8
import Proofs.AbelianHeights.CoreArithmeticNs2522BoundsLogHeightFinrank

namespace CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs152

open CoreArithmeticNs1168.K Matrix

open private abelian_heights_eq_of_compact_matrix_lem from Proofs.AbelianHeights.CoreArithmeticNs2522LogHeightExistsPart2
open private diff_eq_lem_98 from Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixIff8

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem core_arithmetic_prop_lem_1848 (X : PolynomialRingsNs1366 g k Γ) {q : ℕ} {F : V (Fin g) → ℂ}
    (h : MatrixLinearNs1424 X.Ω X.lattice q F) : CoreArithmeticNs2522.AbelianHeightsNs520 k X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  have mem : ((fun i => (l.1 i : ℚ)), fun i => (l.2 i : ℚ)) ∈ PolynomialRingsNs410.MatrixLinearNs2444 (Fin g) := by
    simp only [PolynomialRingsNs410.MatrixLinearNs2444, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const,
      AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun i => ⟨l.1 i, by simp⟩, fun i => ⟨l.2 i, by simp⟩⟩
  convert h.2 _ (X.exponent _ mem) using 2
  ext i <;> simp [PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem, polynomial_rings_ne_zero_of_matrix_abs_lem]

private theorem core_arithmetic_eq_of_matrix_lem_404 {Ω : Matrix (Fin g) (Fin g) ℂ} {N M : ℕ} (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hN : Even N)
    (b : MatrixLinearNs1568 (Fin g) N) : CoreArithmeticNs2522.AbelianHeightsNs520 M Ω (N ^ 2) fun a => suppCoeffDef N Ω a b := by
  refine ⟨⟨fun z => abelianHeightsDef_556 N Ω z b, differentiable_pi.1 (diff_eq_lem_98 h_step_hyp_61992 N) b, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · beta_reduce
    rw [congrFun (h_step_hyp_61992.complex_analytic_eq_lem_190 N a) b, Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl
  · have e1 : (M : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l = polynomial_rings_ne_zero_of_matrix_abs_lem ((M : ℤ) • l) := by
      ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]
    rw [mvpoly_poly_eq_lem_4, e1, congrFun (h_step_hyp_61992.complex_analytic_eq_lem_546 hN a _) b, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166,
      matrix_linear_eq_zero_lem_1178]
    push_cast
    rw [show ((N : ℂ) ^ 2 * -(sym a (polynomial_rings_ne_zero_of_matrix_abs_lem ((M : ℤ) • l)) : ℂ) + (N : ℂ) ^ 2 * (sym a (polynomial_rings_ne_zero_of_matrix_abs_lem ((M : ℤ) • l)) : ℂ)) = 0 by
      ring, PolynomialRingsNs1402.torus_fourier_ne_zero_lem, one_mul]

theorem core_arithmetic_ne_zero_of_matrix_lem_4 {Ω : Matrix (Fin g) (Fin g) ℂ} {ι : Type} [Fintype ι] {N M : ℕ} (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hN : Even N)
    (N₀ : N ≠ 0) (M₀ : M ≠ 0) {P : ι → V (Fin g) → ℂ} (hP : ∀ l, CoreArithmeticNs2522.AbelianHeightsNs520 M Ω (N ^ 2) (P l)) :
    ∃ φ : (Fin g → ℂ) → ι ⊕ MatrixLinearNs1568 (Fin g) N → ℂ, Cone Set.univ φ ∧
      ∀ a, ∃ e : ℂ, e ≠ 0 ∧ ∀ l, P l a = e * φ (convex_measure_exists_lem_240 Ω a) (.inl l) := by
  obtain ⟨R, hR⟩ := h_step_hyp_61992.polynomial_rings_prop_lem_1754
  have E := core_arithmetic_eq_lem_1250 h_step_hyp_61992 hN N₀
  choose f hf e using fun l => (hP l).artin_galois_prop_lem_1672
  let φ : (Fin g → ℂ) → ι ⊕ MatrixLinearNs1568 (Fin g) N → ℂ := fun z => Sum.elim (f · z) (abelianHeightsDef_556 N Ω z)
  have fac (l a) : P l a = ex ((N : ℂ) ^ 2 * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)) * φ (convex_measure_exists_lem_240 Ω a) (.inl l) := by
    rw [e]
    push_cast
    rfl
  let ψ : ι ⊕ MatrixLinearNs1568 (Fin g) N → V (Fin g) → ℂ := fun j a => Sum.elim (P · a) (suppCoeffDef N Ω a) j
  have value (a) : (ψ · a) = ex ((N : ℂ) ^ 2 * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)) • φ (R a) := funext fun j => by
    rw [hR]
    cases j with
    | inl l => exact fac l a
    | inr b => exact congrFun (h_step_hyp_61992.complex_analytic_eq_lem_190 N a) b
  have h_diff_hyp_18 : Differentiable ℂ φ := differentiable_pi.2 fun j => by
    cases j with
    | inl l => exact hf l
    | inr b => exact differentiable_pi.1 E.differentiable b
  let W : (ι ⊕ MatrixLinearNs1568 (Fin g) N → ℂ) →L[ℂ] (MatrixLinearNs1568 (Fin g) N → ℂ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (.inr b)
  have comp : abelianHeightsDef_556 N Ω = W ∘ φ := rfl
  have compact : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ z ∈ Set.univ, ∃ w ∈ C, ∃ c : ℂ, φ z = c • φ w := by
    have hψ (j) : CoreArithmeticNs2522.AbelianHeightsNs520 M Ω (N ^ 2) (ψ j) := by
      cases j with
      | inl l => exact hP l
      | inr b => exact core_arithmetic_eq_of_matrix_lem_404 h_step_hyp_61992 hN b
    obtain ⟨C, hC, cover⟩ := abelian_heights_eq_of_compact_matrix_lem h_step_hyp_61992 E M₀ hψ
    refine ⟨_, hC.image R.continuous, Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨x, rfl⟩ := R.surjective z
    obtain ⟨a, ha, c, hc⟩ := cover x
    rw [value, value, ← eq_inv_smul_iff₀ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _), smul_smul, smul_smul] at hc
    exact ⟨_, ⟨a, ha, rfl⟩, _, hc⟩
  refine ⟨φ, ⟨isOpen_univ, isPreconnected_univ, analytic_prop_of_diff_on_diff_lem_2 isOpen_univ h_diff_hyp_18.differentiableOn,
    fun z _ o => E.ne_zero z (by rw [comp, Function.comp_apply, o, map_zero]), compact,
    fun z _ t c ht => E.deriv_eq_zero_fld z t c (by
      rw [comp, (W.hasFDerivAt.comp z (h_diff_hyp_18 z).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, ht, map_smul,
        Function.comp_apply])⟩, fun a => ⟨_, PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _, fun l => fac l a⟩⟩

end CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs152
