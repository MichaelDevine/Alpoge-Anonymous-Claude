import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
set_option autoImplicit false

namespace CanonicalHeights.P.CombinatoricsGraphNs468
open CoreArithmeticNs1168.K
open Matrix hiding vec
theorem combinatoricsGraphDef_634 (x : Fin 4) : ∃ (y : Fin 4) (z : ℤ), -(((x : ℕ) : ℝ) / (4 : ℕ)) = ((y : ℕ) : ℝ) / (4 : ℕ) + z := by
  fin_cases x
  exacts [⟨0, 0, by norm_num⟩, ⟨3, -1, by norm_num⟩, ⟨2, -1, by norm_num⟩, ⟨1, -1, by norm_num⟩]
theorem mvpoly_poly_eq_lem_14 {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} (s : MatrixLinearNs1282 W) (b : MatrixLinearNs1568 (Fin h) 4) :
    ∃ (b' : MatrixLinearNs1568 (Fin h) 4) (t : ℚ), ∀ a, suppCoeffDef 4 W (-a) b = ex t * suppCoeffDef 4 W a b' := by
  choose y z c using combinatoricsGraphDef_634
  let b' : MatrixLinearNs1568 (Fin h) 4 := (y ∘ b.1, y ∘ b.2)
  let l : (Fin h → ℤ) × (Fin h → ℤ) := (z ∘ b.1, z ∘ b.2)
  have q : -IsConvexMeasureExistsPred2 b = IsConvexMeasureExistsPred2 b' + polynomial_rings_ne_zero_of_matrix_abs_lem l := Prod.ext (funext fun i => c _) (funext fun i => c _)
  obtain ⟨t, ht⟩ : ∃ t : ℚ, sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) (IsConvexMeasureExistsPred2 b') = t :=
    ⟨(fun i => (l.1 i : ℚ)) ⬝ᵥ (PolynomialRingsNs410.polynomialRingsDef_1072 b').2 - (fun i => (l.2 i : ℚ)) ⬝ᵥ (PolynomialRingsNs410.polynomialRingsDef_1072 b').1, by simp [sym, polynomial_rings_ne_zero_of_matrix_abs_lem, IsConvexMeasureExistsPred2, PolynomialRingsNs410.polynomialRingsDef_1072, dotProduct]⟩
  refine ⟨b', (l.1 ⬝ᵥ l.2 : ℤ) - t, fun a => ?_⟩
  have k := congrFun (core_arithmetic_eq_of_matrix_lem_796 1 (IsConvexMeasureExistsPred2 b') (polynomial_rings_ne_zero_of_matrix_abs_lem l) (CoreArithmeticNs1168.K.CoreArithmeticNs1748 W)) (((4 : ℕ) : ℝ) • a)
  rw [s.complex_analytic_eq_lem_544, ← q, ht] at k
  have e1 : suppCoeffDef 4 W (-a) b = mvpoly_poly_eq_lem_4 1 (-IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1168.K.CoreArithmeticNs1748 W) (((4 : ℕ) : ℝ) • a) := by
    have : sym (IsConvexMeasureExistsPred2 b) (-(((4 : ℕ) : ℝ) • a)) = sym (-IsConvexMeasureExistsPred2 b) (((4 : ℕ) : ℝ) • a) := by simp [sym]
    unfold suppCoeffDef mvpoly_poly_eq_lem_4
    rw [smul_neg, this, ← complex_analytic_eq_lem_968, neg_add, neg_neg]
  refine mul_left_cancel₀ (matrix_linear_ne_zero_lem_362 ((1 : ℝ) * ((t : ℝ) : ℂ))) ?_
  rw [e1, ← mul_assoc, ← matrix_linear_eq_lem_4958, show ((1 : ℝ) * ((t : ℝ) : ℂ) + (((l.1 ⬝ᵥ l.2 : ℤ) - t : ℚ) : ℂ)) = ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) by
    rw [Rat.cast_sub, Rat.cast_intCast, Complex.ofReal_ratCast, Complex.ofReal_one]; ring, matrix_linear_eq_lem_3028]
  refine k.symm.trans ?_
  simp only [suppCoeffDef, mvpoly_poly_eq_lem_4, Pi.smul_apply, smul_eq_mul]
  ring
theorem matrix_linear_prop_of_matrix_lem : IsMatrixLinearEqPred658 fun x _ _ => ∃ J : Matrix _ _ Q, (∀ a, ConvexMeasureNs1122 (x (-a)) (J *ᵥ x a)) ∧ ∀ a, 2 • a = 0 → J *ᵥ x a = x a := by
  intro h e W c ε θ finrankDef_12 T _ x τ ρ P
  choose σ t ht using CombinatoricsGraphNs468.mvpoly_poly_eq_lem_14 finrankDef_12.sg
  let J : Matrix (MatrixLinearNs1568 (Fin h) 4) (MatrixLinearNs1568 (Fin h) 4) Q := of fun b j => if j = σ b then ε (t b) else 0
  have matrix_eq_zero_lem_168 : ∀ y b, (J *ᵥ y) b = ε (t b) * y (σ b) := fun y b => by simp [J, mulVec, dotProduct]
  have ne : ∀ {v} {s : ℂ} {y}, suppCoeffDef 4 W v = s • y → s ≠ 0 := fun {v s y} k z =>
    finrankDef_12.sg.abelian_heights_ne_zero_lem_360 (m := 4) (by decide) (by norm_num) v (by rw [k, z, zero_smul])
  have key : ∀ a v (s : ℂ), suppCoeffDef 4 W v = s • (e ∘ x a) → ∀ b, suppCoeffDef 4 W (-v) b = s * e ((J *ᵥ x a) b) := fun a v s k b => by
    rw [ht, k, matrix_eq_zero_lem_168, map_mul, finrankDef_12.ex]
    simp only [Pi.smul_apply, Function.comp, smul_eq_mul]
    ring
  refine ⟨J, fun a => ?_, fun a a2 => ?_⟩ <;> obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := QuotientAddGroup.mk_surjective (ρ a) <;>
    obtain ⟨s, k⟩ := P.val a v core_arithmetic_eq_lem_15176.symm
  · obtain ⟨s', k'⟩ := P.val (-a) (-v) (by rw [map_neg, ← core_arithmetic_eq_lem_15176]; rfl)
    have w : ∀ b, s' * e (x (-a) b) = s * e ((J *ᵥ x a) b) := fun b => (congrFun k' b).symm.trans (key a v s k b)
    obtain ⟨b, matrix_linear_eq_lem_4104⟩ := Function.ne_iff.1 (finrankDef_12.sg.abelian_heights_ne_zero_lem_360 (m := 4) (by decide) (by norm_num) (-v))
    have mvpoly_poly_eq_lem_1986 : s' * e (x (-a) b) ≠ 0 := fun z => matrix_linear_eq_lem_4104 ((congrFun k' b).trans z)
    have polynomial_rings_eq_lem_4406 : (J *ᵥ x a) b ≠ 0 := fun z => mvpoly_poly_eq_lem_1986 (by rw [w, z, map_zero, mul_zero])
    refine ⟨x (-a) b / (J *ᵥ x a) b, div_ne_zero (fun z => mvpoly_poly_eq_lem_1986 (by rw [z, map_zero, mul_zero])) polynomial_rings_eq_lem_4406, funext fun i => e.injective
      (mul_left_cancel₀ (ne k') ?_)⟩
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, ← mul_assoc, ← mul_div_assoc, w, w, mul_div_cancel_right₀ _ ((map_ne_zero e).2 polynomial_rings_eq_lem_4406)]
  · have m : v + v ∈ SchemesCurvesNs286.T.CoreArithmeticNs1946 h := (QuotientAddGroup.eq_zero_iff _).1 (by
      rw [QuotientAddGroup.mk_add, core_arithmetic_eq_lem_15176, ← map_add, ← two_nsmul, a2, map_zero])
    obtain ⟨l, hl⟩ : ∃ l, polynomial_rings_ne_zero_of_matrix_abs_lem l = v + v := AddSubgroup.closure_induction (fun _ m => m) ⟨0, by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]⟩
      (by rintro _ _ - - ⟨l, rfl⟩ ⟨l', rfl⟩; exact ⟨l + l', by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]⟩)
      (by rintro _ - ⟨l, rfl⟩; exact ⟨-l, by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]⟩) m
    have w := finrankDef_12.sg.complex_analytic_eq_lem_546 (m := 4) (by decide) (-v) l
    have z : sym (-v) (v + v) = 0 := by simp [sym, dotProduct_comm v.1 v.2]
    rw [hl, neg_add_cancel_left, z, Complex.ofReal_zero, mul_zero, matrix_linear_ne_zero_lem_322, one_smul] at w
    exact funext fun b => e.injective (mul_left_cancel₀ (ne k) ((key a v s k b).symm.trans (congrFun (w.symm.trans k) b)))
end CanonicalHeights.P.CombinatoricsGraphNs468
