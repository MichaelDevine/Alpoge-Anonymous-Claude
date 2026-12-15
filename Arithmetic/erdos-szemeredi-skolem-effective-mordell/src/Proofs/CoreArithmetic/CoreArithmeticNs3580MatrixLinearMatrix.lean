import Proofs.CoreArithmetic.PolynomialRingsNs410ConvexMeasureExists
import Proofs.CoreArithmetic.ArtinGaloisNs790
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap

namespace PolynomialRingsNs410.CoreArithmeticNs3580

open Complex ComplexConjugate NumberField ArtinGaloisNs790 SchemesCurvesNs36 CoreArithmeticNs1168 CoreArithmeticNs1168.K
variable {σ σ' : RingAut ℂ} {τ τ' : ℂ} {κ N M M₀ L : ℕ} {F G W : ℂ → ℂ} {e : AlgebraicNumbers →+* ℂ}

open PolynomialRingsNs1402 CoreArithmeticNs3402 Matrix in
theorem matrix_linear_prop_of_matrix_lem {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ} [NeZero m]
    {F F' : V n → ℂ} (h : MatrixLinearNs1282 Ω) (h' : MatrixLinearNs1282 Ω') (hm : Even m) (hF : ComplexAnalyticNs154 Ω 1 F) (hF' : ComplexAnalyticNs154 Ω' 1 F')
    (hn : F ≠ 0) (hl : ∀ l, mvpoly_poly_eq_lem_4 1 ((m : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) F = F) (hl' : ∀ l, mvpoly_poly_eq_lem_4 1 ((m : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) F' = F')
    (T : V n →ₗ[ℝ] V n) (Λ : AddSubgroup (V n)) {c : ℂ}
    (h₁ : ∀ l, ∃ l', T (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem (l + (2 : ℤ) • l'))
    (h₂ : ∀ l l', T (polynomial_rings_ne_zero_of_matrix_abs_lem l) = (m : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l' → ∃ l'', polynomial_rings_ne_zero_of_matrix_abs_lem l = (m : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l'')
    (h₃ : ∀ a ∈ Λ, σ (F a) = c * F' (T a))
    (h₄ : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (ex (sym a b)) = ex (sym (T a) (T b)))
    (h₅ : ∀ l, polynomial_rings_ne_zero_of_matrix_abs_lem l ∈ Λ) (h₆ : ∀ b : MatrixLinearNs1568 n m, IsConvexMeasureExistsPred2 b ∈ Λ) :
    ∃ d : ℂ, ∀ a ∈ Λ, σ (CoreArithmeticNs1748 Ω a) = d * CoreArithmeticNs1748 Ω' (T a) := by
  have k : (Fintype.card (MatrixLinearNs1568 n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((card_eq_zero_of_sum_lem (m := m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c₀, hc⟩ := matrix_linear_eq_lem_6592 h hm hF hl b
  have c0 : c₀ ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  choose U hU using h₁
  obtain ⟨u, hu⟩ := matrix_linear_exists_lem_1284 b
  have hu' : (m : ℝ) • T (IsConvexMeasureExistsPred2 b) = polynomial_rings_ne_zero_of_matrix_abs_lem (u + (2 : ℤ) • U u) := by rw [← map_smul, hu, hU]
  obtain ⟨c₁, hc'⟩ := witt_subspace_eq_lem_1006 h' hm hF' hl' hu'
  choose r hr using fun c : MatrixLinearNs1568 n m => zmodZmodDef (m := m) (up c + (2 : ℤ) • U (up c))
  choose w hw using fun c => hr c 0
  simp only [show up (0 : MatrixLinearNs1568 n m) = 0 from rfl, zero_add] at hw
  have inj : Function.Injective r := fun c c' e => by
    obtain ⟨l, hl⟩ := h₂ (up c + (-1 : ℤ) • up c') (w c + (-1 : ℤ) • w c') (by
      rw [matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, map_add, map_smul, hU, hU, hw, hw, e]
      simp only [matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018]
      push_cast
      module)
    rw [← Int.cast_natCast, ← matrix_linear_eq_zero_lem_1018] at hl
    exact polynomial_rings_eq_lem_1100 (l := l) (by rw [← inj_eq_lem_514 hl]; simp)
  have key : ∀ a ∈ Λ, σ c₀ * σ (CoreArithmeticNs1748 Ω a) = c * c₁ * CoreArithmeticNs1748 Ω' (T a) := fun a ha => by
    have y := sub_mem ha (h₆ b)
    have e := congrArg σ (congrFun hc (a - IsConvexMeasureExistsPred2 b))
    have e' := congrFun hc' (T (a - IsConvexMeasureExistsPred2 b))
    rw [CoreArithmeticNs3402.Q, ← (Finite.injective_iff_bijective.1 inj).sum_comp
      fun c => ex (-2 * sym (T (IsConvexMeasureExistsPred2 b)) (polynomial_rings_ne_zero_of_matrix_abs_lem (up c))) • S (up c) F'] at e'
    rw [Finset.sum_congr rfl fun c _ => (CoreArithmeticNs3402.convex_measure_exists_lem_240 hm hl' hu' (up (r c)) (w c)).symm] at e'
    simp only [← hw] at e'
    simp only [P, S, mvpoly_poly_eq_lem_4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel, map_sum,
      map_mul, ← hU, ← map_add, ofReal_one, one_mul] at e e'
    rw [h₄ _ (h₆ b) _ y] at e
    refine mul_left_cancel₀ (torus_fourier_ne_zero_lem_4 (sym (T (IsConvexMeasureExistsPred2 b)) (T (a - IsConvexMeasureExistsPred2 b)))) ?_
    rw [mul_left_comm, ← e, mul_left_comm, mul_assoc, ← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a1 := h₄ _ (neg_mem (add_mem (h₆ b) (h₆ b))) _ (h₅ (up l))
    rw [map_neg, map_add, matrix_linear_eq_lem_13944, matrix_linear_eq_lem_13944, matrix_linear_eq_lem_10454, matrix_linear_eq_lem_10454, ← two_mul,
      ← two_mul] at a1
    push_cast at a1
    rw [neg_mul, neg_mul, a1, h₄ _ (h₅ _) _ y, h₃ _ (add_mem y (h₅ _)), artin_galois_ne_zero_lem_124, map_zpow₀, map_neg,
      map_one, ← artin_galois_ne_zero_lem_124, complex_analytic_exists_lem_2 (s := ((up l + (2 : ℤ) • U (up l)).1 ⬝ᵥ
        (up l + (2 : ℤ) • U (up l)).2 : ℤ)) (t := ((up l).1 ⬝ᵥ (up l).2 : ℤ))
        ((up l).1 ⬝ᵥ (U (up l)).2 + (U (up l)).1 ⬝ᵥ (up l).2 + 2 * ((U (up l)).1 ⬝ᵥ (U (up l)).2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Prod.smul_fst,
        Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring)]
    ring
  exact ⟨(σ c₀)⁻¹ * (c * c₁), fun a ha => by
    rw [mul_assoc, ← key a ha, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]⟩

end PolynomialRingsNs410.CoreArithmeticNs3580
