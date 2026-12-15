import Mathlib
import Proofs.PolynomialRings.MatrixLinearNs1428MvpolyPolyEqPart2
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open MvPolynomial

private lemma mvpoly_poly_eq_lem_864 {σ : Type*} {P : MvPolynomial σ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (r : ℂ) (x : σ → ℂ) : eval (r • x) P = r ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hd]
  ring

variable {g M : ℕ}

private def mvpolyPolyCardDef (T : Finset (MatrixLinearNs1568 g M)) : MvPolynomial (MatrixLinearNs1568 g M) ℂ := ∏ i ∈ T, X i

private lemma card_prop_lem_62 (T : Finset (MatrixLinearNs1568 g M)) :
    (mvpolyPolyCardDef T).IsHomogeneous T.card := by
  have h := IsHomogeneous.prod T (fun i => (X i : MvPolynomial (MatrixLinearNs1568 g M) ℂ)) (fun _ => 1)
    (fun i _ => isHomogeneous_X ℂ i)
  simpa [mvpolyPolyCardDef] using h

private lemma polynomial_rings_eq_lem_1076 (T : Finset (MatrixLinearNs1568 g M)) (τ : ArtinGaloisNs1088 g) :
    eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (mvpolyPolyCardDef T) = polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ := by
  simp [mvpolyPolyCardDef, polynomial_rings_prop_of_mvpoly_poly_lem_412, map_prod]

private def mvpolyPolyDef_610 (c₀ : MatrixLinearNs1568 g M) (T : Finset (MatrixLinearNs1568 g M)) (K : ℕ) (d : Option (MatrixLinearNs1568 g M) →₀ ℕ) :
    MvPolynomial (MatrixLinearNs1568 g M) ℂ :=
  X c₀ ^ (K + 4 ^ g * d none - ∑ c, d (some c)) * mvpolyPolyCardDef T ^ (K - d none) *
    ∏ c, X c ^ d (some c)

private lemma polynomial_rings_prop_of_card_sum_lem (c₀ : MatrixLinearNs1568 g M) {T : Finset (MatrixLinearNs1568 g M)} (hT : T.card = 4 ^ g)
    {K : ℕ} {d : Option (MatrixLinearNs1568 g M) →₀ ℕ} (ha : d none ≤ K) (hb : ∑ c, d (some c) ≤ K) :
    (mvpolyPolyDef_610 c₀ T K d).IsHomogeneous ((4 ^ g + 1) * K) := by
  have h := (((isHomogeneous_X_pow c₀ (K + 4 ^ g * d none - ∑ c, d (some c))).mul
    ((card_prop_lem_62 T).pow (K - d none))).mul
    (IsHomogeneous.prod Finset.univ (fun c => (X c : MvPolynomial (MatrixLinearNs1568 g M) ℂ) ^ d (some c))
      (fun c => d (some c)) (fun c _ => isHomogeneous_X_pow c _)))
  rw [mvpolyPolyDef_610]
  convert h using 1
  rw [hT, Nat.mul_sub]
  have h1 : 4 ^ g * d none ≤ 4 ^ g * K := Nat.mul_le_mul_left _ ha
  generalize 4 ^ g * d none = u at h1 ⊢
  generalize ∑ c, d (some c) = b at hb ⊢
  generalize 4 ^ g = N at h1 ⊢
  rw [Nat.add_mul, one_mul]
  omega

private lemma prod_eq_of_sum_lem_64 (c₀ : MatrixLinearNs1568 g M) (T : Finset (MatrixLinearNs1568 g M)) {K : ℕ}
    {d : Option (MatrixLinearNs1568 g M) →₀ ℕ} (ha : d none ≤ K) (hb : ∑ c, d (some c) ≤ K) {v : complexAnalyticDef_90 g}
    (h₀ : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀ ≠ 0) (hχ : polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v) ≠ 0) :
    eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v)) (mvpolyPolyDef_610 c₀ T K d) =
      (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀ * polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v)) ^ K * ∏ j, complexAnalyticDef_102 M c₀ T v j ^ d j := by
  have hb' : ∑ c, d (some c) ≤ K + 4 ^ g * d none := le_add_right hb
  simp only [mvpolyPolyDef_610, map_mul, map_pow, map_prod, eval_X, polynomial_rings_eq_lem_1076,
    Fintype.prod_option, complexAnalyticDef_102, Option.elim, artin_galois_eq_lem_56, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ h₀ hb', pow_sub₀ _ hχ ha]
  rw [pow_add, pow_mul]
  field_simp
  ring

private def mvpolyPolyMvpolyDef_174 (c₀ : MatrixLinearNs1568 g M) (T : Finset (MatrixLinearNs1568 g M)) (f : MvPolynomial (Option (MatrixLinearNs1568 g M)) ℂ) :
    MvPolynomial (MatrixLinearNs1568 g M) ℂ :=
  ∑ d ∈ f.support, C (f.coeff d) * mvpolyPolyDef_610 c₀ T f.totalDegree d

private lemma tot_deg_sum_le_of_mvpoly_poly_lem_10 {f : MvPolynomial (Option (MatrixLinearNs1568 g M)) ℂ} {d : Option (MatrixLinearNs1568 g M) →₀ ℕ}
    (hd : d ∈ f.support) : d none ≤ f.totalDegree ∧ ∑ c, d (some c) ≤ f.totalDegree := by
  have h := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option] at h
  omega

private lemma tot_deg_prop_of_mvpoly_poly_lem_14 (c₀ : MatrixLinearNs1568 g M) {T : Finset (MatrixLinearNs1568 g M)} (hT : T.card = 4 ^ g)
    (f : MvPolynomial (Option (MatrixLinearNs1568 g M)) ℂ) :
    (mvpolyPolyMvpolyDef_174 c₀ T f).IsHomogeneous ((4 ^ g + 1) * f.totalDegree) :=
  IsHomogeneous.sum _ _ _ fun _ hd =>
    (polynomial_rings_prop_of_card_sum_lem c₀ hT (tot_deg_sum_le_of_mvpoly_poly_lem_10 hd).1 (tot_deg_sum_le_of_mvpoly_poly_lem_10 hd).2).C_mul _

private lemma tot_deg_eq_of_mvpoly_poly_lem_20 (c₀ : MatrixLinearNs1568 g M) (T : Finset (MatrixLinearNs1568 g M))
    (f : MvPolynomial (Option (MatrixLinearNs1568 g M)) ℂ) {v : complexAnalyticDef_90 g}
    (h₀ : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀ ≠ 0) (hχ : polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v) ≠ 0) :
    eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v)) (mvpolyPolyMvpolyDef_174 c₀ T f) =
      (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀ * polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v)) ^ f.totalDegree * eval (complexAnalyticDef_102 M c₀ T v) f := by
  rw [mvpolyPolyMvpolyDef_174, map_sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_mul, eval_C, prod_eq_of_sum_lem_64 c₀ T (tot_deg_sum_le_of_mvpoly_poly_lem_10 hd).1 (tot_deg_sum_le_of_mvpoly_poly_lem_10 hd).2 h₀ hχ]
  ring

theorem polynomial_rings_ne_zero_lem_72 : PolynomialRingsNs692 := by
  intro g M c₀ T hT
  refine ⟨fun f => ?_, fun F hF => ?_⟩
  · refine ⟨fun τ => eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (X c₀ * mvpolyPolyCardDef T * mvpolyPolyMvpolyDef_174 c₀ T f),
      ⟨_, _, (((isHomogeneous_X ℂ c₀).mul (card_prop_lem_62 T)).mul
        (tot_deg_prop_of_mvpoly_poly_lem_14 c₀ hT f)), fun _ => Set.mem_univ _, rfl⟩, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    simp only [map_mul, eval_X, polynomial_rings_eq_lem_1076]
    by_cases h : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀ ≠ 0 ∧ polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v) ≠ 0
    · have hv' : v ∈ towerBound M c₀ T := ⟨core_arithmetic_eq_lem_15176, h⟩
      rw [tot_deg_eq_of_mvpoly_poly_lem_20 c₀ T f h.1 h.2]
      simp [hv', h.1, h.2]
    · have hv' : v ∉ towerBound M c₀ T := fun hO => h hO.2
      rw [not_and_or, not_not, not_not] at h
      rcases h with h | h <;> simp [h, hv']
  · obtain ⟨k, P, hP, -, rfl⟩ := hF
    refine ⟨rename some P, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    have h₀ : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀ ≠ 0 := core_arithmetic_eq_lem_15176.2.1
    have hx : complexAnalyticDef_102 M c₀ T v ∘ some = (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀)⁻¹ • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) := by
      funext c
      simp [complexAnalyticDef_102, artin_galois_eq_lem_56, div_eq_inv_mul]
    rw [eval_rename, hx, mvpoly_poly_eq_lem_864 hP]
    simp [h₀]

end MatrixLinearNs2372.MatrixLinearNs1428
