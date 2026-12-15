import Proofs.MatrixLinear.BMatrixLinearExpansion
import Proofs.MatrixLinear.AbelianHeightsNs16LogSuppCoeff
import Proofs.MatrixLinear.MatrixLinearNs698PolynomialRingsNs2228
import Proofs.MatrixLinear.ConvexMeasureNs1594ComplexAnalytic6
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmetic472
import Proofs.CombinatoricsGraph.MatrixLinearNs2372BaseMvpolyPolyEq
import Proofs.CombinatoricsGraph.MatrixLinearNs2372CombinatoricsGraphEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B
open Matrix Complex PureShimura MvPolynomial
open MatrixLinearNs2372 (ArtinGaloisNs1088 MatrixLinearNs1568 absDef_314 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 artin_galois_exists_of_submodule_lem ConvexMeasureCellNs8 polynomial_rings_prop_of_mvpoly_poly_lem_412 den matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568 core_arithmetic_le_lem_1154)
open CoreArithmeticNs192.MatrixLinearNs698 (det_norm_mem_lem polynomial_rings_le_lem_608 exp_le_lem_480 mvpoly_poly_prod_mem_lem_6)
open CoreArithmeticNs3740 (CoreArithmeticNs1748 MatrixLinearNs2340)
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 matrixMatrixDef_4)
variable {g M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

theorem core_arithmetic_le_lem_104 (l : ConvexMeasureCellNs8 g M 𝒯) : ∃ C₁ C₂ C₃ δ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 < δ ∧ ∀ τ ∈ absDef_314 g,
    1 ≤ C₁ * (‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 4 * (τ.map im).det) ∧ ∃ t : ℝ, 0 ≤ t ∧ ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 4 * (τ.map im).det ≤ C₃ * (1 + t) ^ g ∧
      ∀ T ∈ 𝒯, ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ‖ ≤ C₂ * Real.exp (-(δ * t)) * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 4 ^ g := by
  obtain ⟨M0, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id l
  obtain ⟨B, constantZero, hB⟩ := polynomial_rings_le_lem_608 (g := g) MatrixLinearNs2372.combinatorics_graph_eq_lem_1990 hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  refine ⟨B / δ ^ 4, |D| / δ ^ 4 ^ g, |D| ^ 4 * B, δ, by positivity, by positivity, by positivity, δ0, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t
  replace r := (MatrixLinearNs2372.matrix_linear_eq_lem_7884 g).2.1 _ _ _ hc cc r
  obtain ⟨t0, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hB _ r
  obtain ⟨⟨i, d1⟩, d2, d3⟩ := hD _ r
  have e : ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 4 * (τ.map im).det = ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (MatrixLinearNs2372.arithmeticAction γ.1 τ)‖ ^ 4 * ((MatrixLinearNs2372.arithmeticAction γ.1 τ).map im).det := by
    rw [← (det_norm_mem_lem (CoreArithmeticNs192.ConvexMeasureNs1594.core_arithmetic_eq_lem_24658 matrix_linear_eq_lem_7998) γ t).2.2, pow_mul ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (MatrixLinearNs2372.arithmeticAction γ.1 τ)‖ 2 2, (core_arithmetic_le_lem_1154 g M 𝒯 l).2.2.2.2.2.2.1 γ τ t]
    ring
  refine ⟨?_, _, t0, ?_, fun T hT => ?_⟩
  · rw [e, div_mul_eq_mul_div, one_le_div (by positivity), mul_left_comm]
    exact (pow_le_pow_left₀ δ0.le (d1.trans (norm_le_pi_norm _ i)) 4).trans (le_mul_of_one_le_right (by positivity) mvpoly_poly_eq_lem_1986)
  · rw [e, mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (abs_nonneg D)).2 fun i =>
      (d2 i).trans (le_abs_self D)) 4) polynomial_rings_eq_lem_4406 r.1.2.det_pos.le (by positivity)
  · obtain ⟨π, ζ, z, tt, mvpolyPolyDef_182⟩ := bs.mono γ
    obtain ⟨s, -, hs⟩ := mvpolyPolyDef_182 τ t
    have matrix_linear_mem_lem_1776 : ∀ i, ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (MatrixLinearNs2372.arithmeticAction γ.1 τ) (π i)‖ = ‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖ := fun i => by
      rw [hs, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z i) (by positivity), mul_one]
    have matrix_linear_ne_zero_lem_38 := d3 _ (tt T hT)
    simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, matrix_linear_mem_lem_1776, Finset.prod_mul_distrib, Finset.prod_const,
      bs.card T hT] at matrix_linear_ne_zero_lem_38
    have matrix_linear_mem_lem_616 : δ ≤ ‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ := by
      obtain ⟨i, rfl⟩ := π.surjective i
      exact (d1.trans_eq (matrix_linear_mem_lem_1776 i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg s))
    rw [polynomial_rings_prop_of_mvpoly_poly_lem_412, norm_prod, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ δ0.le matrix_linear_mem_lem_616 _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc, mul_comm _ (‖s‖ ^ _)]
    exact mul_le_mul_of_nonneg_right (matrix_linear_ne_zero_lem_38.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le)) (by positivity)
theorem det_norm_le_of_mvpoly_poly_lem (l : ConvexMeasureCellNs8 g M 𝒯) {T} (hT : T ∈ 𝒯) {k : ℕ} {P : MvPolynomial (MatrixLinearNs1568 g M) ℂ} (h : P.IsHomogeneous k) :
    ∃ K : ℝ, ∀ τ ∈ absDef_314 g, ‖eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) ((∏ i ∈ T, X i) * P)‖ ^ 4 * (τ.map im).det ^ (4 ^ g + k) ≤ K := by
  obtain ⟨_, C₂, C₃, δ, -, p2, core_arithmetic_ne_zero_lem_70, δ0, s⟩ := core_arithmetic_le_lem_104 l
  obtain ⟨C, hC⟩ := ((core_arithmetic_le_lem_1154 g M 𝒯 l).2.2.2.2.2.2.2 k P h).bdd
  obtain ⟨K, hK⟩ := exp_le_lem_480 δ0 (g * (4 ^ g + k))
  refine ⟨(C₂ * C) ^ 4 * C₃ ^ (4 ^ g + k) * K, fun τ u => ?_⟩
  obtain ⟨-, t, t0, a1, a2⟩ := s τ u
  have d := u.2.det_pos
  have e0 := Real.exp_pos (-(δ * t))
  have e1 : Real.exp (-(δ * t)) ^ 4 ≤ Real.exp (-(δ * t)) :=
    pow_le_of_le_one e0.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) four_ne_zero
  rw [map_mul, show eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (∏ i ∈ T, X i) = polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ by simp [polynomial_rings_prop_of_mvpoly_poly_lem_412], norm_mul]
  calc _ ≤ (C₂ * Real.exp (-(δ * t)) * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 4 ^ g * (C * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ k)) ^ 4 * (τ.map im).det ^ (4 ^ g + k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (mul_le_mul (a2 T hT) (hC τ u) (norm_nonneg _) (by positivity)) 4) (by positivity)
    _ = (C₂ * C) ^ 4 * (Real.exp (-(δ * t)) ^ 4 * (‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 4 * (τ.map im).det) ^ (4 ^ g + k)) := by
        generalize 4 ^ g = q
        ring
    _ ≤ (C₂ * C) ^ 4 * (Real.exp (-(δ * t)) * (C₃ * (1 + t) ^ g) ^ (4 ^ g + k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul e1 (pow_le_pow_left₀ (by positivity) a1 _) (by positivity) e0.le) (by positivity)
    _ ≤ _ := by
        rw [mul_pow C₃, ← pow_mul, mul_left_comm (Real.exp _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hK t t0) (by positivity)

variable {D : PolynomialRingsNs280} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {p b : ℕ} {𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (mvpolyPolyDef_720 : CoreArithmeticNs1748 D 1 τ p 1 𝒥) (m : ∀ y ∈ D.X, τ y ∈ absDef_314 g)
theorem val_lt_lem_18 {y : IsPolynomialRingsEqPred490 D.n ℝ} (u : y ∈ D.X) : y ∈ W.SchemesCurvesNs450 D (W.artin_galois_iff_lem_86 1) :=
  ⟨u, (congrArg (· *ᵥ y) (Matrix.map_one _ Rat.cast_zero Rat.cast_one)).trans (one_mulVec y)⟩
include mvpolyPolyDef_720 m
theorem det_norm_exists_lem_2 : ∃ C > 0, ∀ y ∈ D.X, 𝒥 y ≠ 0 ∧ ‖𝒥 y‖ ^ 2 * matrixMatrixDef_4 D y ^ p = C * ((τ y).map im).det :=
  mvpolyPolyDef_720.norm_integral_eq_of_measurable_lem.imp fun C h => ⟨h.1, fun y u =>
    have e := (h.2 y (val_lt_lem_18 u)).trans (congrArg _ (pow_one _))
    ⟨fun z => (mul_pos h.1 (m y u).2.det_pos).ne (by rw [← e, z]; simp), e⟩⟩
theorem polynomial_rings_mem_lem_284 {u : ArtinGaloisNs1088 g → ℂ} (h : MatrixLinearNs2372.IsDiffOnDiffMatrixMemPred u) : D.ComplexAnalyticNs154 fun y => u (τ y) := by
  choose f a e using mvpolyPolyDef_720.artin_galois_prop_lem_1672.2
  choose φ c d using a
  have k : ∀ y ∈ D.X, (of fun i j => φ i j (D.co D.y₀ y)) = τ y := fun y v => Matrix.ext fun i j =>
    ((e i j y (val_lt_lem_18 v)).trans (d i j y v)).symm
  exact ⟨_, h.comp (differentiableOn_pi.2 fun i => differentiableOn_pi.2 (c i)) (Set.forall_mem_image.2 fun y v =>
    (congrArg (· ∈ absDef_314 g) (k y v)).mpr (m y v)), fun y v => congrArg u (k y v).symm⟩
theorem polynomial_rings_eq_lem_3784 (l : ConvexMeasureCellNs8 g M 𝒯) (h3 : 3 ∣ M) (artin_galois_le_lem_2990 : Even b) (coreArithmeticDef_2492 : MatrixLinearNs2340 g M b) {γ δ} (v : δ ∈ artin_galois_exists_of_submodule_lem g M) (t : IsFinrankEqPred22 τ γ δ) {y} (u : y ∈ D.X) {s : ℂ}
    (e : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (MatrixLinearNs2372.arithmeticAction δ.1 (τ y)) = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)) : s ^ (2 * b) * 𝒥 (arithmeticAction γ y) ^ b = D.detDef_26 (IsAbsPropPred2 D γ) y ^ (p * b) * 𝒥 y ^ b := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  have d : ((3 : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (h3.mul_left 2)
  have c : CoreArithmeticNs3740.matrixMatrixDef_106 γ * 1 = 1 * CoreArithmeticNs3740.matrixMatrixDef_106 γ := (mul_one _).trans (one_mul _).symm
  rw [coreArithmeticDef_2492 δ s _ (m y u) v e, pow_mul, ← mul_pow (_ ^ p)]
  rcases bs.polynomial_rings_prop_of_mvpoly_poly_lem_702 δ v with h | h
  · rw [← mvpolyPolyDef_720.eqv γ t.1 δ (fun i j => d.trans (h i j)) c (fun y u => t.2 y u.1) y (val_lt_lem_18 u), pow_one, mul_pow, mul_comm]
  · have n : ∀ σ, den (-δ.1) σ = -den δ.1 σ := fun σ => by
      rw [den, den, Matrix.map_neg _ Int.cast_neg, neg_add, ← neg_mul]; rfl
    rw [← mvpolyPolyDef_720.eqv γ t.1 ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => d.trans ((h i j).neg_right.trans (dvd_of_eq (by
      simp only [Matrix.sub_apply, Matrix.neg_apply]; ring)))) c (fun y u => (t.2 y u.1).trans (by
        rw [MatrixLinearNs2372.arithmeticAction, MatrixLinearNs2372.arithmeticAction, n, inv_eq_right_inv ((neg_mul_neg _ _).trans (mul_nonsing_inv _
          ((((abelian_heights_eq_lem_1568 g).2.1 δ).2 _ (m y u.1)).1.isUnit))), mul_neg, ← neg_mul, Matrix.map_neg _ Int.cast_neg, neg_add, ← neg_mul]
        exact congrArg₂ (fun A B => (A * _ + B) * _) (neg_neg _).symm (neg_neg _).symm)) y (val_lt_lem_18 u), pow_one, n, det_neg, mul_pow, mul_pow,
      pow_right_comm, artin_galois_le_lem_2990.neg_one_pow, one_pow, one_mul, mul_comm]
omit mvpolyPolyDef_720 m

theorem exp_le_lem_62 (lv : F.CanonicalHeights) {Λ} (h : MatrixLinearNs596 τ M Λ) : Λ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 := fun γ u =>
  ((h.1 γ).1 u).elim fun _ v => AbelianHeightsNs16.matrix_linear_iff_lem_886 lv (AbelianHeightsNs16.polynomial_rings_eq_lem_90 lv v.2.1)

theorem artin_galois_prop_lem_2776 (lv : F.CanonicalHeights) : IsMatrixLinearEqPred216 := by
  rintro convex_measure_eq_lem_2560 D g _ c τ M 𝒯 Λ p b 𝒥 mvpoly_poly_le_of_submodule_lem l h3 la - matrix_linear_eq_lem_4104 artin_galois_le_lem_2990 coreArithmeticDef_2492 mvpolyPolyDef_720 ω _ ⟨𝒢, hG, rfl⟩
  have m := fun y u => (mvpoly_poly_le_of_submodule_lem y u).1.1
  obtain ⟨C, C0, hC⟩ := det_norm_exists_lem_2 mvpolyPolyDef_720 m
  obtain ⟨st, -, -, -, -, -, -, artinGaloisDef_1592⟩ := core_arithmetic_le_lem_1154 g M 𝒯 l
  have key : ∀ P ∈ 𝒢, ∀ T ∈ 𝒯, ∃ f, (∃ k ≤ p * b * (ω + 4 ^ g), IsForm D.L D.y₀ Λ k f) ∧
      {x ∈ D.X | eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ x)) ((∏ i ∈ T, X i) * P) = 0} = card_iff_lem_18 D f := fun P hP T hT => by
    obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (hG P hP).1
    obtain ⟨K, hK⟩ := det_norm_le_of_mvpoly_poly_lem l hT linear_recurrence_eq_lem_500
    have a := artinGaloisDef_1592 _ _ ((mvpoly_poly_prod_mem_lem_6 l hT).mul linear_recurrence_eq_lem_500)
    refine ((convex_measure_eq_lem_2560 D Λ (exp_le_lem_62 lv la) (p * b * (4 ^ g + k)) _).2 ?_).imp fun f h => ⟨⟨_, Nat.mul_le_mul_left _ (by omega), h.1⟩, h.2⟩
    generalize (∏ i ∈ T, X i) * P = Q, 4 ^ g + k = n at a hK ⊢
    refine ⟨fun x => eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ x)) Q ^ (2 * b) * 𝒥 x ^ (b * n), (AbelianHeightsNs16.artin_galois_prop_lem_1672 D).mul_mem ((AbelianHeightsNs16.artin_galois_prop_lem_1672 D).pow_mem (polynomial_rings_mem_lem_284 mvpolyPolyDef_720 m a.artin_galois_prop_lem_1672) _)
      ((AbelianHeightsNs16.artin_galois_prop_lem_1672 D).pow_mem mvpolyPolyDef_720.artin_galois_prop_lem_1672.1 _), fun γ v y u => ?_, ⟨(C ^ n * K) ^ b, fun y u => ?_⟩, Set.ext fun y => and_congr_right fun u => by
        simp only [mul_eq_zero, pow_ne_zero _ (hC y u).1, or_false, pow_eq_zero_iff (mul_ne_zero two_ne_zero matrix_linear_eq_lem_4104.ne')]⟩
    · obtain ⟨δ, w, t⟩ := (la.1 γ).1 v
      obtain ⟨s, -, e⟩ := (st δ).1 w _ (m y u)
      have e1 := a.inv _ (m y u) _ (m _ (AbelianHeightsNs16.polynomial_rings_mem_lem_578 lv t.1 u)) s ((congrArg (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) (t.2 y u)).trans e)
      have e2 := congrArg (· ^ n) (polynomial_rings_eq_lem_3784 mvpolyPolyDef_720 m l h3 artin_galois_le_lem_2990 coreArithmeticDef_2492 w t u e)
      beta_reduce at e1 e2 ⊢
      rw [e1]
      linear_combination eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)) Q ^ (2 * b) * e2
    · have d := (m y u).2.det_pos
      refine le_of_eq_of_le (b := (C ^ n * (‖eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)) Q‖ ^ 4 * ((τ y).map im).det ^ n)) ^ b) ?_
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hK _ (m y u)) (by positivity)) _)
      rw [mul_left_comm, ← mul_pow C, ← (hC y u).2, norm_mul, norm_pow, norm_pow]
      ring
  choose! f f1 f2 using key
  refine ⟨Set.image2 f 𝒢 𝒯, Set.forall_mem_image2.2 f1, Set.ext fun y => and_congr_right fun u => Iff.trans ?_ Set.forall_mem_image2.symm⟩
  refine (and_iff_right (m y u)).trans (forall₂_congr fun P hP => ⟨fun e T hT => ((f2 P hP T hT).le ⟨u, by
    rw [map_mul, e, mul_zero]⟩).2, fun e => ?_⟩)
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  obtain ⟨T, hT, n⟩ := bs.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ (m y u)
  exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((f2 P hP T hT).ge ⟨u, e T hT⟩).2)).resolve_left (by simpa only [map_prod, eval_X] using n)

theorem polynomial_rings_eq_lem_2430 (lv : F.CanonicalHeights) (fr : AbelianHeightsNs16.IsMatrixLinearExistsPred404) (matrix_linear_nonempty_lem_12 : MatrixLinearNs642.IsPolynomialRingsExistsPred100) (matrixLinearDef_1116 : MatrixLinearNs642.MvpolyPolyCoeffStruct60) : IsMatrixLinearEqPred836 := by
  intro convex_measure_eq_lem_2560 D g _ c τ M 𝒯 Λ p b 𝒥 mvpoly_poly_le_of_submodule_lem l h3 la p0 matrix_linear_eq_lem_4104 artin_galois_le_lem_2990 coreArithmeticDef_2492 mvpolyPolyDef_720 k f₀ hf
  have m := fun y u => (mvpoly_poly_le_of_submodule_lem y u).1.1
  obtain ⟨C, C0, hC⟩ := det_norm_exists_lem_2 mvpolyPolyDef_720 m
  obtain ⟨f, f1, f2, ⟨C₀, linear_recurrence_eq_lem_228⟩, linear_recurrence_eq_lem_836⟩ := (convex_measure_eq_lem_2560 D Λ (exp_le_lem_62 lv la) k _).1 ⟨f₀, hf, rfl⟩
  obtain ⟨φ, a1, a2⟩ : D.ComplexAnalyticNs154 fun x => f x ^ (p * b) / 𝒥 x ^ (b * k) := (AbelianHeightsNs16.artin_galois_prop_lem_1672 D).mul_mem ((AbelianHeightsNs16.artin_galois_prop_lem_1672 D).pow_mem f1 _)
    (AbelianHeightsNs16.prod_mem_lem_170 ((AbelianHeightsNs16.artin_galois_prop_lem_1672 D).pow_mem mvpolyPolyDef_720.artin_galois_prop_lem_1672.1 _) fun y u => pow_ne_zero _ (hC y u).1)
  obtain ⟨B₀, T, d, _, -, matrix_linear_eq_lem_6810, -, h⟩ := fr D
  obtain ⟨B, _, _, mvpoly_poly_eq_lem_1986, -, -, polynomial_rings_eq_lem_4406⟩ := matrixLinearDef_1116 _ _ _ _ _ c D.mem
  have e := fun y u => (h y u).2.2.2.2.2 _ (polynomial_rings_eq_lem_4406 _ _ (mvpoly_poly_le_of_submodule_lem y u)).1
  have e1 : ∀ y ∈ D.X, φ (T (B (τ y))) = f y ^ (p * b) / 𝒥 y ^ (b * k) := fun y u => (congrArg φ (e y u).1).trans (a2 y u).symm
  have on : ∀ σ ∈ MatrixLinearNs2372.IsAbsExistsPred6 c.complexAnalyticDef_2, ∃ y ∈ D.X, τ y = σ := fun σ u => (matrix_linear_nonempty_lem_12 _ _ _ _ _ c D.mem σ u).imp fun y v =>
    ⟨v.1, (matrix_linear_eq_lem_7998 g).2.1 (m y v.1) u.1 ((mvpoly_poly_le_of_submodule_lem y v.1).2.trans v.2.2.symm)⟩
  refine ⟨fun σ => φ (T (B σ)), ⟨a1.comp (f := fun σ => T (B (of σ))) (fun σ u => ?_) fun σ u => ?_, fun σ u σ' u' s hs => ?_, ?_⟩,
    fun y u => ?_⟩
  · obtain ⟨y, v, w⟩ := on _ u
    exact ((matrix_linear_eq_lem_6810 _).2 (w ▸ (e y v).2.elim fun _ z => z.2.2.trans_ne z.1)).differentiableAt.comp_differentiableWithinAt σ
      (differentiableOn_pi.2 (fun i => differentiableOn_pi.2 (mvpoly_poly_eq_lem_1986 i)) σ u)
  · obtain ⟨y, v, w⟩ := on _ u
    exact ⟨y, v, (e y v).1.symm.trans (congrArg (fun σ => T (B σ)) w)⟩
  · obtain ⟨y, v, rfl⟩ := on _ u
    obtain ⟨y', v', rfl⟩ := on _ u'
    obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := id l
    obtain ⟨δ, w, x⟩ := bs.sep _ u.1 _ u'.1 ⟨s, fun z => (core_arithmetic_le_lem_1154 g M 𝒯 l).2.2.2.1 _ u'.1 (by rw [hs, z, zero_smul]), hs⟩
    obtain ⟨γ, t⟩ := la.2 δ w y v y' v' x
    have v1 := AbelianHeightsNs16.polynomial_rings_mem_lem_578 lv t.1 v
    have e2 := congrArg (· ^ k) (polynomial_rings_eq_lem_3784 mvpolyPolyDef_720 m l h3 artin_galois_le_lem_2990 coreArithmeticDef_2492 w t v (x ▸ hs))
    beta_reduce at e2 ⊢
    rw [x, ← t.2 y v, e1 _ v1, e1 y v, f2 γ ((la.1 γ).2 ⟨δ, w, t⟩) y v, ← mul_div_assoc,
      div_eq_div_iff (pow_ne_zero _ (hC _ v1).1) (pow_ne_zero _ (hC y v).1)]
    linear_combination (-f y ^ (p * b)) * e2
  · obtain ⟨C₁, _, _, _, p1, -, -, -, s⟩ := core_arithmetic_le_lem_104 l
    refine ⟨√(|C₀| ^ (p * b) * (C₁ / C) ^ (b * k)), fun σ u => ?_⟩
    obtain ⟨y, v, rfl⟩ := on _ u
    have matrixLinearDef_936 : 0 ≤ matrixMatrixDef_4 D y := norm_nonneg _
    have n0 := norm_pos_iff.2 (hC y v).1
    beta_reduce
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, Real.sq_sqrt (by positivity), e1 y v, mul_assoc (_ ^ _)]
    refine (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (s _ u.1).1 (n := b * k))).trans (le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ((linear_recurrence_eq_lem_228 y v).trans (le_abs_self _)) _) (by positivity)))
    rw [show ((τ y).map im).det = ‖𝒥 y‖ ^ 2 * matrixMatrixDef_4 D y ^ p / C from eq_div_of_mul_eq C0.ne' ((mul_comm _ _).trans (hC y v).2.symm),
      norm_div, norm_pow, norm_pow, div_pow, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  · beta_reduce
    rw [e1 y u, linear_recurrence_eq_lem_836, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (hC y u).1), pow_eq_zero_iff (mul_pos p0 matrix_linear_eq_lem_4104).ne']
    exact (and_iff_right u).symm
end PureShimuraBounds.B
