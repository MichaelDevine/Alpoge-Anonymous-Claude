import Proofs.PolynomialRings.QArtinGaloisNe
import Proofs.ConvexMeasure.CoreArithmeticNs3740Deriv10
import Proofs.CombinatoricsGraph.PSumEq18
set_option autoImplicit false
noncomputable section

namespace PureShimura.MatrixLinearNs1772.Q
open Matrix Complex Filter Topology PureShimura.CoreArithmeticNs3740
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 tensorKronecker matrixMatrixDef_4 IsDiffAbsExistsPred)
open PureShimura.CombinatoricsGraphNs1064.P (core_arithmetic_eq_lem_24950 polynomial_rings_mem_lem_578 schemesCurvesDef_654 matrix_eq_lem_372 det_norm_ne_zero_lem mvpoly_poly_coeff_le_lem_62 matrix_linear_le_lem_14)
open Z.CoreArithmeticNs3500 (polynomial_rings_eq_lem_90)
variable {D : PolynomialRingsNs280} {x y z : IsPolynomialRingsEqPred490 D.n ℝ} {c k : ℕ} {γ : matrixLinearDef_768 D.n} {ι : Type}

def MatrixLinearNs1586 (c : ℕ) (D : PolynomialRingsNs280) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < rho D x y ∧ rho D x y * (1 + derivDef_10 D y x / c) ≤ 1 ∧
  1 ≤ rho D x y * (1 + derivDef_10 D y x) ^ c ∧ derivDef_10 D y x = derivDef_10 D x y ∧ ∀ v, euclid_norm_eq_lem_8 D x v ≤ (1 + √(derivDef_10 D y x)) ^ c * euclid_norm_eq_lem_8 D y v
def CoreArithmeticNs1994 (c : ℕ) (D : PolynomialRingsNs280) : Prop := ∀ (ι : Type) (q : ι → IsPolynomialRingsEqPred490 D.n ℝ) (δ R : ℝ) (k : ℕ) (s : Finset ι), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 →
  0 ≤ R → c ≤ k → (∀ i, q i ∈ D.X ∧ ∀ j, i ≠ j → δ ≤ derivDef_10 D (q i) (q j)) → (∀ i ∈ s, R ≤ derivDef_10 D x (q i)) →
    ∑ i ∈ s, √(rho D x (q i) ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem matrix_linear_eq_zero_lem_1612 : derivDef_10 D x x = 0 := by simp [derivDef_10, euclid_norm_eq_lem_8]
theorem IsMatrixLinearExistsPred212 (h : artinGaloisDef_846) : IsMatrixLinearPropPred94 CoreArithmeticNs1994 := fun n => (h n).imp fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 abelianHeightsDef_526 IsNormNormLePred sep log_eventually_lem_8 => by
  classical
  rw [← Finset.sum_image (f := fun y => √(rho D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, matrix_linear_eq_zero_lem_1612]))]
  refine a.2 D l δ R k _ x hx d0 d1 abelianHeightsDef_526 IsNormNormLePred fun y m => ?_
  obtain ⟨i, polynomial_rings_eq_lem, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, log_eventually_lem_8 i polynomial_rings_eq_lem, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
theorem matrix_linear_le_lem_1790 (h : x ∈ D.X) : (D.exp_norm_exists_lem_6 x).PosDef := (connectedComponentIn_subset _ _ h).2
theorem matrix_linear_le_lem_2120 (h : x ∈ D.X) (v : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ euclid_norm_eq_lem_8 D x v := (matrix_linear_le_lem_1790 h).posSemidef.dotProduct_mulVec_nonneg v
theorem matrix_linear_le_lem_1878 (h : x ∈ D.X) : 0 ≤ derivDef_10 D x y := matrix_linear_le_lem_2120 h _
theorem MatrixLinearNs1586.det_eq_lem_342 (N : MatrixLinearNs1586 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : derivDef_10 D x z ≤ 2 * derivDef_10 D x y + 2 * ((1 + √(derivDef_10 D x y)) ^ c * derivDef_10 D y z) := by
  have a := matrix_linear_le_lem_2120 hx ((y - x) - (z - y))
  have b := (N x hx y hy).2.2.2.2 (z - y)
  rw [(N x hx y hy).2.2.2.1] at b
  rw [derivDef_10.eq_1 D x z, ← sub_add_sub_cancel' y x z]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left b zero_le_two))
  rw [derivDef_10]
  generalize y - x = u at a ⊢
  generalize z - y = v at a ⊢
  simp only [euclid_norm_eq_lem_8, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a ⊢
  linarith
theorem matrix_linear_le_lem_2372 : derivDef_10 D x y = (y - x) ⬝ᵥ D.exp_norm_exists_lem_6 x *ᵥ (y - x) := rfl
theorem matrix_linear_le_lem_1272 (u : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ matrixMatrixDef_4 D u := norm_nonneg _
attribute [local irreducible] rho derivDef_10 CombinatoricsGraphNs1064.matrixMatrixDef_4 PolynomialRingsNs280.detDef_26
theorem MatrixLinearNs1586.artin_galois_mem_lem_968 (N : MatrixLinearNs1586 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) (l : derivDef_10 D x y ≤ 1) : derivDef_10 D x z ≤ 2 * derivDef_10 D x y + 2 * (2 ^ c * derivDef_10 D y z) :=
  (N.det_eq_lem_342 hx hy).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith [Real.sqrt_le_one.2 l]) c) (matrix_linear_le_lem_1878 hy)) zero_le_two))
theorem MatrixLinearNs1586.matrix_linear_le_lem_42 (N : MatrixLinearNs1586 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : rho D x y ≤ 1 := (le_mul_of_one_le_right (N x hx y hy).1.le
  (le_add_of_nonneg_right (div_nonneg (matrix_linear_le_lem_1878 hy) c.cast_nonneg))).trans (N x hx y hy).2.1
theorem MatrixLinearNs1586.val_mem_lem (N : MatrixLinearNs1586 c D) (c0 : 0 < c) (hx : x ∈ D.X) (hy : y ∈ D.X) (hz : z ∈ D.X) :
    rho D x z ^ c ≤ (2 * (1 + √(derivDef_10 D y x)) ^ (c + 2) * c) ^ c * rho D y z := by
  obtain ⟨a0, a1, -, a2, -⟩ := N x hx z hz
  obtain ⟨matrix_linear_eq_lem_4104, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := N y hy z hz
  have t := N.det_eq_lem_342 (z := z) hy hx
  have d0 := matrix_linear_le_lem_1878 (y := z) hx
  have d1 := matrix_linear_le_lem_1878 (y := z) hy
  have c1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 c0
  rw [a2, one_add_div (by positivity), ← mul_div_assoc, div_le_one (by positivity)] at a1
  rw [polynomial_rings_eq_lem_4406] at mvpoly_poly_eq_lem_1986
  nth_rw 1 [← Real.sq_sqrt (matrix_linear_le_lem_1878 (y := x) hy)] at t
  have s0 := Real.sqrt_nonneg (derivDef_10 D y x)
  generalize √(derivDef_10 D y x) = s at t s0 ⊢
  have abelianHeightsDef_260 := one_le_pow₀ (n := c) (le_add_of_nonneg_right s0 : 1 ≤ 1 + s)
  have e : 1 + derivDef_10 D y z ≤ 2 * (1 + s) ^ (c + 2) * (c + derivDef_10 D x z) := by
    rw [pow_add]
    generalize (1 + s) ^ c = w at t abelianHeightsDef_260 ⊢
    calc _ ≤ 2 * (1 * (1 + s) ^ 2) * 1 + 2 * (w * 1) * derivDef_10 D x z := by nlinarith
      _ ≤ 2 * (w * (1 + s) ^ 2) * c + 2 * (w * (1 + s) ^ 2) * derivDef_10 D x z := by gcongr; nlinarith
      _ = _ := by ring
  calc _ ≤ rho D x z ^ c * (rho D y z * (2 * (1 + s) ^ (c + 2) * (c + derivDef_10 D x z)) ^ c) := le_mul_of_one_le_right (by positivity)
        (mvpoly_poly_eq_lem_1986.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e c) matrix_linear_eq_lem_4104.le))
    _ = (2 * (1 + s) ^ (c + 2) * (rho D x z * (c + derivDef_10 D x z))) ^ c * rho D y z := by
        generalize 2 * (1 + s) ^ (c + 2) = A
        generalize c + derivDef_10 D x z = B
        ring
    _ ≤ _ := by gcongr
theorem absDef {t : ι → ℂ} {a : ℂ} {B : ℝ} (h : HasSum t a) (b : ∀ s : Finset ι, ∑ i ∈ s, ‖t i‖ ≤ B) : ‖a‖ ≤ B :=
  (h.norm_le_of_bounded (summable_of_sum_le (fun _ => norm_nonneg _) b).hasSum fun _ => le_rfl).trans
    (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) b)
theorem matrix_linear_le_lem_358 {g : ℝ} (matrixLinearDef_936 : 0 ≤ g) (g1 : g ≤ 1) : g ^ k ≤ √(g ^ k) :=
  Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity) (pow_le_one₀ matrixLinearDef_936 g1) two_ne_zero)

variable (cn : IsDiffAbsExistsPred) (norm_le_lem_256 : ArtinGaloisStruct496)
include cn
theorem core_arithmetic_mem_lem_396 (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) : derivDef_10 D (arithmeticAction γ x) (arithmeticAction γ y) = derivDef_10 D x y := by
  have a := ((cn D).2.2.1 γ h).1
  rw [matrix_linear_le_lem_2372, matrix_linear_le_lem_2372, arithmeticAction, arithmeticAction, ← mulVec_sub, CombinatoricsGraphNs1064.P.matrix_linear_eq_zero_lem_1236 a, mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_right _ _ a.1,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
def polynomial_rings_eq_lem_48 (k : ℕ) (p : IsPolynomialRingsEqPred490 D.n ℝ) (γ : matrixLinearDef_768 D.n) (x : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := √(matrixMatrixDef_4 D p ^ k) / D.detDef_26 (tensorKronecker D p * IsAbsPropPred2 D γ) x ^ k
include norm_le_lem_256
theorem norm_ne_zero_lem_94 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : D.detDef_26 (tensorKronecker D y * IsAbsPropPred2 D γ) x ≠ 0 ∧
    ‖polynomial_rings_eq_lem_48 k y γ x‖ * √(matrixMatrixDef_4 D x ^ k) = √(rho D x (arithmeticAction γ⁻¹ y) ^ k) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ D.X, arithmeticAction γ z = y := ⟨_, polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (inv_mem h)) hy, MatrixLinearNs806.matrix_linear_eq_lem_4446 γ⁻¹ y⟩
  obtain ⟨-, n, -, e⟩ := (norm_le_lem_256 D z hz).2.2.1 x hx
  replace e := e _ ((cn D).2.2.1 γ (polynomial_rings_eq_lem_90 h))
  rw [IsCardProdExistsPred12, IsCardProdExistsPred12, show (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = IsAbsPropPred2 D γ from Matrix.ext fun _ _ => ofReal_intCast _] at e
  replace e := (congrArg (· * _) ((schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 h) hx).2.1 (tensorKronecker D (arithmeticAction γ z)))).trans e
  have n' := left_ne_zero_of_mul (e.trans_ne n)
  have g := @matrix_linear_le_lem_1272 D
  have := norm_ne_zero_iff.2 n'
  have := norm_ne_zero_iff.2 (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 h) hz).1
  refine ⟨n', (Real.sqrt_sq (by positivity)).symm.trans (congrArg _ ?_)⟩
  rw [MatrixLinearNs806.matrix_linear_eq_lem_4446, rho, ← e, ← (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 h) hz).2.2, polynomial_rings_eq_lem_48, norm_div, norm_mul, norm_star, norm_pow, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt (pow_nonneg (g _) k), Real.sq_sqrt (pow_nonneg (g _) k),
    pow_right_comm, ← div_pow, ← mul_pow]
  congr 1
  field_simp

theorem sumDef_340 (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (N : MatrixLinearNs1586 c D) (c0 : 0 < c) {Γ : Subgroup (matrixLinearDef_768 D.n)} (le : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) (hy : y ∈ D.X) {e : ℕ}
    (IsNormNormLePred : c * e * 2 ≤ k) (matrix_linear_le_lem_2338 : Summable fun γ : Γ => √(rho D D.y₀ (arithmeticAction γ.1⁻¹ y) ^ (e * 2))) :
    PolynomialRingsNs606.IsLinearRecurrenceMemPred2 D Γ k fun x => ∑' γ : Γ, polynomial_rings_eq_lem_48 k y γ.1 x := by
  obtain ⟨ch, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨A, PolynomialRingsNs498, hA⟩ := ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_10708 (toBilin' (D.exp_norm_exists_lem_6 D.y₀))
  refine ⟨(CombinatoricsGraphNs1064.P.sum_mem_of_norm_lem_2 ch (q := (c + 2) * c * e + n * k) (fun γ => CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_2016 ((CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).algebraMap_mem _).1 (det_norm_ne_zero_lem cn _).1
    (fun x q => (norm_ne_zero_lem_94 (k := 0) cn norm_le_lem_256 (le γ.2) q hy).1) k) (matrix_linear_le_lem_2338.mul_right
      (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k)) fun γ => ⟨by positivity, fun x q => ?_⟩).1,
    fun δ d x q => ?_⟩
  · have m := polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (inv_mem (le γ.2))) hy
    obtain ⟨matrixLinearDef_936, g1, -, g2, -⟩ := g x q
    have abelianHeightsDef_526 := (N x q _ m).1
    have r1 := (N _ mvpoly_poly_coeff_le_lem_62 _ m).1
    have s : 1 + √(derivDef_10 D D.y₀ x) ≤ (1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖) := by
      rw [add_mul, one_mul, mul_assoc]
      refine add_le_add (matrix_linear_le_lem_14 x) ((Real.sqrt_le_sqrt (((matrix_linear_le_lem_2372.trans (toBilin'_apply' _ _ _).symm).trans_le (le_abs_self _)).trans
        (hA _ _))).trans ?_)
      rw [mul_assoc, Real.sqrt_mul PolynomialRingsNs498.le, Real.sqrt_mul_self (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le x D.y₀, mul_nonneg (norm_nonneg x) (norm_nonneg D.y₀)])
        (Real.sqrt_nonneg _)
    calc ‖polynomial_rings_eq_lem_48 k y γ.1 x‖ ≤ ‖polynomial_rings_eq_lem_48 k y γ.1 x‖ * (√(matrixMatrixDef_4 D x ^ k) * (|C| * (1 + ‖x‖) ^ n) ^ k) := le_mul_of_one_le_right (norm_nonneg _)
          ((one_le_pow₀ (g2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
            matrixLinearDef_936.le))).trans (((mul_pow _ _ k).trans (mul_comm _ _)).trans_le
              (mul_le_mul_of_nonneg_right (matrix_linear_le_lem_358 matrixLinearDef_936.le g1) (by positivity))))
      _ ≤ ((2 * ((1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖)) ^ (c + 2) * c) ^ c * rho D D.y₀ (arithmeticAction γ.1⁻¹ y)) ^ e *
            (|C| * (1 + ‖x‖) ^ n) ^ k := by
          rw [← mul_assoc, (norm_ne_zero_lem_94 cn norm_le_lem_256 (le γ.2) q hy).2]
          refine mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (pow_le_pow_of_le_one abelianHeightsDef_526.le (N.matrix_linear_le_lem_42 q m) IsNormNormLePred)).trans ?_)
            (by positivity)
          rw [pow_mul, Real.sqrt_sq (by positivity), pow_mul]
          exact pow_le_pow_left₀ (by positivity) ((N.val_mem_lem c0 q mvpoly_poly_coeff_le_lem_62 m).trans (by gcongr)) e
      _ = _ := by
          rw [pow_mul _ e, Real.sqrt_sq (by positivity)]
          generalize 1 + √A * (1 + ‖D.y₀‖) = u
          generalize 1 + ‖x‖ = w
          ring
  · rw [← tsum_mul_left, ← (Equiv.mulRight (⟨δ, d⟩ : Γ)).tsum_eq]
    refine tsum_congr fun γ => ?_
    show polynomial_rings_eq_lem_48 k y γ.1 _ = D.detDef_26 (IsAbsPropPred2 D δ) x ^ k * polynomial_rings_eq_lem_48 k y (γ.1 * δ) x
    rw [polynomial_rings_eq_lem_48, polynomial_rings_eq_lem_48, matrix_eq_lem_372, ← mul_assoc, (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 (le d)) q).2.1, mul_pow, ← div_div,
      mul_div_cancel₀ _ (pow_ne_zero _ (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 (le d)) q).1)]

end PureShimura.MatrixLinearNs1772.Q
