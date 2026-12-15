import Mathlib
import Proofs.ConvexMeasure.CoreArithmeticNs3740Deriv10
import Proofs.PolynomialRings.QArtinGaloisNe
import Proofs.CombinatoricsGraph.PSumEq18
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex Filter Topology
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (core_arithmetic_eq_lem_24950 polynomial_rings_mem_lem_578 schemesCurvesDef_654 matrix_eq_lem_372 det_norm_ne_zero_lem mvpoly_poly_coeff_le_lem_62 matrix_linear_le_lem_14 core_arithmetic_eq_lem_248)
open Z.CoreArithmeticNs3500 (polynomial_rings_eq_lem_90)

section h_step_hyp_310
variable {D : PolynomialRingsNs280} {x y z : IsPolynomialRingsEqPred490 D.n ℝ} {c k : ℕ} {γ : matrixLinearDef_768 D.n} {ι : Type}

def MatrixLinearNs2522 (c : ℕ) (D : PolynomialRingsNs280) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < rho D x y ∧ rho D x y * (1 + derivDef_10 D y x / c) ≤ 1 ∧
  1 ≤ rho D x y * (1 + derivDef_10 D y x) ^ c ∧ derivDef_10 D y x = derivDef_10 D x y ∧ ∀ v, euclid_norm_eq_lem_8 D x v ≤ (1 + √(derivDef_10 D y x)) ^ c * euclid_norm_eq_lem_8 D y v
def SumStruct108 (c : ℕ) (D : PolynomialRingsNs280) : Prop := ∀ (ι : Type) (q : ι → IsPolynomialRingsEqPred490 D.n ℝ) (δ R : ℝ) (k : ℕ) (s : Finset ι), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 →
  0 ≤ R → c ≤ k → (∀ i, q i ∈ D.X ∧ ∀ j, i ≠ j → δ ≤ derivDef_10 D (q i) (q j)) → (∀ i ∈ s, R ≤ derivDef_10 D x (q i)) →
    ∑ i ∈ s, √(rho D x (q i) ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem matrix_linear_eq_zero_lem_398 : derivDef_10 D x x = 0 := by simp [derivDef_10, euclid_norm_eq_lem_8]
theorem matrix_linear_eq_lem_1006 (h : artinGaloisDef_846) : IsMatrixLinearPropPred94 SumStruct108 := fun n => (h n).imp fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 abelianHeightsDef_526 IsNormNormLePred sep log_eventually_lem_8 => by
  classical
  rw [← Finset.sum_image (f := fun y => √(rho D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, matrix_linear_eq_zero_lem_398]))]
  refine a.2 D l δ R k _ x hx d0 d1 abelianHeightsDef_526 IsNormNormLePred fun y m => ?_
  obtain ⟨i, polynomial_rings_eq_lem, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, log_eventually_lem_8 i polynomial_rings_eq_lem, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
theorem matrix_linear_le_lem_174 (h : x ∈ D.X) : (D.exp_norm_exists_lem_6 x).PosDef := (connectedComponentIn_subset _ _ h).2
theorem matrix_linear_le_lem_826 (h : x ∈ D.X) (v : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ euclid_norm_eq_lem_8 D x v := (matrix_linear_le_lem_174 h).posSemidef.dotProduct_mulVec_nonneg v
theorem matrix_linear_le_lem_446 (h : x ∈ D.X) : 0 ≤ derivDef_10 D x y := matrix_linear_le_lem_826 h _
theorem MatrixLinearNs2522.det_eq_lem_342 (N : MatrixLinearNs2522 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : derivDef_10 D x z ≤ 2 * derivDef_10 D x y + 2 * ((1 + √(derivDef_10 D x y)) ^ c * derivDef_10 D y z) := by
  have a := matrix_linear_le_lem_826 hx ((y - x) - (z - y))
  have b := (N x hx y hy).2.2.2.2 (z - y)
  rw [(N x hx y hy).2.2.2.1] at b
  rw [derivDef_10.eq_1 D x z, ← sub_add_sub_cancel' y x z]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left b zero_le_two))
  rw [derivDef_10]
  generalize y - x = u at a ⊢
  generalize z - y = v at a ⊢
  simp only [euclid_norm_eq_lem_8, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a ⊢
  linarith
theorem matrix_linear_le_lem_482 : derivDef_10 D x y = (y - x) ⬝ᵥ D.exp_norm_exists_lem_6 x *ᵥ (y - x) := rfl
theorem matrix_linear_le_lem_308 (u : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ matrixMatrixDef_4 D u := norm_nonneg _
attribute [local irreducible] rho derivDef_10 CombinatoricsGraphNs1064.matrixMatrixDef_4 PolynomialRingsNs280.detDef_26
theorem MatrixLinearNs2522.artin_galois_mem_lem_968 (N : MatrixLinearNs2522 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) (l : derivDef_10 D x y ≤ 1) : derivDef_10 D x z ≤ 2 * derivDef_10 D x y + 2 * (2 ^ c * derivDef_10 D y z) :=
  (N.det_eq_lem_342 hx hy).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith [Real.sqrt_le_one.2 l]) c) (matrix_linear_le_lem_446 hy)) zero_le_two))
theorem MatrixLinearNs2522.matrix_linear_le_lem_42 (N : MatrixLinearNs2522 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : rho D x y ≤ 1 := (le_mul_of_one_le_right (N x hx y hy).1.le
  (le_add_of_nonneg_right (div_nonneg (matrix_linear_le_lem_446 hy) c.cast_nonneg))).trans (N x hx y hy).2.1
theorem MatrixLinearNs2522.val_mem_lem (N : MatrixLinearNs2522 c D) (c0 : 0 < c) (hx : x ∈ D.X) (hy : y ∈ D.X) (hz : z ∈ D.X) :
    rho D x z ^ c ≤ (2 * (1 + √(derivDef_10 D y x)) ^ (c + 2) * c) ^ c * rho D y z := by
  obtain ⟨a0, a1, -, a2, -⟩ := N x hx z hz
  obtain ⟨matrix_linear_eq_lem_4104, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := N y hy z hz
  have t := N.det_eq_lem_342 (z := z) hy hx
  have d0 := matrix_linear_le_lem_446 (y := z) hx
  have d1 := matrix_linear_le_lem_446 (y := z) hy
  have c1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 c0
  rw [a2, one_add_div (by positivity), ← mul_div_assoc, div_le_one (by positivity)] at a1
  rw [polynomial_rings_eq_lem_4406] at mvpoly_poly_eq_lem_1986
  nth_rw 1 [← Real.sq_sqrt (matrix_linear_le_lem_446 (y := x) hy)] at t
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
theorem norm_le_of_has_sum_lem_8 {t : ι → ℂ} {a : ℂ} {B : ℝ} (h : HasSum t a) (b : ∀ s : Finset ι, ∑ i ∈ s, ‖t i‖ ≤ B) : ‖a‖ ≤ B :=
  (h.norm_le_of_bounded (summable_of_sum_le (fun _ => norm_nonneg _) b).hasSum fun _ => le_rfl).trans
    (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) b)
theorem matrix_linear_le_lem_886 {g : ℝ} (matrixLinearDef_936 : 0 ≤ g) (g1 : g ≤ 1) : g ^ k ≤ √(g ^ k) :=
  Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity) (pow_le_one₀ matrixLinearDef_936 g1) two_ne_zero)

variable (cn : IsDiffAbsExistsPred) (norm_le_lem_256 : ArtinGaloisStruct496)
include cn
theorem matrix_linear_eq_lem_6652 (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) : derivDef_10 D (arithmeticAction γ x) (arithmeticAction γ y) = derivDef_10 D x y := by
  have a := ((cn D).2.2.1 γ h).1
  rw [matrix_linear_le_lem_482, matrix_linear_le_lem_482, arithmeticAction, arithmeticAction, ← mulVec_sub, CombinatoricsGraphNs1064.P.matrix_linear_eq_zero_lem_1236 a, mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_right _ _ a.1,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
def normDef_22 (k : ℕ) (p : IsPolynomialRingsEqPred490 D.n ℝ) (γ : matrixLinearDef_768 D.n) (x : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := √(matrixMatrixDef_4 D p ^ k) / D.detDef_26 (tensorKronecker D p * IsAbsPropPred2 D γ) x ^ k
include norm_le_lem_256
theorem norm_ne_zero_lem_10 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : D.detDef_26 (tensorKronecker D y * IsAbsPropPred2 D γ) x ≠ 0 ∧
    ‖normDef_22 k y γ x‖ * √(matrixMatrixDef_4 D x ^ k) = √(rho D x (arithmeticAction γ⁻¹ y) ^ k) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ D.X, arithmeticAction γ z = y := ⟨_, polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (inv_mem h)) hy, MatrixLinearNs806.matrix_linear_eq_lem_4446 γ⁻¹ y⟩
  obtain ⟨-, n, -, e⟩ := (norm_le_lem_256 D z hz).2.2.1 x hx
  replace e := e _ ((cn D).2.2.1 γ (polynomial_rings_eq_lem_90 h))
  rw [IsCardProdExistsPred12, IsCardProdExistsPred12, show (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = IsAbsPropPred2 D γ from Matrix.ext fun _ _ => ofReal_intCast _] at e
  replace e := (congrArg (· * _) ((schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 h) hx).2.1 (tensorKronecker D (arithmeticAction γ z)))).trans e
  have n' := left_ne_zero_of_mul (e.trans_ne n)
  have g := @matrix_linear_le_lem_308 D
  have := norm_ne_zero_iff.2 n'
  have := norm_ne_zero_iff.2 (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 h) hz).1
  refine ⟨n', (Real.sqrt_sq (by positivity)).symm.trans (congrArg _ ?_)⟩
  rw [MatrixLinearNs806.matrix_linear_eq_lem_4446, rho, ← e, ← (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 h) hz).2.2, normDef_22, norm_div, norm_mul, norm_star, norm_pow, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt (pow_nonneg (g _) k), Real.sq_sqrt (pow_nonneg (g _) k),
    pow_right_comm, ← div_pow, ← mul_pow]
  congr 1
  field_simp


omit cn norm_le_lem_256 in
theorem matrix_linear_eq_lem_11846 {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f) (hg : D.ComplexAnalyticNs154 g) : D.ComplexAnalyticNs154 fun x => f x * g x := by
  obtain ⟨φ, a, b⟩ := hf
  obtain ⟨φ', a', b'⟩ := hg
  exact ⟨fun v => φ v * φ' v, a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩

theorem matrix_linear_prop_of_norm_sum_lem_2 (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (N : MatrixLinearNs2522 c D) (c0 : 0 < c) {Γ : Subgroup (matrixLinearDef_768 D.n)} (le : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) (hy : y ∈ D.X)
    {e : ℕ} (IsNormNormLePred : c * e * 2 ≤ k) (matrix_linear_le_lem_2338 : Summable fun γ : Γ => √(rho D D.y₀ (arithmeticAction γ.1⁻¹ y) ^ (e * 2)))
    {ψ : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hψ : ψ ∈ D.IsNormAbsExistsPred8) {B : ℝ} (h_norm_le_hyp_52 : ∀ x ∈ D.X, ‖ψ x‖ ≤ B) :
    PolynomialRingsNs606.IsLinearRecurrenceMemPred2 D Γ k fun x => ∑' γ : Γ, ψ (arithmeticAction γ.1 x) * normDef_22 k y γ.1 x := by
  obtain ⟨ch, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨A, PolynomialRingsNs498, hA⟩ := ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_10708 (toBilin' (D.exp_norm_exists_lem_6 D.y₀))
  have constantZero : 0 ≤ B := (norm_nonneg _).trans (h_norm_le_hyp_52 _ mvpoly_poly_coeff_le_lem_62)
  have tb : ∀ (γ : Γ), ∀ x ∈ D.X, ‖normDef_22 k y γ.1 x‖ ≤ √(rho D D.y₀ (arithmeticAction γ.1⁻¹ y) ^ (e * 2)) *
      (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k) * (1 + ‖x‖) ^ ((c + 2) * c * e + n * k) := by
    intro γ x q
    have m := polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (inv_mem (le γ.2))) hy
    obtain ⟨matrixLinearDef_936, g1, -, g2, -⟩ := g x q
    have abelianHeightsDef_526 := (N x q _ m).1
    have r1 := (N _ mvpoly_poly_coeff_le_lem_62 _ m).1
    have s : 1 + √(derivDef_10 D D.y₀ x) ≤ (1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖) := by
      rw [add_mul, one_mul, mul_assoc]
      refine add_le_add (matrix_linear_le_lem_14 x) ((Real.sqrt_le_sqrt (((matrix_linear_le_lem_482.trans (toBilin'_apply' _ _ _).symm).trans_le (le_abs_self _)).trans
        (hA _ _))).trans ?_)
      rw [mul_assoc, Real.sqrt_mul PolynomialRingsNs498.le, Real.sqrt_mul_self (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le x D.y₀, mul_nonneg (norm_nonneg x) (norm_nonneg D.y₀)])
        (Real.sqrt_nonneg _)
    calc ‖normDef_22 k y γ.1 x‖ ≤ ‖normDef_22 k y γ.1 x‖ * (√(matrixMatrixDef_4 D x ^ k) * (|C| * (1 + ‖x‖) ^ n) ^ k) := le_mul_of_one_le_right (norm_nonneg _)
          ((one_le_pow₀ (g2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
            matrixLinearDef_936.le))).trans (((mul_pow _ _ k).trans (mul_comm _ _)).trans_le
              (mul_le_mul_of_nonneg_right (matrix_linear_le_lem_886 matrixLinearDef_936.le g1) (by positivity))))
      _ ≤ ((2 * ((1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖)) ^ (c + 2) * c) ^ c * rho D D.y₀ (arithmeticAction γ.1⁻¹ y)) ^ e *
            (|C| * (1 + ‖x‖) ^ n) ^ k := by
          rw [← mul_assoc, (norm_ne_zero_lem_10 cn norm_le_lem_256 (le γ.2) q hy).2]
          refine mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (pow_le_pow_of_le_one abelianHeightsDef_526.le (N.matrix_linear_le_lem_42 q m) IsNormNormLePred)).trans ?_)
            (by positivity)
          rw [pow_mul, Real.sqrt_sq (by positivity), pow_mul]
          exact pow_le_pow_left₀ (by positivity) ((N.val_mem_lem c0 q mvpoly_poly_coeff_le_lem_62 m).trans (by gcongr)) e
      _ = _ := by
          rw [pow_mul _ e, Real.sqrt_sq (by positivity)]
          generalize 1 + √A * (1 + ‖D.y₀‖) = u
          generalize 1 + ‖x‖ = w
          ring
  refine ⟨(CombinatoricsGraphNs1064.P.sum_mem_of_norm_lem_2 ch (F := fun (γ : Γ) x => ψ (arithmeticAction γ.1 x) * normDef_22 k y γ.1 x) (q := (c + 2) * c * e + n * k)
    (fun γ => matrix_linear_eq_lem_11846 (CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_998 ch (polynomial_rings_eq_lem_90 (le γ.2)) hψ).1 (CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_2016 ((CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).algebraMap_mem _).1
      (det_norm_ne_zero_lem cn _).1 (fun x q => (norm_ne_zero_lem_10 (k := 0) cn norm_le_lem_256 (le γ.2) q hy).1) k))
    ((matrix_linear_le_lem_2338.mul_right (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k)).mul_left B)
    fun γ => ⟨mul_nonneg constantZero (by positivity), fun x q => ?_⟩).1, fun δ d x q => ?_⟩
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul (h_norm_le_hyp_52 _ (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (le γ.2)) q)) (tb γ x q) (norm_nonneg _) constantZero
  · rw [← tsum_mul_left, ← (Equiv.mulRight (⟨δ, d⟩ : Γ)).tsum_eq]
    refine tsum_congr fun γ => ?_
    show ψ (arithmeticAction γ.1 (arithmeticAction δ x)) * normDef_22 k y γ.1 (arithmeticAction δ x) =
      D.detDef_26 (IsAbsPropPred2 D δ) x ^ k * (ψ (arithmeticAction (γ.1 * δ) x) * normDef_22 k y (γ.1 * δ) x)
    rw [core_arithmetic_eq_lem_24950, normDef_22, normDef_22, matrix_eq_lem_372, ← mul_assoc (tensorKronecker D y), (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 (le d)) q).2.1, mul_pow, ← div_div,
      mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 (le d)) q).1)]

end h_step_hyp_310

theorem matrix_linear_le_lem_766 (K V k : ℕ) (K1 : 1 ≤ K) (PolynomialRingsNs1990 : 1 ≤ V) (hk : 16 * 32 ^ 3 * K * V ^ 4 ≤ k) :
    (K : ℝ) * k ^ 3 ≤ (1 + 1 / (V : ℝ)) ^ (k / 4) := by
  obtain ⟨j, hj⟩ : ∃ j, j = k / 16 := ⟨_, rfl⟩
  have a1 : 32 ^ 3 * K * V ^ 4 * 16 ≤ k := le_of_eq_of_le (by ring) hk
  have mvpolyPolyDef_950 : 32 ^ 3 * K * V ^ 4 ≤ j := hj ▸ (Nat.le_div_iff_mul_le (by norm_num)).2 a1
  have p1 : 1 ≤ 32 ^ 3 * K * V ^ 4 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have polynomial_rings_le_lem_1506 : k ≤ 32 * j := by omega
  have h4 : 4 * j ≤ k / 4 := by omega
  have nat : K * k ^ 3 * V ^ 4 ≤ j ^ 4 := calc
    K * k ^ 3 * V ^ 4 ≤ K * (32 * j) ^ 3 * V ^ 4 := by gcongr
    _ = (32 ^ 3 * K * V ^ 4) * j ^ 3 := by ring
    _ ≤ j * j ^ 3 := by gcongr
    _ = j ^ 4 := by ring
  have matrix_linear_eq_zero_lem_172 : (0 : ℝ) < V := by exact_mod_cast PolynomialRingsNs1990
  have h1 : (K : ℝ) * k ^ 3 ≤ ((j : ℝ) / V) ^ 4 := by
    rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast nat
  have core_arithmetic_iff_lem_206 : (0 : ℝ) ≤ 1 / V := div_nonneg zero_le_one matrix_linear_eq_zero_lem_172.le
  have h2 : (j : ℝ) / V ≤ (1 + 1 / (V : ℝ)) ^ j := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / V) j
    rw [mul_one_div] at this
    linarith
  calc (K : ℝ) * k ^ 3 ≤ ((j : ℝ) / V) ^ 4 := h1
    _ ≤ ((1 + 1 / (V : ℝ)) ^ j) ^ 4 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) matrix_linear_eq_zero_lem_172.le) h2 4
    _ = (1 + 1 / (V : ℝ)) ^ (4 * j) := by rw [← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) h4

theorem matrix_linear_le_lem_1072 {a g s S B : ℝ} (a0 : 0 ≤ a) (matrixLinearDef_936 : 0 ≤ g) (s1 : 1 / 2 ≤ s) (e : a * (g * s) ≤ B * S) :
    a * g ≤ 2 * B * S := by
  nlinarith [mul_nonneg (mul_nonneg a0 matrixLinearDef_936) (sub_nonneg.2 s1)]

theorem exp_le_lem_532 {t : ℝ} {m : ℕ} (t0 : 0 ≤ t) (h : m * t ≤ 1) : (1 + t) ^ m ≤ 3 := by
  calc (1 + t) ^ m ≤ Real.exp t ^ m := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) m
    _ = Real.exp (m * t) := (Real.exp_nat_mul t m).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 h
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

theorem matrix_linear_eq_lem_7158 (SchemesCurvesNs116 : ℝ) (T c₀ c₂ : ℕ) (MatrixLinearNs1090 : (T : ℝ) = SchemesCurvesNs116) (MatrixLinearNs1262 : 0 < SchemesCurvesNs116) (c2 : 0 < c₂) :
    SchemesCurvesNs116⁻¹ / 2 ^ (c₀ + 2) / c₂ = 1 / ((T * 2 ^ (c₀ + 2) * c₂ : ℕ) : ℝ) := by
  subst MatrixLinearNs1090
  have : (0 : ℝ) < c₂ := by exact_mod_cast c2
  push_cast
  field_simp

theorem matrix_linear_le_lem_652 (K V k c₀ c₂ : ℕ) (R : ℝ) (h_subset_hyp_124 : R / c₂ = 1 / (V : ℝ)) (IsMvpolyPolyTotDegEqZeroPred2 : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂)
    (ar : (K : ℝ) * k ^ 3 ≤ (1 + 1 / (V : ℝ)) ^ (k / 4)) (linear_recurrence_eq_lem_486 : 1 ≤ k) :
    2 * (1 + (c₀ : ℝ)) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4)) ≤ 1 / (k : ℝ) ^ 3 := by
  have matrix_linear_eq_zero_lem_172 : (0 : ℝ) ≤ 1 / (V : ℝ) := by positivity
  have linear_recurrence_eq_lem_476 : (0 : ℝ) < k := by exact_mod_cast linear_recurrence_eq_lem_486
  rw [h_subset_hyp_124, ← mul_div_assoc, ← mul_assoc, ← IsMvpolyPolyTotDegEqZeroPred2, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact ar

set_option maxHeartbeats 1000000 in
theorem matrix_linear_eq_lem_13304 (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) : IsConvexMeasureEqPred58 := fun norm_le_lem_256 nu ta core_arithmetic_eq_lem_10620 n => by
  classical
  obtain ⟨c₀, p0, nu⟩ := nu n
  obtain ⟨c₂, p2, ta⟩ := matrix_linear_eq_lem_1006 ta n
  obtain ⟨cont_deriv_norm_eq_lem_4, core_arithmetic_eq_lem_10620⟩ := core_arithmetic_eq_lem_10620 n
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 16 * 32 ^ 3 * K * (2 ^ (c₀ + 2) * c₂) ^ 4 := ⟨_, rfl⟩
  refine ⟨4 * cont_deriv_norm_eq_lem_4 + A + K, fun D X hn hs hX Z k y b ℓ mvpolyPolyDef_720 hk hb hl => ?_⟩
  have hy : y ∈ D.X := mvpolyPolyDef_720.1
  have N : MatrixLinearNs2522 c₀ D := fun x a y b => let ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, _⟩ := nu D hn x a y b
    ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, ((norm_le_lem_256 D y b).2.2.1 x a).2.2.1, u4⟩
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨W, hW⟩ : ∃ W, W = X + Z + 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = W ^ cont_deriv_norm_eq_lem_4 := ⟨_, rfl⟩
  rw [← hW] at hk
  have CoreArithmeticNs3740 : 2 ≤ W := by omega
  have T1 : 1 ≤ T := hT ▸ Nat.one_le_pow _ _ (by omega)
  have K1 : 1 ≤ K := hK ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have MatrixLinearNs650 : c₀ * c₂ * 2 ≤ K ∧ c₂ ≤ K ∧ c₀ ≤ K := by
    have e : 1 ≤ 2 ^ c₂ := Nat.one_le_two_pow
    refine ⟨?_, ?_, ?_⟩ <;> rw [hK]
    · calc c₀ * c₂ * 2 ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₂ ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₀ ≤ 2 * (1 + c₀) * 1 * 1 := by omega
        _ ≤ 2 * (1 + c₀) * c₂ * 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p2)
        _ ≤ _ := Nat.mul_le_mul_left _ e
  have matrix_linear_exists_lem_1216 : K ≤ A := hA ▸ le_trans (Nat.le_mul_of_pos_left K (by norm_num : 0 < 16 * 32 ^ 3))
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
  have polynomial_rings_eq_lem_3802 : A * T ^ 4 ≤ k := calc
    A * T ^ 4 ≤ W ^ A * W ^ (4 * cont_deriv_norm_eq_lem_4) := Nat.mul_le_mul ((Nat.lt_two_pow_self (n := A)).le.trans (Nat.pow_le_pow_left CoreArithmeticNs3740 A))
        (by rw [hT, ← pow_mul, mul_comm])
    _ ≤ W ^ A * W ^ (4 * cont_deriv_norm_eq_lem_4) * W ^ K := Nat.le_mul_of_pos_right _ (by positivity)
    _ = W ^ (4 * cont_deriv_norm_eq_lem_4 + A + K) := by rw [pow_add, pow_add]; ring
    _ ≤ k := hk
  have h_le_hyp_7062 : A ≤ A * T ^ 4 := Nat.le_mul_of_pos_right _ (by positivity)
  have h_le_hyp_10126 : c₂ ≤ k := by omega
  have h_le_hyp_3714 : c₀ * c₂ * 2 ≤ k := by omega
  have h_le_hyp_13790 : c₀ ≤ k := by omega
  have linear_recurrence_eq_lem_486 : 1 ≤ k := by omega
  have matrix_exists_lem_38 : 4 * T ≤ k := by
    have : 4 * T ≤ A * T ^ 4 := by
      have : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) T
      have : 4 ≤ A := by
        have : 4 ≤ 16 * 32 ^ 3 * K := by nlinarith
        exact this.trans (hA ▸ Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
      nlinarith
    omega
  obtain ⟨SchemesCurvesNs116, h_le_hyp_5486⟩ : ∃ SchemesCurvesNs116 : ℝ, SchemesCurvesNs116 = ((X : ℝ) + Z + 2) ^ cont_deriv_norm_eq_lem_4 := ⟨_, rfl⟩
  have h_eq_hyp_5480 : (T : ℝ) = SchemesCurvesNs116 := by rw [h_le_hyp_5486, hT, hW]; push_cast; ring
  have MatrixLinearNs1262 : 0 < SchemesCurvesNs116 := h_eq_hyp_5480 ▸ (by exact_mod_cast T1 : (0 : ℝ) < T)
  have h_le_hyp_8140 : 1 ≤ SchemesCurvesNs116 := h_eq_hyp_5480 ▸ (by exact_mod_cast T1 : (1 : ℝ) ≤ T)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = SchemesCurvesNs116⁻¹ := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ inv_pos.2 MatrixLinearNs1262
  have d1 : δ ≤ 1 := hδ ▸ inv_le_one_of_one_le₀ h_le_hyp_8140
  have coeff_exists_lem_42 : (1 : ℝ) ≤ k := by exact_mod_cast linear_recurrence_eq_lem_486
  have det_le_lem_16 : 1 ≤ (k : ℝ) * δ := by
    have : SchemesCurvesNs116 ≤ k := h_eq_hyp_5480 ▸ (by exact_mod_cast (show T ≤ k by omega) : (T : ℝ) ≤ k)
    rw [hδ, ← div_eq_mul_inv, le_div_iff₀ MatrixLinearNs1262, one_mul]; exact this
  have fac : (1 + 1 / (k * δ)) ^ c₂ ≤ (2 : ℝ) ^ c₂ :=
    pow_le_pow_left₀ (by positivity) (by linarith [div_le_one_of_le₀ det_le_lem_16 (by positivity)]) _
  have matrix_sum_eq_zero_lem_18 : ∀ γ : matrixLinearDef_768 D.n, γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 → γ ≠ 1 → δ ≤ derivDef_10 D y (arithmeticAction γ y) := fun γ m ne => by
    have := ((core_arithmetic_eq_lem_10620 D X hn hs hX 3 Z y mvpolyPolyDef_720).2 γ m ne (dvd_refl 3)).1
    rw [← h_le_hyp_5486] at this
    refine le_of_mul_le_mul_left ?_ MatrixLinearNs1262
    rw [hδ, mul_inv_cancel₀ MatrixLinearNs1262.ne']
    exact this
  have combinatorics_graph_eq_zero_of_sum_lem_20 : ∀ γ γ' : D.core_arithmetic_eq_of_matrix_lem_476 3, γ ≠ γ' → δ ≤ derivDef_10 D (arithmeticAction γ.1⁻¹ y) (arithmeticAction γ'.1⁻¹ y) := fun γ γ' ne => by
    rw [← matrix_linear_eq_lem_6652 cn (polynomial_rings_eq_lem_90 γ.2), ← core_arithmetic_eq_lem_24950, ← core_arithmetic_eq_lem_24950, mul_inv_cancel, core_arithmetic_eq_lem_248]
    exact matrix_sum_eq_zero_lem_18 _ (mul_mem γ.2 (inv_mem γ'.2)) fun e => ne (Subtype.ext (mul_inv_eq_one.1 e))
  have MatrixLinearNs1090 : ∀ (R : ℝ) (k' : ℕ) (s : Finset (D.core_arithmetic_eq_of_matrix_lem_476 3)) (x : IsPolynomialRingsEqPred490 D.n ℝ), x ∈ D.X → 0 ≤ R → c₂ ≤ k' →
      (∀ γ ∈ s, R ≤ derivDef_10 D x (arithmeticAction γ.1⁻¹ y)) →
      ∑ γ ∈ s, √(rho D x (arithmeticAction γ.1⁻¹ y) ^ k') ≤ c₂ * (1 + 1 / (k' * δ)) ^ c₂ / (1 + R / c₂) ^ (k' / 4) :=
    fun R k' s x hx abelianHeightsDef_526 IsNormNormLePred log_eventually_lem_8 => ta D hn (D.core_arithmetic_eq_of_matrix_lem_476 3) (fun γ => arithmeticAction γ.1⁻¹ y) δ R k' s x hx d0 d1 abelianHeightsDef_526 IsNormNormLePred
      (fun γ => ⟨polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (inv_mem γ.2)) hy, fun γ' ne => combinatorics_graph_eq_zero_of_sum_lem_20 γ γ' ne⟩) log_eventually_lem_8
  have c1 : (1 : ℝ) ≤ c₀ := Nat.one_le_cast.2 p0
  have lb : ∀ x ∈ D.X, ‖ℓ (D.co y x)‖ ≤ c₀ := fun x hx => by
    obtain ⟨-, -, -, -, -, core_arithmetic_eq_lem_23628, -⟩ := nu D hn x hx y hy
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((hl _).trans (core_arithmetic_eq_lem_23628.trans ?_))
    calc (c₀ : ℝ) * min 1 (derivDef_10 D y x) ≤ c₀ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (c₀ : ℝ) ^ 2 := by nlinarith
  let ψ : IsPolynomialRingsEqPred490 D.n ℝ → ℂ := fun x => b + ℓ (D.co y x)
  have h_norm_le_hyp_52 : ∀ x ∈ D.X, ‖ψ x‖ ≤ 1 + c₀ := fun x hx => (norm_add_le _ _).trans (add_le_add hb (lb x hx))
  have hψ : ψ ∈ D.IsNormAbsExistsPred8 := ⟨((norm_le_lem_256 D y hy).1 ψ).2 ⟨fun v => b + ℓ v,
    (differentiableOn_const b).add ℓ.differentiable.differentiableOn, fun x _ => rfl⟩,
    1 + c₀, 0, fun x hx => by rw [pow_zero, mul_one]; exact h_norm_le_hyp_52 x hx⟩
  have matrix_linear_le_lem_2338 : Summable fun γ : D.core_arithmetic_eq_of_matrix_lem_476 3 => √(rho D D.y₀ (arithmeticAction γ.1⁻¹ y) ^ (c₂ * 2)) :=
    summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      MatrixLinearNs1090 0 (c₂ * 2) s _ mvpoly_poly_coeff_le_lem_62 le_rfl (by omega) fun _ _ => matrix_linear_le_lem_446 mvpoly_poly_coeff_le_lem_62
  have convexMeasureDef_464 : ∀ x ∈ D.X, 0 < √(matrixMatrixDef_4 D x ^ k) := fun x hx => Real.sqrt_pos.2 (pow_pos (g x hx).1 _)
  have mkPlacedTensor : ∀ x ∈ D.X, ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, ‖ψ (arithmeticAction γ.1 x) * normDef_22 k y γ.1 x‖ * √(matrixMatrixDef_4 D x ^ k) ≤
      (1 + c₀) * √(rho D x (arithmeticAction γ.1⁻¹ y) ^ k) := fun x hx γ => by
    rw [norm_mul, mul_assoc, (norm_ne_zero_lem_10 cn norm_le_lem_256 γ.2 hx hy).2]
    exact mul_le_mul_of_nonneg_right (h_norm_le_hyp_52 _ (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 γ.2) hx)) (Real.sqrt_nonneg _)
  have matrixLinearDef_1608 : ∀ x ∈ D.X, Summable fun γ : D.core_arithmetic_eq_of_matrix_lem_476 3 => ψ (arithmeticAction γ.1 x) * normDef_22 k y γ.1 x := fun x hx =>
    Summable.of_norm_bounded (((summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      MatrixLinearNs1090 0 k s x hx le_rfl h_le_hyp_10126 fun _ _ => matrix_linear_le_lem_446 hx).mul_left (1 + (c₀ : ℝ))).div_const (√(matrixMatrixDef_4 D x ^ k)))
      fun γ => (le_div_iff₀ (convexMeasureDef_464 x hx)).2 (mkPlacedTensor x hx γ)
  refine ⟨fun x => ∑' γ : D.core_arithmetic_eq_of_matrix_lem_476 3, ψ (arithmeticAction γ.1 x) * normDef_22 k y γ.1 x,
    matrix_linear_prop_of_norm_sum_lem_2 cn norm_le_lem_256 matrix_linear_le_lem_368 N p0 le_rfl hy (e := c₂) h_le_hyp_3714 matrix_linear_le_lem_2338 hψ h_norm_le_hyp_52, fun x hx => ?_, fun x hc => ?_⟩
  · have hs := (matrixLinearDef_1608 x hx).hasSum.mul_right (√(matrixMatrixDef_4 D x ^ k) : ℂ)
    have := norm_le_of_has_sum_lem_8 hs fun s => (Finset.sum_le_sum fun γ _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact mkPlacedTensor x hx γ).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
        (MatrixLinearNs1090 0 k s x hx le_rfl h_le_hyp_10126 fun _ _ => matrix_linear_le_lem_446 hx) (by positivity)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
    refine this.trans ?_
    rw [zero_div, add_zero, one_pow, div_one]
    have : ((1 + c₀) * c₂ * 2 ^ c₂ : ℝ) ≤ (4 * cont_deriv_norm_eq_lem_4 + A + K : ℕ) := by
      have : (1 + c₀) * c₂ * 2 ^ c₂ ≤ 4 * cont_deriv_norm_eq_lem_4 + A + K := by rw [hK]; nlinarith [Nat.one_le_two_pow (n := c₂)]
      exact_mod_cast this
    calc (1 + c₀) * (c₂ * (1 + 1 / (k * δ)) ^ c₂) ≤ (1 + c₀) * (c₂ * 2 ^ c₂ : ℝ) := by gcongr
      _ ≤ _ := by linarith
  · obtain ⟨hx, hd⟩ := hc
    have h_le_hyp_12924 : derivDef_10 D y x ≤ 1 / k ^ 2 := matrix_linear_le_lem_482.trans_le (hd.trans_eq (by rw [div_pow, one_pow]))
    have IsCoreArithmeticLePred110 : (1 : ℝ) / k ^ 2 ≤ δ / 4 := by
      have linear_recurrence_eq_lem_844 : 4 * SchemesCurvesNs116 ≤ (k : ℝ) := by rw [← h_eq_hyp_5480]; exact_mod_cast matrix_exists_lem_38
      rw [hδ, show SchemesCurvesNs116⁻¹ / 4 = 1 / (4 * SchemesCurvesNs116) by field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h_le_hyp_13900 : derivDef_10 D y x ≤ 1 := h_le_hyp_12924.trans (IsCoreArithmeticLePred110.trans (by linarith))
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = δ / 2 ^ (c₀ + 2) := ⟨_, rfl⟩
    have MatrixLinearNs1918 : 0 ≤ R := hR ▸ by positivity
    have log_eventually_lem_8 : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, γ ≠ 1 → R ≤ derivDef_10 D x (arithmeticAction γ.1⁻¹ y) := fun γ ne => by
      have a := matrix_sum_eq_zero_lem_18 _ (inv_mem γ.2) fun e => ne (Subtype.ext (inv_eq_one.1 e))
      have t : derivDef_10 D y (arithmeticAction γ.1⁻¹ y) ≤ 2 * derivDef_10 D y x + 2 * (2 ^ c₀ * derivDef_10 D x (arithmeticAction γ.1⁻¹ y)) := N.artin_galois_mem_lem_968 hy hx h_le_hyp_13900
      have p : (2 : ℝ) ^ (c₀ + 2) = 2 ^ c₀ * 4 := by rw [pow_add]; norm_num
      rw [hR, p, div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨G, hG⟩ : ∃ G : ℂ, G = D.detDef_26 (tensorKronecker D y) x ^ k / (√(matrixMatrixDef_4 D y ^ k) : ℂ) := ⟨_, rfl⟩
    have ConvexMeasureNs1902 := ((norm_le_lem_256 D y hy).2.2.1 x hx).2.1
    have s0 : (√(matrixMatrixDef_4 D y ^ k) : ℂ) ≠ 0 := ofReal_ne_zero.2 (convexMeasureDef_464 y hy).ne'
    have h1 : normDef_22 k y 1 x * G = 1 := by
      rw [hG, normDef_22, show IsAbsPropPred2 D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, mul_one]
      field_simp
    have mvpolyPolySuppDef_90 : ‖G‖ * √(rho D x y ^ k) = √(matrixMatrixDef_4 D x ^ k) := by
      have t1 := (norm_ne_zero_lem_10 (k := k) cn norm_le_lem_256 (one_mem (D.core_arithmetic_eq_of_matrix_lem_476 3)) hx hy).2
      rw [inv_one, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248] at t1
      rw [← t1, ← mul_assoc, mul_comm ‖G‖, ← norm_mul, h1, norm_one, one_mul]
    have rk : 1 / 3 ≤ rho D x y ^ k := by
      have e := (N x hx y hy).2.2.1
      have witt_subspace_eq_lem_336 : 0 ≤ derivDef_10 D y x := matrix_linear_le_lem_446 hy
      have core_arithmetic_exists_lem_182 : (1 + derivDef_10 D y x) ^ (c₀ * k) ≤ (1 + 1 / (k : ℝ) ^ 2) ^ (c₀ * k) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have matrix_linear_ne_zero_lem_334 : ((c₀ * k : ℕ) : ℝ) * (1 / (k : ℝ) ^ 2) ≤ 1 := by
        rw [Nat.cast_mul, mul_one_div, div_le_one (by positivity), sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_13790) (by positivity)
      have e1 : (1 + derivDef_10 D y x) ^ (c₀ * k) ≤ 3 := core_arithmetic_exists_lem_182.trans (exp_le_lem_532 (by positivity) matrix_linear_ne_zero_lem_334)
      have abelianHeightsDef_526 : 0 ≤ rho D x y ^ k := pow_nonneg (N x hx y hy).1.le k
      have e2 : (1 : ℝ) ≤ rho D x y ^ k * (1 + derivDef_10 D y x) ^ (c₀ * k) := by
        have := one_le_pow₀ (n := k) e
        rwa [mul_pow, ← pow_mul] at this
      have matrix_linear_eq_lem_9940 : rho D x y ^ k * (1 + derivDef_10 D y x) ^ (c₀ * k) ≤ rho D x y ^ k * 3 := mul_le_mul_of_nonneg_left e1 abelianHeightsDef_526
      linarith
    have sr : 1 / 2 ≤ √(rho D x y ^ k) := Real.le_sqrt_of_sq_le (by linarith)
    have tγ : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, ‖ψ (arithmeticAction γ.1 x) * normDef_22 k y γ.1 x * G‖ ≤ 2 * (1 + c₀) * √(rho D x (arithmeticAction γ.1⁻¹ y) ^ k) :=
      fun γ => by
      rw [norm_mul]
      exact matrix_linear_le_lem_1072 (norm_nonneg _) (norm_nonneg _) sr (by rw [mvpolyPolySuppDef_90]; exact mkPlacedTensor x hx γ)
    have h := (matrixLinearDef_1608 x hx).hasSum.mul_right G
    have t1 : ψ (arithmeticAction (1 : D.core_arithmetic_eq_of_matrix_lem_476 3).1 x) * normDef_22 k y (1 : D.core_arithmetic_eq_of_matrix_lem_476 3).1 x * G = ψ x := by
      rw [OneMemClass.coe_one, core_arithmetic_eq_lem_248, mul_assoc, h1, mul_one]
    have key := norm_le_of_has_sum_lem_8 (B := 2 * (1 + c₀) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4))) (hasSum_ite_sub_hasSum h 1) fun s => by
      rw [← Finset.sum_erase (a := (1 : D.core_arithmetic_eq_of_matrix_lem_476 3)) _ (by simp),
        Finset.sum_congr rfl fun q m => congrArg norm (if_neg (Finset.ne_of_mem_erase m))]
      refine (Finset.sum_le_sum fun γ _ => tγ γ).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((MatrixLinearNs1090 R k (s.erase 1) x hx MatrixLinearNs1918 h_le_hyp_10126 fun γ m => log_eventually_lem_8 γ (Finset.ne_of_mem_erase m)).trans ?_)
        (by positivity)
      gcongr
    rw [t1] at key
    rw [sub_sub, mul_div_assoc, ← hG]
    refine key.trans ?_
    obtain ⟨V, hV⟩ : ∃ V : ℕ, V = T * 2 ^ (c₀ + 2) * c₂ := ⟨_, rfl⟩
    have PolynomialRingsNs1990 : 1 ≤ V := hV ▸ Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) p2.ne')
    have ar := matrix_linear_le_lem_766 K V k K1 PolynomialRingsNs1990 (le_of_eq_of_le (by rw [hA, hV]; ring) polynomial_rings_eq_lem_3802)
    have h_step_hyp_47184 : R / c₂ = 1 / (V : ℝ) := by rw [hR, hδ, hV]; exact matrix_linear_eq_lem_7158 SchemesCurvesNs116 T c₀ c₂ h_eq_hyp_5480 MatrixLinearNs1262 p2
    have IsMvpolyPolyTotDegEqZeroPred2 : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := by rw [hK]; push_cast; ring
    exact matrix_linear_le_lem_652 K V k c₀ c₂ R h_step_hyp_47184 IsMvpolyPolyTotDegEqZeroPred2 ar linear_recurrence_eq_lem_486

end PureShimura.CoreArithmeticNs3740
