import Proofs.MatrixLinear.MatrixLinearNs2150DetProdExists
import Proofs.MatrixLinear.SPolynomialRingsNs8
import Proofs.MatrixLinear.AbelianHeightsNs16ConvexMeasureExists

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.MatrixLinearNs2150
open Matrix Complex PureShimura PureShimura.L MixedShimura.S CoreArithmeticNs3622
open MatrixLinearNs2372 (artinGaloisDef_1040 AbelianHeightsNs14 ArtinGaloisNs1088 PolynomialRingsNs660 matrixDef_792 matrixDef_106)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 MatrixLinearNs2262 MatrixLinearNs1734 IsMatrixLinearIffPred110 IsMatrixLinearIffPred122 IsMatrixLinearIffPred138 IsDetIffPred6 matrix_linear_eq_lem_9940 matrixMatrixDef_14)

variable {n g r k : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ x y s s' : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲)
theorem propIndicator {P : IsPolynomialRingsEqPred490 n ℂ → Prop} (h : ∀ x, P (matrix_det_eq_lem_2 ℂ x)) (a : ∀ x y (t : ℂ), P x → P y → P (x + t • y)) (x : IsPolynomialRingsEqPred490 n ℂ) : P x := by
  have z : P 0 := by convert h 0; ext; simp [matrix_det_eq_lem_2]
  rw [pi_eq_sum_univ' x]
  refine Finset.sum_induction _ _ (fun x y p q => by simpa using a x y 1 p q) z fun i _ => ?_
  have := a 0 _ (x i) z (h (Pi.single i 1))
  rw [zero_add] at this
  convert this; ext j; simp [matrix_det_eq_lem_2, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
def matrix_linear_eq_lem_5424 : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] AbelianHeightsNs14 (g + r) ℂ := Fintype.linearCombination ℂ fun i => OptimalSubvarieties.toC (e.ρ (Pi.single i 1))
theorem matrix_eq_lem_2660 (φ : ℂ →ₗ[ℚ] ℚ) (x : IsPolynomialRingsEqPred490 n ℂ) : (matrix_linear_eq_lem_5424 e x).map φ = e.ρ (φ ∘ x) := by
  conv_rhs => rw [pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext a b
  simp [matrix_linear_eq_lem_5424, Fintype.linearCombination_apply, Matrix.sum_apply, OptimalSubvarieties.toC, mul_comm (x _), ← Rat.smul_def, mul_comm (φ _)]
theorem matrix_eq_lem_2662 (x : IsPolynomialRingsEqPred490 n ℚ) : matrix_linear_eq_lem_5424 e (matrix_det_eq_lem_2 ℂ x) = mvpolyPolyMvpolyDef_106 ℂ (e.ρ x) := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b; simp [matrix_linear_eq_lem_5424, Fintype.linearCombination_apply, Matrix.sum_apply, OptimalSubvarieties.toC, mvpolyPolyMvpolyDef_106, matrix_det_eq_lem_2]
theorem matrix_abs_eq_lem_32 (x y : IsPolynomialRingsEqPred490 n ℂ) : matrix_linear_eq_lem_5424 e (ad D.L ℂ x *ᵥ y) = matrix_linear_eq_lem_5424 e x * matrix_linear_eq_lem_5424 e y - matrix_linear_eq_lem_5424 e y * matrix_linear_eq_lem_5424 e x := by
  induction x using propIndicator with
  | h x =>
    refine matrix_eq_zero_lem_182 fun φ => ?_
    rw [matrix_eq_lem_2660, show ad D.L ℂ (matrix_det_eq_lem_2 ℂ x) = mvpolyPolyMvpolyDef_106 ℂ (ad D.L ℚ x) from (matrix_sum_eq_lem_132 (Rat.castHom ℂ) x).symm, matrix_linear_eq_zero_lem_1356, (e.matrix_linear_le_of_matrix_lem_2 x).2.2,
      Matrix.map_sub _ (map_sub φ), matrix_eq_lem_2662, matrix_eq_lem_744, matrix_eq_lem_1770, matrix_eq_lem_2660]
  | a x z t p q =>
    rw [matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, add_mulVec, smul_mulVec, map_add, map_smul, p, q, map_add, map_smul]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
theorem matrix_linear_eq_lem_6000 (x : IsPolynomialRingsEqPred490 n ℂ) : mvpolyPolyMvpolyDef_106 ℂ e.α * ad D.L ℂ x = ad B.D.L ℂ (mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ x) * mvpolyPolyMvpolyDef_106 ℂ e.α :=
  matrix_eq_zero_lem_182 fun φ => by rw [matrix_eq_lem_744, matrix_eq_lem_1770, S.submodule_mem_lem_92, S.submodule_mem_lem_92, matrix_linear_eq_zero_lem_1356, (e.matrix_linear_le_of_matrix_lem_2 _).2.1]
theorem matrix_linear_eq_zero_lem_406 (x y : IsPolynomialRingsEqPred490 n ℂ) : mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ ad D.L ℂ x *ᵥ y = ad B.D.L ℂ (mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ x) *ᵥ mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ y := by
  rw [mulVec_mulVec, matrix_linear_eq_lem_6000, mulVec_mulVec]
theorem matrix_linear_eq_zero_lem_1580 (h : matrix_linear_eq_lem_5424 e x = 0) (h' : mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ x = 0) : x = 0 := matrix_eq_zero_lem_294 fun φ => e.inj.2.1 _
  (by rw [← matrix_eq_lem_2660, h]; exact Matrix.map_zero _ (map_zero φ)) (by rw [← matrix_linear_eq_zero_lem_1356, h']; exact funext fun _ => map_zero φ)
theorem inj (h : matrix_linear_eq_lem_5424 e x = matrix_linear_eq_lem_5424 e y) (h' : mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ x = mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ y) : x = y :=
  sub_eq_zero.1 (matrix_linear_eq_zero_lem_1580 e (by rw [map_sub, h, sub_self]) (by rw [mulVec_sub, h', sub_self]))
theorem polynomial_rings_prop_of_diff_lem (x : IsPolynomialRingsEqPred490 n ℂ) : PolynomialRingsNs660 (matrix_linear_eq_lem_5424 e x) ∧ ∃ c : ℂ, ∀ j, matrix_linear_eq_lem_5424 e x *ᵥ OptimalSubvarieties.low ℂ g j = -c • OptimalSubvarieties.low ℂ g j := by
  induction x using propIndicator with
  | h x =>
    obtain ⟨a, c, b⟩ := (e.matrix_linear_le_of_matrix_lem_2 x).1
    rw [matrix_eq_lem_2662]
    refine ⟨mvpoly_poly_coeff_lt_lem_20 (Rat.castHom ℂ) a, -c, fun j => funext fun i => ?_⟩
    have := congrFun (b j) i
    simp [OptimalSubvarieties.low, mvpolyPolyMvpolyDef_106, Pi.single_apply] at this ⊢
    rw [this]; split_ifs <;> simp
  | a x z t p q =>
    obtain ⟨p, c, p'⟩ := p
    obtain ⟨q, c', q'⟩ := q
    rw [map_add, map_smul]
    refine ⟨?_, c + t * c', fun j => by rw [add_mulVec, smul_mulVec, p', q']; module⟩
    rw [PolynomialRingsNs660, transpose_add, transpose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_add_add_comm, ← smul_add,
      show _ + _ = _ from p, show _ + _ = _ from q, smul_zero, add_zero]
theorem matrix_card_eq_zero_lem_2 : ∃ β : Matrix (Fin n) (Fin B.D.n) ℂ, mvpolyPolyMvpolyDef_106 ℂ e.α * β = 1 :=
  (artin_galois_eq_zero_lem_558 (e.inj.1.trans (Fintype.card_fin _).symm)).elim fun β b => ⟨mvpolyPolyMvpolyDef_106 ℂ β, by rw [← matrix_eq_lem_2100, b, matrix_eq_lem_1778]⟩
theorem matrix_linear_eq_zero_lem_890 (h : x ∈ G D ℂ (k + 1)) : mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ x = 0 := by
  obtain ⟨β, b⟩ := matrix_card_eq_zero_lem_2 e
  have key : ∀ j, ∀ u ∈ G D ℂ j, (mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 B.D.L ℂ *ᵥ mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ u = 0 := fun j u m => by
    have := matrix_eq_lem_1636 (L := B.D.L) (mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ matrix_det_eq_lem_2 ℂ D.w) (mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ x) (mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ u)
    rw [← matrix_linear_eq_zero_lem_406, ← matrix_linear_eq_zero_lem_406, show ad D.L ℂ (matrix_det_eq_lem_2 ℂ D.w) *ᵥ x = _ from h, show ad D.L ℂ (matrix_det_eq_lem_2 ℂ D.w) *ᵥ u = _ from m] at this
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 (by push_cast at this ⊢; linear_combination this)).resolve_left
      (Nat.cast_ne_zero.2 (by omega) : ((k + 1 + j : ℕ) : ℂ) ≠ 0)
  refine eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 B.D.mem) (funext fun i => ?_)
  rw [← single_one_dotProduct i (_ *ᵥ _), matrix_linear_eq_lem_2948, ← one_mulVec (Pi.single i 1), ← b, ← mulVec_mulVec, ← matrix_linear_exists_lem_22 (D := D) (β *ᵥ _)]
  simp only [mulVec_add, dotProduct_add, key _ _ (matrix_abs_lt_lem_2 _), key _ _ (prod_eq_lem_6 _), key _ _ (log_sum_prod_exists_lem _), add_zero, Pi.zero_apply]
theorem tensorLiouvilleDef_20 (a : ad D.L ℂ μ *ᵥ x = -x) (h : mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ x = 0) : CoreArithmeticNs20 D ℂ *ᵥ x = 0 := by
  rw [← matrix_linear_exists_lem_22 (D := D) x, mulVec_add, mulVec_add, matrix_linear_eq_zero_lem_890 e (prod_eq_lem_6 x), matrix_linear_eq_zero_lem_890 e (log_sum_prod_exists_lem x), add_zero, add_zero] at h
  have : ad D.L ℂ (CoreArithmeticNs20 D ℂ *ᵥ x) * mvpolyPolyMvpolyDef_106 ℂ (CoreArithmeticNs20 D ℚ) = 0 := matrix_eq_zero_lem_182 fun φ => by
    rw [matrix_eq_lem_1770, S.submodule_mem_lem_92, Matrix.map_zero _ (map_zero φ)]
    refine matrix_eq_lem_776 fun v => ?_
    rw [← mulVec_mulVec, zero_mulVec]
    exact e.inj.2.2.2 _ (by rw [← matrix_linear_eq_lem_5262, matrix_linear_eq_zero_lem_1356]; exact matrix_abs_lt_lem_2 _) (by rw [← matrix_linear_eq_zero_lem_1356, h]; exact funext fun _ => map_zero φ) _ (matrix_abs_lt_lem_2 v)
  rw [matrix_linear_eq_lem_5262] at this
  rw [← neg_eq_zero, ← mulVec_neg, ← a, (matrix_linear_exists_lem_284 μ x).1, matrix_eq_lem_1910, mulVec_mulVec, this, zero_mulVec, neg_zero]
section
variable (M : IsMatrixLinearIffPred110)
include M
theorem matrix_linear_eq_of_matrix_lem_4 (x : IsPolynomialRingsEqPred490 n ℂ) : ∃ c a v S, PolynomialRingsNs660 a ∧ matrix_linear_eq_lem_5424 e x = linearRecurrenceDef c a v S := by
  obtain ⟨p, c, q⟩ := polynomial_rings_prop_of_diff_lem e x
  obtain ⟨a, v, S, h, -, h'⟩ := ((M g r).2.1 ℂ _ c).1 ⟨p, q⟩
  exact ⟨c, a, v, S, h, h'⟩
theorem convexMeasureDef_68 {c a v S} (p : PolynomialRingsNs660 a) (h : matrix_linear_eq_lem_5424 e x = linearRecurrenceDef c a v S) : matrix_linear_eq_lem_5424 e (W D ℂ *ᵥ x) = linearRecurrenceDef 0 0 v ((2 : ℂ) • S) := by
  have : matrix_linear_eq_lem_5424 e (matrix_det_eq_lem_2 ℂ D.w) = linearRecurrenceDef (-1) 0 0 0 := by
    rw [matrix_eq_lem_2662, e.inj.2.2.1, mvpolyPolyMvpolyDef_106, Matrix.map_neg _ Rat.cast_neg, ← neg_one_smul ℂ, OptimalSubvarieties.IsConvexMeasureLtPred,
      show Matrix.map _ Rat.cast = _ from matrix_linear_eq_lem_10452 (Rat.castHom ℂ) _ _ _ _, matrix_linear_eq_lem_9470 _ _ _ _ M]
    simp
  rw [W, matrix_abs_eq_lem_32, this, h, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 abs_prod_exists_lem_2 p]
  simp [matrixLinearDef_962]
theorem sum_eq_lem_26 (h : x ∈ G D ℂ 1) : ∃ v S, matrix_linear_eq_lem_5424 e x = linearRecurrenceDef 0 0 v S := by
  obtain ⟨c, a, v, S, p, q⟩ := matrix_linear_eq_of_matrix_lem_4 e M x
  exact ⟨_, _, by rw [← convexMeasureDef_68 e M p q, submodule_iff_lem_66.1 h, Nat.cast_one, one_smul]⟩
theorem coreArithmeticDef_14 (h : x ∈ G D ℂ 2) : ∃ S, matrix_linear_eq_lem_5424 e x = linearRecurrenceDef 0 0 0 S := by
  obtain ⟨c, a, v, S, p, q⟩ := matrix_linear_eq_of_matrix_lem_4 e M x
  have b := convexMeasureDef_68 e M p q
  rw [submodule_iff_lem_66.1 h, map_smul, Nat.cast_ofNat] at b
  obtain rfl : v = 0 := Matrix.ext fun i j => by
    have := congrFun (congrFun b (matrix_linear_eq_lem_9940 g r (.inl i))) (matrix_linear_eq_lem_9940 g r (.inr (.inr j)))
    rw [Matrix.smul_apply, q, matrix_linear_eq_zero_lem_1672, matrix_linear_eq_zero_lem_1672, smul_eq_mul] at this
    rw [Matrix.zero_apply]; linear_combination this
  exact ⟨S, smul_right_injective _ (two_ne_zero' ℂ) (b.trans (by simp [matrix_linear_eq_lem_9470 _ _ _ _ M]))⟩
end
theorem matrix_linear_mem_lem_804 (h : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : (e.σ μ).1 ∈ OptimalSubvarieties.absDef_574 g r ∧ (e.σ μ).2 ∈ B.D.X ∧ mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ μ = -I • mvpoly_poly_eq_lem_10 (e.σ μ).2 ∧
    OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1 = (2 * I) • matrix_linear_eq_lem_5424 e μ := by
  obtain ⟨a, b, c⟩ := (e.pt μ _).1 ⟨h, rfl⟩
  exact ⟨a.1, a.2, by rw [b, smul_smul]; simp [mvpolyPolyMvpolyDef_106], c⟩
theorem matrix_linear_ne_zero_lem_456 (l : MatrixLinearNs2372.coefficientNorm) (h : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : PolynomialRingsNs660 (matrixMatrixDef_14 (MatrixLinearNs2372.artinGaloisDef_132 (OptimalSubvarieties.tau_2 (e.σ μ).1))) :=
  mvpoly_poly_coeff_lt_lem_20 ofRealHom ((l g).1 _ (matrix_linear_mem_lem_804 e h).1.2).2.1
theorem polynomialRingsDef_1182 : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
theorem core_arithmetic_mem_lem_848 (h : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (x : IsPolynomialRingsEqPred490 n ℂ) :
    OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1 * matrix_linear_eq_lem_5424 e x - matrix_linear_eq_lem_5424 e x * OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1 = (2 * I) • matrix_linear_eq_lem_5424 e (ad D.L ℂ μ *ᵥ x) := by
  rw [(matrix_linear_mem_lem_804 e h).2.2.2, matrix_abs_eq_lem_32, smul_mul_assoc, mul_smul_comm, smul_sub]
def Y (T : ArtinGaloisNs1088 (g + r)) : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] ArtinGaloisNs1088 (g + r) where
  toFun x := matrixDef_792 T * matrix_linear_eq_lem_5424 e x * matrixDef_106 T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' t x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem witt_subspace_eq_lem_2884 (T : ArtinGaloisNs1088 (g + r)) (x : IsPolynomialRingsEqPred490 n ℂ) : Y e T x = matrixDef_792 T * matrix_linear_eq_lem_5424 e x * matrixDef_106 T := rfl
section
variable (M : IsDetIffPred6) (h : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀)
include M h
theorem matrix_linear_eq_zero_of_det_lem_22 : OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1 * OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1 = -1 := by
  have u := (M g r _ (matrix_linear_mem_lem_804 e h).1).1.isUnit
  have d : (fromBlocks (I • 1) 0 0 (-I • 1) * fromBlocks (I • 1) 0 0 (-I • 1) : AbelianHeightsNs14 (g + r) ℂ) = -1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp [smul_smul]
  rw [OptimalSubvarieties.matrixLinearDef_1292, mul_assoc, mul_assoc (OptimalSubvarieties.matrixLinearDef_1116 _) _ (OptimalSubvarieties.matrixLinearDef_1116 _)⁻¹, nonsing_inv_mul_cancel_left _ _ u, mul_assoc, ← mul_assoc (fromBlocks _ _ _ _), d,
    neg_mul, one_mul, mul_neg, mul_nonsing_inv _ u]
theorem core_arithmetic_eq_lem_7212 : OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1 * matrixDef_106 (e.σ μ).1 = I • matrixDef_106 (e.σ μ).1 := (((M g r _ (matrix_linear_mem_lem_804 e h).1).2.1 _).2 rfl).1
include e in
theorem split (x : IsPolynomialRingsEqPred490 n ℂ) : ∃ x' z, ad D.L ℂ μ *ᵥ x' = -x' ∧ x = x' + (ad D.L ℂ μ + 1) *ᵥ z := by
  have c : ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x = ad D.L ℂ μ *ᵥ x := by
    refine inj e ?_ ?_
    · have q := matrix_linear_eq_zero_of_det_lem_22 e M h
      rw [(matrix_linear_mem_lem_804 e h).2.2.2, smul_mul_smul_comm, show 2 * I * (2 * I) = -4 by linear_combination 4 * I_mul_I, neg_smul, neg_inj,
        ← eq_inv_smul_iff₀ (by norm_num)] at q
      simp only [matrix_abs_eq_lem_32]
      generalize matrix_linear_eq_lem_5424 e μ = X at q ⊢
      generalize matrix_linear_eq_lem_5424 e x = Z
      calc _ = X * X * (X * Z) - 3 • (X * X * (Z * X)) + 3 • (X * Z * (X * X)) - Z * X * (X * X) := by noncomm_ring
        _ = _ := by simp only [q, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
    · have q := matrix_linear_eq_lem_2648 (AbelianHeightsNs16.IsConvexMeasureExistsPred2 (matrix_linear_mem_lem_804 e h).2.1)
      simp only [matrix_linear_eq_zero_lem_406, (matrix_linear_mem_lem_804 e h).2.2.1, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, smul_smul]
      rw [mulVec_mulVec, mulVec_mulVec, ← pow_three' (ad _ _ _), q, neg_mulVec, smul_neg, ← neg_smul]
      congr 1; linear_combination I * I_mul_I
  refine ⟨(2 : ℂ)⁻¹ • (ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x - ad D.L ℂ μ *ᵥ x), x - (2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ x, ?_, ?_⟩ <;>
    simp only [mulVec_smul, mulVec_sub, add_mulVec, one_mulVec, c] <;> module
theorem matrix_linear_eq_zero_lem_1250 (z : IsPolynomialRingsEqPred490 n ℂ) : Y e (e.σ μ).1 ((ad D.L ℂ μ + 1) *ᵥ z) = 0 := by
  have s : PolynomialRingsNs660 (OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1) := by rw [(matrix_linear_mem_lem_804 e h).2.2.2, ← map_smul]; exact (polynomial_rings_prop_of_diff_lem e _).1
  have l := matrix_eq_zero_lem_104 (matrix_linear_mem_lem_804 e h).1.1 s
  rw [core_arithmetic_eq_lem_7212 e M h, transpose_smul, Matrix.smul_mul, ← matrix_eq_zero_lem_76 (matrix_linear_mem_lem_804 e h).1.1] at l
  refine (smul_eq_zero.1 ?_).resolve_left polynomialRingsDef_1182
  rw [add_mulVec, one_mulVec, map_add, smul_add, ← map_smul, witt_subspace_eq_lem_2884, map_smul, ← core_arithmetic_mem_lem_848 e h, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.mul_assoc _ (OptimalSubvarieties.matrixLinearDef_1292 _), core_arithmetic_eq_lem_7212 e M h, witt_subspace_eq_lem_2884]
  simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul]; module
theorem matrix_linear_eq_zero_lem_1094 (a : ad D.L ℂ μ *ᵥ x = -x) (b : Y e (e.σ μ).1 x = 0) : matrix_linear_eq_lem_5424 e x = 0 := by
  have p := core_arithmetic_mem_lem_848 e h x
  have q := matrix_linear_eq_zero_of_det_lem_22 e M h
  have o := core_arithmetic_eq_lem_7212 e M h
  have l := matrix_eq_zero_lem_104 (matrix_linear_mem_lem_804 e h).1.1 (polynomial_rings_prop_of_diff_lem e x).1
  rw [a, map_neg] at p
  rw [witt_subspace_eq_lem_2884] at b
  generalize matrix_linear_eq_lem_5424 e x = Z at *
  generalize OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1 = X at *
  have c : X * Z = -I • Z := by
    have : (2 * I) • (X * Z + Z * X) = 0 := by
      calc _ = -(X * ((2 * I) • -Z) + ((2 * I) • -Z) * X) := by
            simp only [smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul]; module
        _ = Z * (X * X) - X * X * Z := by rw [← p]; noncomm_ring
        _ = 0 := by rw [q]; noncomm_ring
    linear_combination (norm := module) (2 : ℂ)⁻¹ • p + (2 : ℂ)⁻¹ • (smul_eq_zero.1 this).resolve_left polynomialRingsDef_1182
  have k : ∀ u, matrixDef_792 (e.σ μ).1 *ᵥ Z *ᵥ u = 0 → Z *ᵥ u = 0 := fun u => matrix_linear_eq_zero_lem_1406 o (by rw [mulVec_mulVec, c, smul_mulVec])
  have z : Z * matrixDef_106 (e.σ μ).1 = 0 := matrix_eq_lem_776 fun u => by
    rw [← mulVec_mulVec, zero_mulVec]; exact k _ (by rw [mulVec_mulVec, mulVec_mulVec, b, zero_mulVec])
  exact matrix_eq_lem_776 fun u => (k u (by rw [mulVec_mulVec, l, z]; simp)).trans (zero_mulVec u).symm
include e in
theorem polynomial_rings_le_lem_6 (M' : IsMatrixLinearIffPred110) (l : MatrixLinearNs2372.coefficientNorm) (m : s ∈ G D ℂ 2) : ad D.L ℂ μ *ᵥ s = -s := by
  obtain ⟨S, q⟩ := coreArithmeticDef_14 e M' m
  refine inj e (smul_right_injective _ polynomialRingsDef_1182 ((core_arithmetic_mem_lem_848 e h s).symm.trans ?_)) (by rw [matrix_linear_eq_zero_lem_406, mulVec_neg, matrix_linear_eq_zero_lem_890 e m]; simp)
  rw [(M g r _ (matrix_linear_mem_lem_804 e h).1).2.2.1, q, ((M' g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (matrix_linear_ne_zero_lem_456 e l h) abs_prod_exists_lem_2]
  beta_reduce
  rw [map_neg, q, smul_neg, ← neg_smul, matrix_linear_eq_lem_9470 _ _ _ _ M']
  simp [matrixLinearDef_962]
end
section
variable {CoreArithmeticNs2796 : PureShimura.MatrixLinearNs718 B.D.L B.D.y₀} (h : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (f : PureShimura.IsFrame B.D.L B.D.y₀ (e.σ μ).2 CoreArithmeticNs2796)
include h f
theorem matrix_linear_eq_zero_lem_776 : (of CoreArithmeticNs2796)ᵀ * matrix_linear_mem_lem_2370 B.D.L ℂ * mvpolyPolyMvpolyDef_106 ℂ e.α * (ad D.L ℂ μ + 1) = 0 := by
  have a := congrArg (fun Z => Zᵀ * matrix_linear_mem_lem_2370 B.D.L ℂ * mvpolyPolyMvpolyDef_106 ℂ e.α) f.2.1
  simp only [← matrix_eq_lem_400, transpose_mul, transpose_smul, Matrix.smul_mul, Matrix.mul_assoc (of CoreArithmeticNs2796)ᵀ, matrix_linear_eq_lem_290, Matrix.neg_mul,
    Matrix.mul_neg, neg_eq_iff_eq_neg] at a
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc _ _ (ad D.L ℂ μ), matrix_linear_eq_lem_6000, (matrix_linear_mem_lem_804 e h).2.2.1, matrix_linear_eq_zero_lem_1314, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (matrix_linear_mem_lem_2370 _ _), a, Matrix.mul_assoc, smul_neg, smul_smul]
  simp
theorem matrix_linear_eq_zero_lem_1346 (hc : Lie.IsFinrankClosedConvexExistsPred) (a : ad D.L ℂ μ *ᵥ x = -x) (b : ((of CoreArithmeticNs2796)ᵀ * matrix_linear_mem_lem_2370 B.D.L ℂ * mvpolyPolyMvpolyDef_106 ℂ e.α) *ᵥ x = 0) : mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ x = 0 := by
  have p := AbelianHeightsNs16.matrix_linear_eq_of_matrix_lem_1234 (AbelianHeightsNs16.abs_mem_of_submodule_matrix_lem_4 hc f.1) (AbelianHeightsNs16.IsConvexMeasureExistsPred2 f.1) f.2.1 f.2.2
  have c := matrix_linear_eq_zero_lem_406 e μ x
  rw [a, mulVec_neg, (matrix_linear_mem_lem_804 e h).2.2.1, matrix_linear_eq_zero_lem_1314, neg_smul, neg_mulVec, neg_inj, smul_mulVec] at c
  rw [← mulVec_mulVec] at b
  generalize mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ x = z at *
  have d : ad B.D.L ℂ (mvpoly_poly_eq_lem_10 (e.σ μ).2) *ᵥ z = -I • z := by
    conv_rhs => rw [c, smul_smul]
    simp
  have q : ((B.D.mvpoly_poly_coeff_ne_zero_lem (e.σ μ).2)ᵀ * matrix_linear_mem_lem_2370 B.D.L ℂ) *ᵥ z = 0 := by
    rw [p, transpose_mul, Matrix.mul_assoc, ← mulVec_mulVec, b, mulVec_zero]
  refine eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 B.D.mem) (Eq.trans ?_ q)
  simp only [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.artinGaloisDef_152, transpose_neg, transpose_smul, transpose_add, pow_two, transpose_mul, neg_mul, smul_mul_assoc, add_mul,
    mul_assoc, matrix_linear_eq_lem_290, mul_neg]
  rw [← mul_assoc _ᵀ, matrix_linear_eq_lem_290]
  simp only [neg_mul, neg_mulVec, smul_mulVec, add_mulVec, ← mulVec_mulVec, d, mulVec_smul, neg_neg, smul_neg, smul_smul]
  simp only [mul_neg, I_mul_I, neg_neg]; module
end
section
variable {R : Type} [Field R] [CharZero R] {s s' : IsPolynomialRingsEqPred490 n R}
theorem abs_le_lem_986 (h : s ∈ G D R 2) (v : IsPolynomialRingsEqPred490 n R) : ad D.L R s *ᵥ v ∈ G D R 2 := by
  rw [← matrix_linear_exists_lem_22 (D := D) v, mulVec_add, mulVec_add, matrix_linear_eq_zero_lem_260 h (prod_eq_lem_6 v), matrix_linear_eq_zero_lem_1064 h (log_sum_prod_exists_lem v), add_zero, add_zero]; simpa only [add_zero] using matrix_linear_eq_zero_lem_640 h (matrix_abs_lt_lem_2 v)
theorem matrix_linear_eq_zero_lem_1014 (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : ad D.L R s * ad D.L R s' = 0 :=
  matrix_eq_lem_776 fun v => by rw [← mulVec_mulVec, matrix_linear_eq_zero_lem_1064 h (abs_le_lem_986 h' v), zero_mulVec]
theorem matrix_linear_eq_lem_1814 (h : s ∈ G D R 2) : MatrixLinearNs2814 D.L (1 + ad D.L R s) ∧ (1 + ad D.L R s) * (1 + ad D.L R (-s)) = 1 := ⟨fun x => by
    rw [add_mulVec, one_mulVec, matrix_linear_eq_lem_7480, add_mul (ad D.L R x), mul_add (ad D.L R (_ *ᵥ _)), matrix_linear_eq_zero_lem_1014 (abs_le_lem_986 h x) h, matrix_linear_eq_lem_4996]
    noncomm_ring, by
  rw [add_mul, mul_add (ad D.L R s), matrix_linear_eq_zero_lem_1014 h (neg_mem h), matrix_linear_eq_lem_11984]; noncomm_ring⟩
end
theorem matrix_iff_lem_172 (x : IsPolynomialRingsEqPred490 n ℂ) : x = mvpoly_poly_eq_lem_10 (re ∘ x) + I • mvpoly_poly_eq_lem_10 (im ∘ x) := funext fun i => by simp [mvpoly_poly_eq_lem_10, mul_comm I]
theorem matrix_eq_lem_2990 {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (A' : Matrix b c ℝ) : (A * A').map ofReal = A.map ofReal * A'.map ofReal :=
  Matrix.map_mul (f := ofRealHom)
theorem matrix_linear_eq_lem_3260 {a : CoreArithmeticNs1920 n ℝ} (h : IsMatrixLinearEqPred634 D μ₀ a) : MatrixLinearNs2814 D.L (a.map ofReal) ∧ a.map ofReal * a⁻¹.map ofReal = 1 := ⟨fun x => by
    have e : ∀ u, a.map ofReal * ad D.L ℂ (mvpoly_poly_eq_lem_10 u) = ad D.L ℂ (a.map ofReal *ᵥ mvpoly_poly_eq_lem_10 u) * a.map ofReal := fun u => by
      rw [← matrix_linear_eq_of_matrix_lem_1158, matrix_eq_lem_400, matrix_eq_lem_400, ← matrix_eq_lem_2990, ← matrix_eq_lem_2990, h.2.1]
    rw [matrix_iff_lem_172 x]
    simp only [mulVec_add, mulVec_smul, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, e], by
  rw [← matrix_eq_lem_2990, mul_nonsing_inv _ h.1.isUnit]; exact Matrix.map_one _ ofReal_zero ofReal_one⟩
theorem det_mem_lem_24 {c c' : CoreArithmeticNs1920 n ℂ} (h : MatrixLinearNs2814 D.L c ∧ c * c' = 1) : (ad D.L ℂ (c *ᵥ μ) + 1).rank = (ad D.L ℂ μ + 1).rank := by
  rw [← rank_mul_eq_right_of_isUnit_det c (ad D.L ℂ μ + 1) (isUnit_det_of_right_inverse h.2),
    ← rank_mul_eq_left_of_isUnit_det c' (c * _) (isUnit_det_of_left_inverse h.2), h.1.matrix_linear_eq_lem_11628 h.2, mul_add, add_mul, mul_one, h.2]
theorem artinGaloisDef_56 (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) (h : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : (ad D.L ℂ μ + 1).rank + matrixLinearDef_510 D μ₀ = n := by
  obtain ⟨a, s, p, q, rfl⟩ := ((artinGaloisDef_260 n D μ₀ h₀).2.1 μ h).2.1
  rw [← mulVec_mulVec, det_mem_lem_24 (matrix_linear_eq_lem_3260 p), det_mem_lem_24 (matrix_linear_eq_lem_1814 q), matrixLinearDef_510, Nat.add_sub_cancel' (rank_le_width _)]
theorem matrix_linear_iff_lem_736 (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) {F : MatrixLinearNs718 D μ₀} (f : IsFrame D μ₀ μ F) :
    (of F)ᵀ *ᵥ x = 0 ↔ ∃ z, (ad D.L ℂ μ + 1) *ᵥ z = x := by
  have : LinearMap.range (ad D.L ℂ μ + 1).mulVecLin = LinearMap.ker (of F)ᵀ.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨z, rfl⟩
      have := congrArg transpose f.2.1
      rw [transpose_mul, transpose_transpose, transpose_neg] at this
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.mul_add, this, Matrix.mul_one,
        neg_add_cancel, zero_mulVec]
    · have a := (of F)ᵀ.mulVecLin.finrank_range_add_finrank_ker
      have b := artinGaloisDef_56 artinGaloisDef_260 h₀ f.1
      have c := (rank_transpose (of F)).trans f.2.2
      rw [Module.finrank_fin_fun] at a
      unfold rank at b c
      omega
  exact (SetLike.ext_iff.1 this x).symm
theorem matrix_linear_prop_lem_1790 {c c' : CoreArithmeticNs1920 n ℂ} (h : MatrixLinearNs2814 D.L c ∧ c * c' = 1) {F : MatrixLinearNs718 D μ₀} (f : IsFrame D μ₀ μ F) (m : c *ᵥ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) :
    IsFrame D μ₀ (c *ᵥ μ) (c'ᵀ * of F :) := by
  refine ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_transpose]; exact isUnit_det_of_left_inverse h.2)).trans f.2.2⟩
  change _ * (c'ᵀ * of F) = -(c'ᵀ * of F)
  rw [h.1.matrix_linear_eq_lem_11628 h.2, ← Matrix.mul_assoc, ← transpose_mul, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 h.2, one_mul, transpose_mul,
    Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
end MixedShimura.MatrixLinearNs2150
