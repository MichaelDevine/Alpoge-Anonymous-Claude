import Proofs.LinearRecurrence.ArtinGaloisNs3102CoreArithmeticNs3204
import Proofs.MatrixLinear.KMvpolyPolyCoeff
import Proofs.CoreArithmetic.LDerivEqCont
import Proofs.CoreArithmetic.LPolyCoeffNat

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.ArtinGaloisNs3102.K
open Matrix Polynomial PureShimura.L
open Lie (matrix_linear_le_of_matrix_lem_2 MatrixLinearNs34)
open NormedSpace (exp)
variable {D : PolynomialRingsNs280} {x x' y h Z : IsPolynomialRingsEqPred490 D.n ℂ} {g g' P P' : CoreArithmeticNs1920 D.n ℂ}

theorem mvpoly_poly_tot_deg_ne_zero_lem_16 {c : ℂ} (e : ad D.L ℂ x *ᵥ Z = c • Z) : ad D.L ℂ x * ad D.L ℂ Z = ad D.L ℂ Z * (ad D.L ℂ x + c • 1) := by
  rw [mul_add, mul_smul_comm, mul_one, ← matrix_linear_eq_zero_lem_1314, ← e, matrix_linear_eq_lem_4996, add_sub_cancel]
theorem matrix_linear_eq_zero_lem_1320 (a : ArtinGaloisNs2546 D.L x) (e : ad D.L ℂ x *ᵥ Z = Z) :
    ad D.L ℂ Z ^ 3 = 0 ∧ ad D.L ℂ Z * mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x) = 0 ∧ mvpoly_poly_coeff_ne_zero_lem (-ad D.L ℂ x) * ad D.L ℂ Z = 0 :=
  convexMeasureDef_696 a (by simpa using mvpoly_poly_tot_deg_ne_zero_lem_16 (c := 1) (e.trans (one_smul _ _).symm))
theorem combinatorics_graph_eq_lem_5334 (a : ArtinGaloisNs2546 D.L x) : ArtinGaloisNs2546 D.L (-x) := by rw [ArtinGaloisNs2546, matrix_linear_eq_lem_11984]; exact matrix_linear_eq_lem_8260 a
theorem val_exists_lem_92 (a : MatrixLinearNs2814 D.L g) (e : g * g' = 1) (j : ℕ) : ad D.L ℂ (g *ᵥ x) ^ j = g * ad D.L ℂ x ^ j * g' :=
  (congrArg (· ^ j) (a.matrix_linear_eq_lem_11628 e x)).trans (Units.conj_pow ⟨g, g', e, mul_eq_one_comm.1 e⟩ _ j)
theorem matrix_linear_eq_lem_8284 (a : MatrixLinearNs2814 D.L g) (e : g * g' = 1) :
    (ArtinGaloisNs2546 D.L x → ArtinGaloisNs2546 D.L (g *ᵥ x)) ∧ (ad D.L ℂ (g *ᵥ x) ^ 2).trace = (ad D.L ℂ x ^ 2).trace :=
  ⟨fun b => (val_exists_lem_92 a e 3).trans (by rw [b, a.matrix_linear_eq_lem_11628 e]), by rw [val_exists_lem_92 a e, trace_mul_cycle, mul_eq_one_comm.1 e, one_mul]⟩
theorem matrix_linear_eq_zero_lem_1054 (e : ad D.L ℂ Z ^ 3 = 0) : D.e2 Z * D.e2 (-Z) = 1 := by
  have : ad D.L ℂ Z * (ad D.L ℂ Z * ad D.L ℂ Z) = 0 := (pow_three _).symm.trans e
  simp only [PolynomialRingsNs280.e2, matrix_linear_eq_lem_11984, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, sq, mul_assoc, this, mul_one,
    one_mul, mul_zero]
  module
theorem matrix_linear_eq_lem_120 (a : ArtinGaloisNs2546 D.L x) (e : matrix_linear_le_of_matrix_lem_2 D.L ℂ x y = y - x ∨ matrix_linear_le_of_matrix_lem_2 D.L ℂ x y = x - y) :
    ∃ Z, (Z = x - y ∨ Z = y - x) ∧ ad D.L ℂ Z ^ 3 = 0 ∧ y = D.e2 Z *ᵥ x := by
  have k : ∀ Z (c : ℂ), ad D.L ℂ x *ᵥ Z = c • Z → D.e2 Z *ᵥ x = x - c • Z := fun Z c b => by
    simp only [PolynomialRingsNs280.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, matrix_eq_lem_1910 Z x, b, mulVec_neg, mulVec_smul, matrix_linear_eq_zero_lem_986,
      smul_zero, neg_zero, add_zero, sub_eq_add_neg]
  unfold matrix_linear_le_of_matrix_lem_2 at e
  rcases e with e | e
  · have : ad D.L ℂ x *ᵥ (x - y) = x - y := by rw [mulVec_sub, matrix_linear_eq_zero_lem_986, e, zero_sub, neg_sub]
    exact ⟨_, .inl rfl, (matrix_linear_eq_zero_lem_1320 a this).1, by rw [k _ 1 (by rwa [one_smul]), one_smul, sub_sub_cancel]⟩
  have : ad D.L ℂ x *ᵥ (y - x) = -(y - x) := by rw [mulVec_sub, matrix_linear_eq_zero_lem_986, e, sub_zero, neg_sub]
  exact ⟨_, .inr rfl, (matrix_linear_eq_zero_lem_1320 (combinatorics_graph_eq_lem_5334 a) (by rw [matrix_linear_eq_lem_11984, neg_mulVec, this, neg_neg])).1, by
    rw [k _ (-1) (by rwa [neg_one_smul]), neg_one_smul, sub_neg_eq_add, add_sub_cancel]⟩
theorem abs_eq_lem_666 (c : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x x') (a : ArtinGaloisNs2546 D.L x) : ArtinGaloisNs2546 D.L x' ∧ (ad D.L ℂ x' ^ 2).trace = (ad D.L ℂ x ^ 2).trace := by
  induction c with
  | refl => exact ⟨a, rfl⟩
  | tail _ e i =>
    obtain ⟨Z, -, b, rfl⟩ := matrix_linear_eq_lem_120 i.1 e
    exact (matrix_linear_eq_lem_8284 (core_arithmetic_eq_lem_6198 b) (matrix_linear_eq_zero_lem_1054 b)).imp (· i.1) (·.trans i.2)
theorem artin_galois_eq_lem_822 (c : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x x') : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x' x := by
  induction c with
  | refl => exact .refl
  | tail _ e i => exact .head (e.imp (fun e => (matrix_eq_lem_1910 _ _).trans ((congrArg _ e).trans (neg_sub _ _)))
      fun e => (matrix_eq_lem_1910 _ _).trans ((congrArg _ e).trans (neg_sub _ _))) i
theorem matrix_eq_lem_2710 {V W : Type} [Sub V] [Sub W] {B : V → V → V} {B' : W → W → W} (f : V → W) (φ : V → W) (s : ∀ a b, f a - f b = φ (a - b))
    (b : ∀ a b, B' (f a) (f b) = φ (B a b)) {x y : V} (c : CoreArithmeticNs3204 B x y) : CoreArithmeticNs3204 B' (f x) (f y) :=
  c.lift f fun _ _ e => by rw [Function.onFun, b, s, s]; exact e.imp (congrArg φ) (congrArg φ)
theorem matrix_linear_eq_lem_6584 (a : MatrixLinearNs2814 D.L g) (c : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x y) : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) (g *ᵥ x) (g *ᵥ y) :=
  matrix_eq_lem_2710 _ _ (fun _ _ => (mulVec_sub _ _ _).symm) (fun _ _ => (a.matrix_linear_le_of_matrix_lem_2 _ _).symm) c
theorem matrix_linear_eq_lem_11378 (c : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x y) : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) (-x) (-y) := c.lift (- ·) fun _ _ e => by
  simpa only [Function.onFun, matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_11984, neg_mulVec, mulVec_neg, neg_neg, neg_sub_neg] using e.symm
theorem matrix_linear_eventually_lem_2 (x : IsPolynomialRingsEqPred490 D.n ℂ) : (mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x))ᵀ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * mvpoly_poly_coeff_ne_zero_lem (-ad D.L ℂ x) :=
  .trans (by rw [mvpoly_poly_coeff_ne_zero_lem, mvpoly_poly_coeff_ne_zero_lem, transpose_smul, transpose_add, transpose_pow]) (matrix_eq_lem_2322 ((matrix_linear_eq_lem_290 x).trans (mul_neg _ _).symm))

theorem matrix_linear_eq_lem_3368 (a : ArtinGaloisNs2546 D.L x) (a' : ArtinGaloisNs2546 D.L x') (t : (ad D.L ℂ x ^ 2).trace = (ad D.L ℂ x' ^ 2).trace) {S : CoreArithmeticNs1920 D.n ℂ}
    (s : mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x') = S * (mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x) * mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x'))) : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x x' := by
  have u := (isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_14 (R := ℂ) D.mem).isUnit
  obtain ⟨w, e⟩ := mulVec_surjective_iff_isUnit.2 u (Sᵀ *ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ x)
  obtain ⟨ξ, e1, e2⟩ : ∃ ξ, ad D.L ℂ (-x) *ᵥ ξ = ξ ∧ mvpoly_poly_coeff_ne_zero_lem (-ad D.L ℂ x') *ᵥ (x - ξ) = 0 := by
    refine ⟨mvpoly_poly_coeff_ne_zero_lem (-ad D.L ℂ x) *ᵥ w, by rw [matrix_linear_eq_lem_11984, mulVec_mulVec, matrix_linear_eq_lem_6342 (matrix_linear_eq_lem_8260 a)], mulVec_injective_iff_isUnit.2 u ?_⟩
    rw [mulVec_zero, mulVec_mulVec, ← matrix_linear_eventually_lem_2, mulVec_sub, mulVec_mulVec, mul_assoc, ← matrix_linear_eventually_lem_2, ← mul_assoc, ← mulVec_mulVec w, e,
      mulVec_mulVec, ← transpose_mul, ← transpose_mul, ← s, mulVec_mulVec, sub_self]
  have p := (matrix_linear_eq_zero_lem_1320 (combinatorics_graph_eq_lem_5334 a) e1).2.2
  rw [matrix_linear_eq_lem_11984, neg_neg] at p
  rw [matrix_linear_eq_lem_11984, neg_mulVec, neg_eq_iff_eq_neg] at e1
  have c1 : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x (x - ξ) := .single (.inr (by rw [matrix_linear_le_of_matrix_lem_2, mulVec_sub, matrix_linear_eq_zero_lem_986, e1]; simp))
  replace p : mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x) * ad D.L ℂ (x - ξ) = mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x) := by rw [matrix_linear_eq_lem_7996, mul_sub, p, sub_zero, matrix_linear_eq_lem_4892 a]
  generalize x - ξ = y at e2 c1 p
  obtain ⟨Z, z⟩ : ∃ Z, mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x') *ᵥ y = Z := ⟨_, rfl⟩
  have matrix_linear_mem_lem_1776 : ad D.L ℂ x' *ᵥ Z = Z := by rw [← z, mulVec_mulVec, matrix_linear_eq_lem_6342 a']
  have cm := mvpoly_poly_tot_deg_ne_zero_lem_16 (x := x') (Z := y - Z) (c := 0) (by
    rw [mulVec_sub, matrix_linear_mem_lem_1776, ← matrix_eq_lem_492 (ad D.L ℂ x'), sub_mulVec, e2, z, sub_zero, sub_self, zero_smul])
  rw [zero_smul, add_zero] at cm
  have q : ad D.L ℂ (y - Z) * mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x') = ad D.L ℂ y * mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x') := by rw [matrix_linear_eq_lem_7996, sub_mul, (matrix_linear_eq_zero_lem_1320 a' matrix_linear_mem_lem_1776).2.1, sub_zero]
  have witt_subspace_eq_lem_336 : mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x') * ad D.L ℂ (y - Z) = mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x') := (congrArg (· * _) s).trans (by
    rw [mul_assoc, mul_assoc, matrix_eq_lem_2322 cm, q, ← mul_assoc (mvpoly_poly_coeff_ne_zero_lem _), p, ← s])
  have c2 : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x (y - Z) := c1.tail (.inl (by
    rw [matrix_linear_le_of_matrix_lem_2, mulVec_sub, matrix_linear_eq_zero_lem_986, ← congrArg (_ *ᵥ ·) z, mulVec_mulVec, ← q, ← matrix_eq_lem_2322 cm, witt_subspace_eq_lem_336, z]; simp))
  obtain ⟨b, t'⟩ := abs_eq_lem_666 c2 a
  have core_arithmetic_exists_lem_182 : ad D.L ℂ (y - Z) * mvpoly_poly_coeff_ne_zero_lem (-ad D.L ℂ x') = -mvpoly_poly_coeff_ne_zero_lem (-ad D.L ℂ x') := u.mul_left_cancel (by
    rw [← mul_assoc, neg_eq_iff_eq_neg.1 (matrix_linear_eq_lem_290 (L := D.L) (y - Z)).symm, neg_mul,
      mul_assoc, mul_neg, ← matrix_linear_eventually_lem_2, ← mul_assoc, ← transpose_mul, witt_subspace_eq_lem_336])
  rw [matrix_eq_lem_2322 cm] at witt_subspace_eq_lem_336
  have matrix_linear_ne_zero_lem_334 : ad D.L ℂ (y - Z) * ad D.L ℂ x' = ad D.L ℂ x' * ad D.L ℂ x' := by
    linear_combination (norm := noncomm_ring) witt_subspace_eq_lem_336 - core_arithmetic_exists_lem_182 - matrix_linear_eq_lem_6342 a' - matrix_linear_eq_lem_6342 (matrix_linear_eq_lem_8260 a') -
      (ad D.L ℂ (y - Z) - ad D.L ℂ x') * matrix_eq_lem_492 (ad D.L ℂ x')
  refine matrix_inj_exists_lem D.mem (sub_eq_zero.1 ?_ : ad D.L ℂ (y - Z) = ad D.L ℂ x') ▸ c2
  rw [← t'] at t
  unfold ArtinGaloisNs2546 at b a'
  generalize ad D.L ℂ (y - Z) = A, ad D.L ℂ x' = B at *
  have linear_recurrence_eq_lem_500 : (A - B) ^ 2 = A ^ 2 - B ^ 2 := by linear_combination (norm := noncomm_ring) -(2 * matrix_linear_ne_zero_lem_334 + cm)
  have linear_recurrence_eq_lem_320 : (A - B) * (A - B) ^ 2 = A - B := by
    rw [linear_recurrence_eq_lem_500]
    linear_combination (norm := noncomm_ring) b - a' - matrix_linear_ne_zero_lem_334 * B - (cm + matrix_linear_ne_zero_lem_334) * A - B * (cm + matrix_linear_ne_zero_lem_334)
  have := matrix_linear_eq_lem_9624 (A := (A - B) ^ 2) (by linear_combination (norm := noncomm_ring) (A - B) * linear_recurrence_eq_lem_320)
  rw [congrArg trace linear_recurrence_eq_lem_500, trace_sub, t, sub_self, eq_comm, Nat.cast_eq_zero, rank, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot] at this
  rw [← linear_recurrence_eq_lem_320, toLin'.injective (this.trans (map_zero _).symm), mul_zero]

theorem matrix_linear_mem_lem_1596 (a : IsPolynomialRingsEqPred490 D.n ℂ) : exp (ad D.L ℂ a) ∈ MatrixLinearNs974 D.L := by
  unfold MatrixLinearNs974; exact Submonoid.subset_closure (Set.mem_range_self a)
theorem PolynomialRingsStruct354 (a : IsPolynomialRingsEqPred490 D.n ℂ) : exp (ad D.L ℂ a) * exp (ad D.L ℂ (-a)) = 1 := by
  rw [matrix_linear_eq_lem_11984, ← Matrix.exp_add_of_commute _ _ (Commute.refl (ad D.L ℂ a)).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem matrix_linear_eq_lem_1146 (a : ArtinGaloisNs2546 D.L x) (y : IsPolynomialRingsEqPred490 D.n ℂ) : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x (exp (ad D.L ℂ y) *ᵥ x) := by
  obtain ⟨k, t, e, T, u⟩ := small (ad D.L ℂ y) (mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x))
  rw [← one_smul ℂ (ad D.L ℂ y), ← e, smul_assoc, Matrix.exp_nsmul]
  rw [← matrix_linear_eq_zero_lem_1314] at u ⊢
  have b := core_arithmetic_mem_lem_320 (L := D.L) (t • y)
  have i := PolynomialRingsStruct354 (t • y)
  generalize exp (ad D.L ℂ (t • y)) = g, exp (ad D.L ℂ (-(t • y))) = g' at *
  have c : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x (g *ᵥ x) := matrix_linear_eq_lem_3368 a ((matrix_linear_eq_lem_8284 b i).1 a) (matrix_linear_eq_lem_8284 (x := x) b i).2.symm (S := g * T⁻¹.1) (by
    rw [show mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ (g *ᵥ x)) = g * mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x) * g' by rw [← matrix_eq_lem_2322 (b x).symm, mul_assoc, i, mul_one]]
    have := matrix_linear_eq_zero_lem_112 a
    generalize mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x) = π at u this
    linear_combination (norm := noncomm_ring) g * T⁻¹.1 * (u * π - this) * g' - g * T.inv_mul * π * g')
  induction k + 1 with
  | zero => rw [pow_zero, one_mulVec]; exact .refl
  | succ j i => rw [pow_succ', ← mulVec_mulVec]; exact c.trans (matrix_linear_eq_lem_6584 b i)
theorem sum_eq_lem_2258 (m : g ∈ MatrixLinearNs974 D.L) : MatrixLinearNs2814 D.L g ∧ (∃ g' ∈ MatrixLinearNs974 D.L, g * g' = 1) ∧ ∀ x, ArtinGaloisNs2546 D.L x → CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x (g *ᵥ x) := by
  induction m using Submonoid.closure_induction with
  | mem _ m => obtain ⟨a, rfl⟩ := m; exact ⟨core_arithmetic_mem_lem_320 a, ⟨_, matrix_linear_mem_lem_1596 _, PolynomialRingsStruct354 a⟩, fun x b => matrix_linear_eq_lem_1146 b a⟩
  | one => exact ⟨fun x => by simp, ⟨1, one_mem _, mul_one _⟩, fun x _ => (one_mulVec x).symm ▸ .refl⟩
  | mul g h _ _ a b =>
    obtain ⟨a1, ⟨g', a2, a3⟩, polynomial_rings_le_lem_1128⟩ := a
    obtain ⟨mvpoly_poly_eq_lem_1986, ⟨h', polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩, polynomial_rings_exists_lem_690⟩ := b
    exact ⟨a1.mul mvpoly_poly_eq_lem_1986, ⟨_, mul_mem polynomial_rings_eq_lem_4406 a2, by rw [mul_assoc, ← mul_assoc h, polynomial_rings_eq_lem_3516, one_mul, a3]⟩, fun x c =>
      mulVec_mulVec x g h ▸ (polynomial_rings_le_lem_1128 x c).trans (matrix_linear_eq_lem_6584 a1 (polynomial_rings_exists_lem_690 x c))⟩
theorem matrix_eq_lem_400 (y : IsPolynomialRingsEqPred490 D.n ℝ) : ad D.L ℂ (mvpoly_poly_eq_lem_10 y) = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := by
  ext i j; simp [ad, mvpoly_poly_eq_lem_10, Matrix.sum_apply]
theorem matrix_linear_eq_lem_1486 {y : IsPolynomialRingsEqPred490 D.n ℝ} (m : y ∈ matrix_linear_nonempty_lem_12 D.L) : ArtinGaloisNs2546 D.L (core_arithmetic_le_lem_90 y) := by
  rw [ArtinGaloisNs2546, core_arithmetic_le_lem_90, matrix_linear_eq_zero_lem_1314, _root_.smul_pow, matrix_eq_lem_400, ← map_pow, m.1, map_neg, smul_neg, ← neg_smul, Odd.neg_pow (by decide), neg_neg,
    Complex.I_pow_three]

theorem artin_galois_eq_lem_9794 (hc : Lie.IsFinrankClosedConvexExistsPred) : IsLinearRecurrenceMemPred10 := fun D => ⟨fun g m => let ⟨a, ⟨_, b, c⟩, d⟩ := sum_eq_lem_2258 m
  ⟨⟨.of_mul_eq_one _ c, a⟩, (inv_eq_right_inv c).symm ▸ b, d⟩, fun y m => ⟨matrix_linear_eq_lem_1486 (connectedComponentIn_subset _ _ m), by
    obtain ⟨Y, -, -, rfl⟩ := (hc _ _ _ D.mem).2.2.2.2.2.1 y m
    convert matrix_linear_eq_lem_1146 (matrix_linear_eq_lem_1486 D.mem) (mvpoly_poly_eq_lem_10 Y) using 1
    open scoped Matrix.Norms.Operator in
    rw [core_arithmetic_le_lem_90, core_arithmetic_le_lem_90, mulVec_smul, matrix_eq_lem_400, ← show _ = exp (Complex.ofRealHom.mapMatrix (ad D.L ℝ Y)) from
      NormedSpace.map_exp _ (continuous_id.matrix_map Complex.continuous_ofReal) _]
    exact congrArg _ (funext fun i => Complex.ofRealHom.map_mulVec _ _ i)⟩, fun _ _ c => ⟨artin_galois_eq_lem_822 c, fun a => (abs_eq_lem_666 c a).1⟩⟩

theorem tor (u : P' * P = 1) {b c : IsPolynomialRingsEqPred490 D.n ℂ} (a : MatrixLinearNs2814 D.L (P * diagonal b * P')) (r : ∀ i j l, b i * b j = b l → c i + c j = c l) :
    ∃ h, P * diagonal c * P' = ad D.L ℂ h := by
  have k : ∀ (c : IsPolynomialRingsEqPred490 D.n ℂ) i, (P * diagonal c * P') *ᵥ P *ᵥ Pi.single i 1 = c i • P *ᵥ Pi.single i 1 := fun c i => by
    rw [mulVec_mulVec, mul_assoc, u, mul_one, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul']; rfl
  have k' : ∀ c w : IsPolynomialRingsEqPred490 D.n ℂ, P' *ᵥ (P * diagonal c * P') *ᵥ w = fun l => c l * (P' *ᵥ w) l := fun c w => by
    rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, u, one_mul, ← mulVec_mulVec]; exact funext (mulVec_diagonal _ _)
  refine matrix_linear_exists_of_matrix_lem_38 D.mem fun x => ?_
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 (.of_mul_eq_one_right _ u) x
  refine LinearMap.congr_fun (f := matrixDef_478 D.L ℂ ∘ₗ mulVecLin _ ∘ₗ mulVecLin P) (g := (LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) ∘ₗ
    matrixDef_478 D.L ℂ ∘ₗ mulVecLin P) (LinearMap.pi_ext' fun i => LinearMap.ext_ring ((IsUnit.of_mul_eq_one_right _ u).mul_right_cancel
      (toLin'.injective (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)))) x
  change (ad D.L ℂ (_ *ᵥ P *ᵥ Pi.single i 1) * P) *ᵥ Pi.single j 1 =
    ((_ * ad D.L ℂ (P *ᵥ Pi.single i 1) - ad D.L ℂ (P *ᵥ Pi.single i 1) * _) * P) *ᵥ Pi.single j 1
  have e := congrArg (P' *ᵥ ·) (a.matrix_linear_le_of_matrix_lem_2 (P *ᵥ Pi.single i 1) (P *ᵥ Pi.single j 1))
  simp only [k, k', matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul] at e
  rw [← mulVec_mulVec, ← mulVec_mulVec _ _ P, sub_mulVec, ← mulVec_mulVec _ _ (ad _ _ _), ← mulVec_mulVec _ (ad _ _ _), k, k, matrix_linear_eq_zero_lem_1314,
    smul_mulVec, mulVec_smul, eq_sub_iff_add_eq, ← add_smul]
  refine mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ u) ((mulVec_smul _ _ _).trans (.trans (funext fun l => ?_) (k' _ _).symm))
  exact mul_eq_mul_right_iff.2 ((mul_eq_mul_right_iff.1 (show b i * b j * _ = b l * _ by
    linear_combination (norm := skip) -congrFun e l; simp; ring)).imp_left (r i j l))

theorem convex_measure_eq_lem_138 (matrix_linear_ne_zero_lem_760 : MatrixLinearNs1452.IsAbsLePred72) : IsLinearRecurrenceMemPred14 := fun D g a t => by
  obtain ⟨s, e, -, -, b, c, -, d, rfl, f, -⟩ := matrix_linear_ne_zero_lem_760 _ D.L ℂ (det_ne_zero_lem_14 D.mem) g a
  refine mul_mem ?_ (matrix_linear_eq_lem_12620 d ▸ matrix_linear_mem_lem_1596 e)
  obtain ⟨P, P', v, u, rfl, -⟩ := matrix_exists_of_separable_lem (A := s) (PerfectField.separable_iff_squarefree.2 c.minpoly_squarefree)
    (by rw [minpoly_toLin', minpoly.aeval])
  have v0 : ∀ i, v i ≠ 0 := fun i z => spectrum.zero_notMem ℂ b.1 ((polynomial_rings_lt_lem_142 u v).ge ⟨i, z⟩)
  have cm : Commute (P * diagonal v * P') (IsNilpotent.exp (ad D.L ℂ e) - 1) := .sub_right (matrix_linear_eq_lem_12620 d ▸ Commute.exp_right
    (show Commute _ _ from (b.2 e).trans (by rw [f]))) (.one_right _)
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := matrixLinearDef_900 (fun i => .mk0 _ (v0 i)) fun z m => t z (Subgroup.closure_mono (by
    rintro _ ⟨i, rfl⟩ k
    refine (polynomial_rings_lt_lem_142 u v).ge ⟨i, rfl⟩ (spectrum.mem_resolventSet_iff.2 ?_)
    have := ((Commute.refl _).mul_left cm.symm).add_right (.refl _)
    rw [← mul_one_add, add_sub_cancel] at this
    convert (cm.isNilpotent_mul_left d.isNilpotent_exp_sub_one).isUnit_add_left_of_commute k (.sub_right
      (Algebra.commute_algebraMap_right _ _) this) using 1
    simp [mul_sub]) m)
  obtain ⟨h, k⟩ := tor u b.2 fun i j l k => complexAnalyticDef_38 i j l (Units.ext k)
  exact (congrArg exp k).symm.trans ((matrix_exists_lem_258 u w).trans (congrArg (P * diagonal · * P') (funext abelianHeightsDef_260))) ▸ matrix_linear_mem_lem_1596 h

end PureShimura.ArtinGaloisNs3102.K
