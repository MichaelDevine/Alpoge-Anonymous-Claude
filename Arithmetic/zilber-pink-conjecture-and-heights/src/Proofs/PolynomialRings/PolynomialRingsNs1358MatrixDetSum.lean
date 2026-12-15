import Proofs.PolynomialRings.PolynomialRingsNs1194AbelianHeightsEq
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe
import Proofs.PolynomialRings.CoreArithmeticNs3786SubmoduleAbsMem
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.PolynomialRingsNs1358
open Matrix PureShimura PureShimura.L PureShimura.PolynomialRingsNs280 Filter
open PolynomialRingsNs1194 (polynomial_rings_le_of_matrix_lem_6 polynomial_rings_le_lem_556 polynomial_rings_prop_lem_860 polynomial_rings_le_lem_1792 inj_card_iff_lem)
open MatrixLinearNs2372 (artinGaloisDef_934 matrixMatrixDef_80)
open PolynomialRingsNs274 renaming tensorPower → q

section
variable {n x : ℕ} {M N Y : CoreArithmeticNs1920 n ℤ} (l : n ≤ x)
include l
theorem matrix_det_sum_eq_lem (h : ∀ i j, |M i j| ≤ x) : |M.det| ≤ (q (q x) : ℕ) := by
  refine (det_le (abv := AbsoluteValue.abs) h).trans ?_
  rw [Fintype.card_fin, nsmul_eq_mul]
  exact_mod_cast PolynomialRingsNs274.tensor_liouville_le_lem_8 ((Nat.factorial_le l).trans (PolynomialRingsNs274.polynomial_rings_le_lem_838 x)) (PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem (by omega) (by omega))
theorem artin_galois_le_lem_818 (u : ∀ i j, |M i j| ≤ x) (v : ∀ i j, |N i j| ≤ x) (i j) : |(M * N) i j| ≤ (q (q x) : ℕ) :=
  (PolynomialRingsNs1194.tensor_liouville_le_lem_8 u v i j).trans (Nat.cast_le.2 (PolynomialRingsNs274.tensor_liouville_le_lem_8 (l.trans (PolynomialRingsNs274.matrix_linear_exists_lem_1464 x)) (PolynomialRingsNs274.tensor_liouville_le_lem_8 le_rfl le_rfl)))
theorem matrix_linear_le_lem_368 : (2 * x + 1) ^ (n * n) ≤ q (q x) := PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem (by nlinarith [PolynomialRingsNs274.sqrt_norm_sum_le_lem x]) ((PolynomialRingsNs274.tensor_liouville_le_lem_8 l l).trans (by omega))
theorem on (i j) : |(1 : CoreArithmeticNs1920 n ℤ) i j| ≤ x := by
  have := i.pos
  rw [one_apply]
  split_ifs <;> simp <;> omega
theorem IsSubmoduleMatrixMatrixIffPred (e : Y * N = M) (d : N.det ≠ 0) (u : ∀ i j, |M i j| ≤ x) (v : ∀ i j, |N i j| ≤ x) (i j) : |Y i j| ≤ (q^[4] x : ℕ) := by
  have a : ∀ i j, |N.adjugate i j| ≤ (q (q x) : ℕ) := fun i j => by
    rw [adjugate_apply]
    refine matrix_det_sum_eq_lem l fun r s => ?_
    rw [updateRow_apply]
    split_ifs
    · simpa only [one_apply, Pi.single_apply] using on l s i
    · exact v r s
  have := artin_galois_le_lem_818 (l.trans (PolynomialRingsNs274.polynomial_rings_le_lem_384 2 x)) (fun i j => (u i j).trans (Nat.cast_le.2 (PolynomialRingsNs274.polynomial_rings_le_lem_384 2 x))) a i j
  rw [← e, mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans this
end

variable {D : PolynomialRingsNs280} {γ : matrixLinearDef_768 D.n}
theorem matrixLinearDef_962 (γ : matrixLinearDef_768 D.n) (y) : arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := by rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]
theorem inj (γ : matrixLinearDef_768 D.n) : Function.Injective (arithmeticAction γ) := Function.LeftInverse.injective (matrixLinearDef_962 γ)
theorem small (sg : IsLinearRecurrenceIffPred8) {R : ℕ} {P y} (b : ContainsSpecialLinear R) (n : D.n ≤ R) (p : MatrixLinearNs1282 R P) (a : IsMatrixLinearEqPred634 D.L D.y₀ γ) (h : D.PolynomialRingsNs6 P (1 / R) y)
    (k : ArtinGaloisNs3170 R (arithmeticAction γ y)) : MatrixLinearNs1282 (q^[10] (A 2 R)) γ := by
  obtain ⟨-, P₀, d, s, χ', w'⟩ := k
  obtain ⟨-, χ, w⟩ := PureShimuraBounds.F.PolynomialRingsNs632.convex_measure_eq_lem_1212 a h
  have un : ∀ g : matrixLinearDef_768 D.n, |g.1.det| = 1 := fun g => Int.isUnit_iff_abs_eq.1 (isUnits_det_units g)
  obtain ⟨U, hU⟩ : ∃ U, U = (γ * P)⁻¹.1 * P₀ := ⟨_, rfl⟩
  have e : (γ * P).1 * U = P₀ := by rw [hU, ← mul_assoc, Units.mul_inv, one_mul]
  have matrix_linear_eq_lem_1834 : |U.det| = |P₀.det| := by rw [hU, det_mul, abs_mul, un, one_mul]
  have r : R ≤ A 1 R := ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl
  have r2 : R ≤ A 2 R := ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl
  have c : 1 / (A 1 R : ℝ) ≤ 1 / R := one_div_le_one_div_of_le (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) b)) (Nat.cast_le.2 r)
  have u := sg _ (A 1 R) _ U χ χ' (b.trans r) (n.trans r) (abs_ne_zero.1 (matrix_linear_eq_lem_1834 ▸ abs_ne_zero.2 d))
    (matrix_linear_eq_lem_1834 ▸ (matrix_det_sum_eq_lem n s).trans (Nat.cast_le.2 (PolynomialRingsNs274.mvpoly_poly_le_lem_174 (k := 2) b))) (polynomial_rings_le_of_matrix_lem_6 w c) (by
      have : matrixMatrixDef_80 P₀ = artinGaloisDef_1108 ℝ (γ * P) * matrixMatrixDef_80 U := e ▸ Matrix.map_mul (f := Int.castRingHom ℝ)
      rw [this, transpose_mul] at w'
      simpa only [mul_assoc] using polynomial_rings_le_of_matrix_lem_6 w' c)
  rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at u
  have polynomial_rings_not_lem_24 := n.trans r2
  have i := IsSubmoduleMatrixMatrixIffPred (Y := γ⁻¹.1) (polynomial_rings_not_lem_24.trans (PolynomialRingsNs274.polynomial_rings_le_lem_384 2 _)) (by rw [← e, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]) d
    (artin_galois_le_lem_818 polynomial_rings_not_lem_24 (fun i j => (p i j).1.trans (Nat.cast_le.2 r2)) u) fun i j => (s i j).trans (Nat.cast_le.2 (r2.trans (PolynomialRingsNs274.polynomial_rings_le_lem_384 2 _)))
  have convexMeasureDef_106 := polynomial_rings_not_lem_24.trans (PolynomialRingsNs274.polynomial_rings_le_lem_384 6 _)
  exact fun r s => ⟨IsSubmoduleMatrixMatrixIffPred convexMeasureDef_106 γ.mul_inv (abs_ne_zero.1 (un _ ▸ one_ne_zero)) (on convexMeasureDef_106) i r s, (i r s).trans (Nat.cast_le.2 (PolynomialRingsNs274.polynomial_rings_le_lem_384 4 _))⟩

theorem polynomial_rings_prop_lem_2038 (a : IsMatrixLinearEqPred634 D.L D.y₀ γ) {v y} (h : D.WittSubspacePointsNs4 v y) : D.WittSubspacePointsNs4 (artinGaloisDef_1108 ℂ γ * v * artinGaloisDef_1108 ℂ γ⁻¹) (arithmeticAction γ y) := by
  have e : D.artinGaloisDef_152 (arithmeticAction γ y) = artinGaloisDef_1108 ℂ γ * D.artinGaloisDef_152 y * artinGaloisDef_1108 ℂ γ⁻¹ :=
    (congrArg (ad D.L ℂ) (funext fun i => by simp [mvpoly_poly_eq_lem_10, arithmeticAction, mulVec, dotProduct])).trans (matrix_linear_eq_lem_7176 a (mvpoly_poly_eq_lem_10 y))
  have m : ∀ x y, artinGaloisDef_1108 ℂ γ * x * artinGaloisDef_1108 ℂ γ⁻¹ * (artinGaloisDef_1108 ℂ γ * y * artinGaloisDef_1108 ℂ γ⁻¹) = artinGaloisDef_1108 ℂ γ * (x * y) * artinGaloisDef_1108 ℂ γ⁻¹ := fun x y => by
    simp only [mul_assoc]
    rw [← mul_assoc (artinGaloisDef_1108 ℂ γ⁻¹), (matrix_linear_eq_lem_8980 γ).2, one_mul]
  have o : ∀ x, 1 - artinGaloisDef_1108 ℂ γ * x * artinGaloisDef_1108 ℂ γ⁻¹ = artinGaloisDef_1108 ℂ γ * (1 - x) * artinGaloisDef_1108 ℂ γ⁻¹ := fun x => by rw [mul_sub, sub_mul, mul_one, (matrix_linear_eq_lem_8980 γ).1]
  have p : D.pm (arithmeticAction γ y) = artinGaloisDef_1108 ℂ γ * D.pm y * artinGaloisDef_1108 ℂ γ⁻¹ := by
    rw [PolynomialRingsNs280.pm, PolynomialRingsNs280.pm, e, sq, sq, m]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  have l : D.mvpoly_poly_coeff_ne_zero_lem (arithmeticAction γ y) = artinGaloisDef_1108 ℂ γ * D.mvpoly_poly_coeff_ne_zero_lem y * artinGaloisDef_1108 ℂ γ⁻¹ := by
    rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, e, sq, sq, m]
    simp only [mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
  exact ⟨by rw [p, o, m, m, h.1, mul_zero, zero_mul], by rw [l, o, m, m, h.2, mul_zero, zero_mul]⟩
theorem abs_ne_zero_of_mvpoly_poly_lem_22 (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (a : IsMatrixLinearEqPred634 D.L D.y₀ γ) {y} (h : D.ArtinGaloisNs2220 y) : D.ArtinGaloisNs2220 fun t => arithmeticAction γ (y t) := by
  refine ⟨fun i => ?_, fun t m => a.2.le ⟨_, h.2.1 t m, rfl⟩, h.2.2.imp fun t m => ⟨m.1, (inj γ).ne m.2⟩⟩
  obtain ⟨φ, d, e⟩ := ((ho D).2.1 (fun y => D.co D.y₀ y i) ⟨(· i), (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).2.2 γ a
  exact (d.comp (differentiableOn_pi.2 h.1) fun t m => ⟨_, h.2.1 t m, rfl⟩).congr fun t m => e _ (h.2.1 t m)
theorem artinGaloisDef_56 (tb : MatrixLinearNs2372.MvpolyPolyStruct106) {n r : ℕ} (g g' : CoreArithmeticNs1920 n ℂ) {w : ℂ → CoreArithmeticNs1920 n ℂ} (h : MatrixLinearNs2372.ComplexAnalyticNs154 (artinGaloisDef_934 w)) (k : MatrixLinearNs2372.IsMvpolyPolyMatrixExistsPred142 r (artinGaloisDef_934 w)) :
    MatrixLinearNs2372.ComplexAnalyticNs154 (artinGaloisDef_934 fun t => g * w t * g') ∧ MatrixLinearNs2372.IsMvpolyPolyMatrixExistsPred142 r (artinGaloisDef_934 fun t => g * w t * g') := by
  have h' : ∀ i j, DifferentiableOn ℂ (fun t => w t i j) (Metric.ball 0 1) := fun i j => h (i, j)
  have e : ∀ t p, artinGaloisDef_934 (fun t => g * w t * g') t p = ∑ j, (∑ i, g p.1 i * w t i j) * g' j p.2 := fun _ _ => rfl
  have u : MatrixLinearNs2372.ComplexAnalyticNs154 (artinGaloisDef_934 fun t => g * w t * g') := fun p => by
    simp only [e]
    exact .fun_sum fun j _ => (DifferentiableOn.fun_sum fun i _ => (h' i j).const_mul (g p.1 i)).mul_const (g' j p.2)
  refine ⟨u, (tb _ _ r _ _ h u k).2 fun p => ?_⟩
  obtain ⟨Q, a⟩ : ∃ Q, ∀ t, artinGaloisDef_934 (fun t => g * w t * g') t p = MvPolynomial.eval (artinGaloisDef_934 w t) Q :=
    ⟨∑ j, (∑ i, MvPolynomial.C (g p.1 i) * MvPolynomial.X (i, j)) * MvPolynomial.C (g' j p.2), fun t => by
      simp only [e, map_sum, _root_.map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rfl⟩
  exact ⟨Polynomial.X - Polynomial.C Q, ⟨0, Metric.mem_ball_self one_pos, ((Polynomial.monic_X_sub_C Q).map _).ne_zero⟩,
    fun t _ => by rw [a]; simp⟩
theorem linear_recurrence_eq_of_computable_lem {N K Z c : ℕ} {T ε : ℝ} (u : N * K ≤ Z) (k : (1 : ℝ) ≤ K) (t : 0 ≤ T) (e : ε ≤ 1) :
    N • (c * (K * T) ^ ε) ≤ (Z * c : ℕ) * T ^ ε := by
  have w := (Real.rpow_le_rpow_of_exponent_le k e).trans_eq (Real.rpow_one _)
  rw [Real.mul_rpow (zero_le_one.trans k) t, nsmul_eq_mul, Nat.cast_mul, mul_left_comm (c : ℝ), ← mul_assoc, mul_assoc (Z : ℝ)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left w N.cast_nonneg).trans (by exact_mod_cast u)) (by positivity)

theorem polynomial_rings_mem_lem_350 (lv : PureShimura.F.CanonicalHeights) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (tb : MatrixLinearNs2372.MvpolyPolyStruct106) (sg : IsLinearRecurrenceIffPred8) : IsComplexAnalyticExistsPred74 := by
  intro D M κ _ θ 𝒯 _ _ B R 𝔉 c P b n p h cn δ e W e0 coreArithmeticDef_1054 T S v T1 hS hc
  classical
  have artinGaloisDef_260 : ∀ {γ}, γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M → IsMatrixLinearEqPred634 D.L D.y₀ γ := fun m => (((lv D M).1 _).1 m).1
  have IsPolynomialRingsLtPred158 : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ y ∈ W, arithmeticAction γ y ∈ W := by
    obtain ⟨𝒢, f, rfl⟩ := coreArithmeticDef_1054
    intro γ m y u
    have x : arithmeticAction γ y ∈ D.X := (artinGaloisDef_260 m).2.le ⟨_, u.1, rfl⟩
    obtain ⟨s, -, z⟩ := (B.sep y u.1 _ x).2 ⟨γ, m, rfl⟩
    exact ⟨x, fun Q k => let ⟨⟨_, _, j⟩, _⟩ := f Q k; by rw [z, PureShimuraBounds.B.CoreArithmeticNs3786.submodule_abs_mem_lem_20 j, u.2 Q k, mul_zero]⟩
  obtain ⟨a, sum_le_lem_288, a3, k⟩ : ∃ a, D.n ≤ a ∧ q^[3] a ≤ A 3 R ∧ ∀ y, D.PolynomialRingsNs6 P (1 / R) y → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, 𝔉 (arithmeticAction γ y) ∧ MatrixLinearNs1282 a γ :=
    ⟨_, (ArtinGaloisNs2270.IsIdealAbsExistsPred n).trans (PolynomialRingsNs274.polynomial_rings_le_lem_384 10 _), (Function.iterate_add_apply q 3 10 _).ge.trans
      ((PolynomialRingsNs274.mvpoly_poly_le_lem_174 (b.trans (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)) (by decide)).trans_eq ArtinGaloisNs2270.core_arithmetic_le_lem_2860),
      fun y r => (h y r.1).imp fun γ u => ⟨u.1, u.2.1, small sg b n p (artinGaloisDef_260 u.1) r u.2.2⟩⟩
  choose! γ g1 g2 coreArithmeticDef_2204 using k
  obtain ⟨G, CoreArithmeticNs3954, G2⟩ := inj_card_iff_lem D.n a
  have K1 : (1 : ℝ) ≤ (q (q a) : ℕ) := Nat.one_le_cast.2 (PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem (a := 1) (b := 0) (Nat.le_add_left 1 _) (Nat.zero_le _))
  have MatrixLinearNs2180 := zero_le_one.trans T1
  obtain ⟨g, coreArithmeticDef_2634, hg⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S) (t := G.filter (· ∈ D.core_arithmetic_eq_of_matrix_lem_476 M)) (f := γ)
    (b := c δ e * ((q (q a) : ℕ) * T) ^ (1 / (e : ℝ)))
    (fun p m => Finset.mem_filter.2 ⟨(G2 _).2 (coreArithmeticDef_2204 p (hS p m).2.1), g1 p (hS p m).2.1⟩) ((linear_recurrence_eq_of_computable_lem ((PolynomialRingsNs274.tensor_liouville_le_lem_8 ((G.card_filter_le _).trans (CoreArithmeticNs3954.trans (matrix_linear_le_lem_368 sum_le_lem_288))) le_rfl).trans a3) K1 MatrixLinearNs2180
      ((div_le_one (Nat.cast_pos.2 e0)).2 (Nat.one_le_cast.2 e0))).trans_lt hc)
  obtain ⟨s, m⟩ := Finset.mem_filter.1 coreArithmeticDef_2634
  rw [G2] at s
  have mp : ∀ u : CoreArithmeticNs1920 D.n ℤ, (g.1 * u * g⁻¹.1).map (Int.cast : ℤ → ℂ) = artinGaloisDef_1108 ℂ g * u.map Int.cast * artinGaloisDef_1108 ℂ g⁻¹ := fun u =>
    (Matrix.map_mul (f := Int.castRingHom ℂ)).trans (congrArg (· * _) (Matrix.map_mul (f := Int.castRingHom ℂ)))
  obtain ⟨_, m1, _, log_sum_prod_exists_lem, y, w, ar, hw, sumDef_200, polynomial_rings_lt_lem_158, r1, abs_ne_zero_lem_140⟩ := cn δ e W e0 coreArithmeticDef_1054 _ ((S.filter (γ · = g)).image (arithmeticAction g))
    (fun z => g.1 * v (arithmeticAction g⁻¹ z) * g⁻¹.1) (one_le_mul_of_one_le_of_one_le K1 T1) (fun z u => by
      obtain ⟨z, u', rfl⟩ := Finset.mem_image.1 u
      obtain ⟨o, o'⟩ := Finset.mem_filter.1 u'
      obtain ⟨h1, h2, h3, h4⟩ := hS z o
      rw [matrixLinearDef_962, mp]
      refine ⟨IsPolynomialRingsLtPred158 _ m z h1, o' ▸ g2 z h2, polynomial_rings_prop_lem_2038 (artinGaloisDef_260 m) h3, fun i j => ?_⟩
      have := PolynomialRingsNs1194.tensor_liouville_le_lem_8 (PolynomialRingsNs1194.tensor_liouville_le_lem_8 (fun i j => (s i j).1) (N := v z) (b := ⌊T⌋₊) fun i j => by
        rw [Int.natCast_floor_eq_floor MatrixLinearNs2180, Int.le_floor]
        exact_mod_cast h4 i j) (fun i j => (s i j).2) i j
      have x : D.n * (D.n * (a * ⌊T⌋₊) * a) ≤ q (q a) * ⌊T⌋₊ :=
        le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (PolynomialRingsNs274.tensor_liouville_le_lem_8 (PolynomialRingsNs274.tensor_liouville_le_lem_8 sum_le_lem_288 le_rfl) (PolynomialRingsNs274.tensor_liouville_le_lem_8 sum_le_lem_288 le_rfl)))
      exact le_trans (by exact_mod_cast this.trans (Nat.cast_le.2 x)) (mul_le_mul_of_nonneg_left (Nat.floor_le MatrixLinearNs2180) (Nat.cast_nonneg _)))
    (by rwa [Finset.card_image_of_injective _ (inj g)])
  obtain ⟨z, u, rfl⟩ := Finset.mem_image.1 m1
  obtain ⟨z', u', rfl⟩ := Finset.mem_image.1 log_sum_prod_exists_lem
  have r := artinGaloisDef_56 tb (artinGaloisDef_1108 ℂ g⁻¹) (artinGaloisDef_1108 ℂ g⁻¹⁻¹) hw r1
  refine ⟨z, (Finset.mem_filter.1 u).1, z', (Finset.mem_filter.1 u').1, _, _, abs_ne_zero_of_mvpoly_poly_lem_22 ho (artinGaloisDef_260 (inv_mem m)) ar, r.1, by rw [sumDef_200, matrixLinearDef_962], ?_, r.2,
    fun t o => ⟨IsPolynomialRingsLtPred158 _ (inv_mem m) _ (abs_ne_zero_lem_140 t o).1, polynomial_rings_prop_lem_2038 (artinGaloisDef_260 (inv_mem m)) (abs_ne_zero_lem_140 t o).2⟩⟩
  rw [polynomial_rings_lt_lem_158, matrixLinearDef_962, mp, ← mul_assoc, ← mul_assoc, (matrix_linear_eq_lem_8980 g).2, one_mul, mul_assoc, (matrix_linear_eq_lem_8980 g⁻¹).1, mul_one]

theorem polynomial_rings_eq_lem_6120 (lv : PureShimura.F.CanonicalHeights) (idx : AbelianHeightsNs16.IsMatrixLinearLtPred70) : IsComplexAnalyticEqPred220 := fun submoduleDef_184 li ge a0 re artin_galois_le_lem_820 D C M M0 LinearRecurrenceNs110 => by
  obtain ⟨s, ζ, i⟩ := a0 D M _ _ _ M0 LinearRecurrenceNs110 (C.base M M0 LinearRecurrenceNs110).1
  obtain ⟨c, PP, c0, r⟩ := PureShimuraBounds.F.PolynomialRingsNs632.artin_galois_eq_lem_5626 lv re idx D M M0
  obtain ⟨F, f⟩ := li s ζ
  obtain ⟨_, g⟩ := ge D
  have z : ∀ x : ℤ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have y : ∀ x : ℝ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨b, ⟨mvpoly_poly_eq_lem_1986, -⟩, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := (g.and (i.and ((y (1 / c)).and
    (PP.eventually_all.2 fun P _ => show ∀ᶠ b in atTop, MatrixLinearNs1282 b P from
      eventually_all.2 fun i => eventually_all.2 fun j => (z _).and (z _))))).exists
  have p : (0 : ℝ) < b := (one_div_pos.2 c0).trans_le polynomial_rings_eq_lem_3516
  choose E e using fun P => artin_galois_le_lem_820 D P _ (one_div_pos.2 p)
  refine eventually_atTop.1 (((eventually_gt_atTop 0).and ((eventually_ge_atTop PP.card).and ((eventually_ge_atTop (artinGaloisDef (IsCombinatoricsGraphLePred60 F) b)).and
    (PP.eventually_all.2 fun P _ => y (E P))))).mono fun a ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ => ⟨a1, PP, 1 / b, a2, fun x m => ?_, fun P m =>
      ⟨fun U x N u v w => (e P U x N u v w).imp fun _ k => ⟨fun i j => (k.1 i j).trans
        (mul_le_mul_of_nonneg_right (polynomial_rings_le_lem_1128 P m) (sq_nonneg _)), k.2⟩,
      polynomial_rings_prop_lem_860 (submoduleDef_184 D M _ _ _ M0 LinearRecurrenceNs110 (C.base M M0 LinearRecurrenceNs110).1 s ζ F b f mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 P (polynomial_rings_exists_lem_690 P m)) (polynomial_rings_le_lem_1792 a3)⟩⟩)
  obtain ⟨γ, u, P, v, w⟩ := r x m
  exact ⟨γ, u, P, v, polynomial_rings_le_lem_556 w ((one_div_le p c0).2 polynomial_rings_eq_lem_3516)⟩

end PureShimuraBounds.PolynomialRingsNs120.PolynomialRingsNs1358
