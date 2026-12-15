import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.PolynomialRings.QSumNeZero
import Proofs.WittSubspace.KAbs16
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixMatrix208

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.PolynomialRingsNs1902
open PureShimura PureShimura.PolynomialRingsNs280 Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.K
open CoreArithmeticNs1968.Q (sum_ne_zero_of_abs_lem core_arithmetic_eq_lem_7758 polynomial_rings_ne_zero_lem_182 polynomial_rings_mem_lem_626 polynomial_rings_eq_lem_5958 polynomial_rings_iff_lem_234)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open PolynomialRingsNs1684 (matrixMatrixDef_106)
variable {D : PolynomialRingsNs280} {R d k a b e K W L : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {x y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem IsCoreArithmeticExistsPred22 {ι : Type} (T : Finset ι) (u : ι → ℂ) : ∃ c ≤ T.card, ∀ t ∈ T, 1 ≤ ‖(2 * c : ℂ) - u t‖ := by
  by_contra! h
  have : Nonempty ι := ⟨(h 0 (Nat.zero_le _)).choose⟩
  choose! g g1 g2 using h
  obtain ⟨p, p1, q, witt_subspace_eq_lem_336, n, z⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (T.card + 1)) (t := T) (f := g)
    (by simp) fun c m => g1 c (Finset.mem_range_succ_iff.1 m)
  have u1 := g2 p (Finset.mem_range_succ_iff.1 p1)
  have core_arithmetic_eq_lem_20322 := g2 q (Finset.mem_range_succ_iff.1 witt_subspace_eq_lem_336)
  have := norm_sub_le_norm_sub_add_norm_sub (2 * p : ℂ) (u (g q)) (2 * q)
  rw [norm_sub_rev (u _), show (2 * p - 2 * q : ℂ) = ((2 * p - 2 * q : ℤ) : ℂ) by push_cast; rfl, Complex.norm_intCast] at this
  rw [z] at u1
  have w : |(2 * p - 2 * q : ℤ)| < 2 := by exact_mod_cast (by linarith : |((2 * p - 2 * q : ℤ) : ℝ)| < 2)
  rw [abs_lt] at w
  omega
theorem mvpoly_poly_eq_lem {ι : Type} {S : Finset ι} {w : ι → ℝ} {τ c : ℝ} (t : 0 < τ) (h : ∀ i ∈ S, τ ≤ w i) {i} (m : i ∈ S)
    (l : ∏ i ∈ S, w i ≤ c * τ ^ S.card) : w i ≤ c * τ := by
  classical
  rw [← Finset.mul_prod_erase _ _ m, ← Finset.card_erase_add_one m, pow_succ', ← mul_assoc] at l
  refine le_of_mul_le_mul_right (le_trans (mul_le_mul_of_nonneg_left ?_ (t.le.trans (h i m))) l) (pow_pos t _)
  exact (Finset.prod_const τ).ge.trans (Finset.prod_le_prod₀ (fun _ _ => t.le) fun j n => h j (Finset.mem_of_mem_erase n))
theorem det_eq_lem_278 {E : Type} {s : Set E} {u : E → ℝ} (c : BddAbove (u '' s)) :
    (∀ p ∈ s, u p ≤ 0) ∨ ∃ q ∈ s, 0 < u q ∧ ∀ p ∈ s, u p ≤ 2 * u q := by
  refine or_iff_not_imp_left.2 fun h => ?_
  push Not at h
  obtain ⟨p, m, v⟩ := h
  have l := fun p (m : p ∈ s) => le_csSup c (Set.mem_image_of_mem u m)
  obtain ⟨_, ⟨q, n, rfl⟩, w⟩ := exists_lt_of_lt_csSup ⟨_, Set.mem_image_of_mem u m⟩ (half_lt_self (v.trans_le (l p m)))
  exact ⟨q, n, by linarith [l p m], fun p m => by linarith [l p m]⟩

theorem abs_exists_lem_270 (B : ContainsSpecialLinear R) (n : D.n ≤ R) (h : ArtinGaloisNs2100 D R α) : (∀ i j, |(α i j : ℝ)| ≤ R + 1) ∧ ∃ d ≤ A 6 R, ArtinGaloisNs3002 D D d α := by
  have l := fun i j => PureShimuraBounds.K.CoreArithmeticNs186.norm_le_lem_130 R _ (PureShimuraBounds.K.P.coeff_ne_zero_lem_18 (Rat.castHom ℂ) (h.2 i j))
  have s : ∀ i j, |(α i j : ℝ)| ≤ R + 1 := fun i j => (Complex.norm_ratCast _).ge.trans (l i j).1
  obtain ⟨Z, z⟩ := (artin_galois_iff_lem_806 (d := R.factorial) (α := α)).1 fun i j => by
    obtain ⟨k, e⟩ := Nat.dvd_factorial (α i j).den_pos ((l i j).2.2.2.2.2.2 (α i j) rfl).1
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  have u := PureShimura.Z.ConvexMeasureSitesNs.det_mem_lem_28 h.1
  have d0 : Z.det ≠ 0 := fun o => by
    have : (matrixMatrixDef_106 Z).det = 0 := (Int.cast_det Z).symm.trans (by rw [o, Int.cast_zero])
    rw [z, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 R.factorial_ne_zero)) u.ne_zero this
  have c : ((R.factorial * Z.det.natAbs ^ 2 : ℕ) : ℚ) = Z.det ^ 2 * R.factorial := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm]
  have matrix_linear_le_lem_2338 : ∀ (t : ℤ) (Y : CoreArithmeticNs1920 D.n ℤ), matrixMatrixDef_106 (t • Y) = (t : ℚ) • matrixMatrixDef_106 Y := fun t Y => Matrix.ext fun _ _ => Int.cast_mul _ _
  have j : (R.factorial : ℚ) • matrixMatrixDef_106 Z.adjugate = (Z.det : ℚ) • α⁻¹ := by
    have := congrArg (α⁻¹ * matrixMatrixDef_106 ·) Z.mul_adjugate
    simp only [matrix_eq_lem_1324, matrix_linear_le_lem_2338, matrix_eq_lem_350, z] at this
    rwa [smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_one, ← mul_assoc, nonsing_inv_mul _ u, one_mul] at this
  refine ⟨s, R.factorial * Z.det.natAbs ^ 2, ?_, complex_analytic_iff_lem_66.2 ⟨mul_pos R.factorial_pos (pow_pos (Int.natAbs_pos.2 d0) 2),
    mul_nonsing_inv _ u, h.1.2.2, (PureShimura.Z.ConvexMeasureSitesNs.det_eq_lem_346 h.1).2.2, ⟨Z.det ^ 2 • Z, ?_⟩, (Z.det * R.factorial * R.factorial) • Z.adjugate, ?_⟩⟩
  · have f := ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B (j := 0) le_rfl
    have t := det_le (A := Z) (abv := AbsoluteValue.abs) (x := (R.factorial * (R + 1) : ℕ)) fun i j => by
      have v : ((Z i j : ℤ) : ℝ) = R.factorial * (α i j : ℝ) := by exact_mod_cast (congrFun₂ z i j : ((Z i j : ℤ) : ℚ) = R.factorial * α i j)
      have w := mul_le_mul_of_nonneg_left (s i j) (Nat.cast_nonneg R.factorial)
      rw [← Nat.abs_cast R.factorial, ← abs_mul, ← v, Nat.abs_cast] at w
      rw [AbsoluteValue.abs_apply]
      exact_mod_cast w
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, Int.abs_eq_natAbs] at t
    exact ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.up f) (ArtinGaloisNs2270.tensorPower B (le_trans (by exact_mod_cast t) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.up (ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B (j := 0) n))
      (ArtinGaloisNs2270.tensorPower B (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B f (ArtinGaloisNs2270.ad B (j := 0) le_rfl (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)))) (ArtinGaloisNs2270.IsIdealAbsExistsPred n)))) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)))
  · rw [matrix_linear_le_lem_2338, z, c, smul_smul, Int.cast_pow]
  · rw [matrix_linear_le_lem_2338, c, Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_smul, j, smul_smul]
    congr 1
    ring
theorem card_norm_le_of_abs_lem_2 (h : ∀ i j, |(α i j : ℝ)| ≤ e) (n : D.n ≤ e) : ‖mvpoly_poly_eq_lem_4 (D' := D) α x‖ ≤ e ^ 2 * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le .univ fun j => (α i j : ℝ) * x j).trans
    ((Finset.sum_le_card_nsmul _ _ (e * ‖x‖) fun j _ => ?_).trans ?_)
  · exact (norm_mul _ _).trans_le (mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) e.cast_nonneg)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two, mul_assoc]
    gcongr

variable (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred)
include cn
theorem matrixLinearDef_1292 (h : ArtinGaloisNs3002 D D d α) (m : x ∈ D.X) : matrixMatrixDef_4 D (mvpoly_poly_eq_lem_4 α x) * ‖D.detDef_26 (coeff_deg_sum_mem_lem α) x‖ ^ 2 = matrixMatrixDef_4 D x := by
  have a : N.MatrixLinearNs34 D (submoduleMatrixMatrixDef_2 α) := ⟨isUnit_det_of_right_inverse (B := submoduleMatrixMatrixDef_2 α⁻¹) (by rw [← PureShimura.L.matrix_eq_lem_2850, core_arithmetic_eq_lem_13728 h, PureShimura.L.matrix_eq_lem_870]),
    PureShimura.L.submodule_abs_mem_lem_16 h.2.1⟩
  have u := (MatrixLinearNs806.Ab.matrix_det_eq_lem_186 a).1
  have := ((cn D).1 _ (MatrixLinearNs806.Ab.matrix_det_eq_lem_186 a) x m _ (((cn D).2.1 _ ⟨a, h.2.1.2⟩).2 x m)).2.2
  rw [show (submoduleMatrixMatrixDef_2 α).map Complex.ofReal = coeff_deg_sum_mem_lem α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this u
  rwa [show (coeff_deg_sum_mem_lem α).map star = coeff_deg_sum_mem_lem α from Matrix.ext fun i j => star_ratCast _, mul_assoc, nonsing_inv_mul _ u, mul_one] at this
variable (sl : MatrixLinearNs806.SL)
include sl
theorem polynomial_rings_eq_lem_6594 (h : ArtinGaloisNs3002 D D d α) (w : D.ArtinGaloisNs1316 3 k f) : D.ArtinGaloisNs1316 (3 * d ^ 2) k (CoreArithmeticNs1968.Q.cont_measurable_norm_eq_lem k α f) := by
  refine ⟨(((sl D _ (core_arithmetic_eq_lem_7758 h)).1 3 three_pos).choose_spec.2 k f w).1, fun γ g y m => ?_⟩
  obtain ⟨Z, z⟩ := (complex_analytic_iff_lem_66.1 h).2.2.2.2.1
  obtain ⟨δ, u, v⟩ := sum_ne_zero_of_abs_lem (M := 3) ((mul_one d).subst (motive := fun d => ArtinGaloisNs3002 D D d _) (complex_analytic_prop_lem_10 h (matrix_linear_mem_lem_924 g))) h (A := Z * γ.1)
    (by rw [matrix_eq_lem_1324, z, smul_mul_assoc]; rfl) z fun i j => by
      rw [← mul_sub_one, mul_apply]
      exact Finset.dvd_sum fun l _ => ((core_arithmetic_iff_lem_334.1 g).2 l j).mul_left _
  rw [← core_arithmetic_eq_lem_4192, polynomial_rings_mem_lem_626 cn (matrix_linear_mem_lem_924 g) m, v, polynomial_rings_eq_lem_5958 cn w u h m, matrix_eq_lem_2290]

theorem matrix_linear_prop_of_matrix_lem (IsMatrixSumEqPred2 : ArtinGaloisNs2080.IsMvpolyPolyAbsExistsPred12) {C : D.LinearRecurrenceNs6} (h : ArtinGaloisNs3002 D D d α) (s : ∀ i j, |(α i j : ℝ)| ≤ e) (n : D.n ≤ e) (bs : MatrixLinearNs826.ComplexAnalyticNs18 3 k (C.θ 3))
    (mvpolyPolySuppDef_90 : IsAbsExistsPred132 D (3 * d ^ 2) b) (convexMeasureDef_860 : IsNormLePred20 D b) (co : IsNormAbsLePred8 D b) (cm : IsMvpolyPolyNormLePred2 a e C) (l1 : b ≤ a) (sqrtNormIntegralDef : a ≤ e)
    (core_arithmetic_le_lem_1308 : ((2 * b + 1) ^ D.n) ^ D.n ≤ a) (core_arithmetic_le_lem_2090 : (b * (1 + e ^ 5)) ^ b ≤ K) (core_arithmetic_le_lem_6338 : K ^ (k + 1) ≤ W) (core_arithmetic_le_lem_4034 : 2 * a ≤ W)
    (core_arithmetic_le_lem_1406 : e * (4 * W ^ 2) ^ a + W ≤ L) (m : y ∈ D.X) (i) : ‖CoreArithmeticNs1968.Q.cont_measurable_norm_eq_lem k α (C.θ 3 · i) y‖ ≤ L * ‖C.θ 3 y‖ := by
  classical
  obtain ⟨-, linear_recurrence_eq_lem_476, polynomial_rings_iff_lem_218, -, matrixLinearDef_580⟩ := bs
  have : Nonempty _ := ⟨i⟩
  obtain ⟨o, IsMatrixLinearLePred76⟩ := Finite.exists_max fun i => ‖C.θ 3 y i‖
  have t : ‖C.θ 3 y‖ = ‖C.θ 3 y o‖ := ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 IsMatrixLinearLePred76).antisymm (norm_le_pi_norm _ o)
  have t0 : 0 < ‖C.θ 3 y o‖ := t ▸ norm_pos_iff.2 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  obtain z | ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := det_eq_lem_278 (s := IsCoreArithmeticEqPred2670 D b) (u := fun x => ‖C.θ 3 x‖) (by
    choose c p q using fun i => (polynomial_rings_iff_lem_218 i).1.2
    refine ⟨∑ i, |c i| * (1 + b) ^ p i, ?_⟩
    rintro _ ⟨x, v, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => le_trans ((q i x v.1).trans ?_)
      (Finset.single_le_sum (f := fun i => |c i| * (1 + b : ℝ) ^ p i) (fun _ _ => by positivity) (Finset.mem_univ i))
    have := v.2
    gcongr
    exact le_abs_self _)
  · exact absurd (convexMeasureDef_860 k _ 0 (polynomial_rings_iff_lem_218 o) (fun p v => (norm_le_pi_norm _ o).trans (z p v)) y m) (by rw [zero_mul]; exact t0.not_ge)
  let T := Fintype.piFinset fun _ : Fin D.n => Fintype.piFinset fun _ : Fin D.n => Finset.Icc (-(b : ℤ)) b
  have sumDef_210 : T.card ≤ a := by
    refine le_trans (le_of_eq ?_) core_arithmetic_le_lem_1308
    simp only [T, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 2
    omega
  obtain ⟨c, c1, c2⟩ := IsCoreArithmeticExistsPred22 T fun Z => CoreArithmeticNs1968.Q.cont_measurable_norm_eq_lem k (α * matrixMatrixDef_106 Z) (C.θ 3 · i) y / C.θ 3 y o
  have matrix_linear_eq_lem_12938 : ‖(2 * c : ℂ)‖ ≤ W := by exact_mod_cast (by omega : 2 * c ≤ W)
  have schemesCurvesDef_832 := polynomial_rings_eq_lem_6594 cn sl h (polynomial_rings_iff_lem_218 i)
  have fg : D.ArtinGaloisNs1316 (3 * d ^ 2) k fun p => 2 * c * C.θ 3 p o - CoreArithmeticNs1968.Q.cont_measurable_norm_eq_lem k α (C.θ 3 · i) p :=
    have u := PolynomialRingsNs1568.K.sum_mem_lem_1720 (2 * c) (PolynomialRingsNs1568.K.witt_subspace_eq_lem_1516 (polynomial_rings_iff_lem_218 o) (dvd_mul_right 3 (d ^ 2)))
    ⟨(CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).sub_mem u.1 schemesCurvesDef_832.1, fun γ g p v => (congrArg₂ (· - ·) (u.2 γ g p v) (schemesCurvesDef_832.2 γ g p v)).trans (mul_sub ..).symm⟩
  obtain ⟨S, s0, s1, s2⟩ := polynomial_rings_iff_lem_234 cn sl (mul_pos three_pos (pow_pos h.1 2)) fg
  obtain ⟨P, -, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := IsMatrixSumEqPred2 D 3 k 1 _ _ S ⟨linear_recurrence_eq_lem_476, fun j f => ⟨matrixLinearDef_580 j f, fun ⟨P, u, v⟩ => PolynomialRingsNs1568.K.witt_subspace_eq_lem_792
    (PolynomialRingsNs1568.K.witt_subspace_eq_of_mvpoly_poly_lem_6 (wt := 1) (fun o => (mul_one k).symm.subst (motive := fun k => D.ArtinGaloisNs1316 3 k _) (polynomial_rings_iff_lem_218 o)) u) v⟩⟩ (by rw [mul_one]; exact s2)
  have combinatorics_graph_eq_lem_5482 : ∀ p : D.X, ‖MvPolynomial.eval (C.θ 3 p) (P.coeff 0)‖ = ∏ G ∈ S, ‖G p‖ := fun p => by
    rw [← Polynomial.eval₂_at_zero, core_arithmetic_ne_zero_lem_70, norm_prod]
    simp only [zero_sub, norm_neg]
  have matrix_linear_eventually_of_submodule_lem_4 : ∀ G ∈ S, ∃ Z ∈ T, ArtinGaloisNs3002 D D 1 (matrixMatrixDef_106 Z) ∧
      G = D.X.restrict fun p => 2 * c * C.θ 3 p o - CoreArithmeticNs1968.Q.cont_measurable_norm_eq_lem k (α * matrixMatrixDef_106 Z) (C.θ 3 · i) p := fun G v => by
    obtain ⟨γ, g, rfl⟩ := (s0 G).1 v
    obtain ⟨τ, u1, -, core_arithmetic_eq_lem_20322⟩ := mvpolyPolySuppDef_90.2 γ⁻¹ (inv_mem (core_arithmetic_le_lem_6248 (one_dvd 3) g))
    have wittMvpolyPolyDef_84 : τ⁻¹ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 := by simpa using mul_mem (core_arithmetic_le_lem_6248 (dvd_mul_right 3 _) core_arithmetic_eq_lem_20322) g
    refine ⟨τ⁻¹.1, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 (abs_le.1 (u1 i j).2),
      matrix_linear_mem_lem_924 wittMvpolyPolyDef_84, funext fun p => ?_⟩
    have u4 := polynomial_rings_eq_lem_5958 cn fg (inv_mem core_arithmetic_eq_lem_20322) (matrix_linear_mem_lem_924 wittMvpolyPolyDef_84) p.2
    rw [← core_arithmetic_eq_lem_18252, show (τ⁻¹ * γ⁻¹)⁻¹ * τ⁻¹ = γ by group] at u4
    refine u4.trans ((div_eq_iff (pow_ne_zero _ (polynomial_rings_ne_zero_lem_182 cn (matrix_linear_mem_lem_924 wittMvpolyPolyDef_84) p.2).1)).2 ?_)
    have h_lt_hyp_1872 : C.θ 3 (arithmeticAction τ⁻¹ p) o = _ * C.θ 3 p o := (polynomial_rings_iff_lem_218 o).2 _ wittMvpolyPolyDef_84 p p.2
    beta_reduce
    rw [polynomial_rings_mem_lem_626 cn (matrix_linear_mem_lem_924 wittMvpolyPolyDef_84) p.2, core_arithmetic_eq_lem_4192, h_lt_hyp_1872, matrix_eq_lem_2290]
    change _ = (2 * c * C.θ 3 p o - CoreArithmeticNs1968.Q.cont_measurable_norm_eq_lem k (α * submoduleDef_162 τ⁻¹) (C.θ 3 · i) p) * _
    ring
  have Sc : S.card ≤ a := (Finset.card_le_card fun G v => let ⟨Z, u, _, w⟩ := matrix_linear_eventually_of_submodule_lem_4 G v
    Finset.mem_image.2 ⟨Z, u, w.symm⟩).trans (Finset.card_image_le.trans sumDef_210)
  have e1 : 1 ≤ e := ((Nat.one_le_pow _ _ (by positivity)).trans core_arithmetic_le_lem_1308).trans sqrtNormIntegralDef
  have IsMvpolyPolyCardExistsPred10 : ∀ p ∈ D.X, ‖p‖ ≤ (e ^ 5 : ℕ) → mvpoly_poly_coeff_ne_zero_lem b p ≤ K ∧ ∀ j, ‖C.θ 3 p j‖ ≤ 2 * ‖C.θ 3 x‖ * W := fun p v w =>
    ⟨artin_galois_le_lem_3524 w core_arithmetic_le_lem_2090, fun j => (convexMeasureDef_860 k _ _ (polynomial_rings_iff_lem_218 j) (fun q u => (norm_le_pi_norm _ j).trans (core_arithmetic_le_lem_5916 q u)) p v).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ norm_le_lem_444.le (artin_galois_le_lem_3524 w core_arithmetic_le_lem_2090) _).trans (by exact_mod_cast core_arithmetic_le_lem_6338)) (by positivity))⟩
  have := cm S.card Sc (P.coeff 0) ((4 * W ^ 2 * ‖C.θ 3 x‖) ^ S.card) (by simpa [p1] using p2 0) (fun p v => by
    refine (combinatorics_graph_eq_lem_5482 ⟨p, v.1⟩).trans_le ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun G u => ?_).trans_eq (Finset.prod_const _))
    obtain ⟨Z, u1, core_arithmetic_eq_lem_20322, rfl⟩ := matrix_linear_eventually_of_submodule_lem_4 G u
    have q := complex_analytic_prop_lem_10 h core_arithmetic_eq_lem_20322
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := IsMvpolyPolyCardExistsPred10 p v.1 (v.2.trans (Nat.cast_le.2 (Nat.le_self_pow (by decide) e)))
    have polynomial_rings_eq_lem_3516 := (IsMvpolyPolyCardExistsPred10 (mvpoly_poly_eq_lem_4 (α * matrixMatrixDef_106 Z) p) (q.2.1.2 p v.1) (by
      rw [core_arithmetic_eq_lem_9512]
      refine (card_norm_le_of_abs_lem_2 s n).trans ((mul_le_mul_of_nonneg_left ((card_norm_le_of_abs_lem_2 (fun i j => ?_) n).trans
        (mul_le_mul_of_nonneg_left v.2 (by positivity))) (by positivity)).trans_eq (by push_cast; ring))
      have := (abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 u1 i) j))).trans (Nat.cast_le.2 (l1.trans sqrtNormIntegralDef))
      change |(((Z i j : ℤ) : ℚ) : ℝ)| ≤ _
      exact_mod_cast this)).2 i
    obtain ⟨_, _, IsCoreArithmeticLtPred24, -⟩ := (cn D).2.2.2.2
    have g1 := matrixLinearDef_1292 cn q v.1
    have g2 := (IsCoreArithmeticLtPred24 _ (q.2.1.2 p v.1)).2.1
    have coreArithmeticDef_2204 := (co.1 p v.1).2.1.trans (mul_le_mul_of_nonneg_right mvpoly_poly_eq_lem_1986 (IsCoreArithmeticLtPred24 p v.1).1.le)
    have ideal_zmod_eventually_lem := norm_pos_iff.2 (polynomial_rings_ne_zero_lem_182 cn q v.1).1
    have K1 : (1 : ℝ) ≤ K := core_arithmetic_le_lem_1252.trans mvpoly_poly_eq_lem_1986
    have artin_galois_eq_lem_10278 : 1 ≤ W * ‖D.detDef_26 (coeff_deg_sum_mem_lem (α * matrixMatrixDef_106 Z)) p‖ ^ k := by
      refine le_trans (le_trans (one_le_pow₀ ?_) (mul_pow _ _ _).le) (mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ K1 k.le_succ).trans (by exact_mod_cast core_arithmetic_le_lem_6338)) (by positivity))
      replace coreArithmeticDef_2204 := coreArithmeticDef_2204.trans (mul_le_mul_of_nonneg_left (g1.ge.trans (mul_le_of_le_one_left (sq_nonneg _) g2)) K.cast_nonneg)
      by_contra! w
      nlinarith
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_mul _ _).trans_le (mul_le_mul matrix_linear_eq_lem_12938 (polynomial_rings_eq_lem_4406 o) (norm_nonneg _) W.cast_nonneg))
      (show _ ≤ 2 * ‖C.θ 3 x‖ * W * W from ?_)).trans_eq (by ring))
    rw [CoreArithmeticNs1968.Q.cont_measurable_norm_eq_lem, norm_div, norm_pow, div_le_iff₀ (pow_pos ideal_zmod_eventually_lem k), mul_assoc]
    exact polynomial_rings_eq_lem_3516.trans (le_mul_of_one_le_right (by positivity) artin_galois_eq_lem_10278)) x (artin_galois_prop_lem_1860 l1 x1) y m
  rw [combinatorics_graph_eq_lem_5482 ⟨y, m⟩, mul_pow, ← mul_assoc, mul_right_comm, t] at this
  have r := mvpoly_poly_eq_lem t0 (fun G u => by
    obtain ⟨Z, u1, -, rfl⟩ := matrix_linear_eventually_of_submodule_lem_4 G u
    have := mul_le_mul_of_nonneg_right (c2 Z u1) t0.le
    rwa [one_mul, ← norm_mul, sub_mul, div_mul_cancel₀ _ (norm_pos_iff.1 t0)] at this) s1 (le_of_mul_le_mul_right this (pow_pos core_arithmetic_le_lem_5742 _))
  have CoreArithmeticNs1616 : 1 ≤ W := by have := (Nat.one_le_pow _ _ (by positivity)).trans core_arithmetic_le_lem_1308; omega
  have l : (e * (4 * W ^ 2) ^ S.card + W : ℝ) ≤ L := by
    exact_mod_cast le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left e (Nat.pow_le_pow_right (by positivity) Sc)) W) core_arithmetic_le_lem_1406
  rw [t]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l t0.le)
  rw [add_mul, ← sub_sub_cancel (2 * c * C.θ 3 y o) (CoreArithmeticNs1968.Q.cont_measurable_norm_eq_lem ..), add_comm]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right matrix_linear_eq_lem_12938 t0.le)) r)

theorem core_arithmetic_eq_lem_134 (IsMatrixSumEqPred2 : ArtinGaloisNs2080.IsMvpolyPolyAbsExistsPred12) {F : ℕ → ℕ} {S : WittSubspaceNs1120} (g : PolynomialRingsNs712 F) (red : IsArtinGaloisExistsPred504 F) (co : IsDiffAbsExistsPred F) (convexMeasureDef_860 : IsMatrixExistsPred44 F) (cm : IsMatrixLinearEqPred1446 F S) : IsMatrixLinearExistsPred430 (IsCombinatoricsGraphLePred60 F) S := by
  intro D R b s l α q k h_step_hyp_3140 bs y m
  obtain ⟨a1, d, d1, h⟩ := abs_exists_lem_270 s.1 s.2.1.1 q
  have B := (core_arithmetic_le_lem_846 g s 4).1
  have SchemesCurvesNs650 := (core_arithmetic_le_lem_846 g s 2).1
  have r : ∀ j, R ≤ F^[j] R := fun j => J.abs_le_of_mono_lem_12 g j.zero_le R
  have polynomial_rings_not_lem_24 : ∀ j, D.n ≤ A j (F^[2] R) := fun j => ArtinGaloisNs2270.IsIdealAbsExistsPred (s.2.1.1.trans (r 2))
  have polynomial_rings_exists_lem_690 : ∀ j, F^[2] R ≤ A j (F^[4] R) := fun j => ArtinGaloisNs2270.IsIdealAbsExistsPred (J.abs_le_of_mono_lem_12 g (by decide) R)
  have polynomial_rings_le_lem_1128 : ∀ j, F^[3] R ≤ A j (F^[4] R) := fun j => ArtinGaloisNs2270.IsIdealAbsExistsPred (J.abs_le_of_mono_lem_12 g (by decide) R)
  have c := matrix_linear_prop_of_matrix_lem cn sl IsMatrixSumEqPred2 (K := A 4 (F^[4] R)) (W := A 5 (F^[4] R)) (L := A 10 (F^[4] R)) h
    (fun i j => (a1 i j).trans (by exact_mod_cast (ArtinGaloisNs2270.ad s.1 (j := 0) le_rfl (ArtinGaloisNs2270.IsAbelianHeightsLePred24 s.1 (by decide))).trans (artin_galois_le_lem_1066 g (i := 0) (k := 4) R)))
    (s.2.1.1.trans (r 4)) bs
    ((red D _ (core_arithmetic_le_lem_846 g s 1)).2.2 _ (mul_pos three_pos (pow_pos h.1 2))
      ((ArtinGaloisNs2270.core_arithmetic_le_lem_90 s.1 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 s.1 (by decide)) (ArtinGaloisNs2270.tensorPower s.1 d1 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 s.1 (by decide)))).trans (artin_galois_le_lem_1066 g (i := 0) (k := 1) R)))
    (ComplexAnalyticNs36.at convexMeasureDef_860 g s 0 2) (ComplexAnalyticNs36.at co g s 0 2) (ComplexAnalyticNs36.at cm g s 3 4) (J.abs_le_of_mono_lem_12 g (a := 2) (by decide) R) (polynomial_rings_le_lem_1128 0)
    ((ArtinGaloisNs2270.tensorPower SchemesCurvesNs650 (ArtinGaloisNs2270.tensorPower SchemesCurvesNs650 (ArtinGaloisNs2270.ad SchemesCurvesNs650 (ArtinGaloisNs2270.core_arithmetic_le_lem_90 SchemesCurvesNs650 (j := 0) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 SchemesCurvesNs650 (by decide)) le_rfl) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 SchemesCurvesNs650 (by decide))) (polynomial_rings_not_lem_24 _)) (polynomial_rings_not_lem_24 _)).trans
      (artin_galois_le_lem_1066 g (i := 2) (k := 3) R))
    (ArtinGaloisNs2270.tensorPower B (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (polynomial_rings_exists_lem_690 _) (ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) (ArtinGaloisNs2270.tensorPower B (j := 0) le_rfl (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))))) (polynomial_rings_exists_lem_690 _))
    (ArtinGaloisNs2270.tensorPower B le_rfl (ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.IsIdealAbsExistsPred (h_step_hyp_3140.trans (r 4))) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)))) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) (polynomial_rings_le_lem_1128 _))
    (ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) (ArtinGaloisNs2270.tensorPower B (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) (ArtinGaloisNs2270.tensorPower B le_rfl (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)))) (polynomial_rings_le_lem_1128 _)))
      (ArtinGaloisNs2270.up le_rfl)) m
  have u : ((A 10 (F^[4] R) : ℕ) : ℝ) ^ 2 ≤ b := by
    exact_mod_cast ((ArtinGaloisNs2270.tensorPower B le_rfl (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide : 2 ≤ _))).trans (artin_galois_le_lem_1066 g (i := 4) (k := 6) R)).trans (artin_galois_le_lem_1132 g l)
  obtain ⟨_, _, IsCoreArithmeticLtPred24, -⟩ := (cn D).2.2.2.2
  have matrixLinearDef_936 := (IsCoreArithmeticLtPred24 y m).1
  have g1 := (IsCoreArithmeticLtPred24 _ (h.2.1.2 y m)).1
  have v : ‖(S.C D).θ 3 (mvpoly_poly_eq_lem_4 α y)‖ ≤ A 10 (F^[4] R) * ‖(S.C D).θ 3 y‖ * ‖D.detDef_26 (coeff_deg_sum_mem_lem α) y‖ ^ k :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have := c i
      rwa [CoreArithmeticNs1968.Q.cont_measurable_norm_eq_lem, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (polynomial_rings_ne_zero_lem_182 cn h m).1) k)] at this
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) v 2) (pow_pos g1 k).le).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right u (by positivity)))
  rw [← matrixLinearDef_1292 cn h m]
  change _ * matrixMatrixDef_4 D (mvpoly_poly_eq_lem_4 α y) ^ k = _
  ring

end PureShimuraBounds.PolynomialRingsNs736.PolynomialRingsNs1902
