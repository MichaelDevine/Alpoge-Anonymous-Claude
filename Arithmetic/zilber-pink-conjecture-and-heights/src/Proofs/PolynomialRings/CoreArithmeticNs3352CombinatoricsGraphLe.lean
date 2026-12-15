import Proofs.PolynomialRings.CoreArithmeticNs3352PolynomialRingsNs1066
import Proofs.PolynomialRings.CoreArithmeticNs3352PolynomialRingsLe
import Proofs.CoreArithmetic.CoreArithmeticNs3352Poly8
import Proofs.CombinatoricsGraph.NMvpolyPolyTot

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352
open Matrix Finset PureShimura PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1968 PureShimura.CoreArithmeticNs1968.MatrixLinearNs1352

theorem combinatorics_graph_le_lem_3168 {X : ℝ} (h : 2 ≤ X) {a b c : ℕ} (e : a + b ≤ c) : a * X ^ b + 1 ≤ X ^ c :=
  (tensorPower h a b).trans (pow_le_pow_right₀ (by linarith) (by omega))
theorem ArtinGaloisStruct12 {X : ℝ} (h : 2 ≤ X) {m c : ℕ} (e : m ≤ c) : m + 1 ≤ X ^ c := by simpa using combinatorics_graph_le_lem_3168 h (a := m) (b := 0) e
theorem Q.core_arithmetic_eq_zero_lem_8 {X : ℝ} (h : 2 ≤ X) {m j b c : ℕ} {z} (u : Q m (X ^ b) j z) (e : (2 * m + 3) ^ j + b ≤ c) : ArtinGaloisNs2100 (X ^ c) z :=
  card_eq_lem_560 u (by have := combinatorics_graph_le_lem_3168 h e; push_cast at this; linarith)
theorem Q.convexMeasureDef_16 {X : ℝ} (h : 2 ≤ X) {m b c : ℕ} {z} (u : ArtinGaloisNs2100 (X ^ b) z) (e : b ≤ c) : Q m (X ^ c) 0 z :=
  card_eq_lem_560 u (by rw [pow_zero, one_mul]; exact pow_le_pow_right₀ (by linarith) e)
theorem poly_coeff_nat_deg_eq_lem {R : ℕ} {z : ℂ} (h : PolynomialRingsNs410 R z) : ArtinGaloisNs2100 (R + 1) z := by
  obtain ⟨P, p0, -, c, e⟩ := h
  refine poly_eq_of_coeff_lem_4 ((Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).2 p0) (fun i => ?_) ((Polynomial.eval_map_algebraMap P z).trans e)
  rw [Polynomial.coeff_map]
  refine ⟨isIntegral_algebraMap, fun σ => ?_⟩
  rw [eq_intCast, map_intCast, Complex.norm_intCast]
  have : |(P.coeff i : ℝ)| ≤ R := by exact_mod_cast c i
  linarith [Real.add_one_le_exp (R : ℝ)]
theorem norm_le_lem {R : ℕ} (b : ContainsSpecialLinear R) : R + 1 ≤ 2 ^ R ^ 3 ∧ 2 ^ R ^ 3 ≤ 2 ^ R ^ 7 ∧ 4 * 2 ^ R ^ 7 ≤ A 1 R :=
  ⟨(core_arithmetic_exists_lem_80 b).1, (core_arithmetic_exists_lem_80 b).2.1, (core_arithmetic_exists_lem_80 b).2.2.trans (PureShimuraBounds.N.matrix_linear_mem_of_mvpoly_poly_lem_134 R)⟩
theorem mono_le_lem_34 (k R : ℕ) : 2 * A k R ≤ A (k + 1) R := ((matrixDef_316 _).trans (PureShimuraBounds.N.matrix_linear_mem_of_mvpoly_poly_lem_134 _)).trans_eq (Function.iterate_succ_apply' _ k R).symm
theorem mono_eq_lem_118 (R : ℕ) : Monotone (A · R) := monotone_nat_of_le_succ fun k => (Nat.le_mul_of_pos_left _ two_pos).trans (mono_le_lem_34 k R)
theorem coreArithmeticDef_224 : SubmoduleMatrixStruct := fun σ τ _ _ R x z X b c h hx IsMvpolyPolyCoeffNeZeroPred i => by
  obtain ⟨P, mvpolyPolyIdealDef_138, e, t, n⟩ := IsMvpolyPolyCoeffNeZeroPred (i, ())
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := norm_le_lem b
  have := polyDef_8 b
  have F := polynomial_rings_le_lem_1934 (ArtinGaloisStruct12 h (le_refl (2 ^ R ^ 3)))
  have U := polynomial_rings_eq_lem_5972 (σ := Unit) (k := R + 1) F (norm_sum_le_lem_24 b (by omega) le_rfl)
  let y : σ × Unit ⊕ Unit → Polynomial ℂ := Sum.elim (fun a => .C (x a.1)) fun _ => .X
  have ev : ∀ t, (P.eval₂ Polynomial.C y).eval t = PureShimuraBounds.ev (x, t) P := fun t =>
    (MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) _ _ _).trans (MvPolynomial.eval₂Hom_congr (RingHom.ext fun _ => Polynomial.eval_C)
      (funext (Sum.forall.2 ⟨fun _ => Polynomial.eval_C, fun _ => Polynomial.eval_X⟩)) rfl)
  have k := U.ev (j := 0) (PowerSeries.C (R := ℂ)) (x := Polynomial.coeToPowerSeries.ringHom ∘ y) mvpolyPolyIdealDef_138.1 (norm_sum_le_lem_24 b le_rfl (by
    simpa [MatrixLinearNs44.ι] using c)) (fun μ => coeff_deg_eq_zero_lem_6 F 0 (.convexMeasureDef_16 h (card_eq_lem_560 (poly_coeff_nat_deg_eq_lem (mvpolyPolyIdealDef_138.2 μ)) (ArtinGaloisStruct12 h le_rfl)) (by omega))) (Sum.forall.2
      ⟨fun a => (congrArg (T _ _ _) (Polynomial.coe_C (x a.1))).mpr (coeff_deg_eq_zero_lem_6 F 0 (.convexMeasureDef_16 (b := 1) h ((pow_one X).symm ▸ hx _) (by omega))),
        fun _ => (congrArg (T _ _ _) Polynomial.coe_X).mpr (coeff_deg_eq_zero_lem_6 F _ F.mvpoly_poly_eq_lem)⟩)
  rw [← show Polynomial.coeToPowerSeries.ringHom.comp Polynomial.C = PowerSeries.C from RingHom.ext Polynomial.coe_C,
    ← MvPolynomial.eval₂_comp_left] at k
  have n1 := abelian_heights_le_lem_14 b le_rfl (show 2 * (0 + 2 * R + 1) ≤ R ^ 3 by omega)
  refine card_eq_lem_560 (matrix_linear_exists_of_poly_lem (P := P.eval₂ Polynomial.C y) (n := R + 1) (fun q => n (by rw [← ev, q, Polynomial.eval_zero])) (Nat.lt_succ_of_le
    ((MvPolynomial.aeval_natDegree_le P mvpolyPolyIdealDef_138.1 y (Sum.forall.2 ⟨fun _ => (Polynomial.natDegree_C _).trans_le zero_le_one,
      fun _ => Polynomial.natDegree_X_le⟩)).trans_eq (mul_one R))) (fun l => (congrArg (ArtinGaloisNs2100 _) (Polynomial.coeff_coe _ l.1)).mp
        ((k _ ((Finsupp.degree_single _ _).trans_lt l.2)).core_arithmetic_eq_zero_lem_8 h le_rfl))
    ((ev _).trans e)) (combinatorics_graph_le_lem_3168 h ?_)
  omega
theorem core_arithmetic_eq_lem_13294 (matrix_linear_nonempty_lem_12 : IsPolynomialRingsExistsPred100) : IsPolynomialRingsLePred8 := fun D C s K N g R fd b c matrix_linear_le_lem_2338 d J ⟨n, υ, _, core_arithmetic_eq_zero_lem_70, _, _, coreArithmeticDef_570, pr⟩ _ l X x ψ W h _ f hf i ν e => by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := norm_le_lem b
  have := polyDef_8 b
  have n1 := abelian_heights_le_lem_14 b le_rfl (show 2 * ((J + 2) * (2 * R + 13)) ≤ R ^ 3 by
    have := Nat.mul_le_mul (show J + 2 ≤ 3 * R by omega) (show 2 * R + 13 ≤ 3 * R by omega)
    rw [mul_mul_mul_comm] at this; omega)
  have : A 1 R ≤ A 4 R ∧ A 4 R ≤ A 5 R ∧ 2 * A 5 R ≤ A 7 R := ⟨mono_eq_lem_118 R (by omega), mono_eq_lem_118 R (by omega), (mono_le_lem_34 5 R).trans (mono_eq_lem_118 R (by omega))⟩
  refine (polynomial_rings_prop_of_mvpoly_poly_lem_186 (J := J) (polynomial_rings_le_lem_1934 (ArtinGaloisStruct12 h (show 2 ^ R ^ 3 ≤ A 5 R by omega))) (fun _ _ => abs_eq_lem_1548) ⟨by have := matrix_linear_le_lem_2338.1; omega, fun i a b =>
    s.hH.2.1 ▸ (matrix_linear_le_lem_2338.2 i a b).trans (by omega)⟩ ((Nat.factorial_le_pow _).trans (norm_sum_le_lem_24 b (matrix_linear_le_lem_2338.1.trans R.le_succ) (matrix_linear_le_lem_2338.1.trans R.le_succ)))
    (norm_sum_le_lem_24 b (by omega) (by omega)) (norm_sum_le_lem_24 b le_rfl (by have := core_arithmetic_eq_zero_lem_70.1; rw [Fintype.card_fin] at this; omega)) matrix_linear_le_lem_2338.1 (by omega) (fun _ => id) pr f
    (fun i => .convexMeasureDef_16 h (coreArithmeticDef_224 _ _ (A 4 R) _ _ X (show 65536 ≤ _ by omega) (by rw [Fintype.card_fin]; omega) h (fun j => (congrArg (ArtinGaloisNs2100 X) (f.pt.1 _)).mp (hf j 0 (by simp)))
      (matrix_linear_nonempty_lem_12 D C s K N g R fd b c matrix_linear_le_lem_2338 n υ core_arithmetic_eq_zero_lem_70 coreArithmeticDef_570 x) i) (Function.iterate_add_apply _ 1 4 R).ge)
    (fun j ν l => .convexMeasureDef_16 (b := 1) h ((pow_one X).symm ▸ hf j ν (by omega)) (by omega)) i ν (by omega)).core_arithmetic_eq_zero_lem_8 h (by omega)
theorem finrank_card_eq_zero_of_submodule_abs_lem (s : PolynomialRingsNs1658) (d R : ℕ) (b : ContainsSpecialLinear R) (matrix_linear_le_lem_2338 : ConvexMeasurePermNs s.s.L R) (X : ℝ) (W : IsPolynomialRingsEqPred490 s.s.N (MvPowerSeries (Fin d) ℂ)) (h : 2 ≤ X)
    (u : ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → ArtinGaloisNs2100 X ((W i).coeff ν)) : (∀ i j, ArtinGaloisNs2100 (X ^ A 1 R) (M₁ W i j)) ∧ ∀ i j, ArtinGaloisNs2100 (X ^ A 1 R) (M₂ W i j) := by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := norm_le_lem b
  have := polyDef_8 b
  have n1 := abelian_heights_le_lem_14 (m := R) b (by omega) (show 18 ≤ R ^ 3 by omega)
  exact (small (polynomial_rings_le_lem_1934 (ArtinGaloisStruct12 h (le_refl R))) (fun _ _ => abs_eq_lem_1548) ⟨matrix_linear_le_lem_2338.1, s.hH.2.1 ▸ matrix_linear_le_lem_2338.2⟩ (by omega) fun i ν l =>
    .convexMeasureDef_16 (b := 1) h ((pow_one X).symm ▸ u i ν (by omega)) (by omega)).imp (fun k i j => (k i j).core_arithmetic_eq_zero_lem_8 h (by omega)) fun k i j => (k i j).core_arithmetic_eq_zero_lem_8 h (by omega)

end PureShimuraBounds.CoreArithmeticNs3352
