import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.AbelianHeights.ZCardStruct40
import Proofs.CombinatoricsGraph.ConvexMeasureNs1604MatrixEq592

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.ConvexMeasureNs1604
open PureShimura.MatrixLinearNs806 hiding k
open Matrix PureShimura.L PureShimura.MatrixLinearNs806.CoreArithmeticNs170 PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.TensorLiouvilleNs16.T
open PureShimura.CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 IsSumEqZeroPred4 CoreArithmeticNs226 IsArtinGaloisExistsPred334 CoreArithmeticNs812)
variable {Fs : ℕ → ℕ} {PolynomialRingsNs2078 : WittSubspaceNs1120} {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {j l : ℕ} {f f' : T.R}

section
open MvPolynomial (aeval monomial)
def MatrixLinearNs2886 (m : T.MatrixLinearNs1644) (j : ℕ) (f : T.R) : Prop := ∃ μ : m.κ →₀ ℕ, (μ.sum fun _ e => e) ≤ j ∧ f = aeval m.z (monomial μ (1 : AlgebraicNumbers))
theorem mvpoly_poly_eq_lem_298 (i : m.κ) : MatrixLinearNs2886 m 1 (m.z i) := ⟨.single i 1, by simp, (MvPolynomial.aeval_X _ _).symm⟩
theorem matrix_linear_mem_lem_2708 : MatrixLinearNs2886 m 0 1 := ⟨0, by simp, by simp⟩
theorem MatrixLinearNs2886.mul : MatrixLinearNs2886 m j f → MatrixLinearNs2886 m l f' → MatrixLinearNs2886 m (j + l) (f * f') := fun ⟨μ, a, b⟩ ⟨ν, c, d⟩ =>
  ⟨μ + ν, (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).trans_le (add_le_add a c), by
    rw [b, d, ← map_mul, MvPolynomial.monomial_mul, one_mul]⟩
theorem MatrixLinearNs2886.pow (h : MatrixLinearNs2886 m j f) (n : ℕ) : MatrixLinearNs2886 m (j * n) (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact matrix_linear_mem_lem_2708
  | succ n i => rw [pow_succ]; exact i.mul h
theorem card_prod_mem_lem_14 {a r : ℕ} (e : m.κ ≃ (Fin (a + 1) → Fin r)) (A : Finset (Fin r)) (i : Fin r) : MatrixLinearNs2886 m r (core_arithmetic_le_lem_90 e A i) := by
  have : MatrixLinearNs2886 m A.card (∏ l ∈ A, m.z (mvpoly_poly_eq_lem e l i)) := by
    induction A using Finset.cons_induction with
    | empty => exact matrix_linear_mem_lem_2708
    | cons a A h u => rw [Finset.prod_cons, Finset.card_cons, mul_comm]; exact u.mul (mvpoly_poly_eq_lem_298 _)
  have := this.mul ((mvpoly_poly_eq_lem_298 (mvpoly_poly_eq_lem e i i)).pow (r - A.card))
  rwa [one_mul, Nat.add_sub_cancel' ((Finset.card_le_univ A).trans_eq (Fintype.card_fin r))] at this
theorem mvpoly_poly_le_of_deg_lem {σ K : Type} [Field K] {R : ℕ} (b : 65536 ≤ R) {c : ℤ} (u : |c| ≤ 1) {μ : σ →₀ ℕ} (l : (μ.sum fun _ e => e) ≤ R) :
    PureShimuraBounds.PolynomialRingsNs8 R (monomial μ (c : K)) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_monomial_le _ _).trans l, fun ν => ?_⟩
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [PureShimuraBounds.M.matrix_det_le_of_abs_lem b u, PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_102 (PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 b)]
theorem MatrixLinearNs2886.coreArithmeticDef_62 (h : MatrixLinearNs2886 m j f) {R : ℕ} (l : j ≤ R) (b : 65536 ≤ R) (c : ℤ) (u : |c| ≤ 1) (e : f' = c * f) : PureShimuraBounds.M.IsMultiplicativeSpectrumPoint m R f' := by
  obtain ⟨μ, v, w⟩ := h
  refine ⟨_, mvpoly_poly_le_of_deg_lem b u (v.trans l), ?_⟩
  rw [e, w, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, map_intCast]
theorem MatrixLinearNs2886.sf (h : MatrixLinearNs2886 m j f) {R : ℕ} (l : j ≤ R) (b : 65536 ≤ R) : PureShimuraBounds.M.PolynomialRingsNs90 m R f := by
  refine ⟨_, Polynomial.monic_X_sub_C f, (Polynomial.natDegree_X_sub_C_le f).trans (by omega), fun i => ?_, by simp⟩
  rcases i with _ | _ | i
  · exact h.coreArithmeticDef_62 l b (-1) (by simp) (by simp)
  · exact matrix_linear_mem_lem_2708.coreArithmeticDef_62 R.zero_le b 1 (by simp) (by simp)
  · exact h.coreArithmeticDef_62 l b 0 (by simp) (by simp [Polynomial.coeff_X])
end

theorem polynomial_rings_prop_lem_1224 (matrixLinearDef_1292 : PureShimuraBounds.PolynomialRingsNs712 Fs) (core_arithmetic_lt_lem_330 : MvpolyPolyTotDegStruct32) (matrix_linear_le_of_matrix_lem_2 : IsPolynomialRingsIffPred54) (matrixDetMatrixDef_20 : PureShimuraBounds.M.CombinatoricsGraphNs484 Fs PolynomialRingsNs2078) (dep : PureShimuraBounds.PolynomialRingsNs736.IsIdealTotDegLtPred Fs PolynomialRingsNs2078) (fin : PureShimuraBounds.Z.IsMvpolyPolyMatrixEventuallyPred Fs)
    (matrix_linear_exists_of_surj_lem : PureShimuraBounds.M.IsMatrixLinearEqPred678 Fs PolynomialRingsNs2078) (mvpoly_poly_ideal_mem_lem_2 : PureShimuraBounds.M.IsMatrixLinearEventuallyPred32 Fs) (norm_iff_lem_82 : PureShimuraBounds.M.MvpolyPolyTotDegStruct32 Fs) : PureShimuraBounds.M.IsValExistsPred90 (PureShimuraBounds.IsCombinatoricsGraphLePred60 Fs) PolynomialRingsNs2078 := by
  intro D C submoduleAbsDef_18 polynomialRingsDef_244 s0
  have ch := matrixLinearDef_1292.complex_analytic_eq_lem_4 s0.1
  obtain ⟨T, o, m, z⟩ := matrixDetMatrixDef_20.absDef_436 polynomialRingsDef_244 s0 PureShimuraBounds.M.norm_abs_le_lem_8
  have is := z.is
  have m0 := z.mvpoly_poly_eq_lem_12.1
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := matrix_linear_le_of_matrix_lem_2 T D D o 1 C m (schemes_curves_mem_lem_272 D) is
  obtain ⟨a, e, v, -⟩ := is.prodDef_104
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (IsConvexMeasureExistsPred2 o 1 x) (e i j) := v
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨q, ql, q0, hd⟩ : PureShimuraBounds.PolynomialRingsNs736.IsComplexAnalyticExistsPred64 submoduleAbsDef_18 (Fs submoduleAbsDef_18) C := by rw [polynomialRingsDef_244]; exact dep D submoduleAbsDef_18 _ s0 le_rfl
  obtain ⟨c, c0, hd⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ D.X, ∃ α, H.MatrixLinearNs2350 D q α ∧
      c * H.normSumProdDef D (C.θ 3) (C.𝒯 3) y ≤ H.normSumProdDef D (C.θ 3) (C.𝒯 3) (H.matrix_linear_eq_lem_120 D α y) ^ 2 := by
    have p : (0 : ℝ) < Fs submoduleAbsDef_18 := Nat.cast_pos.2 (by omega)
    exact ⟨_, inv_pos.2 p, fun y h => (hd 2 (by omega) y h).imp fun _ k => ⟨k.1, (inv_mul_le_iff₀ p).2 k.2⟩⟩
  obtain ⟨M, n, 𝒜, matrixLinearDef_216, -, f1, sq, f2⟩ := fin D (Fs submoduleAbsDef_18) _ z.sd le_rfl q ql q0
  choose d hk using fun i => core_arithmetic_exists_lem_762 (f1.2.1.choose_spec.2 i).1.1
  choose g hg using fun i => polynomial_rings_eq_lem_3516 _ _ (hk i)
  choose c₁ c1 c2 using fun t : Fin (n + 1) × m.κ => norm_le_lem_276 m (artin_galois_eq_lem_2514 (g := g t.1) (m.matrix_linear_mem_lem_1776 t.2))
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨j₀, -⟩ := Function.ne_iff.1 (B.model.ne _ sumDef_200)
  obtain ⟨A₀, a0, -⟩ := B.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ sumDef_200
  haveI : Nonempty (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) := ⟨0, ⟨A₀, a0⟩, j₀⟩
  have key := fun t : C.𝒯 3 × Fin (C.r 3) => core_arithmetic_lt_lem_330 T m (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _ _ (fun i => T.ρ (g i.1)⁻¹ (core_arithmetic_le_lem_90 e i.2.1 i.2.2) ^ 2)
    ((∑ t, c₁ t) ^ (C.r 3 * 2) * (C.𝒯 3).card ^ 2 / c) (Nat.mul_pos j₀.pos two_pos) (by
      simpa only [one_mul, mul_two] using zmod_eq_lem_358 (prod_exists_lem_18 e t.1 t.2) (tot_deg_le_of_mvpoly_poly_lem_204 (m.matrix_linear_mem_lem_1776 (mvpoly_poly_eq_lem e t.2 t.2)) (C.r 3)))
    (fun i => tot_deg_le_of_mvpoly_poly_lem_204 (artin_galois_eq_lem_2514 (prod_exists_lem_18 _ _ _)) 2) fun x => by
      obtain ⟨β, k, l⟩ := hd _ (polynomial_rings_eq_lem_4406 x).1
      obtain ⟨i, δ, dl, rfl⟩ := f2 β k
      obtain ⟨j, n, u⟩ := combinatorics_graph_exists_lem_420 nnnormHom (B.model.ne _ (polynomial_rings_eq_lem_4406 x).1)
      obtain ⟨j', n', u'⟩ := combinatorics_graph_exists_lem_420 nnnormHom (B.model.ne _ (polynomial_rings_eq_lem_4406 (g i • x)).1)
      obtain ⟨A, k', IsMatrixLinearLePred76⟩ := (C.𝒯 3).exists_max_image (fun A => ‖∏ l ∈ A, C.θ 3 (IsConvexMeasureExistsPred2 o 1 (g i • x)) l / C.θ 3 (IsConvexMeasureExistsPred2 o 1 (g i • x)) j'‖) ⟨_, a0⟩
      rw [norm_sum_prod_mem_lem _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩ n u] at l
      replace l := l.trans_eq (congrArg (· ^ 2) (norm_sum_prod_mem_lem _ ((B.sep _ (polynomial_rings_eq_lem_4406 (g i • x)).1 _ (k.1.2.2.2 _ (polynomial_rings_eq_lem_4406 x).1)).2
        ⟨δ, dl, (core_arithmetic_eq_lem_9512 _ _ _).trans (by rw [polynomial_rings_exists_lem_690 _ _ x (hg i)]; exact core_arithmetic_eq_lem_4192 _ _)⟩) n' u'))
      have l1 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) t.1.2) c0.le).trans (l.trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_le_card_nsmul _ _ _ IsMatrixLinearLePred76) 2))
      have sqrtNormIntegralDef := (c2 (i, mvpoly_poly_eq_lem e j j) (g i • x) _ (core_arithmetic_le_lem_4808 (v _) n' nnnormHom u').1).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun t _ => c1 t) (Finset.mem_univ _)) (norm_nonneg _))
      have core_arithmetic_le_lem_1308 : ‖T.ev x (core_arithmetic_le_lem_90 e t.1 t.2)‖ ≤ ‖T.ev x (m.z (mvpoly_poly_eq_lem e j j))‖ ^ C.r 3 * ‖∏ k ∈ t.1.1, C.θ 3 (IsConvexMeasureExistsPred2 o 1 x) k / C.θ 3 (IsConvexMeasureExistsPred2 o 1 x) j‖ := by
        exact_mod_cast (core_arithmetic_le_lem_4808 (v x) n nnnormHom u).2 t.1 t.2
      have core_arithmetic_le_lem_2090 : ‖_‖ ≤ ‖T.ev x (m.z (mvpoly_poly_eq_lem e j j))‖ := (core_arithmetic_le_lem_4808 (v x) n nnnormHom u).1 (mvpoly_poly_eq_lem e t.2 t.2)
      have s0 := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => c1 t
      refine .trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (i, ⟨A, k'⟩, j')) (by positivity))
      rw [T.matrix_linear_eq_lem_3452] at sqrtNormIntegralDef
      rw [← le_div_iff₀' c0, nsmul_eq_mul] at l1
      rw [map_mul, map_pow, map_pow, artin_galois_eq_lem_146, inv_inv, polynomial_rings_eq_lem_2986 (v _) n', div_self n', one_pow, mul_one, norm_mul, norm_pow, norm_pow, norm_mul,
        norm_pow]
      refine (mul_le_mul (core_arithmetic_le_lem_1308.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) sqrtNormIntegralDef _) l1 (norm_nonneg _) (by positivity)))
        (pow_le_pow_left₀ (norm_nonneg _) (core_arithmetic_le_lem_2090.trans sqrtNormIntegralDef) _) (by positivity) (by positivity)).trans_eq ?_
      ring
  have subsetLogPrice := fun i => (mvpoly_poly_ideal_mem_lem_2 T m (Fs (Fs (Fs submoduleAbsDef_18))) m0.up).1 m (g i) m0.up
    ((matrix_linear_exists_of_surj_lem (Fs (Fs submoduleAbsDef_18)) T D D o 1 3 m z.sum_eq_lem_2258.up).1 D 1 3 m (g i) _ z.sum_eq_lem_2258.up (sq i) (hg i).symm)
  have abelianHeightsDef_526 := f1.1
  have r1 : C.r 3 ≤ Fs submoduleAbsDef_18 := le_trans (by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.le_self_pow a.succ_ne_zero _) m0.2.1
  have r2 := ((Finset.card_le_univ (C.𝒯 3)).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])).trans
    (matrixLinearDef_1292.pow (Fs submoduleAbsDef_18) (a := 2) (c := C.r 3))
  have matrix_linear_le_lem_238 := matrixLinearDef_1292.mul (Fs submoduleAbsDef_18) (a := C.r 3) (c := 2)
  have matrix_linear_le_lem_1950 := matrixLinearDef_1292.mul (Fs (Fs (Fs submoduleAbsDef_18))) (a := n + 1) (by omega) (matrixLinearDef_1292.mul (Fs (Fs submoduleAbsDef_18)) r2 (c := C.r 3))
  have val_fld_864 := matrixLinearDef_1292.computable_abs_exists_lem (Fs (Fs (Fs submoduleAbsDef_18))) (a := (Fs (Fs (Fs submoduleAbsDef_18))))
  replace key := fun t : C.𝒯 3 × Fin (C.r 3) => norm_iff_lem_82 T m (Fs (Fs (Fs (Fs submoduleAbsDef_18)))) m0.up (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _
    (fun i => T.ρ (g i.1)⁻¹ (core_arithmetic_le_lem_90 e i.2.1 i.2.2) ^ 2) (by simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using matrix_linear_le_lem_1950)
    (((card_prod_mem_lem_14 e t.1 t.2).mul ((mvpoly_poly_eq_lem_298 (mvpoly_poly_eq_lem e t.2 t.2)).pow (C.r 3))).sf (by omega) (by omega))
    (fun i => by rw [← map_pow]; exact (subsetLogPrice i.1).2.1 _ (((card_prod_mem_lem_14 e _ _).pow 2).sf (by omega) (by omega))) _ rfl (key t)
  refine ⟨(Fs (Fs (Fs submoduleAbsDef_18))).factorial, by omega, Nat.factorial_pos _, PureShimuraBounds.M.matrix_linear_eq_of_prime_val_lem_2 (PureShimuraBounds.M.matrix_linear_eq_lem_4194 (PureShimuraBounds.M.matrix_linear_eq_lem_12162 key) (PureShimuraBounds.M.matrix_linear_eq_lem_12162 fun i => (subsetLogPrice i).2.2.2)) ?_⟩
  rintro p V - - ⟨k, iso⟩ h y hy _ ⟨j, n, u, A, hA, rfl⟩
  obtain ⟨x, rfl, matrix_linear_mem_lem_1776⟩ : ∃ x, IsConvexMeasureExistsPred2 o 1 x = y ∧ T.ev x (m.z (mvpoly_poly_eq_lem e j j)) = 1 := by
    obtain ⟨x, rfl, -⟩ := mvpoly_poly_eq_lem_1986 y hy
    exact ⟨(Units.mk0 _ (combinatorics_graph_ne_zero_lem_90 (v x) n))⁻¹ • x, convex_measure_eq_lem_1706 _ _, by simp [schemes_curves_eq_lem_1672, combinatorics_graph_ne_zero_lem_90 (v x) n]⟩
  obtain ⟨⟨i, A', l⟩, k⟩ := k (⟨A, hA⟩, j) x
  obtain ⟨j', n', u'⟩ := combinatorics_graph_exists_lem_420 V.valuation.toMonoidWithZeroHom (B.model.ne _ (polynomial_rings_eq_lem_4406 (g i • x)).1)
  refine ⟨𝒜 i, ∏ l ∈ A'.1, C.θ 3 (IsConvexMeasureExistsPred2 o 1 (g i • x)) l / C.θ 3 (IsConvexMeasureExistsPred2 o 1 (g i • x)) j', PureShimuraBounds.M.abs_exists_lem_270 matrixLinearDef_1292 (PureShimuraBounds.M.matrix_linear_le_lem_2262 s0) (sq i) (hk i), ?_⟩
  rw [← polynomial_rings_exists_lem_690 _ _ x (hg i), ← (polynomial_rings_eq_lem_4406 _).2.2.2, ← (polynomial_rings_eq_lem_4406 _).2.2.2]
  refine ⟨⟨j', n', fun l => (V.valuation_le_one_iff _).1 (u' l), _, A'.2, rfl⟩, ?_, fun ⟨s, t⟩ => ⟨s, ((iso i).2 _).1 (T.polynomialRingsDef_124 _ _ _ ▸ t)⟩⟩
  have artinGaloisDef_98 := (V.valuation_le_one_iff _).2 (val_lt_lem_84 (fun i => by rw [prod_eq_lem_84 (v x) n, matrix_linear_mem_lem_1776, one_mul]; exact prod_mem fun _ _ => u _)
    (((iso i).1 (T.ρ (g i)⁻¹ (m.z (mvpoly_poly_eq_lem e j' j')))).1 (by rw [artin_galois_eq_lem_12]; exact m.artin_galois_le_lem_568 bot_le (m.core_arithmetic_mem_lem_880 V _))))
  rw [artin_galois_eq_lem_146, inv_inv] at artinGaloisDef_98
  rw [map_mul, map_pow, polynomial_rings_eq_lem_2986 (v x) n, matrix_linear_mem_lem_1776, div_self n, one_pow, one_pow, one_mul, mul_one, mul_one, map_pow, map_pow, artin_galois_eq_lem_146, inv_inv] at k
  exact k.trans (pow_le_pow_left₀ zero_le (((core_arithmetic_le_lem_4808 (v _) n' V.valuation.toMonoidWithZeroHom u').2 _ _).trans
    (mul_le_of_le_one_left' (pow_le_one' artinGaloisDef_98 _))) 2)
end PureShimura.ConvexMeasureNs1604
