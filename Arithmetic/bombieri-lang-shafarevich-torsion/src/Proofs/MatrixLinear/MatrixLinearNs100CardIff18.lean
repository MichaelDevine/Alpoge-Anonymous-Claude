import Proofs.MatrixLinear.PolynomialRingsNs1360PolynomialRingsNs1928
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.MatrixLinearNs100
open Matrix PureShimura PureShimura.MatrixLinearNs44.PolynomialRingsNs1360 PureShimura.MatrixLinearNs806.MatrixLinearNs1450 Polynomial
open MatrixLinearNs790 (matrixMatrixDef_106)

abbrev card_iff_lem_18 {ι : Type} (a : Matrix ι ι ℤ) : Matrix ι ι ℝ := a.map Int.cast

theorem card_eq_lem_12 {n R : ℕ} (g : CoreArithmeticNs1418.ContainsSpecialLinear R) (l : n ≤ R) : ∃ c ≤ CoreArithmeticNs1418.E 1 R, MatrixLinearNs650 n c := by
  obtain ⟨c, lc, H⟩ := MatrixLinearNs790.Z.matrix_linear_eq_lem_3956 (Fin n) R g ((Fintype.card_fin n).trans_le l)
  refine ⟨c, lc, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : CoreArithmeticNs1920 n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (submoduleDef_248 s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ MatrixLinearNs790.core_arithmetic_eq_of_tendsto_lem _ from fun _ => MatrixLinearNs790.Z.matrix_linear_eq_zero_of_submodule_matrix_lem_6 (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (matrixMatrixDef_106 z) (submoduleDef_248 s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩

def ArtinGaloisNs2632 (m x : ℕ) (t : ℝ) : Prop := ∃ (q : ℤ[X]) (τ : Fin m → ℂ), (q.Monic ∧ q.natDegree ≤ 1 + m) ∧ (∀ μ : ℂ, aeval μ q = 0 → μ.re = 0 ∧ ‖μ‖ ≤ (m * x : ℕ)) ∧
  (∀ k, aeval (τ k) q = 0) ∧ ∑ k, τ k = Complex.I / 2 * t

theorem inf_place_exists_lem {m x : ℕ} {J Q : CoreArithmeticNs1920 m ℝ} {B : CoreArithmeticNs1920 m ℤ} (j : J * J = -1) (c : J * card_iff_lem_18 B = card_iff_lem_18 B * J) (p : Q.PosDef) (s : (card_iff_lem_18 B)ᵀ * Q = -(Q * card_iff_lem_18 B))
    (b : ∀ i j, |B i j| ≤ x) : ArtinGaloisNs2632 m x (J * card_iff_lem_18 B).trace := by
  let f : CoreArithmeticNs1920 m ℝ →+* CoreArithmeticNs1920 m ℂ := Complex.ofRealHom.mapMatrix
  have e : f (card_iff_lem_18 B) = B.map (algebraMap ℤ ℂ) := Matrix.ext fun _ _ => by simp [f]
  have matrix_linear_eq_zero_of_norm_lem_2 : ∀ A, (f A).trace = (A.trace : ℝ) := fun A => by simp [f, trace]
  have j' : f J * f J = -1 := by rw [← map_mul, j, map_neg, map_one]
  have c' : Commute (f J) (f (card_iff_lem_18 B)) := Commute.map c f
  obtain ⟨τ, t1, t2⟩ := submodule_abs_mem_lem_20 (e := (1 / 2 : ℂ) • (1 + Complex.I • f J)) (B := f (card_iff_lem_18 B)) (by
    have : Complex.I • f J * Complex.I • f J = 1 := by rw [smul_mul_smul_comm, j', Complex.I_mul_I, neg_smul_neg, one_smul]
    generalize Complex.I • f J = K at this
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, this]
    module) (((Commute.one_left _).add_left (c'.smul_left _)).smul_left _)
  have r : ∀ μ : ℂ, aeval μ (X * B.charpoly) = 0 → μ.re = 0 ∧ ‖μ‖ ≤ (m * x : ℕ) := fun μ z => by
    simp only [map_mul, aeval_X, mul_eq_zero, ← poly_norm_abs_iff_lem] at z
    rcases z with rfl | z
    exacts [⟨rfl, norm_zero.trans_le (Nat.cast_nonneg _)⟩, ⟨matrix_linear_eq_zero_lem_700 p s (show PolynomialRingsNs1928 (f (card_iff_lem_18 B)) μ from e ▸ z), card_norm_le_of_coeff_lem b z⟩]
  have z : ∀ k, aeval (τ k) (X * B.charpoly) = 0 := fun k => by
    simp only [map_mul, aeval_X, mul_eq_zero, ← poly_norm_abs_iff_lem, ← e]
    exact t2 k
  refine ⟨_, τ, ⟨monic_X.mul (charpoly_monic _), natDegree_mul_le.trans (add_le_add natDegree_X_le (by simp))⟩, r, z, Complex.ext ?_ ?_⟩
  · simp [fun k => (r _ (z k)).1]
  · rw [← t1, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, ← map_mul, trace_smul, trace_add, trace_smul, matrix_linear_eq_zero_of_norm_lem_2, matrix_linear_eq_zero_of_norm_lem_2]
    simp

variable {ι : Type}
theorem mvpoly_poly_eq_lem [Fintype ι] [DecidableEq ι] {m x : ℕ} (e : Fin m ≃ ι) {J Q : Matrix ι ι ℝ} {B : Matrix ι ι ℤ} (j : J * J = -1) (c : J * card_iff_lem_18 B = card_iff_lem_18 B * J) (p : Q.PosDef)
    (s : (card_iff_lem_18 B)ᵀ * Q = -(Q * card_iff_lem_18 B)) (b : ∀ i j, |B i j| ≤ x) : ArtinGaloisNs2632 m x (J * card_iff_lem_18 B).trace := by
  have z : card_iff_lem_18 (B.submatrix e e) = (card_iff_lem_18 B).submatrix e e := rfl
  have := inf_place_exists_lem (J := J.submatrix e e) (Q := Q.submatrix e e) (B := B.submatrix e e) (by rw [submatrix_mul_equiv, j, ← submatrix_one_equiv e]; rfl)
    (by rw [z, submatrix_mul_equiv, submatrix_mul_equiv, c]) (p.submatrix e.injective)
    (by rw [z, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, s]; rfl) fun i j => b _ _
  rw [z, submatrix_mul_equiv] at this
  rwa [show ((J * card_iff_lem_18 B).submatrix e e).trace = (J * card_iff_lem_18 B).trace from e.sum_comp (J * card_iff_lem_18 B).diag] at this

def IsMatrixLinearLePred76 {n : ℕ} (ε : ι × ι ≃ Fin n) : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] Matrix ι ι ℚ := ⟨⟨fun v => of fun a b => v (ε (a, b)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem submodule_matrix_eq_lem_16 {n : ℕ} (ε : ι × ι ≃ Fin n) (v : IsPolynomialRingsEqPred490 n ℚ) (a b : ι) : IsMatrixLinearLePred76 ε v a b = v (ε (a, b)) := rfl

theorem artin_galois_le_of_submodule_sum_lem {n x : ℕ} (ε : ι × ι ≃ Fin n) {V : Submodule ℚ (Matrix ι ι ℚ)} (h : MatrixLinearNs790.ConvexMeasurePermNs (V : Set (Matrix ι ι ℚ)) x) : MatrixLinearNs806.MatrixLinearNs1724 (V.comap (IsMatrixLinearLePred76 ε)) x := fun v core_arithmetic_eq_lem_15176 => by
  obtain ⟨w, hw, e⟩ := (Submodule.span_le (p := (Submodule.span ℚ {v ∈ V.comap (IsMatrixLinearLePred76 ε) | ∃ a, v = submoduleDef_248 a ∧ ∀ i, |a i| ≤ x}).map (IsMatrixLinearLePred76 ε))).2 (by
    rintro _ ⟨m, z, rfl, b⟩
    have e : IsMatrixLinearLePred76 ε (submoduleDef_248 fun k => z (ε.symm k).1 (ε.symm k).2) = matrixMatrixDef_106 z := Matrix.ext fun a b => by simp [submodule_matrix_eq_lem_16, submoduleDef_248, matrixMatrixDef_106]
    exact ⟨_, Submodule.subset_span ⟨Submodule.mem_comap.2 (e ▸ m), _, rfl, fun i => by exact_mod_cast b _ _⟩, e⟩) (h core_arithmetic_eq_lem_15176)
  rwa [show v = w from funext fun k => by obtain ⟨⟨a, b⟩, rfl⟩ := ε.surjective k; exact (congrFun (congrFun e a) b).symm]

theorem ExpStruct28 {n x y : ℕ} (ε : ι × ι ≃ Fin n) {V : Submodule ℚ (Matrix ι ι ℚ)} (h : MatrixLinearNs806.MatrixLinearNs1724 (V.comap (IsMatrixLinearLePred76 ε)) x) (l : x ≤ y) : MatrixLinearNs790.ConvexMeasurePermNs (V : Set (Matrix ι ι ℚ)) y := fun z hz => by
  obtain ⟨v, rfl⟩ : ∃ v, IsMatrixLinearLePred76 ε v = z := ⟨fun k => z (ε.symm k).1 (ε.symm k).2, Matrix.ext fun a b => by simp [submodule_matrix_eq_lem_16]⟩
  refine Submodule.mem_comap.1 (propIndicator h (fun a m b => ?_) hz)
  exact Submodule.subset_span ⟨m, of fun i j => a (ε (i, j)), rfl, fun i j => by exact_mod_cast (b _).trans (Int.ofNat_le.2 l)⟩

theorem abelian_heights_le_lem_14 (n m c x : ℕ) : n * (((1 + m) ^ (n * m) * (m * (m * x)) ^ 2 + 2) ^ c * x) ≤ (x + 2) ^ (n + (((1 + m) ^ (n * m) * m ^ 4 + 2) * c + 1)) := by
  have a : ∀ k, k < (x + 2) ^ k := fun k => Nat.lt_pow_self (by omega)
  rw [pow_add (x + 2), pow_succ (x + 2), pow_mul (x + 2)]
  refine Nat.mul_le_mul (a n).le (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ c) (by omega))
  rw [show (1 + m) ^ (n * m) * (m * (m * x)) ^ 2 = (1 + m) ^ (n * m) * m ^ 4 * x ^ 2 by ring, pow_add (x + 2)]
  generalize (1 + m) ^ (n * m) * m ^ 4 = K
  exact le_trans (show _ ≤ (K + 1) * (x + 2) ^ 2 by nlinarith [Nat.zero_le (K * x), Nat.zero_le (x ^ 2)]) (Nat.mul_le_mul_right ((x + 2) ^ 2) (a K))

open MatrixLinearNs2372 CoreArithmeticNs1418 in
theorem ideal_exists_of_prime_lem (h R x : ℕ) (τ : ArtinGaloisNs1088 h) (U : Submodule ℚ (AbelianHeightsNs14 h ℚ)) (matrix_linear_mem_of_mvpoly_poly_lem_134 : CoreArithmeticNs1418.ContainsSpecialLinear R) (hR : 4 * h ≤ R) (hτ : τ ∈ absDef_314 h)
    (hU : ∀ z ∈ U, PolynomialRingsNs660 z ∧ artinGaloisDef_132 τ * toR z = toR z * artinGaloisDef_132 τ) (hs : MatrixLinearNs790.ConvexMeasurePermNs (U : Set (AbelianHeightsNs14 h ℚ)) x) :
    MatrixLinearNs790.ConvexMeasurePermNs {z | z ∈ U ∧ (artinGaloisDef_132 τ * toR z).trace = 0} ((x + 2) ^ E 5 R : ℕ) := by
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, -⟩ := (matrix_linear_eq_lem_7998 h).1 τ hτ
  obtain ⟨m, hm, ⟨e⟩⟩ : ∃ m ≤ R, Nonempty (Fin m ≃ artinGaloisDef_1040 h) := ⟨h + h, by omega, ⟨finSumFinEquiv.symm⟩⟩
  let ε : artinGaloisDef_1040 h × artinGaloisDef_1040 h ≃ Fin (m * m) := (e.prodCongr e).symm.trans finProdFinEquiv
  obtain ⟨c, lc, IsNormNormLePred⟩ := card_eq_lem_12 (n := m * m) (matrix_linear_mem_of_mvpoly_poly_lem_134.E 1) (matrix_linear_prop_of_surj_lem_4 matrix_linear_mem_of_mvpoly_poly_lem_134 (.mul (.coreArithmeticDef_56 hm) (.coreArithmeticDef_56 hm)))
  rw [abs_le_lem_1444] at lc
  obtain ⟨A, a1, a2, a3⟩ := lin_indep_exists_lem (artin_galois_le_of_submodule_sum_lem ε hs)
  let l : AbelianHeightsNs14 h ℚ →ₗ[ℚ] ℝ := AddMonoidHom.toRatLinearMap (AddMonoidHom.mk' (fun z => (artinGaloisDef_132 τ * toR z).trace) fun a b => by
    rw [← trace_add, ← mul_add]; congr 2; ext; simp [toR])
  have r : ∀ j, ArtinGaloisNs2632 m x (l (IsMatrixLinearLePred76 ε (submoduleDef_248 (A j)))) := fun j => by
    have z : toR (IsMatrixLinearLePred76 ε (submoduleDef_248 (A j))) = card_iff_lem_18 (of fun a b => A j (ε (a, b))) := Matrix.ext fun a b => by simp [toR, submodule_matrix_eq_lem_16, submoduleDef_248]
    obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := hU _ (a2 j)
    have wittMvpolyPolyDef_84 : PolynomialRingsNs660 (toR (IsMatrixLinearLePred76 ε (submoduleDef_248 (A j)))) := by
      have := congrArg (Rat.castHom ℝ).mapMatrix u1
      rw [map_add, map_mul, map_mul, map_zero, show (Rat.castHom ℝ).mapMatrix (J (Fin h) ℚ) = J (Fin h) ℝ by simp [J, fromBlocks_map, Matrix.map_neg]] at this
      exact this
    change ArtinGaloisNs2632 m x (artinGaloisDef_132 τ * toR _).trace
    rw [z] at core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 ⊢
    refine mvpoly_poly_eq_lem e mvpolyPolyDef_950 core_arithmetic_eq_lem_20322 prop_fld_68 ?_ fun _ _ => a1 _ _
    rw [PolynomialRingsNs660] at wittMvpolyPolyDef_84
    rw [MatrixLinearNs2372.matrixMatrixDef_250]
    linear_combination (norm := noncomm_ring) -(wittMvpolyPolyDef_84 * artinGaloisDef_132 τ) - J (Fin h) ℝ * core_arithmetic_eq_lem_20322
  choose q t witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 using r
  obtain ⟨G, g1, g2⟩ := PureShimura.MatrixLinearNs44.PolynomialRingsNs1360.rel q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 (fun p => t p.1 p.2) fun p => matrix_linear_ne_zero_lem_334 p.1 p.2
  rw [Fintype.card_fin] at g1
  have hm' := hm.trans (core_arithmetic_le_lem_4468 2 R)
  refine ExpStruct28 (V := U ⊓ LinearMap.ker l) ε (PureShimura.MatrixLinearNs44.PolynomialRingsNs1360.core_arithmetic_prop_lem_12 IsNormNormLePred _ A G x _ a1 g1 (fun v core_arithmetic_eq_lem_15176 => (a3 v).1 core_arithmetic_eq_lem_15176.1) fun s => ?_) ((abelian_heights_le_lem_14 _ m c x).trans
    (Nat.pow_le_pow_right (by omega) (up (matrix_linear_eq_lem_192 (k := 2) matrix_linear_mem_of_mvpoly_poly_lem_134 (.add (.mul (.coreArithmeticDef_56 hm') (.coreArithmeticDef_56 hm')) (.add (.mul (.add (.mul (.pow (.add .abelian_heights_le_lem_14 (.coreArithmeticDef_56 hm'))
      (.mul (.mul (.coreArithmeticDef_56 hm') (.coreArithmeticDef_56 hm')) (.coreArithmeticDef_56 hm'))) (.pow (.coreArithmeticDef_56 hm') .abelian_heights_le_lem_14)) .abelian_heights_le_lem_14) (.coreArithmeticDef_56 lc)) .abelian_heights_le_lem_14))))))
  rw [← g2]
  have : ∑ j, s j • ∑ k, t j k = Complex.I / 2 * (l (IsMatrixLinearLePred76 ε (s ᵥ* MatrixLinearNs790.matrixMatrixDef_106 A)) : ℝ) := by
    simp only [polynomial_rings_eq_lem_7108, map_sum, map_smul, core_arithmetic_exists_lem_1208, Rat.smul_def]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, mul_eq_zero, or_iff_right (by simp), Complex.ofReal_eq_zero]
  exact and_iff_right ((a3 _).2 ⟨s, rfl⟩)

end TorsionPoints.P.MatrixLinearNs100
