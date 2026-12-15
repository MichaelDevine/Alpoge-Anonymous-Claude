import Proofs.LinearRecurrence.SLogCardSum
import Proofs.ComplexAnalytic.AbAbsLe1194
import Proofs.CoreArithmetic.PMatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs322PolynomialRingsRing
import Proofs.MatrixLinear.LMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.S
open Matrix Complex Filter Topology MvPolynomial
open CombinatoricsGraphNs1064 (IsAbsPropPred2)
open CombinatoricsGraphNs1064.P (E CoreArithmeticNs3660 core_arithmetic_mem_lem_278 artin_galois_eq_lem_7100 core_arithmetic_mem_lem_812 polynomial_rings_mem_lem_578 mvpoly_poly_coeff_le_lem_62)
variable {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) {x y : IsPolynomialRingsEqPred490 D.n ℝ} {f : IsMatrixDetPrimeExistsPred2 D} {k m r : ℕ} {S : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {s : ℂ}

theorem matrix_eq_lem_2784 : D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = K.B.map star * K.A.map star ∧ K.A.map star * K.B.map star = 1 := by
  refine ⟨Eq.trans ?_ ((congrArg (·.map (starRingEnd ℂ)) K.matrixLinearDef_184.2.symm).trans Matrix.map_mul),
    (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans
      ((congrArg (·.map (starRingEnd ℂ)) K.matrixLinearDef_184.1).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
  rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.pm, N.CoreArithmeticNs322.matrix_eq_lem_994, show (ad D.L ℝ D.y₀).map ofReal ^ 2 = (ad D.L ℝ D.y₀ ^ 2).map ofReal from
    (map_pow ofRealHom.mapMatrix _ 2).symm]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, map_mul,
    map_sub, conj_I, conj_ofReal, map_inv₀, map_ofNat]
  ring
def ArtinGaloisNs2926 (S : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Set (ℂ × (Fin K.N → ℂ)) := {0}ᶜ ×ˢ (K.cd '' S)
theorem polynomial_rings_ne_zero_lem_456 : CoreArithmeticNs112 D D.X := fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem matrix_mem_lem_222 (h : CoreArithmeticNs112 D S) (hx : x ∈ S) (s0 : s ≠ 0) : ArtinGaloisNs2926 K S ∈ 𝓝 (s, K.cd x) := prod_mem_nhds (isOpen_ne.mem_nhds s0)
  ((((Ab.tendsto_eq_lem_348 K.toComplexAnalyticNs30 (h x hx).1).eventually (h x hx).2).and (K.op.1.eventually_mem (K.bij.2 x (h x hx).1).1)).mono
    fun v a => ⟨_, a.1, (K.bij.1 v a.2).2⟩)
def artinGaloisDef_26 (L : Matrix (Fin K.N) (Fin D.n) ℂ) (q : ℂ × (Fin K.N → ℂ)) : ℂ := q.1⁻¹ * (L * K.matrix_norm_sum_eq_lem q).det
def matrix_linear_exists_lem_1118 (Q : MatrixLinearNs2040 D.n r) (k m : ℕ) (σ : ℂ →+* ℂ) (h : CoreArithmeticNs1920 D.n ℂ) (θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (G : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℂ)
    (ω : Matrix (Fin K.N) (Fin D.n) ℂ → ℂ) (q : ℂ × (Fin K.N → ℂ)) : Prop :=
  WittSubspaceNs1120 Q D.L.c (K.B.map star) k σ (fun i => K.hat k (θ · i) q) (of fun i j => K.hat (k * m) (G · i j) q)
    (fun l i => val_iff_lem_160 K.V (0, h *ᵥ Pi.single l 1) (K.hat k (θ · i)) q)
    (fun l i j => val_iff_lem_160 K.V (0, h *ᵥ Pi.single l 1) (K.hat (k * m) (G · i j)) q) ω
theorem deriv_sum_mem_lem (val_le_lem_110 : IsLogHeightSeparableExistsPred) (z : IsPolynomialRingsEqPred490 D.n ℂ) : K.IsHasSumEqPred k z f y = ∑ l, z l * K.IsHasSumEqPred k (Pi.single l 1) f y :=
  (congrArg ((fderiv ℂ (K.hat k f) (1, K.cd y)).toLinearMap ∘ₗ ((val_le_lem_110 D K).2.1 (1, K.cd y)).1.mk' ∘ₗ LinearMap.inr ℂ ℂ _)
    (pi_eq_sum_univ' z)).trans (by simp only [map_sum, map_smul]; rfl)

section
variable (hy : y ∈ D.X)
include hy
theorem polynomial_rings_eq_lem_4178 : K.hat k f (s, K.cd y) = s ^ k * f y := congrArg (s ^ k * f ·) (K.bij.2 y hy).2.1
theorem matrix_eq_lem_2312 (G : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℂ) : (of fun i j => K.hat k (G · i j) (s, K.cd y)) = s ^ k • G y :=
  Matrix.ext fun i j => polynomial_rings_eq_lem_4178 K (f := (G · i j)) hy
theorem polynomial_rings_eq_lem_1588 : K.matrix_norm_sum_eq_lem (s, K.cd y) = E D y * K.B.map star := congrArg (D.e2 · * K.B.map star) (K.bij.2 y hy).2.2
theorem polynomial_rings_eq_lem_1150 (h : IsMatrixLinearEventuallyPred26 D f y) : AnalyticAt ℂ (K.hat k f) (s, K.cd y) :=
  (analyticAt_fst.pow k).mul (((Ab.complex_analytic_iff_lem_56 K.toComplexAnalyticNs30 hy).1 h).comp_of_eq analyticAt_snd rfl)
theorem witt_subspace_lt_lem_168 (val_le_lem_110 : IsLogHeightSeparableExistsPred) (h : IsMatrixLinearEventuallyPred26 D f y) (z : ℂ × IsPolynomialRingsEqPred490 D.n ℂ) :
    val_iff_lem_160 K.V z (K.hat k f) (s, K.cd y) = s ^ k * (k * z.1 * f y + K.IsHasSumEqPred k z.2 f y) :=
  (((((val_le_lem_110 D K).2.2.2.2 y hy).2 s).2 k f).2 h z).self_of_nhds.trans (polynomial_rings_eq_lem_4178 K hy)
theorem deriv_eq_zero_of_mvpoly_poly_lem (val_le_lem_110 : IsLogHeightSeparableExistsPred) (h : IsMatrixLinearEventuallyPred26 D f y) (g : CoreArithmeticNs1920 D.n ℂ) :
    val_iff_lem_160 K.V (1, g *ᵥ 0) (K.hat k f) (s, K.cd y) = k * K.hat k f (s, K.cd y) := by
  rw [witt_subspace_lt_lem_168 K hy val_le_lem_110 h, polynomial_rings_eq_lem_4178 K hy, deriv_sum_mem_lem K val_le_lem_110]
  simp [mul_left_comm]
theorem sum_eq_lem_1852 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (it : IsDiffAnalyticSubmoduleNeZeroPred) (val_le_lem_110 : IsLogHeightSeparableExistsPred) (artinGaloisDef_132 : IsArtinGaloisEqPred1432) {γ : matrixLinearDef_768 D.n} (a : IsMatrixLinearEqPred634 D.L D.y₀ γ) {ι : Type} [Fintype ι]
    {u : ι → IsMatrixDetPrimeExistsPred2 D} {c : ι → ℂ} (hf : f ∈ D.IsNormAbsExistsPred8) (hu : ∀ i, u i ∈ D.IsNormAbsExistsPred8)
    (e : ∀ x ∈ D.X, f (arithmeticAction γ x) = D.detDef_26 (IsAbsPropPred2 D γ) x ^ k * ∑ i, c i * u i x) (G : CoreArithmeticNs1920 D.n ℂ) (b : Fin D.n) :
    ∑ l, (D.detDef_26 (IsAbsPropPred2 D γ) y ^ m • (IsAbsPropPred2 D γ * G)) l b * K.IsHasSumEqPred k (Pi.single l 1) f (arithmeticAction γ y) =
      D.detDef_26 (IsAbsPropPred2 D γ) y ^ (m + k) * ∑ i, c i * ∑ l, G l b * K.IsHasSumEqPred k (Pi.single l 1) (u i) y := by
  have t := fun x hx => artinGaloisDef_132 D K _ (core_arithmetic_mem_lem_812 a).1 x hx _ ((core_arithmetic_mem_lem_812 a).2.2 x hx)
  have n := fun x hx => pow_ne_zero k (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 (y := x) cn a hx).1
  have q : K.IsHasSumEqPred k (G · b) (diff_on_diff_eq_lem_22 D (IsAbsPropPred2 D γ) k f) y = ∑ i, c i * K.IsHasSumEqPred k (G · b) (u i) y :=
    sum_eq_of_has_deriv_lem (fun i => polynomial_rings_eq_lem_1150 K hy ((it D _).1.1 (hu i).1 y hy)) (Eventually.mono (matrix_mem_lem_222 K polynomial_rings_ne_zero_lem_456 hy one_ne_zero) (by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      simp only [polynomial_rings_eq_lem_4178 K hx, diff_on_diff_eq_lem_22, (t x hx).1, e x hx, mul_div_cancel_left₀ _ (n x hx), Finset.mul_sum _ _ (s ^ k),
        mul_left_comm (s ^ k)])) _
  rw [((t y hy).2.2.2 k f ((it D _).1.1 hf.1 _ (polynomial_rings_mem_lem_578 a hy))).2, diff_on_diff_eq_lem_22, (t y hy).1, div_eq_iff (n y hy), deriv_sum_mem_lem K val_le_lem_110] at q
  simp only [deriv_sum_mem_lem K val_le_lem_110 (G · b)] at q
  rw [pow_add, mul_assoc, mul_comm (_ ^ k), ← q, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
variable (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448)
include ch artinGaloisDef_260
theorem matrix_norm_sum_eq_lem : D.mvpoly_poly_coeff_ne_zero_lem y * (E D y * K.B.map star) = E D y * K.B.map star ∧
    E D y * K.B.map star * (K.A.map star * D.mvpoly_poly_coeff_ne_zero_lem y) = D.mvpoly_poly_coeff_ne_zero_lem y ∧ K.A.map star * (E D y * K.B.map star) = 1 := by
  obtain ⟨p, q⟩ := matrix_eq_lem_2784 K
  have b : D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * K.B.map star = K.B.map star := by rw [p, Matrix.mul_assoc, q, Matrix.mul_one]
  have a : K.A.map star * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = K.A.map star := by rw [p, ← Matrix.mul_assoc, q, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [← b, ← Matrix.mul_assoc (E D y), ← Matrix.mul_assoc, (core_arithmetic_mem_lem_278 ch artinGaloisDef_260 hy).a]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K.B.map star), ← p, CombinatoricsGraphNs1064.P.polynomialRingsDef_1072 ch artinGaloisDef_260 hy,
      mul_nonsing_inv_cancel_left _ _ (core_arithmetic_mem_lem_278 ch artinGaloisDef_260 hy).u]
  · rw [← a, Matrix.mul_assoc, ← Matrix.mul_assoc (D.mvpoly_poly_coeff_ne_zero_lem _), (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hy).2.2, b, q]
theorem matrixLinearDef_1116 {G : CoreArithmeticNs1920 D.n ℂ} (h : (1 - D.mvpoly_poly_coeff_ne_zero_lem y) * G * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = 0) :
    G * K.B.map star = E D y * K.B.map star * (K.A.map star * G * K.B.map star) := by
  have e := congrArg (· * K.B.map star) h
  simp only [(matrix_eq_lem_2784 K).1, Matrix.mul_assoc, (matrix_eq_lem_2784 K).2, Matrix.mul_one, Matrix.zero_mul, Matrix.sub_mul, Matrix.one_mul,
    sub_eq_zero] at e
  rw [Matrix.mul_assoc (K.A.map star), e, ← Matrix.mul_assoc (K.A.map star), ← Matrix.mul_assoc (E D y * _), (matrix_norm_sum_eq_lem K hy ch artinGaloisDef_260).2.1]
end

theorem matrix_linear_ne_zero_lem_22 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (lv : F.CanonicalHeights) (mvpolyPolyIdealDef_138 : CombinatoricsGraphNs1064.IsDetEventuallyPred) (it : IsDiffAnalyticSubmoduleNeZeroPred) (val_le_lem_110 : IsLogHeightSeparableExistsPred) (artinGaloisDef_132 : IsArtinGaloisEqPred1432) : IsCoreArithmeticLtPred76 := by
  intro D K k r θ bs
  have ia := fun γ h => (((lv D 3).1 γ).1 h).1
  have d1 : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, (IsAbsPropPred2 D γ).det = 1 := fun γ h => matrix_det_eq_lem_276 γ (((lv D 3).1 γ).1 h).2
  have polynomial_rings_iff_lem_218 := fun j (f : IsMatrixDetPrimeExistsPred2 D) (a : f ∈ CoreArithmeticNs3660 D) (b : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ (k * j) * f y) =>
    bs.2.2.2.2 j f ⟨a, b⟩
  have h1 := fun m G (h : MatrixLinearNs70 D (k * m) G) => polynomial_rings_iff_lem_218 (m * D.n) _ (det_mem_of_matrix_lem_28 h.1).1 fun γ a y b => by
    simp only [(h.2 y b).2 γ a, det_smul, det_mul, d1 γ a, one_mul, Fintype.card_fin, ← pow_mul, mul_assoc]
  have matrixLinearDef_510 := (val_le_lem_110 D K).2.2.2.1
  refine ⟨?_, fun m G h => ?_⟩
  · choose P _ hP using fun a : {a : ℕ × (IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℂ) // MatrixLinearNs70 D (k * a.1) a.2} => h1 _ _ a.2
    obtain ⟨T, t1, t2⟩ := SchemesCurvesNs32 P
    refine ⟨_, t1.image Subtype.val, fun _ ⟨a, _, e⟩ => e ▸ a.2, fun y hy => ?_⟩
    obtain ⟨m, hm⟩ := eventually_atTop.1 (mvpolyPolyIdealDef_138 D 3 three_pos dvd_rfl y hy)
    obtain ⟨G, g1, g2, coreArithmeticDef_2204⟩ := hm (k * m) (Nat.le_mul_of_pos_left m bs.2.1)
    obtain ⟨a, u, v⟩ := t2 (θ y) ⟨(m, G), g1, coreArithmeticDef_2204⟩ ((hP _ y hy).symm.trans_ne g2)
    exact ⟨a, ⟨a, u, rfl⟩, (hP a y hy).trans_ne v⟩
  have core_arithmetic_eq_lem_23628 := fun j w (F : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℂ) (e : k * j = k * m * (D.n - 1) + w) (a : ∀ i j, (F · i j) ∈ CoreArithmeticNs3660 D)
      (b : ∀ y ∈ D.X, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, F (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ w • (IsAbsPropPred2 D γ * F y)) i l =>
    polynomial_rings_iff_lem_218 j (fun y => ((G y).adjugate * F y) i l) (matrixLinearDef_806 ((det_mem_of_matrix_lem_28 h.1).2 i) fun p => a p l) fun γ u y v => by
      simp only [(h.2 y v).2 γ u, b y v γ u, adjugate_smul, adjugate_mul_distrib, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc (G y).adjugate, ← Matrix.mul_assoc (IsAbsPropPred2 D γ).adjugate, adjugate_mul, d1 γ u, one_smul,
        Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin, e]
      ring
  refine ⟨h1 m G h, polynomial_rings_iff_lem_218 _ _ (pow_mem (det_mem_of_matrix_lem_28 (F := fun y => K.A.map star * G y * K.B.map star) fun i j => matrixLinearDef_806
    (fun l => matrixLinearDef_806 (fun _ => (CoreArithmeticNs3660 D).algebraMap_mem _) fun p => h.1 p l) fun _ => (CoreArithmeticNs3660 D).algebraMap_mem _).1 k)
    fun γ u y v => ?_, fun a => ⟨fun i => polynomial_rings_iff_lem_218 _ _ (matrixLinearDef_806 (fun l => h.1 l a) fun l => matrixLinearDef_510 _ _ _ (bs.2.2.1 i).1) fun γ u y v => ?_,
      fun i j => ?_⟩⟩
  · have e : K.A.map star * (IsAbsPropPred2 D γ * G y) * K.B.map star =
        K.A.map star * IsAbsPropPred2 D γ * E D y * K.B.map star * (K.A.map star * G y * K.B.map star) := by
      simpa only [Matrix.mul_assoc] using congrArg (K.A.map star * IsAbsPropPred2 D γ * ·) (matrixLinearDef_1116 K v ch artinGaloisDef_260 (h.2 y v).1)
    show (K.A.map star * G (arithmeticAction γ y) * K.B.map star).det ^ k = _ * (K.A.map star * G y * K.B.map star).det ^ k
    rw [(h.2 y v).2 γ u, Matrix.mul_smul, Matrix.smul_mul, det_smul, e, det_mul, ← ((val_le_lem_110 D K).2.2.2.2 y v).1, Fintype.card_fin]
    ring
  · simp only [(h.2 y v).2 γ u]
    simpa only [Finset.univ_unique, Finset.sum_singleton, one_mul, Nat.mul_succ] using sum_eq_lem_1852 K v cn it val_le_lem_110 artinGaloisDef_132 (ia γ u)
      (u := fun _ : Unit => (θ · i)) (c := fun _ => 1) (bs.2.2.1 i).1 (fun _ => (bs.2.2.1 i).1) (fun x hx => by
        rw [Fintype.sum_unique, one_mul]
        exact (bs.2.2.1 i).2 γ u x hx) (G y) a
  have e : k * (m * (D.n + 1)) = k * m * (D.n - 1) + (k * m + k * m) := by
    rw [show D.n + 1 = D.n - 1 + 2 by have := a.pos; omega]
    ring
  refine ⟨core_arithmetic_eq_lem_23628 _ _ _ e (fun i j => matrixLinearDef_806 (fun l => h.1 l a) fun l => matrixLinearDef_510 _ _ _ (h.1 i j)) (fun y v γ u => Matrix.ext fun i j => ?_) i j,
    ?_, fun m' G' h' => core_arithmetic_eq_lem_23628 _ _ G' (by ring) h'.1 (fun y v => (h'.2 y v).2) i j⟩
  · simp only [(h.2 y v).2 γ u]
    exact sum_eq_lem_1852 K v cn it val_le_lem_110 artinGaloisDef_132 (ia γ u) (h.1 i j) (fun p => h.1 p j)
      (fun x hx => congrFun (congrFun ((h.2 x hx).2 γ u) i) j) (G y) a
  · simp only [Matrix.mul_assoc]
    refine core_arithmetic_eq_lem_23628 _ _ (fun y => ad D.L ℂ (G y · a) * G y) e (N.CoreArithmeticNs322.PolynomialRingsRingNs.mul (N.CoreArithmeticNs322.MatrixLinearNs2564.ad fun l => h.1 l a) h.1) (fun y v γ u => ?_) i j
    simp only [(h.2 y v).2 γ u]
    refine (congrArg (· * _) (L.matrix_linear_eq_zero_lem_1314 _ (IsAbsPropPred2 D γ *ᵥ (G y · a)))).trans ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, ← Matrix.mul_assoc, (core_arithmetic_mem_lem_812 (ia γ u)).1.2]

variable {θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {G : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℂ}
theorem IsSubmoduleMatrixMatrixIffPred (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (it : IsDiffAnalyticSubmoduleNeZeroPred) (val_le_lem_110 : IsLogHeightSeparableExistsPred) (IsMatrixSumEqPred2 : IsCoreArithmeticLtPred76) (bs : ComplexAnalyticNs18 3 k θ) (h : MatrixLinearNs70 D (k * m) G) :
    (∀ x ∈ D.X, (∀ i, IsMatrixLinearEventuallyPred26 D (θ · i) x) ∧ ∀ a b, IsMatrixLinearEventuallyPred26 D (G · a b) x) ∧
      ∃ Q : MatrixLinearNs2040 D.n r, ∀ q ∈ ArtinGaloisNs2926 K D.X, matrix_linear_exists_lem_1118 K Q k m (.id ℂ) 1 θ G (artinGaloisDef_26 K · q) q := by
  have h0 := fun x hx => And.intro (fun i => (it D _).1.1 (bs.2.2.1 i).1.1 x hx) fun a b => (it D _).1.1 (h.1 a b).1 x hx
  obtain ⟨⟨PolynomialRingsNs244, a1, mvpoly_poly_eq_lem_1986⟩, ⟨BinaryPolynomial, a2, polynomial_rings_eq_lem_4406⟩, c⟩ := (IsMatrixSumEqPred2 D K k r θ bs).2 m G h
  choose MatrixLinearNs1854 a3 polynomial_rings_eq_lem_3516 using fun a => (c a).1
  choose CoreArithmeticNs1156 polynomial_rings_le_lem_1128 polynomial_rings_exists_lem_690 using fun a i j => ((c a).2 i j).1
  choose PolynomialRingsNs612 polynomial_rings_le_lem_1056 core_arithmetic_le_lem_4402 using fun a i j => ((c a).2 i j).2.1
  refine ⟨h0, ⟨PolynomialRingsNs244, BinaryPolynomial, MatrixLinearNs1854, CoreArithmeticNs1156, PolynomialRingsNs612⟩, ?_⟩
  rintro ⟨s, _⟩ ⟨s0, y, hy, rfl⟩
  simp only [matrix_linear_exists_lem_1118, artinGaloisDef_26, polynomial_rings_eq_lem_4178 K hy, polynomial_rings_eq_lem_1588 K hy, witt_subspace_lt_lem_168 K hy val_le_lem_110 ((h0 y hy).1 _), witt_subspace_lt_lem_168 K hy val_le_lem_110 ((h0 y hy).2 _ _), one_mulVec,
    mul_zero, zero_mul, zero_add]
  refine WittSubspaceNs1120.smul (Q := ⟨PolynomialRingsNs244, BinaryPolynomial, MatrixLinearNs1854, CoreArithmeticNs1156, PolynomialRingsNs612⟩) (t := θ y) (g := G y) (dt := fun l i => K.IsHasSumEqPred k (Pi.single l 1) (θ · i) y)
    (dg := fun l i j => K.IsHasSumEqPred (k * m) (Pi.single l 1) (G · i j) y) (ω := fun L => (L * (E D y * K.B.map star)).det)
    ⟨mvpoly_poly_eq_lem_1986 y hy, fun L => ?_, (polynomial_rings_eq_lem_3516 · · y hy), (polynomial_rings_exists_lem_690 · · · y hy), (core_arithmetic_le_lem_4402 · · · y hy)⟩ a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 s0
  show (L * G y * K.B.map star).det ^ k = eval (θ y) BinaryPolynomial * (L * (E D y * K.B.map star)).det ^ k
  rw [← polynomial_rings_eq_lem_4406 y hy, Matrix.mul_assoc L, matrixLinearDef_1116 K hy ch artinGaloisDef_260 (h.2 y hy).1, ← Matrix.mul_assoc L, det_mul, mul_pow, mul_comm]

abbrev linear_recurrence_eq_zero_of_submodule_matrix_lem_2 (k m : ℕ) (θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (G : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℂ) (w : CoreArithmeticNs1920 D.n ℂ) :=
  lin_indep_exists_lem (fun i => K.hat k (θ · i)) (fun i j => K.hat (k * m) (G · i j)) w⁻¹
theorem IsSubmoduleIffPred (val_le_lem_110 : IsLogHeightSeparableExistsPred) (Q : MatrixLinearNs2040 D.n r) (k m : ℕ) : ∃ R : ℂ × IsPolynomialRingsEqPred490 D.n ℂ → _ → MvPolynomial (Fin r ⊕ (Fin D.n × Fin D.n) ⊕ Unit) ℂ,
    ∀ (σ : ℂ →+* ℂ) h θ G S (w : CoreArithmeticNs1920 D.n ℂ), w.det = 1 → CoreArithmeticNs112 D S →
      (∀ x ∈ S, (∀ i, IsMatrixLinearEventuallyPred26 D (θ · i) x) ∧ ∀ a b, IsMatrixLinearEventuallyPred26 D (G · a b) x) → (∀ q ∈ ArtinGaloisNs2926 K S, ∃ ω, matrix_linear_exists_lem_1118 K Q k m σ h θ G ω q) →
      ∀ s ≠ 0, ∀ x ∈ S, (G x).det ≠ 0 → ∀ j, AnalyticAt ℂ (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 K k m θ G w j) (s, K.cd x) ∧ ∀ z : ℂ × IsPolynomialRingsEqPred490 D.n ℂ,
        val_iff_lem_160 K.V (σ z.1, (h * w) *ᵥ (σ ∘ z.2)) (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 K k m θ G w j) =ᶠ[𝓝 (s, K.cd x)]
          fun q => eval₂ σ (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 K k m θ G w · q) (R z j) := by
  refine (abelian_heights_le_lem (E := ℂ × (Fin K.N → ℂ)) Q D.L.c (K.B.map star) k (k * m)).imp fun R hR σ h θ G S w abelianHeightsDef_260 op ho polynomialRingsDef_692 s s0 x hx d => ?_
  have hX := (op x hx).1
  simp only [← mulVec_mulVec]
  refine hR σ _ (fun z => K.V (z.1, h *ᵥ z.2)) _ _ w abelianHeightsDef_260
    (fun q => (((val_le_lem_110 D K).2.1 q).1.mk' ∘ₗ LinearMap.prodMap .id h.mulVecLin).isLinear) (fun i => polynomial_rings_eq_lem_1150 K hX ((ho x hx).1 i))
    (fun i j => polynomial_rings_eq_lem_1150 K hX ((ho x hx).2 i j)) ((congrArg det (matrix_eq_lem_2312 K hX G)).trans_ne ((det_smul _ _).trans_ne
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d))) (Eventually.mono (matrix_mem_lem_222 K op hx s0) fun q hq => ⟨polynomialRingsDef_692 q hq, ?_⟩)
  obtain ⟨s, _⟩ := q
  obtain ⟨-, x, hx, rfl⟩ := hq
  exact ⟨fun i => deriv_eq_zero_of_mvpoly_poly_lem K (op x hx).1 val_le_lem_110 ((ho x hx).1 i) h, fun i j => deriv_eq_zero_of_mvpoly_poly_lem K (op x hx).1 val_le_lem_110 ((ho x hx).2 i j) h⟩
theorem polynomialRingsDef_528 (z : ℂ × IsPolynomialRingsEqPred490 D.n ℂ) : (RingHom.id ℂ z.1, (1 * 1 : CoreArithmeticNs1920 D.n ℂ) *ᵥ (RingHom.id ℂ ∘ z.2)) = z :=
  Prod.ext rfl (by rw [mul_one, one_mulVec]; rfl)

end PureShimura.MatrixLinearNs826.S
