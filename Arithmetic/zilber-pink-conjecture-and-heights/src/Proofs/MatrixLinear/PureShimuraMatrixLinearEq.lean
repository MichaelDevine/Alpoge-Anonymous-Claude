import Proofs.ComplexAnalytic.GCoreArithmeticNs1836
import Proofs.MatrixLinear.ArtinGaloisNs2422Matrix478
import Proofs.MatrixLinear.LMvpolyPolyCoeff
import Proofs.CoreArithmetic.WittSubspaceNs1056AbelianHeights260

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122 ConvexMeasureNs412 IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934 ex)
namespace CoreArithmeticNs388
open PureShimura.ArtinGaloisNs2422 Filter Topology
variable {D : PolynomialRingsNs280} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {ξ v : IsPolynomialRingsEqPred490 D.n ℂ} {a : ℂ}

theorem matrix_linear_eq_lem_438 (h : ConvexMeasureNs1494 y a v) : D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ v = -((2 : ℂ)⁻¹ * (I * a + a * a)) • v := by
  rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_smul, h]
  module
theorem matrix_linear_mem_lem_1780 (h : ConvexMeasureNs1494 y I v) : D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ v = v := by
  rw [matrix_linear_eq_lem_438 h, I_mul_I]; module
theorem matrix_linear_eq_lem_1808 (hy : y ∈ D.X) (h : D.pm y *ᵥ ξ = ξ) : ConvexMeasureNs1494 y (-I) ξ := h ▸ matrix_linear_mem_lem_204 hy ξ
theorem matrix_linear_eq_lem_10890 (h : ConvexMeasureNs1494 y (-I) ξ) (core_arithmetic_eq_lem_15176 : ConvexMeasureNs1494 y I v) : D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ D.e2 ξ *ᵥ v = v ∧
    (1 - D.mvpoly_poly_coeff_ne_zero_lem y - D.pm y) *ᵥ D.e2 ξ *ᵥ v = ad D.L ℂ ξ *ᵥ v := by
  have h1 := h.matrix_linear_le_of_matrix_lem_2 core_arithmetic_eq_lem_15176
  have h2 := h.matrix_linear_le_of_matrix_lem_2 h1
  have e : D.mvpoly_poly_coeff_ne_zero_lem y + D.pm y = -(D.artinGaloisDef_152 y * D.artinGaloisDef_152 y) := by rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.pm, sq]; module
  rw [neg_add_cancel] at h1 h2
  rw [add_zero] at h2
  constructor
  · rw [matrix_linear_eq_lem_286, mulVec_add, mulVec_add, mulVec_smul, matrix_linear_mem_lem_1780 core_arithmetic_eq_lem_15176, matrix_linear_eq_lem_438 h1, matrix_linear_eq_lem_438 h2]; simp
  · rw [sub_sub, e, sub_neg_eq_add, add_mulVec, one_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_286]
    unfold ConvexMeasureNs1494 at core_arithmetic_eq_lem_15176 h1 h2
    simp only [mulVec_add, mulVec_smul, core_arithmetic_eq_lem_15176, h1, h2, smul_smul, mul_assoc, neg_mul_neg, I_mul_I, zero_smul, mulVec_zero]
    module
theorem inj (hy : y ∈ D.X) (h : D.pm y *ᵥ ξ = ξ) (z : ∀ v, ConvexMeasureNs1494 y I v → ad D.L ℂ ξ *ᵥ v = 0) : ξ = 0 := by
  have w := matrix_linear_eq_lem_1808 hy h
  refine eq_zero_of_mulVec_eq_zero (L.det_ne_zero_lem_14 (R := ℂ) D.mem) (dotProduct_eq_zero _ fun u => ?_)
  have k : ∀ u, (D.artinGaloisDef_152 y *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ ξ = I * (u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ ξ) := fun u => by
    rw [PolynomialRingsNs280.artinGaloisDef_152, L.matrix_eq_lem_1636, show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ ξ = -I • ξ from w, mulVec_smul, dotProduct_smul]; simp
  have a1 : (D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ ξ = u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ ξ := by
    rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, neg_dotProduct, smul_dotProduct,
      add_dotProduct, smul_dotProduct, k (D.artinGaloisDef_152 y *ᵥ u), k u]
    simp only [smul_eq_mul]
    linear_combination (-(u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ ξ)) * I_mul_I
  have a2 := k (D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ u)
  rw [a1, PolynomialRingsNs280.artinGaloisDef_152, L.matrix_eq_lem_1910, neg_dotProduct, L.matrix_eq_lem_1636, neg_neg, L.matrix_eq_lem_1910, z _ (matrix_linear_eq_lem_9022 hy u), neg_zero, mulVec_zero,
    dotProduct_zero] at a2
  rw [dotProduct_comm]
  exact (mul_eq_zero.1 a2.symm).resolve_left I_ne_zero
theorem sum_eq_lem_20 (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (hx : x ∈ D.X) (h : D.pm x *ᵥ ξ = ξ) (t : D.SchemesCurvesNs116 ξ x y) :
    (∀ v, ConvexMeasureNs1494 x I v → ConvexMeasureNs1494 y I (D.e2 ξ *ᵥ v)) ∧ ∀ u, ConvexMeasureNs1494 y I u → ConvexMeasureNs1494 x I (D.e2 (-ξ) *ᵥ u) := by
  have w := matrix_linear_eq_lem_1808 hx h
  have ww : ConvexMeasureNs1494 y I (mvpoly_poly_eq_lem_10 y - D.e2 ξ *ᵥ mvpoly_poly_eq_lem_10 x) := t.2 ▸ matrix_linear_eq_lem_9022 t.1 _
  have c : D.e2 ξ * D.artinGaloisDef_152 x = (D.artinGaloisDef_152 y - ad D.L ℂ (mvpoly_poly_eq_lem_10 y - D.e2 ξ *ᵥ mvpoly_poly_eq_lem_10 x)) * D.e2 ξ := by
    rw [matrix_linear_eq_lem_7996, PolynomialRingsNs280.artinGaloisDef_152, PolynomialRingsNs280.artinGaloisDef_152, sub_sub_cancel]
    exact ((artinGaloisDef_260 D).1 ξ (((artinGaloisDef_260 D).2.2 x hx).2.1 ξ h)).2 _
  refine ⟨fun v core_arithmetic_eq_lem_15176 => ?_, fun u hu => ?_⟩
  · refine ComplexAnalyticNs6.WittSubspaceNs1056.linear_recurrence_eq_lem_486 (E := (D.artinGaloisDef_152 y).mulVecLin) (W := (ad D.L ℂ (mvpoly_poly_eq_lem_10 y - D.e2 ξ *ᵥ mvpoly_poly_eq_lem_10 x)).mulVecLin) I_mul_I
      (fun u => ?_) (fun u => ?_) ?_ <;> simp only [mulVecLin_apply]
    · rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, convexMeasureDef_696 t.1, neg_mulVec]
    · rw [mulVec_mulVec, ww.shift, add_mulVec, smul_mulVec, mulVec_mulVec]
    · rw [← mulVec_smul, ← show D.artinGaloisDef_152 x *ᵥ v = I • v from core_arithmetic_eq_lem_15176, mulVec_mulVec v (D.e2 ξ), c, ← mulVec_mulVec, sub_mulVec,
        sub_sub_cancel]
  · have z := ConvexMeasureNs1494.mvpoly_poly_eq_lem_20 t.1 2 (ww.matrix_linear_le_of_matrix_lem_2 hu) (by push_cast; ring) (by norm_num)
    have : D.artinGaloisDef_152 x * D.e2 (-ξ) = D.e2 (-ξ) * (D.artinGaloisDef_152 y - ad D.L ℂ (mvpoly_poly_eq_lem_10 y - D.e2 ξ *ᵥ mvpoly_poly_eq_lem_10 x)) := by
      rw [← one_mul (D.artinGaloisDef_152 x), ← (core_arithmetic_eq_zero_lem_140 hx w).1, mul_assoc _ (D.e2 ξ), c, mul_assoc, mul_assoc, (core_arithmetic_eq_zero_lem_140 hx w).2, mul_one]
    rw [ConvexMeasureNs1494, mulVec_mulVec, this, ← mulVec_mulVec, sub_mulVec, z, sub_zero, hu, mulVec_smul]
theorem matrix_linear_eq_lem_9242 {Q : CoreArithmeticNs1920 D.n ℂ} (hy : y ∈ D.X) (h : (1 - D.mvpoly_poly_coeff_ne_zero_lem y) * Q = 0) (u : IsPolynomialRingsEqPred490 D.n ℂ) : ConvexMeasureNs1494 y I (Q *ᵥ u) := by
  rw [sub_mul, one_mul, sub_eq_zero] at h
  rw [h, ← mulVec_mulVec]; exact matrix_linear_eq_lem_9022 hy _
theorem matrix_linear_eq_lem_8102 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → IsPolynomialRingsEqPred490 D.n ℂ} {p : E} (h : AnalyticAt ℂ f p)
    (i j : Fin D.n) : AnalyticAt ℂ (fun q => D.e2 (f q) i j) p := by
  have k : ∀ i j, AnalyticAt ℂ (fun q => ad D.L ℂ (f q) i j) p := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun l _ => (analyticAt_pi_iff.1 h l).mul analyticAt_const
  simp only [PolynomialRingsNs280.e2, sq, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  exact (analyticAt_const.add (k i j)).add (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun l _ => (k i l).mul (k l j)))
theorem matrix_linear_mem_lem_694 (D : PolynomialRingsNs280) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem matrix_linear_eq_lem_4970 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (IsNormAbsLtPred : N.IsAbsExistsPred366) (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (hx : x ∈ D.X) {v : Fin c.N → ℂ} (core_arithmetic_eq_lem_15176 : v ∈ c.Ω) :
    AnalyticAt ℂ (fun v => D.co x (c.pt v)) v := by
  have h0 := matrix_linear_mem_lem_694 D
  have pm : ∀ u, D.pm D.y₀ *ᵥ c.B *ᵥ u = c.B *ᵥ u := fun u => by rw [mulVec_mulVec, c.op.2.2.2.2]
  have core_arithmetic_eq_lem_4396 : ∀ u, N.MatrixLinearNs34 D (D.e2 (c.B *ᵥ u)) := fun u => (artinGaloisDef_260 D).1 _ (((artinGaloisDef_260 D).2.2 _ h0).2.1 _ (pm u))
  have tr : ∀ u ∈ c.Ω, N.IsTensorLiouvilleMemPred2 D (D.e2 (c.B *ᵥ u)) D.y₀ (c.pt u) := fun u h => by
    have := ((((ch D).1 _ h0).2 _ (c.bij.1 u h).1).2.1)
    rwa [← (c.bij.2 _ (c.bij.1 u h).1).2.2, (c.bij.1 u h).2] at this
  obtain ⟨Φ, a, -, e⟩ := IsNormAbsLtPred D x hx _ (c.bij.1 v core_arithmetic_eq_lem_15176).1
  have g : AnalyticAt ℂ (fun u i j => D.e2 (c.B *ᵥ (u - v)) i j) v := analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j =>
    matrix_linear_eq_lem_8102 (((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt _).comp (analyticAt_id.sub analyticAt_const)) i j
  have g1 : (fun i j => D.e2 (c.B *ᵥ (v - v)) i j) = (1 : CoreArithmeticNs1920 D.n ℂ) := by
    rw [sub_self, mulVec_zero, PolynomialRingsNs280.e2, matrix_linear_eq_zero_lem_210]; simp
  have matrix_linear_le_lem_368 := g.continuousAt.tendsto
  rw [g1] at matrix_linear_le_lem_368
  refine (a.comp_of_eq g g1).congr ?_
  filter_upwards [matrix_linear_le_lem_368.eventually (e _ univ_mem), c.op.1.mem_nhds core_arithmetic_eq_lem_15176] with u h hu
  obtain ⟨z, -, t, r⟩ := h (core_arithmetic_eq_lem_4396 _)
  have t' := ((((artinGaloisDef_260 D).2.2 _ h0).2.2.2 _ _ (core_arithmetic_eq_lem_4396 v) (tr v core_arithmetic_eq_lem_15176)).2.1 _ z (core_arithmetic_eq_lem_4396 (u - v))).1 t
  rw [← matrix_linear_eq_lem_9142 h0 (matrix_linear_eq_lem_1808 h0 (pm _)) (matrix_linear_eq_lem_1808 h0 (pm _)), ← mulVec_add, sub_add_cancel] at t'
  rw [← (((artinGaloisDef_260 D).2.2 _ h0).2.2.2 _ _ (core_arithmetic_eq_lem_4396 u) (tr u hu)).1 z t']
  exact r.symm

theorem artin_galois_iff_lem_284 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (IsNormAbsLtPred : N.IsAbsExistsPred366) : G.IsComplexAnalyticExistsPred76 := by
  intro D c U x o
  obtain ⟨-, -, -, -, -, li, fr, -⟩ := core_arithmetic_le_lem_6338 D U x o
  have b := Module.finBasisOfFinrankEq ℂ _ fr
  obtain ⟨π, hπ⟩ := (D.slice U x).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have pm : ∀ s : D.slice U x, D.pm x *ᵥ s.1 = s.1 := fun s => by
    obtain ⟨u, hu⟩ := s.2.2
    have w : ConvexMeasureNs1494 x (-I) s.1 := hu ▸ matrix_linear_mem_lem_204 o.1 u
    rw [PolynomialRingsNs280.pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec, w, mulVec_smul, w, smul_smul, smul_smul,
      neg_mul_neg, mul_neg, I_mul_I]
    module
  let q : Option (Fin (D.finrankDef_12 U x)) × Option (Fin (D.finrankDef_12 U x)) → CoreArithmeticNs1920 D.n ℂ := fun a => a.1.elim (a.2.elim (D.mvpoly_poly_coeff_ne_zero_lem x) fun _ => 0)
    fun i => a.2.elim (ad D.L ℂ (b i) * D.mvpoly_poly_coeff_ne_zero_lem x) fun j => (2 : ℂ)⁻¹ • (ad D.L ℂ (b i) * ad D.L ℂ (b j) * D.mvpoly_poly_coeff_ne_zero_lem x)
  have eq : ∀ z, G.core_arithmetic_eq_lem_23704 q z = D.e2 (b.equivFun.symm z).1 * D.mvpoly_poly_coeff_ne_zero_lem x := fun z => by
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, PolynomialRingsNs280.e2, L.sum_mem_lem_2116, sq, Finset.sum_mul_sum]
    simp only [G.core_arithmetic_eq_lem_23704, q, Fintype.sum_prod_type, Fintype.sum_option, Option.elim, one_mul, mul_one, one_smul, smul_zero,
      Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, Submodule.coe_smul, matrix_linear_eq_zero_lem_1314, smul_mul_smul_comm, add_mul,
      Finset.sum_mul, Finset.smul_sum, add_assoc]
    simp only [smul_mul_assoc, smul_smul, mul_comm (2 : ℂ)⁻¹, zero_add]
  refine ⟨q, fun v => b.equivFun (π (D.co x (c.pt v))), fun v => D.e2 (-D.co x (c.pt v)), fun y hy z h => ?_,
    fun v core_arithmetic_eq_lem_15176 => ⟨((LinearMap.toContinuousLinearMap (b.equivFun.toLinearMap ∘ₗ π)).analyticAt _).comp (matrix_linear_eq_lem_4970 ch artinGaloisDef_260 IsNormAbsLtPred c o.1 core_arithmetic_eq_lem_15176),
      matrix_linear_eq_lem_8102 (matrix_linear_eq_lem_4970 ch artinGaloisDef_260 IsNormAbsLtPred c o.1 core_arithmetic_eq_lem_15176).neg, fun h => ?_⟩⟩
  · obtain ⟨p, t, -⟩ := ((ch D).1 x o.1).2 y hy
    rw [eq] at h
    generalize b.equivFun.symm z = s at h
    have p2 : D.pm x *ᵥ (-D.co x y + s.1) = -D.co x y + s.1 := by rw [mulVec_add, mulVec_neg, p, pm]
    have := inj o.1 p2 fun v core_arithmetic_eq_lem_15176 => by
      have k := (sum_eq_lem_20 artinGaloisDef_260 o.1 p t).2 _ (matrix_linear_eq_lem_9242 hy h.1 v)
      rw [← mulVec_mulVec, matrix_linear_mem_lem_1780 core_arithmetic_eq_lem_15176, mulVec_mulVec, ← matrix_linear_eq_lem_9142 o.1 (matrix_linear_eq_lem_1808 o.1 p).mvpoly_poly_eq_lem_14 (matrix_linear_eq_lem_1808 o.1 (pm s))] at k
      rw [← (matrix_linear_eq_lem_10890 (matrix_linear_eq_lem_1808 o.1 p2) core_arithmetic_eq_lem_15176).2, sub_mulVec, sub_mulVec, one_mulVec, matrix_linear_mem_lem_1780 k, k.pm rfl, sub_self, sub_zero]
    rw [li y hy, neg_add_eq_zero.1 this]; exact s.2
  · have hy := h.1
    obtain ⟨p, t, -⟩ := ((ch D).1 x o.1).2 _ hy
    have e : (π (D.co x (c.pt v))).1 = D.co x (c.pt v) :=
      congrArg Subtype.val (LinearMap.congr_fun hπ ⟨_, (li _ hy).1 h⟩)
    rw [eq, LinearEquiv.symm_apply_apply, e]
    refine ⟨ext_iff_mulVec.2 fun u => ?_, ext_iff_mulVec.2 fun u => ?_⟩
    · rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, matrix_linear_mem_lem_1780 ((sum_eq_lem_20 artinGaloisDef_260 o.1 p t).1 _ (matrix_linear_eq_lem_9022 o.1 u)), sub_self,
        zero_mulVec]
    · rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_mem_lem_1780 ((sum_eq_lem_20 artinGaloisDef_260 o.1 p t).2 _ (matrix_linear_eq_lem_9022 hy u)), mulVec_mulVec,
        (core_arithmetic_eq_zero_lem_140 o.1 (matrix_linear_eq_lem_1808 o.1 p)).2, one_mulVec]

theorem matrix_linear_eq_of_mvpoly_poly_lem_18 {n : ℕ} (f : CoreArithmeticNs1920 n ℂ →ₗ[ℂ] ℂ) (a : ℂ) : ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
    ∀ Q : CoreArithmeticNs1920 n ℂ, eval (fun r => Q r.1 r.2) p = f Q + a :=
  ⟨∑ r, MvPolynomial.X r * C (f (Matrix.single r.1 r.2 1)) + C a, fun Q => by
    conv_rhs => rw [Matrix.matrix_eq_sum_single Q]
    simp only [map_add, map_sum, map_mul, eval_X, eval_C, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]⟩
theorem matrix_linear_eq_lem_818 (tb : MatrixLinearNs2372.MvpolyPolyStruct106) (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) : G.IsComplexAnalyticMemPred := by
  intro D y Q a ar ho cl rk
  have h0 := matrix_linear_mem_lem_694 D
  have z0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have k := fun t ht => ((ch D).1 _ h0).2 _ (ar.2.1 t ht)
  let T : CoreArithmeticNs1920 D.n ℂ → IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 D.n ℂ × IsPolynomialRingsEqPred490 D.n ℂ := fun A =>
    (LinearMap.mulRight ℂ (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * A) ∘ₗ matrixDef_478 D.L ℂ).prod (1 - D.pm D.y₀).mulVecLin
  obtain ⟨S, hS⟩ := (T (Q 0)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ξ h => by
    have a1 : ad D.L ℂ ξ * (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * Q 0) = 0 := congrArg Prod.fst h
    have a2 : (1 - D.pm D.y₀) *ᵥ ξ = 0 := congrArg Prod.snd h
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at a2
    obtain ⟨-, u, hu⟩ := cl 0 z0
    refine inj h0 a2.symm fun v core_arithmetic_eq_lem_15176 => ?_
    rw [← (matrix_linear_eq_lem_10890 (matrix_linear_eq_lem_1808 h0 (k 0 z0).1) core_arithmetic_eq_lem_15176).1, ← matrix_linear_mem_lem_1780 ((sum_eq_lem_20 artinGaloisDef_260 h0 (k 0 z0).1 (k 0 z0).2.1).1 v core_arithmetic_eq_lem_15176), ← hu,
      ← mulVec_mulVec, mulVec_mulVec _ (D.mvpoly_poly_coeff_ne_zero_lem D.y₀), mulVec_mulVec _ (ad D.L ℂ ξ), a1, zero_mulVec])
  choose M hM using fun i j => matrix_linear_eq_of_mvpoly_poly_lem_18 (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (ad D.L ℂ (Pi.single j 1) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀)) (S (0, (1 - D.pm D.y₀) *ᵥ Pi.single j 1) i)
  choose r hr using fun i => matrix_linear_eq_of_mvpoly_poly_lem_18 (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀ - D.pm D.y₀)) 0
  have core_arithmetic_le_lem_5014 : ∀ t, (eval (artinGaloisDef_934 Q t)).mapMatrix (Matrix.of M) = LinearMap.toMatrix' (S ∘ₗ T (Q t)) := fun t => by
    ext i j
    refine (hM i j (Q t)).trans ?_
    change S (_ * Q t, 0) i + _ = _
    rw [← Pi.add_apply (S _), ← map_add, Prod.mk_add_mk, add_zero, zero_add, mul_assoc, LinearMap.toMatrix'_apply]
    rfl
  refine (tb _ _ a _ _ ho ar.1 rk).2 fun j => ⟨Polynomial.C (Matrix.of M).det * Polynomial.X -
    Polynomial.C (((Matrix.of M).adjugate *ᵥ r) j), ⟨0, z0, fun e => ?_⟩, fun t ht => ?_⟩
  · have := congrArg (fun p => p.coeff 1) e
    simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      Polynomial.coeff_C_ne_zero one_ne_zero, mul_one, sub_zero, Polynomial.coeff_zero] at this
    rw [RingHom.map_det, core_arithmetic_le_lem_5014, hS, LinearMap.toMatrix'_id, det_one] at this
    exact one_ne_zero this
  · have w := matrix_linear_eq_lem_1808 h0 (k t ht).1
    have e1 : T (Q t) (D.co D.y₀ (y t)) = ((1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀ - D.pm D.y₀) * Q t, 0) := by
      refine Prod.ext (ext_iff_mulVec.2 fun u => ?_) ?_
      · have := matrix_linear_eq_lem_10890 w ((sum_eq_lem_20 artinGaloisDef_260 h0 (k t ht).1 (k t ht).2.1).2 _ (matrix_linear_eq_lem_9242 (ar.2.1 t ht) (cl t ht).1 u))
        rw [mulVec_mulVec _ (D.e2 _), (core_arithmetic_eq_zero_lem_140 h0 w).2, one_mulVec] at this
        change (ad D.L ℂ _ * (_ * _)) *ᵥ u = _
        rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this.1, this.2]
      · change (1 - D.pm D.y₀) *ᵥ _ = 0
        rw [sub_mulVec, one_mulVec, (k t ht).1, sub_self]
    have e2 : eval (artinGaloisDef_934 Q t) ∘ r = (eval (artinGaloisDef_934 Q t)).mapMatrix (Matrix.of M) *ᵥ D.co D.y₀ (y t) := by
      rw [core_arithmetic_le_lem_5014, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, e1]
      exact funext fun i => (hr i (Q t)).trans (add_zero _)
    have matrix_linear_eq_lem_9940 := (eval (artinGaloisDef_934 Q t)).map_mulVec (Matrix.of M).adjugate r j
    rw [e2, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      ← RingHom.map_det] at matrix_linear_eq_lem_9940
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, matrix_linear_eq_lem_9940]
    exact sub_self _
end CoreArithmeticNs388

end PureShimura
