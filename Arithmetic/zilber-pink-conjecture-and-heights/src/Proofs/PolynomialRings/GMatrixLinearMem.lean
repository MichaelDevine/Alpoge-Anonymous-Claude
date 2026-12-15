import Proofs.ComplexAnalytic.GMatrixEq2242
import Proofs.MatrixLinear.PureShimuraMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura.G
open Matrix Complex MvPolynomial Filter Topology Metric PureShimura PureShimura.CoreArithmeticNs388 PureShimura.ArtinGaloisNs2422 MixedShimura.A CoreArithmeticNs3622
open MatrixLinearNs2372 (ArtinGaloisNs1088 artinGaloisDef_1040 matrixDef_106 artinGaloisDef_934 IsMvpolyPolyMatrixExistsPred142)
open MatrixLinearNs2372.MatrixLinearNs1428 (sym)
open MatrixLinearNs642.MatrixLinearNs1470 (CombinatoricsGraphNs1064)

theorem matrix_linear_mem_lem_1292 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) {D : PolynomialRingsNs280} {y : ℂ → IsPolynomialRingsEqPred490 D.n ℝ} {Q : ℂ → CoreArithmeticNs1920 D.n ℂ} (ar : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ D.X)
    (cl : ∀ t ∈ ball (0 : ℂ) 1, PureShimura.G.CoreArithmeticNs1836 D (y t) (Q t)) (j) : ∃ p q : MvPolynomial _ ℂ, eval (artinGaloisDef_934 Q 0) p ≠ 0 ∧
      ∀ t ∈ ball (0 : ℂ) 1, eval (artinGaloisDef_934 Q t) p * D.co D.y₀ (y t) j = eval (artinGaloisDef_934 Q t) q := by
  have h0 := matrix_linear_mem_lem_694 D
  have z0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have k := fun t ht => ((ch D).1 _ h0).2 _ (ar t ht)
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
  refine ⟨(Matrix.of M).det, ((Matrix.of M).adjugate *ᵥ r) j, ?_, fun t ht => ?_⟩
  · rw [RingHom.map_det, core_arithmetic_le_lem_5014, hS, LinearMap.toMatrix'_id, det_one]
    exact one_ne_zero
  · have w := matrix_linear_eq_lem_1808 h0 (k t ht).1
    have e1 : T (Q t) (D.co D.y₀ (y t)) = ((1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀ - D.pm D.y₀) * Q t, 0) := by
      refine Prod.ext (ext_iff_mulVec.2 fun u => ?_) ?_
      · have := matrix_linear_eq_lem_10890 w ((sum_eq_lem_20 artinGaloisDef_260 h0 (k t ht).1 (k t ht).2.1).2 _ (matrix_linear_eq_lem_9242 (ar t ht) (cl t ht).1 u))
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
    exact matrix_linear_eq_lem_9940.symm

def polynomial_rings_prop_lem_12 (G : ℕ) : Matrix (Fin G) (artinGaloisDef_1040 G) ℂ := fromCols 1 0
theorem polynomial_rings_eq_lem_3554 {G : ℕ} (S T : ArtinGaloisNs1088 G) : polynomial_rings_prop_lem_12 G * fromRows S T = S := by simp [polynomial_rings_prop_lem_12, fromCols_mul_fromRows]
theorem matrix_exists_lem_262 {G : ℕ} (S T : ArtinGaloisNs1088 G) : lo G * fromRows S T = T := by simp [lo, fromCols_mul_fromRows]
section
variable {N N' : Type} [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
theorem polynomial_rings_exists_of_matrix_lem_12 {p : Matrix N N ℂ} {p' : Matrix N' N' ℂ} {Q} (h : CoreArithmeticNs1836 (fromBlocks p 0 0 p') (fromBlocks 1 0 0 0) Q) :
    ((1 - p) * Q.toBlocks₁₁ = 0 ∧ ∃ u, Q.toBlocks₁₁ * u = p) ∧ (1 - p') * Q.toBlocks₂₂ = 0 ∧ ∃ u, Q.toBlocks₂₂ * u = p' := by
  obtain ⟨⟨h1, u, h2⟩, h3⟩ := h
  rw [← fromBlocks_toBlocks Q] at h1 h2 h3
  rw [← fromBlocks_toBlocks u] at h2
  rw [complex_analytic_eq_lem_8, ← fromBlocks_zero] at h1
  simp only [fromBlocks_multiply, fromBlocks_inj, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero,
    zero_add] at h1 h2 h3
  simp only [h3.2.1, ← h3.2.2.1, Matrix.zero_mul, add_zero, zero_add] at h2
  exact ⟨⟨h1.1, _, h2.1⟩, h1.2.2.2, _, h2.2.2.2⟩
omit [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N'] in
theorem polynomial_rings_eq_of_matrix_lem_112 {m : ℕ} (q : _ → Matrix N N ℂ) (q' : _ → Matrix N' N' ℂ) (z : Fin m → ℂ) :
    core_arithmetic_eq_lem_23704 (fun a => fromBlocks (q a) 0 0 (q' a)) z = fromBlocks (core_arithmetic_eq_lem_23704 q z) 0 0 (core_arithmetic_eq_lem_23704 q' z) := by
  ext (i | i) (k | k) <;> simp [core_arithmetic_eq_lem_23704, Matrix.sum_apply]
end
variable {g r L M : ℕ} {B : CoreArithmeticNs3622 g}
def mvpolyPolyIdealDef_20 (x : B.P r) : Matrix (artinGaloisDef_1040 (g + r) ⊕ Fin B.D.n) (artinGaloisDef_1040 (g + r) ⊕ Fin B.D.n) ℂ := fromBlocks (matrixDef_106 x.1 * lo (g + r)) 0 0 (B.D.mvpoly_poly_coeff_ne_zero_lem x.2)

theorem polynomial_rings_eq_lem_5804 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) {z : ℂ → B.P r} {Q} {n : ℕ} (m : ∀ t ∈ ball (0 : ℂ) 1, (z t).2 ∈ B.D.X) (artin_galois_prop_lem_1672 : MatrixLinearNs2372.ComplexAnalyticNs154 fun t => diff_deriv_eq_lem (z t))
    (ho : MatrixLinearNs2372.ComplexAnalyticNs154 (artinGaloisDef_934 Q)) (cl : ∀ t ∈ ball (0 : ℂ) 1, CoreArithmeticNs1836 (mvpolyPolyIdealDef_20 (z t)) (fromBlocks 1 0 0 0) (Q t)) (rk : IsMvpolyPolyMatrixExistsPred142 n (artinGaloisDef_934 Q)) :
    IsMvpolyPolyMatrixExistsPred142 n fun t => diff_deriv_eq_lem (z t) := by
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  suffices ∀ j, ∃ p q : MvPolynomial _ ℂ, eval (artinGaloisDef_934 Q 0) p ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) 1, eval (artinGaloisDef_934 Q t) p * diff_deriv_eq_lem (z t) j = eval (artinGaloisDef_934 Q t) q from
    (a.G.f.val_fld_4174 _ _ n _ _ ho artin_galois_prop_lem_1672 rk).2 fun j => (this j).elim fun p ⟨q, h1, h2⟩ => ⟨.C p * .X - .C q, ⟨0, z0, fun e => h1 (by
      simpa [Polynomial.coeff_C] using congrArg (·.coeff 1) e)⟩, fun t u => by simp [h2 t u]⟩
  rintro (j | j)
  · obtain ⟨u, hu⟩ := (polynomial_rings_exists_of_matrix_lem_12 (cl 0 z0)).1.2
    let K := MvPolynomial ((artinGaloisDef_1040 (g + r) ⊕ Fin B.D.n) × (artinGaloisDef_1040 (g + r) ⊕ Fin B.D.n)) ℂ
    let P := fun A : Matrix (Fin (g + r)) (artinGaloisDef_1040 (g + r)) ℂ => A.map (C : ℂ → K) *
      (of fun i k => MvPolynomial.X (.inl i, .inl k) : MatrixLinearNs2372.AbelianHeightsNs14 (g + r) K) * (u * matrixDef_106 (0 : ArtinGaloisNs1088 (g + r))).map (C : ℂ → K)
    have e : ∀ t A, (eval (artinGaloisDef_934 Q t)).mapMatrix (P A) = A * (Q t).toBlocks₁₁ * (u * matrixDef_106 (0 : ArtinGaloisNs1088 (g + r))) := fun t A => by
      rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
      congr 1
      exacts [congrArg₂ _ (Matrix.ext fun _ _ => eval_C _) (Matrix.ext fun _ _ => eval_X _), Matrix.ext fun _ _ => eval_C _]
    refine ⟨(P (lo (g + r))).det, (P (polynomial_rings_prop_lem_12 (g + r)) * (P (lo (g + r))).adjugate) j.1 j.2, ?_, fun t ht => ?_⟩
    · rw [RingHom.map_det, e, Matrix.mul_assoc, ← Matrix.mul_assoc _ u, hu, Matrix.mul_assoc, matrix_eq_lem_2242, matrix_eq_lem_214, det_one]
      exact one_ne_zero
    · have c := (polynomial_rings_exists_of_matrix_lem_12 (cl t ht)).1.1
      rw [sub_mul, one_mul, sub_eq_zero] at c
      have c' : (eval (artinGaloisDef_934 Q t)).mapMatrix (P (polynomial_rings_prop_lem_12 (g + r))) = (z t).1 * (eval (artinGaloisDef_934 Q t)).mapMatrix (P (lo (g + r))) := by
        rw [e, e, ← Matrix.mul_assoc (z t).1, ← Matrix.mul_assoc (z t).1]
        conv_lhs => rw [c, ← Matrix.mul_assoc, ← Matrix.mul_assoc (polynomial_rings_prop_lem_12 (g + r)), ← Matrix.mul_assoc (polynomial_rings_prop_lem_12 (g + r)), matrixDef_106, polynomial_rings_eq_lem_3554, Matrix.mul_assoc]
      refine Eq.symm (congrFun (congrFun (show (eval (artinGaloisDef_934 Q t)).mapMatrix _ = eval (artinGaloisDef_934 Q t) (P (lo (g + r))).det • (z t).1 from ?_) j.1) j.2)
      rw [map_mul, c', RingHom.map_adjugate, mul_assoc, mul_adjugate, RingHom.map_det, mul_smul_comm, mul_one]
  · obtain ⟨p, q, h⟩ := matrix_linear_mem_lem_1292 x.ch x.aut (Q := fun t => (Q t).toBlocks₂₂) m (fun t u => (polynomial_rings_exists_of_matrix_lem_12 (cl t u)).2) j
    exact ⟨rename (Prod.map .inr .inr) p, rename (Prod.map .inr .inr) q, by simp only [eval_rename]; exact h⟩

theorem artin_galois_iff_lem_284 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) (G : PolynomialRingsNs1390 B r L M) {l : B.L r} {y} (matrix_linear_prop_lem_2132 : ArtinGaloisNs1668 l y) :
    ∃ (q : _ → ComplexAnalyticNs6.AbelianHeightsNs14 G.polynomial_rings_eq_lem_2166 ℂ) (η : ComplexAnalyticNs6.complexAnalyticDef_90 G.polynomial_rings_eq_lem_2166 → Fin (finrankDef_12 l y) → ℂ) (R : ComplexAnalyticNs6.complexAnalyticDef_90 G.polynomial_rings_eq_lem_2166 → ComplexAnalyticNs6.AbelianHeightsNs14 G.polynomial_rings_eq_lem_2166 ℂ),
      (∀ w, fromBlocks 1 0 0 0 * core_arithmetic_eq_lem_23704 q w = core_arithmetic_eq_lem_23704 q w * fromBlocks 1 0 0 0) ∧ (∀ z ∈ B.X r, ∀ w, (1 - mvpolyPolyIdealDef_20 z) * core_arithmetic_eq_lem_23704 q w = 0 → z ∈ submoduleAbsDef l y) ∧
      ∀ v ∈ G.polynomial_rings_eq_lem_2166.X, G.IsConvexMeasureExistsPred2 v ∈ submoduleAbsDef l y → (AnalyticAt ℂ η v ∧ CombinatoricsGraphNs1064 R v) ∧ (1 - mvpolyPolyIdealDef_20 (G.IsConvexMeasureExistsPred2 v)) * core_arithmetic_eq_lem_23704 q (η v) = 0 ∧
        core_arithmetic_eq_lem_23704 q (η v) * R v * mvpolyPolyIdealDef_20 (G.IsConvexMeasureExistsPred2 v) = mvpolyPolyIdealDef_20 (G.IsConvexMeasureExistsPred2 v) := by
  obtain ⟨⟨Ω, Φ, op, -, m0, e0, im, matrix_linear_eq_lem_6810, core_arithmetic_eq_lem_19028, Ξ, b, h⟩, -⟩ := sqrtNormIntegralDef g r B l y matrix_linear_prop_lem_2132
  generalize finrankDef_12 l y = m at *
  have core_arithmetic_eq_lem_17984 : submoduleAbsDef l y ⊆ B.X r := fun z u => ⟨u.1.1, ((B.card_prod_le_lem_40.2.1 _ _).1 u.2.1).2⟩
  have artinGaloisDef_632 := core_arithmetic_eq_lem_17984 (im.le ⟨0, m0, e0⟩)
  have o := artinGaloisDef_632.2
  have polynomial_rings_eq_lem_3844 := (a.l.val_fld_5166 g r _ artinGaloisDef_632.1).1.isUnit
  generalize OptimalSubvarieties.matrixLinearDef_1116 y.1 = F at h polynomial_rings_eq_lem_3844
  let Λ₀ := (Fintype.linearCombination ℂ (M := Fin (g + r) → Fin (g + r) → ℂ) Ξ).prod (Fintype.linearCombination ℂ b)
  replace h : ∀ w, ∀ z ∈ B.X r, (w ∈ Ω ∧ Φ w = z) ↔ (∃ k : ArtinGaloisNs1088 (g + r), k.det ≠ 0 ∧ matrixDef_106 z.1 * k = F * fromRows (1 : ArtinGaloisNs1088 (g + r)) (of (Λ₀ w).1)) ∧
    B.D.co y.2 z.2 = (Λ₀ w).2 := h
  obtain ⟨Λ, hΛ⟩ := Λ₀.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun w e => core_arithmetic_eq_lem_19028 0 m0
    ((HasDerivAt.unique ((matrix_linear_eq_lem_6810 0 m0).differentiableAt.hasFDerivAt.hasLineDerivAt w) ((hasDerivAt_const _ (diff_deriv_eq_lem y)).congr_of_eventuallyEq
      (.of_forall fun t => congrArg diff_deriv_eq_lem ((h _ y artinGaloisDef_632).2 (by
        simpa only [map_add, map_smul, e, smul_zero, add_zero] using (h 0 y artinGaloisDef_632).1 ⟨m0, e0⟩)).2))).trans (map_zero _).symm))
  have pm : ∀ w, B.D.pm y.2 *ᵥ (Λ₀ w).2 = (Λ₀ w).2 := fun w => by
    obtain ⟨t, t1, t0⟩ := (((((continuous_id.smul continuous_const).tendsto' (0 : ℂ) _ (zero_smul _ w)).eventually (op.mem_nhds m0)).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    replace t1 : t • w ∈ Ω := t1
    have u := core_arithmetic_eq_lem_17984 (im.le ⟨_, t1, rfl⟩)
    have := (((x.ch B.D).1 _ o).2 _ u.2).1
    rw [((h _ _ u).1 ⟨t1, rfl⟩).2, map_smul, Prod.smul_snd, mulVec_smul] at this
    exact smul_right_injective _ t0 this
  obtain ⟨q, eq⟩ : ∃ q, ∀ w, core_arithmetic_eq_lem_23704 q w = fromBlocks (F * fromRows (1 : ArtinGaloisNs1088 (g + r)) (of (Λ₀ w).1) * lo (g + r)) 0 0 (B.D.e2 (Λ₀ w).2 * B.D.mvpoly_poly_coeff_ne_zero_lem y.2) :=
    ⟨_, fun w => (polynomial_rings_eq_of_matrix_lem_112 (fun a => a.2.elim (a.1.elim (F * fromRows (1 : ArtinGaloisNs1088 (g + r)) (0 : ArtinGaloisNs1088 (g + r)) * lo (g + r)) fun i => F * fromRows (0 : ArtinGaloisNs1088 (g + r)) (Ξ i) * lo (g + r)) fun _ => 0)
      (fun a => a.1.elim (a.2.elim (B.D.mvpoly_poly_coeff_ne_zero_lem y.2) fun _ => 0) fun i => a.2.elim (ad B.D.L ℂ (b i) * B.D.mvpoly_poly_coeff_ne_zero_lem y.2) fun j =>
        (2 : ℂ)⁻¹ • (ad B.D.L ℂ (b i) * ad B.D.L ℂ (b j) * B.D.mvpoly_poly_coeff_ne_zero_lem y.2)) w).trans (by
      rw [show of (Λ₀ w).1 = ∑ i, w i • Ξ i from rfl, show fromRows (1 : ArtinGaloisNs1088 (g + r)) (∑ i, w i • Ξ i) =
        fromRows 1 0 + ∑ i, w i • fromRows 0 (Ξ i) by ext (i | i) k <;> simp [Matrix.sum_apply],
        show (Λ₀ w).2 = ∑ i, w i • b i from rfl, PolynomialRingsNs280.e2, PureShimura.L.sum_mem_lem_2116, sq, Finset.sum_mul_sum]
      simp only [core_arithmetic_eq_lem_23704, Fintype.sum_prod_type, Fintype.sum_option, Option.elim, one_mul, mul_one, one_smul, smul_zero,
        Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, matrix_linear_eq_zero_lem_1314, smul_mul_smul_comm, add_mul, Finset.sum_mul, Finset.smul_sum,
        add_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [smul_mul_assoc, smul_smul, mul_comm (2 : ℂ)⁻¹, zero_add, mul_comm (w _) (w _)])⟩
  let A := fun v : ComplexAnalyticNs6.complexAnalyticDef_90 G.polynomial_rings_eq_lem_2166 => F⁻¹ * matrixDef_106 (G.IsConvexMeasureExistsPred2 v).1
  refine ⟨q, fun v => Λ (of.symm (lo (g + r) * A v * (polynomial_rings_prop_lem_12 (g + r) * A v)⁻¹), B.D.co y.2 (G.IsConvexMeasureExistsPred2 v).2), fun v => fromBlocks (matrixDef_106 (0 : ArtinGaloisNs1088 (g + r)) * (polynomial_rings_prop_lem_12 (g + r) * A v) * lo (g + r)) 0 0
    (B.D.e2 (-B.D.co y.2 (G.IsConvexMeasureExistsPred2 v).2)), fun w => by rw [eq, sum_mem_lem_1478, sum_mem_lem_1478, one_mul, mul_one, zero_mul, mul_zero],
    fun z hz w e => im.le ⟨w, (h w z hz).2 ?_⟩, fun v core_arithmetic_eq_lem_15176 u => ?_⟩
  · rw [eq, mvpolyPolyIdealDef_20, complex_analytic_eq_lem_8, sum_mem_lem_1478, ← fromBlocks_zero, fromBlocks_inj, sub_mul, one_mul, sub_eq_zero] at e
    obtain ⟨p, t, -⟩ := ((x.ch B.D).1 _ o).2 _ hz.2
    have e1 := congrArg (· * matrixDef_106 (0 : ArtinGaloisNs1088 (g + r))) e.1.symm
    simp only [Matrix.mul_assoc, matrix_eq_lem_2242, Matrix.mul_one] at e1
    refine ⟨⟨_, (isUnit_det_of_left_inverse (B := polynomial_rings_prop_lem_12 (g + r) * (F⁻¹ * matrixDef_106 z.1)) ?_).ne_zero, e1⟩, neg_add_eq_zero.1 ?_⟩
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, e1, nonsing_inv_mul_cancel_left _ _ polynomial_rings_eq_lem_3844, polynomial_rings_eq_lem_3554]
    have p2 : B.D.pm y.2 *ᵥ (-B.D.co y.2 z.2 + (Λ₀ w).2) = -B.D.co y.2 z.2 + (Λ₀ w).2 := by rw [mulVec_add, mulVec_neg, p, pm]
    refine inj o p2 fun v core_arithmetic_eq_lem_15176 => ?_
    have k := (sum_eq_lem_20 x.aut o p t).2 _ (matrix_linear_eq_lem_9242 hz.2 e.2.2.2 v)
    rw [← mulVec_mulVec, matrix_linear_mem_lem_1780 core_arithmetic_eq_lem_15176, mulVec_mulVec, ← matrix_linear_eq_lem_9142 o (matrix_linear_eq_lem_1808 o p).mvpoly_poly_eq_lem_14 (matrix_linear_eq_lem_1808 o (pm w))] at k
    rw [← (matrix_linear_eq_lem_10890 (matrix_linear_eq_lem_1808 o p2) core_arithmetic_eq_lem_15176).2, sub_mulVec, sub_mulVec, one_mulVec, matrix_linear_mem_lem_1780 k, k.pm rfl, sub_self, sub_zero]
  obtain ⟨w, hw⟩ := im.ge u
  obtain ⟨⟨k, -, e1⟩, e2⟩ := (h w _ (core_arithmetic_eq_lem_17984 u)).1 hw
  have matrix_linear_eq_lem_9940 : A v * k = fromRows (1 : ArtinGaloisNs1088 (g + r)) (of (Λ₀ w).1) := by rw [Matrix.mul_assoc, e1, nonsing_inv_mul_cancel_left _ _ polynomial_rings_eq_lem_3844]
  have matrix_linear_eq_lem_662 : polynomial_rings_prop_lem_12 (g + r) * A v * k = 1 := by rw [Matrix.mul_assoc, matrix_linear_eq_lem_9940, polynomial_rings_eq_lem_3554]
  have combinatorics_graph_le_lem_1364 : CombinatoricsGraphNs1064 A v := (CombinatoricsGraphNs1064.const _).mul fun i k => i.rec (fun i => MatrixLinearNs2372.MatrixLinearNs1428.cont_lt_lem_4 (polynomial_rings_eq_lem_1000 _ v) i k) fun _ => analyticAt_const
  have ac : AnalyticAt ℂ (fun v => B.D.co y.2 (G.IsConvexMeasureExistsPred2 v).2) v := matrix_mem_lem_30 _ (matrix_linear_eq_lem_4970 x.ch x.aut x.abelian_heights_le_lem_94 G.c o core_arithmetic_eq_lem_15176.2)
  have hy := (core_arithmetic_eq_lem_17984 u).2
  obtain ⟨p, t, -⟩ := ((x.ch B.D).1 _ o).2 _ hy
  refine ⟨⟨((LinearMap.toContinuousLinearMap Λ).analyticAt _).comp ((((CombinatoricsGraphNs1064.const (lo (g + r))).mul combinatorics_graph_le_lem_1364).mul (((CombinatoricsGraphNs1064.const _).mul combinatorics_graph_le_lem_1364).core_arithmetic_eq_lem_90
    (isUnit_det_of_right_inverse matrix_linear_eq_lem_662).ne_zero)).coreArithmeticDef_34.prod ac), ?_⟩, ?_⟩
  · rintro (i | i) (k | k)
    exacts [((CombinatoricsGraphNs1064.const _).mul ((CombinatoricsGraphNs1064.const _).mul combinatorics_graph_le_lem_1364)).mul (CombinatoricsGraphNs1064.const _) i k, analyticAt_const, analyticAt_const, matrix_linear_eq_lem_8102 ac.neg i k]
  beta_reduce
  rw [inv_eq_right_inv matrix_linear_eq_lem_662, Matrix.mul_assoc (lo (g + r)), matrix_linear_eq_lem_9940, matrix_exists_lem_262, show Λ (of.symm (of (Λ₀ w).1), _) = w from (congrArg (fun s => Λ (_, s)) e2).trans
    (LinearMap.congr_fun hΛ w), eq, ← e1, ← e2, mvpolyPolyIdealDef_20, complex_analytic_eq_lem_8, sum_mem_lem_1478, sum_mem_lem_1478, sum_mem_lem_1478, ← fromBlocks_zero, fromBlocks_inj, fromBlocks_inj]
  refine ⟨⟨by simp only [sub_mul, one_mul, Matrix.mul_assoc, matrix_eq_lem_214, sub_self], rfl, rfl, ext_iff_mulVec.2 fun u => ?_⟩, ?_, rfl, rfl,
    ext_iff_mulVec.2 fun u => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, matrix_linear_mem_lem_1780 ((sum_eq_lem_20 x.aut o p t).1 _ (matrix_linear_eq_lem_9022 o u)), sub_self, zero_mulVec]
  · generalize polynomial_rings_prop_lem_12 (g + r) * A v = k' at matrix_linear_eq_lem_662
    simp only [Matrix.mul_assoc, matrix_eq_lem_214]
    rw [← Matrix.mul_assoc k, mul_eq_one_comm.1 matrix_linear_eq_lem_662, Matrix.one_mul]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_mem_lem_1780 ((sum_eq_lem_20 x.aut o p t).2 _ (matrix_linear_eq_lem_9022 hy u)), mulVec_mulVec,
      (core_arithmetic_eq_zero_lem_140 o (matrix_linear_eq_lem_1808 o p)).2, one_mulVec]
end MixedShimura.G
