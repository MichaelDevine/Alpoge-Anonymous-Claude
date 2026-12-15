import Proofs.MatrixLinear.MatrixLinearNs1944MatrixLinearNe
import Proofs.MatrixLinear.UFinrankExists70

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SchemesCurvesNs.MatrixLinearNs1944
open Matrix Set Complex Filter Topology PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs2422
variable {D : PolynomialRingsNs280} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {G G' : CoreArithmeticNs1920 D.n ℂ} {u w : IsPolynomialRingsEqPred490 D.n ℂ} {a b : ℂ}

theorem matrix_linear_eq_lem_394 (h : ConvexMeasureNs1494 y a u) : D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ u = (-(2⁻¹ * (I * a + a * a))) • u := by
  simp only [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, neg_mulVec, smul_mulVec, add_mulVec, sq, ← mulVec_mulVec, show D.artinGaloisDef_152 y *ᵥ u = a • u from h, mulVec_smul]
  module
theorem matrix_linear_eq_lem_3492 (h : ConvexMeasureNs1494 y (-I) u) : D.pm y *ᵥ u = u := by
  simp only [PolynomialRingsNs280.pm, smul_mulVec, sub_mulVec, sq, ← mulVec_mulVec, show D.artinGaloisDef_152 y *ᵥ u = -I • u from h, mulVec_smul, smul_smul, ← sub_smul]
  rw [show (2 : ℂ)⁻¹ * (I * -I - -I * -I) = 1 by linear_combination -I_mul_I, one_smul]
theorem matrix_linear_eq_lem_6248 (g : L.MatrixLinearNs2814 D.L G) (e : G *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y') : G * D.pm y = D.pm y' * G ∧ G * D.mvpoly_poly_coeff_ne_zero_lem y = D.mvpoly_poly_coeff_ne_zero_lem y' * G := by
  have a : G * D.artinGaloisDef_152 y = D.artinGaloisDef_152 y' * G := by rw [PolynomialRingsNs280.artinGaloisDef_152, g, e, PolynomialRingsNs280.artinGaloisDef_152]
  have b : G * D.artinGaloisDef_152 y ^ 2 = D.artinGaloisDef_152 y' ^ 2 * G := by rw [sq, sq, ← mul_assoc, a, mul_assoc, a, mul_assoc]
  simp only [PolynomialRingsNs280.pm, PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, add_mul, a, b, and_self]
theorem matrix_norm_eq_lem_10 (g : L.MatrixLinearNs2814 D.L G) (i : G * G' = 1) (e₀ : G *ᵥ mvpoly_poly_eq_lem_10 D.y₀ = mvpoly_poly_eq_lem_10 D.y₀) (e : G *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y') :
    D.co D.y₀ y' = G *ᵥ D.co D.y₀ y := by
  have n := isUnit_det_of_right_inverse i
  have a := (matrix_linear_eq_lem_6248 g e).1
  have b := (matrix_linear_eq_lem_6248 g e₀).1
  have c : D.pm y' * D.pm D.y₀ + (1 - D.pm y') * (1 - D.pm D.y₀) = G * (D.pm y * D.pm D.y₀ + (1 - D.pm y) * (1 - D.pm D.y₀)) * G⁻¹ := by
    rw [← mul_nonsing_inv_cancel_right G (_ + _) n]
    congr 1
    linear_combination (norm := noncomm_ring) a + b - 2 * (a * D.pm D.y₀) - 2 * (D.pm y' * b)
  rw [PolynomialRingsNs280.co, PolynomialRingsNs280.co, c, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ n, mulVec_smul, ← congrArg (D.pm y' *ᵥ ·) e₀]
  simp only [mulVec_mulVec, ← a, mul_assoc, nonsing_inv_mul_cancel_left _ _ n]
theorem det_eq_lem_288 (ch : N.PolynomialRingsMapsNs) (g : L.MatrixLinearNs2814 D.L G) (e₀ : G *ᵥ mvpoly_poly_eq_lem_10 D.y₀ = mvpoly_poly_eq_lem_10 D.y₀) (h : y ∈ D.X) :
    D.detDef_26 G y = (G * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ + (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀)).det := by
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have x : ConvexMeasureNs1494 D.y₀ (-I) (D.co D.y₀ y) := (((ch D).1 _ sumDef_200).2 y h).1 ▸ matrix_linear_mem_lem_204 sumDef_200 _
  rw [PolynomialRingsNs280.detDef_26, ← (matrix_linear_eq_lem_6248 g e₀).2, mul_assoc, mul_assoc]
  refine congrArg (fun M => (G * M + (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀)).det) (ext_iff_mulVec.2 fun v => ?_)
  have p := matrix_linear_eq_lem_9022 sumDef_200 v
  simp only [PolynomialRingsNs280.e2, sq, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul, matrix_linear_eq_lem_394 p, matrix_linear_eq_lem_394 (x.matrix_linear_le_of_matrix_lem_2 p),
    matrix_linear_eq_lem_394 (x.matrix_linear_le_of_matrix_lem_2 (x.matrix_linear_le_of_matrix_lem_2 p))]
  simp [← two_mul]
theorem matrix_det_eq_lem_134 {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (IsPolynomialRingsEqPred490 D.n ℂ)) {d : ι → ℂ} (h : ∀ i, G *ᵥ e i = d i • e i) :
    G.det = ∏ i, d i := by
  classical
  rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix e, ← det_diagonal]
  exact congrArg det (Matrix.ext fun i j => by
    by_cases q : i = j <;> simp [LinearMap.toMatrix_apply, h, q])
theorem matrix_linear_eq_lem_14102 {𝔱} (ρ : ArtinGaloisNs2632 D 𝔱) (g : L.MatrixLinearNs2814 D.L G) (i : G * G' = 1) {l : _ → ℂ} (h : ∀ k, G *ᵥ ρ.e k = l k • ρ.e k) (σ) :
    l (σ, 2) * l (σ, 0) = 1 := by_contra fun z => by
  have k : ∀ j, ρ.e j ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ ρ.e (σ, 0) = 0 := fun j => by_contra fun d => by
    have t := matrix_eq_lem_1636 (L := D.L) (ρ.e (σ, 1)) (ρ.e j) (ρ.e (σ, 0))
    rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, ← neg_smul, smul_eq_mul, smul_eq_mul, mul_left_inj' d] at t
    obtain ⟨τ, c⟩ := j
    obtain rfl : σ = τ := by_contra fun q => by simp [q] at t
    obtain rfl : c = 2 := Fin.ext (Nat.cast_injective (R := ℂ) (by simp at t ⊢; linear_combination -t))
    have := congrArg (fun M => ρ.e (σ, 2) ⬝ᵥ M *ᵥ ρ.e (σ, 0)) (g.matrix_linear_mem_lem_2370 i)
    simp only [← mulVec_mulVec] at this
    rw [dotProduct_mulVec _ Gᵀ, vecMul_transpose, h, h, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
      mul_eq_right₀ d] at this
    exact z this
  refine ρ.e.ne_zero (σ, 0) (eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 (R := ℂ) D.mem) (dotProduct_eq_zero_iff.1 fun v => ?_))
  rw [dotProduct_comm, ← ρ.e.sum_repr v]
  simp only [sum_dotProduct, smul_dotProduct, k, smul_zero, Finset.sum_const_zero]
theorem sum_eq_lem_1844 {𝔱} (ρ : ArtinGaloisNs2632 D 𝔱) (i) : ConvexMeasureNs1494 D.y₀ (-I * ∑ j, LinearRecurrenceNs94.wt (ρ.J j) i) (ρ.e i) := by
  have := congrArg (fun x => -I • ArtinGaloisNs2422.matrixDef_478 D.L ℂ x *ᵥ ρ.e i) ρ.matrix_linear_eq_lem_1488
  simp only [map_sum, map_smul, sum_mulVec, smul_mulVec, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at this
  refine this.trans ?_
  rw [mul_smul, Finset.sum_smul]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => ρ.wt _ _)
theorem det_sum_prod_eq_lem {𝔱} (ρ : ArtinGaloisNs2632 D 𝔱) (j c) : ∑ k, LinearRecurrenceNs94.wt (ρ.J k) (ρ.J j, c) = 1 - (c.1 : ℂ) := by simp [LinearRecurrenceNs94.wt]
theorem matrix_det_eq_lem_140 {𝔱} (ρ : ArtinGaloisNs2632 D 𝔱) (g : L.MatrixLinearNs2814 D.L G) (i : G * G' = 1) {l : _ → ℂ} (h : ∀ k, G *ᵥ ρ.e k = l k • ρ.e k) :
    (G * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ + (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀)).det * ∏ j, l (ρ.J j, 0) = 1 := by
  have a := matrix_det_eq_lem_134 (G := G * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ + (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀)) ρ.e (d := fun k => 1 + (l k - 1) * (2⁻¹ * ((∑ j, LinearRecurrenceNs94.wt (ρ.J j) k) *
    ((∑ j, LinearRecurrenceNs94.wt (ρ.J j) k) - 1)))) fun k => by
      rw [add_mulVec, sub_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_394 (sum_eq_lem_1844 ρ k), mulVec_smul, h, one_mulVec]
      generalize ∑ j, LinearRecurrenceNs94.wt (ρ.J j) k = c
      rw [show I * (-I * c) + -I * c * (-I * c) = -(c * (c - 1)) by linear_combination (c * c - c) * I_mul_I]
      module
  rw [a, ← Fintype.prod_of_injective (fun j => (ρ.J j, (2 : Fin 3))) (fun i j q => ρ.J.injective (congrArg Prod.fst q))
    (fun j => l (ρ.J j, 2)) _ ?_ fun j => ?_, ← Finset.prod_mul_distrib]
  · simp only [matrix_linear_eq_lem_14102 ρ g i h, Finset.prod_const_one]
  · rintro ⟨σ, c⟩ q
    by_cases z : σ ∈ range ρ.J
    · obtain ⟨j, rfl⟩ := z
      rw [det_sum_prod_eq_lem]
      fin_cases c
      · simp
      · simp
      · exact (q ⟨j, rfl⟩).elim
    · rw [Finset.sum_eq_zero fun j _ => LinearRecurrenceNs94.abs_eq_lem_1320 fun r => z ⟨j, r⟩]; simp
  · rw [det_sum_prod_eq_lem, show (((2 : Fin 3).1 : ℕ) : ℂ) = 2 by simp]
    ring

section
variable {ψ : IsPolynomialRingsEqPred490 D.n ℂ → IsPolynomialRingsEqPred490 D.n ℝ} {O : Set (IsPolynomialRingsEqPred490 D.n ℂ)} (matrix_linear_le_lem_2040 : IsOpen O)
  (polynomial_rings_le_lem_1078 : D.co D.y₀ '' D.X = O ∩ LinearMap.range (D.pm D.y₀).mulVecLin) (p : ∀ y ∈ D.X, ψ (D.co D.y₀ y) = y)
theorem mvpoly_poly_supp_eq_zero_lem_18 : D.co D.y₀ D.y₀ = 0 := by rw [PolynomialRingsNs280.co, (matrix_linear_eq_zero_lem_1424 D.y₀).pm (by simp), mulVec_zero, smul_zero]
include matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 p
theorem sum_ne_zero_of_abs_lem (h : D.pm D.y₀ *ᵥ u = u) : ∀ᶠ s : ℂ in 𝓝 0, ψ (s • u) ∈ D.X ∧ D.co D.y₀ (ψ (s • u)) = s • u := by
  refine ((continuous_id.smul (continuous_const (y := u))).continuousAt.eventually_mem (s := O) (matrix_linear_le_lem_2040.mem_nhds ?_)).mono fun s m => ?_
  · exact (polynomial_rings_le_lem_1078.le ⟨_, mem_connectedComponentIn D.mem, mvpoly_poly_supp_eq_zero_lem_18.trans (zero_smul ℂ u).symm⟩).1
  · obtain ⟨y, core_arithmetic_le_lem_1694, y2 : _ = s • u⟩ := polynomial_rings_le_lem_1078.ge ⟨m, s • u, (mulVec_smul _ _ _).trans (congrArg _ h)⟩
    rw [← y2, p y core_arithmetic_le_lem_1694]
    exact ⟨core_arithmetic_le_lem_1694, rfl⟩
theorem val_iff_lem_160 (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) {F} (f : D.ComplexAnalyticNs154 F) : ∃ Λ : IsPolynomialRingsEqPred490 D.n ℂ →L[ℂ] ℂ, ∀ u, D.pm D.y₀ *ᵥ u = u →
    HasDerivAt (fun s : ℂ => F (ψ (s • u))) (Λ u) 0 := by
  obtain ⟨φ, a, b⟩ := ((ho D).2.1 F f).2.1
  refine ⟨fderiv ℂ φ 0, fun u h => HasDerivAt.congr_of_eventuallyEq ?_ ((sum_ne_zero_of_abs_lem matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 p h).mono fun s m => (b _ m.1).trans
    (congrArg φ m.2))⟩
  simpa only [Function.comp_def, one_smul, id] using (a 0 ⟨_, mem_connectedComponentIn D.mem, mvpoly_poly_supp_eq_zero_lem_18⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id (0 : ℂ)).smul_const u) (zero_smul ℂ u).symm
theorem matrix_linear_eq_zero_of_has_deriv_lem {M : ℕ} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base M θ 𝒯) (h : D.pm D.y₀ *ᵥ u = u)
    (d : ∀ (ε : ℂ) i, HasDerivAt (fun s : ℂ => θ (ψ (s • ε • u)) i) (ε * a * θ D.y₀ i) 0) : u = 0 := by_contra fun z => by
  obtain ⟨ε, e0, e⟩ := Metric.eventually_nhds_iff_ball.1 (sum_ne_zero_of_abs_lem matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 p h)
  have z' := smul_ne_zero (ofReal_ne_zero.2 e0.ne') z
  replace e : ∀ t ∈ Metric.ball (0 : ℂ) 1, ψ (t • (ε : ℂ) • u) ∈ D.X ∧ D.co D.y₀ (ψ (t • (ε : ℂ) • u)) = t • (ε : ℂ) • u := fun t m => by
    rw [smul_smul]
    refine e _ ?_
    rw [mem_ball_zero_iff] at m ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg e0.le]
    exact mul_lt_of_lt_one_left e0 m
  replace d := d ε
  generalize (ε : ℂ) • u = u at e d z'
  have matrix_linear_eq_lem_4104 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have polynomial_rings_eq_lem_4406 : (2 : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_inv, Complex.norm_ofNat]; norm_num
  refine z' (funext fun i => Eq.trans ?_ (B.core_arithmetic_eq_lem_19028 (fun t => ψ (t • u)) ⟨fun i => (differentiableOn_id.mul_const (u i)).congr fun t m =>
    congrFun (e t m).2 i, fun t m => (e t m).1, _, polynomial_rings_eq_lem_4406, fun q => z' ?_⟩ (ε * a) (fun i => ?_) i))
  · exact ((hasDerivAt_mul_const (u i)).congr_of_eventuallyEq (mem_of_superset (Metric.isOpen_ball.mem_nhds matrix_linear_eq_lem_4104) fun t m =>
      congrFun (e t m).2 i)).deriv.symm
  · simpa using (e _ polynomial_rings_eq_lem_4406).2.symm.trans ((congrArg (D.co D.y₀) q).trans (e _ matrix_linear_eq_lem_4104).2)
  · rw [(d i).deriv, zero_smul, ← mvpoly_poly_supp_eq_zero_lem_18, p _ (mem_connectedComponentIn D.mem)]
end
theorem artin_galois_prop_lem_1672 {T : CombinatoricsGraphNs618} (o : ArtinGaloisNs300 T D) (t : ℂˣ) (f : T.R) : D.ComplexAnalyticNs154 fun y => T.ev (t • o.sec y) f := by
  obtain ⟨N, g, a, rfl⟩ := T.matrixLinearDef_1292 f
  choose φ b c using fun j => diff_prop_of_deriv_lem o (a j)
  exact ⟨fun v => ∑ j ∈ Finset.range N, t.1 ^ j * φ j v, DifferentiableOn.fun_sum fun j _ => (b j).const_mul _, fun y m =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => (a j t _).trans (congrArg _ (c j y m)))⟩
theorem tor {T : CombinatoricsGraphNs618} (o : ArtinGaloisNs300 T D) {𝔱} (ρ : ArtinGaloisNs2632 D 𝔱) {δ} (h : ∀ a ∈ 𝔱, o.mat δ *ᵥ a = a) : L.MatrixLinearNs2814 D.L (CoreArithmeticNs3762.coeff_deg_sum_mem_lem (o.mat δ)) ∧
    CoreArithmeticNs3762.coeff_deg_sum_mem_lem (o.mat δ) *ᵥ mvpoly_poly_eq_lem_10 D.y₀ = mvpoly_poly_eq_lem_10 D.y₀ ∧ ∃ l : _ → ℂ, ∀ i, CoreArithmeticNs3762.coeff_deg_sum_mem_lem (o.mat δ) *ᵥ ρ.e i = l i • ρ.e i := by
  have g : L.MatrixLinearNs2814 D.L (CoreArithmeticNs3762.coeff_deg_sum_mem_lem (o.mat δ)) := Top.U.MatrixLinearNs2806.matrix_det_eq_lem_2 ℂ ((o.inj.2 _).1 ⟨δ, rfl⟩).choose_spec.2.1.1
  have f : ∀ σ, CoreArithmeticNs3762.coeff_deg_sum_mem_lem (o.mat δ) *ᵥ ρ.e (σ, 1) = ρ.e (σ, 1) := fun σ => Submodule.span_le
    (p := LinearMap.eqLocus (CoreArithmeticNs3762.coeff_deg_sum_mem_lem (o.mat δ)).mulVecLin .id).2 (image_subset_iff.2 fun a m =>
      (Top.U.matrix_linear_eq_of_matrix_lem_294 (R := ℂ) _ a).trans (congrArg _ (h a m))) (ρ.tor σ)
  refine ⟨g, smul_right_injective _ I_ne_zero ?_, Classical.skolem.1 (LinearRecurrenceNs94.core_arithmetic_eq_lem_7054 ρ.wt g f)⟩
  simp only [← mulVec_smul, ρ.matrix_linear_eq_lem_1488, mulVec_sum, f]

theorem matrix_linear_eq_lem_5332 (ch : N.PolynomialRingsMapsNs) (matrix_linear_le_lem_368 : AbelianHeightsNs16.IsDiffExistsPred10) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) : IsMatrixLinearExistsPred460 := fun D 𝔱 ρ C M T o m ⟨b, _⟩ M0 LinearRecurrenceNs110 is x polynomialRingsDef_452 => by
  obtain ⟨-, -, -, ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩, ψ, -, p⟩ := matrix_linear_le_lem_368 D
  have sumDef_200 := b.1.1
  have B := (C.base M M0 LinearRecurrenceNs110).1
  obtain ⟨t, rfl⟩ : ∃ t : ℂˣ, x = t • o.sec D.y₀ := polynomialRingsDef_452 ▸ matrix_linear_eq_lem_2972 o x
  choose Λ hΛ using fun f => val_iff_lem_160 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 p ho (artin_galois_prop_lem_1672 o t f)
  have polynomial_rings_eq_lem_1186 : ∀ u : IsPolynomialRingsEqPred490 D.n ℂ, ψ ((0 : ℂ) • u) = D.y₀ := fun u => by rw [zero_smul, ← mvpoly_poly_supp_eq_zero_lem_18, p _ sumDef_200]
  have combinatorics_graph_eq_lem_5482 : ∀ j, D.pm D.y₀ *ᵥ ρ.e (ρ.J j, 0) = ρ.e (ρ.J j, 0) := fun j => matrix_linear_eq_lem_3492 (by simpa [det_sum_prod_eq_lem] using sum_eq_lem_1844 ρ (ρ.J j, 0))
  refine ⟨fun i => ⟨⟨fun f => Λ f (ρ.e (ρ.J (i.cast o.can.2), 0)), fun f f' => (hΛ _ _ (combinatorics_graph_eq_lem_5482 _)).unique (by
    simpa only [map_add] using (hΛ f _ (combinatorics_graph_eq_lem_5482 _)).fun_add (hΛ f' _ (combinatorics_graph_eq_lem_5482 _)))⟩, fun c f => (hΛ _ _ (combinatorics_graph_eq_lem_5482 _)).unique (by
      simp only [map_smul]; exact (hΛ f _ (combinatorics_graph_eq_lem_5482 _)).const_mul c.1)⟩, ⟨fun i f f' => (hΛ _ _ (combinatorics_graph_eq_lem_5482 _)).unique ?_, fun c₀ c h => ?_⟩,
    fun δ h => ?_⟩
  · have := (hΛ f' _ (combinatorics_graph_eq_lem_5482 (i.cast o.can.2))).fun_mul (hΛ f _ (combinatorics_graph_eq_lem_5482 (i.cast o.can.2)))
    simp only [polynomial_rings_eq_lem_1186, ← map_mul, mul_comm f', mul_comm (Λ f' _)] at this
    exact this
  · refine funext (Fintype.linearIndependent_iff.1 (ρ.e.linearIndependent.comp (fun i => (ρ.J (Fin.cast o.can.2 i), 0))
      fun i j q => Fin.cast_injective _ (ρ.J.injective (congrArg Prod.fst q))) c ?_)
    simp only [Function.comp_apply]
    have pu : D.pm D.y₀ *ᵥ ∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0) = ∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0) := by
      simp only [mulVec_sum, mulVec_smul, combinatorics_graph_eq_lem_5482]
    replace h : ∀ j, Λ (m.z j) (∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0)) = -(c₀ * T.ev (t • o.sec D.y₀) (m.z j)) := fun j => by
      simp only [map_sum, map_smul, smul_eq_mul]; exact eq_neg_of_add_eq_zero_right (h j)
    obtain ⟨a, e, v, -⟩ := is.prodDef_104
    obtain ⟨k, linear_recurrence_eq_lem_476 : C.θ M D.y₀ k ≠ 0⟩ := Function.ne_iff.1 (B.model.ne _ sumDef_200)
    choose Θ hΘ using fun i => val_iff_lem_160 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 p ho (B.artin_galois_prop_lem_1672 i).1
    have r : ∀ y ∈ D.X, ∃ s, s ≠ 0 ∧ ∀ i, T.ev (t • o.sec y) (m.z (e.symm (Fin.cons i fun _ => k))) = s * (C.θ M y i * C.θ M y k ^ a) :=
      fun y q => (v (t • o.sec y)).imp fun s w => ⟨artin_galois_ne_zero_lem_200 m w, fun i => by
        rw [w, matrix_linear_ne_zero_lem_240, matrix_linear_eq_lem_4934, (o.sc y q).1, e.apply_symm_apply, Fin.prod_univ_succ]; simp⟩
    refine matrix_linear_eq_zero_of_has_deriv_lem matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 p B pu (a := Θ k (∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0)) / C.θ M D.y₀ k) fun ε i =>
      (hΘ i _ (by rw [mulVec_smul, pu])).congr_deriv ?_
    have := (((hΛ (m.z (e.symm (Fin.cons i fun _ => k))) _ pu).fun_mul (hΘ k _ pu)).congr_of_eventuallyEq
      ((sum_ne_zero_of_abs_lem matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 p pu).mono fun s q => by obtain ⟨_, -, w⟩ := r _ q.1; simp only [w]; ring)).unique
      ((hΛ (m.z (e.symm (Fin.cons k fun _ => k))) _ pu).fun_mul (hΘ i _ pu))
    obtain ⟨s, s0, w⟩ := r _ sumDef_200
    simp only [polynomial_rings_eq_lem_1186, h, w] at this
    rw [map_smul, smul_eq_mul, mul_assoc, div_mul_eq_mul_div]
    exact congrArg _ (eq_div_of_mul_eq linear_recurrence_eq_lem_476 (mul_left_cancel₀ (mul_ne_zero s0 (pow_ne_zero a linear_recurrence_eq_lem_476)) (by linear_combination -this)))
  obtain ⟨g, e₀, l, hl⟩ := tor o ρ h
  have i : CoreArithmeticNs3762.coeff_deg_sum_mem_lem (o.mat δ) * CoreArithmeticNs3762.coeff_deg_sum_mem_lem (o.mat δ⁻¹) = 1 := (Top.U.matrix_eq_lem_2100 _ _).symm.trans (by
    rw [← map_mul, mul_inv_cancel, map_one]; exact Top.U.matrix_eq_lem_1778)
  have cg : ∀ y, CoreArithmeticNs3762.coeff_deg_sum_mem_lem (o.mat δ) *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (o.mat δ) y) := fun y => ((matrix_linear_eq_of_matrix_lem_1158 _ y).trans (congrArg (· *ᵥ mvpoly_poly_eq_lem_10 y)
    (Matrix.ext fun i j => ofReal_ratCast _))).symm
  obtain ⟨s, -, s2⟩ := (o.sc _ sumDef_200).2 δ
  have s1 : ∀ y ∈ D.X, s • δ • t • o.sec y = t • o.sec (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (o.mat δ) y) := fun y q => by
    obtain ⟨s', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (o.sc y q).2 δ
    rw [witt_subspace_eq_lem_336, T.polynomialRingsDef_124, smul_comm, Units.ext (core_arithmetic_exists_lem_182.trans (by rw [s2, det_eq_lem_288 ch g e₀ q, det_eq_lem_288 ch g e₀ sumDef_200]))]
  refine ⟨s, fun σ => l (σ, 0), fun σ => hl _, ?_, ?_, fun Φ P i f => (hΛ _ _ (combinatorics_graph_eq_lem_5482 _)).unique ?_, fun δ' h' => ?_⟩
  · rw [s2, det_eq_lem_288 ch g e₀ sumDef_200, ← mul_pow, matrix_det_eq_lem_140 ρ g i hl, one_pow]
  · rw [s1 _ sumDef_200, show CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (o.mat δ) D.y₀ = D.y₀ from funext fun k => ofReal_injective (congrFun ((cg _).symm.trans e₀) k)]
  · refine ((hΛ f (l (ρ.J (i.cast o.can.2), 0) • ρ.e _) (by rw [mulVec_smul, combinatorics_graph_eq_lem_5482])).congr_deriv (map_smul _ _ _)).congr_of_eventuallyEq
      ((sum_ne_zero_of_abs_lem matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 p (combinatorics_graph_eq_lem_5482 (i.cast o.can.2))).mono fun r q => ?_)
    have := p (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (o.mat δ) _) (((o.inj.2 _).1 ⟨δ, rfl⟩).choose_spec.2.1.2 _ q.1)
    rw [matrix_norm_eq_lem_10 g ‹_› e₀ (cg _), q.2, mulVec_smul, hl] at this
    simp only [P _ f, s1 _ q.1, this]
  · obtain ⟨-, -, l', hl'⟩ := tor o ρ h'
    refine o.inj.1 (map_injective (Rat.cast_injective (α := ℂ)) ?_)
    simp only [map_mul]
    exact (Top.U.matrix_eq_lem_2100 _ _).trans ((LinearRecurrenceNs94.matrix_eq_lem_776 ρ.e fun k => show (CoreArithmeticNs3762.coeff_deg_sum_mem_lem _ * CoreArithmeticNs3762.coeff_deg_sum_mem_lem _) *ᵥ _ = (CoreArithmeticNs3762.coeff_deg_sum_mem_lem _ * CoreArithmeticNs3762.coeff_deg_sum_mem_lem _) *ᵥ _ by
      simp only [← mulVec_mulVec, hl, hl', mulVec_smul, smul_smul, mul_comm]).trans (Top.U.matrix_eq_lem_2100 _ _).symm)
end PureShimura.SchemesCurvesNs.MatrixLinearNs1944
