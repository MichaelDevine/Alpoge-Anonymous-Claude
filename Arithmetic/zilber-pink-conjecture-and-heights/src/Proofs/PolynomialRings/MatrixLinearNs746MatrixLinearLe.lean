import Proofs.MatrixLinear.MatrixLinearNs746MatrixLinearLe

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura.MatrixLinearNs746
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MixedShimura.ConvexMeasureNs386
open MatrixLinearNs2372 (artinGaloisDef_1040 AbelianHeightsNs14 ArtinGaloisNs1088 PolynomialRingsNs660 absDef_314 artinGaloisDef_132 coefficientNorm matrixDef_792 matrixDef_106)
open MatrixLinearNs2372.MatrixLinearNs1428 (mvpolyPolySuppDef_10 sym)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 IsMatrixLinearIffPred110 IsMatrixLinearIffPred138 IsDetIffPred6 matrixMatrixDef_14 tau_2 polynomial_rings_eq_lem_2610 matrixLinearDef_1370 absDef_574 MatrixLinearNs2262 MatrixLinearNs1734 matrix_linear_eq_lem_9940)
variable {n : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {χ χ' : IsPolynomialRingsEqPred490 n ℚ} {φ φ' : IsPolynomialRingsEqPred490 n ℂ → ℂ}
abbrev matrix_linear_le_lem_4 (D : SchemesCurvesNs262 n) (μ₀ : IsPolynomialRingsEqPred490 n ℂ) (a : {a // IsMatrixLinearEqPred634 D μ₀ a}) : ℝ := ∑ i, ∑ j, |a.1 i j|
structure ArtinGaloisNs636 (D : SchemesCurvesNs262 n) (μ₀ : IsPolynomialRingsEqPred490 n ℂ) (χ : IsPolynomialRingsEqPred490 n ℚ) (φ : IsPolynomialRingsEqPred490 n ℂ → ℂ) : Prop where
  ho : ∃ f : MatrixLinearNs718 D μ₀ → ℂ, ∀ μ F, IsFrame D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ
  convexMeasureDef_860 : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, (fun a => φ (matrixMatrixDef_14 a.1⁻¹ *ᵥ μ)) ∈ PolynomialRingsNs1260 (matrix_linear_le_lem_4 D μ₀)
  primeDef_258 : ∀ s ∈ G D ℂ 2, ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, φ ((1 + ad D.L ℂ (-s)) *ᵥ μ) = OptimalSubvarieties.complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ s) * φ μ
theorem polynomial_rings_eq_lem_1404 (s : IsPolynomialRingsEqPred490 n ℂ) : OptimalSubvarieties.complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ 0 ⬝ᵥ s) = 1 := by simp [OptimalSubvarieties.complexAnalyticDef_42, matrix_det_eq_lem_2, dotProduct]
theorem ArtinGaloisNs636.c (c : ℂ) : ArtinGaloisNs636 D μ₀ 0 fun _ => c :=
  ⟨⟨fun _ => c, fun _ _ _ => ⟨analyticAt_const, rfl⟩⟩, fun _ _ => (PolynomialRingsNs1260 _).algebraMap_mem c, fun _ _ _ _ => by rw [polynomial_rings_eq_lem_1404, one_mul]⟩
theorem ArtinGaloisNs636.mul (h : ArtinGaloisNs636 D μ₀ χ φ) (h' : ArtinGaloisNs636 D μ₀ χ' φ') : ArtinGaloisNs636 D μ₀ (χ + χ') fun μ => φ μ * φ' μ :=
  ⟨h.ho.elim fun f p => h'.ho.elim fun f' q => ⟨f * f', fun μ F m => ⟨(p μ F m).1.mul (q μ F m).1,
    congrArg₂ (· * ·) (p μ F m).2 (q μ F m).2⟩⟩,
    fun μ m => mul_mem (h.convexMeasureDef_860 μ m) (h'.convexMeasureDef_860 μ m), fun s a μ m => by
      rw [h.primeDef_258 s a μ m, h'.primeDef_258 s a μ m, show matrix_det_eq_lem_2 ℂ (χ + χ') = matrix_det_eq_lem_2 ℂ χ + matrix_det_eq_lem_2 ℂ χ' from funext fun _ => Rat.cast_add _ _, add_dotProduct,
        OptimalSubvarieties.complexAnalyticDef_42, OptimalSubvarieties.complexAnalyticDef_42, OptimalSubvarieties.complexAnalyticDef_42, mul_add, Complex.exp_add, mul_mul_mul_comm]⟩
theorem ArtinGaloisNs636.core_arithmetic_prop_lem_8 {ι : Type} (t : Finset ι) {φ : ι → IsPolynomialRingsEqPred490 n ℂ → ℂ} (h : ∀ i ∈ t, ArtinGaloisNs636 D μ₀ χ (φ i)) : ArtinGaloisNs636 D μ₀ χ fun μ => ∑ i ∈ t, φ i μ :=
  Finset.sum_fn t φ ▸ Finset.sum_induction φ (ArtinGaloisNs636 D μ₀ χ) (fun _ _ h h' => ⟨h.ho.elim fun f p => h'.ho.elim fun f' q =>
    ⟨f + f', fun μ F m => ⟨(p μ F m).1.add (q μ F m).1, congrArg₂ (· + ·) (p μ F m).2 (q μ F m).2⟩⟩, fun μ m => add_mem (h.convexMeasureDef_860 μ m) (h'.convexMeasureDef_860 μ m),
      fun s a μ m => by rw [Pi.add_apply, h.primeDef_258 s a μ m, h'.primeDef_258 s a μ m, Pi.add_apply, mul_add]⟩)
    ⟨(ArtinGaloisNs636.c 0).ho, (ArtinGaloisNs636.c 0).convexMeasureDef_860, fun _ _ _ _ => (mul_zero _).symm⟩ h
theorem ArtinGaloisNs636.prod_eq_lem_2 {ι : Type} {χ : ι → IsPolynomialRingsEqPred490 n ℚ} {φ : ι → IsPolynomialRingsEqPred490 n ℂ → ℂ} (h : ∀ i, ArtinGaloisNs636 D μ₀ (χ i) (φ i)) (β : ι → ℕ) (t : Finset ι) :
    ArtinGaloisNs636 D μ₀ (∑ i ∈ t, β i • χ i) fun μ => ∏ i ∈ t, φ i μ ^ β i := by
  induction t using Finset.cons_induction with
  | empty => exact .c 1
  | cons i t _ ih =>
    simp only [Finset.sum_cons, Finset.prod_cons]
    refine .mul ?_ ih
    induction β i with
    | zero => simpa using ArtinGaloisNs636.c 1
    | succ k integrable_deriv_eq_of_cont_lem => simpa only [pow_succ, succ_nsmul] using integrable_deriv_eq_of_cont_lem.mul (h i)
variable (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D)
include artinGaloisDef_260 h₀
theorem polynomial_rings_exists_lem_388 (a : {a // IsMatrixLinearEqPred634 D μ₀ a}) {μ} (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : matrixMatrixDef_14 a.1⁻¹ *ᵥ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ :=
  ((artinGaloisDef_260 n D μ₀ h₀).1 _ _ a.2 a.2).2.2.2.2.le ⟨μ, m, rfl⟩
theorem ArtinGaloisNs636.computable_eq_lem_4 (h : ArtinGaloisNs636 D μ₀ χ φ) : ∃ f, NormMatrixDetStruct D μ₀ 0 χ f ∧ ∀ μ F, IsFrame D μ₀ μ F → f F = φ μ := by
  obtain ⟨f, p⟩ := h.ho
  refine ⟨f, ⟨fun F ⟨μ, m⟩ => (p μ F m).1.analyticWithinAt, fun μ F m u d => ?_, fun s a μ F m => ?_, fun μ F m => ?_⟩, fun μ F m => (p μ F m).2⟩
  · rw [pow_zero, mul_one, (p μ F m).2]
    refine (p μ (of F * u :) ⟨m.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) d.isUnit).trans m.2.2⟩).2
    change _ * (of F * u) = -(of F * u)
    rw [← Matrix.mul_assoc, m.2.1, Matrix.neg_mul]
  · rw [(p μ F m).2, ← h.primeDef_258 s a μ m.1]
    exact (p _ _ (matrix_linear_exists_lem (matrix_linear_eq_zero_lem_508 a) m (((artinGaloisDef_260 n D μ₀ h₀).2.1 μ m.1).1 _ ((G D ℂ 2).neg_mem a)))).2
  · obtain ⟨C, N, b⟩ := h.convexMeasureDef_860 μ m.1
    refine ⟨C, N, fun a ha => (congrArg _ (p _ _ (matrix_linear_exists_lem (matrix_eq_lem_588 ha) m (polynomial_rings_exists_lem_388 artinGaloisDef_260 h₀ ⟨a, ha⟩ m.1))).2).trans_le ((b ⟨a, ha⟩).trans_eq ?_)⟩
    rw [abs_of_nonneg (by positivity)]
theorem polynomial_rings_eq_lem_3418 {μ} (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : ComplexAnalyticNs166 (PolynomialRingsNs1260 (matrix_linear_le_lem_4 D μ₀)) fun a => matrixMatrixDef_14 a.1⁻¹ *ᵥ μ := by
  obtain ⟨C, N, b⟩ := ((artinGaloisDef_260 n D μ₀ h₀).2.1 μ m).2.2
  have k : CombinatoricsGraphNs978 (PolynomialRingsNs1260 (matrix_linear_le_lem_4 D μ₀)) fun a => matrixMatrixDef_14 a.1 := fun i j => ⟨1, 1, fun a => (norm_real _).trans_le (by
    rw [one_mul, pow_one, Real.norm_eq_abs]; linarith [abs_le_lem_1718 (fun i j => abs_nonneg (a.1 i j)) i j, le_abs_self (matrix_linear_le_lem_4 D μ₀ a)])⟩
  have p := ((poly_coeff_mem_of_mvpoly_lem 1).add (matrixDef_726 fun i => k.IsMatrixDetNeZeroPred8.matrix_linear_eq_lem_10708 (.const μ) toLin'.toLinearMap (LinearMap.proj i))).tensorPower C N
  exact (CombinatoricsGraphNs978.IsMatrixDetNeZeroPred8 (F := fun a : {a // IsMatrixLinearEqPred634 D μ₀ a} => matrixMatrixDef_14 a.1⁻¹) fun i j => p.le fun a => (norm_real _).trans_le
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (b a.1 a.2 i j))).matrix_linear_eq_lem_10708 (.const μ) toLin'.toLinearMap
omit artinGaloisDef_260 h₀ in
theorem artin_galois_prop_lem_1672 {κ : Type} [Fintype κ] {p : IsPolynomialRingsEqPred490 n ℂ → κ → ℂ} (h : ∀ k, (fun z => p z.1 k) ∈
    linear_recurrence_le_lem {z : IsPolynomialRingsEqPred490 n ℂ × MatrixLinearNs718 D μ₀ | IsFrame D μ₀ z.1 z.2} fun z (p : _ × _) => z.2 p.1 p.2) {ψ : (κ → ℂ) → ℂ}
    (a : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, AnalyticAt ℂ ψ (p μ) ∧ ψ (p μ) = φ μ) : ∃ f : MatrixLinearNs718 D μ₀ → ℂ, ∀ μ F, IsFrame D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ := by
  obtain ⟨ω, q⟩ := complex_analytic_mem_lem_14 h
  exact ⟨fun F => ψ (ω fun p => F p.1 p.2), fun μ F m => ⟨(a μ m.1).1.comp_of_eq' ((q (μ, F) m).1.comp_of_eq'
    ((ContinuousLinearMap.pi fun p : _ × _ => (ContinuousLinearMap.proj p.2).comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ => IsPolynomialRingsEqPred490 (matrixLinearDef_510 D μ₀) ℂ) p.1)).analyticAt F) rfl) (q (μ, F) m).2, (congrArg ψ (q (μ, F) m).2).trans (a μ m.1).2⟩⟩
variable {g r : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲) (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38)
def IsArtinGaloisLtPred2 (v : IsPolynomialRingsEqPred490 r ℚ) (i : Fin n) : ℚ := -(v ⬝ᵥ artin_galois_le_lem_2234 (e.ρ (Pi.single i 1)) *ᵥ v) / 2
omit artinGaloisDef_260 h₀ in
theorem convex_measure_eq_lem_1498 {R : Type} [Field R] [CharZero R] (v : IsPolynomialRingsEqPred490 r ℚ) (s : IsPolynomialRingsEqPred490 n R) :
    matrix_det_eq_lem_2 R (IsArtinGaloisLtPred2 e v) ⬝ᵥ s = -(matrix_det_eq_lem_2 R v ⬝ᵥ artin_galois_le_lem_2234 (convexMeasureDef_652 e R s) *ᵥ matrix_det_eq_lem_2 R v) / 2 := by
  rw [show artin_galois_le_lem_2234 (convexMeasureDef_652 e R s) = ∑ i, s i • mvpolyPolyMvpolyDef_106 R (artin_galois_le_lem_2234 (e.ρ (Pi.single i 1))) by
    ext; simp [artin_galois_le_lem_2234, convexMeasureDef_652, mvpolyPolyMvpolyDef_106, Fintype.linearCombination_apply, Matrix.sum_apply], sum_mulVec, dotProduct_sum, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, dotProduct_smul, matrix_linear_eq_of_matrix_lem_546]
  simp only [matrix_det_eq_lem_2, IsArtinGaloisLtPred2, dotProduct, smul_eq_mul]
  push_cast; ring
include a x
theorem polynomial_rings_eq_lem_3322 (M : ℕ) (k) : ArtinGaloisNs636 D μ₀ (IsArtinGaloisLtPred2 e (OptimalSubvarieties.suppCoeffDef k.1)) fun μ => OptimalSubvarieties.co M (e.σ μ).1 k := by
  obtain ⟨-, -, 𝓗, h1, -, -, h2, -⟩ := a.IsMatrixLinearLePred76 g r
  have mvpolyPolyDef_182 := (h1 _).1 (h2 M k)
  have c := fun μ m => matrix_linear_eq_of_mvpoly_poly_lem_4 (IsConvexMeasureExistsPred2 e (μ := μ) m).1.1
  refine ⟨artin_galois_prop_lem_1672 (p := fun μ => mvpolyPolySuppDef_10 (e.σ μ).1) (fun p => (combinatorics_graph_exists_of_mvpoly_poly_lem_4 e a.G.f.val_fld_574 a.l.val_fld_388 a.l.val_fld_5166 artinGaloisDef_260 h₀ x.ch x.aut).1 _ _) fun μ m =>
    ⟨mvpolyPolyDef_182.1 _ ((c μ m).symm ▸ (IsConvexMeasureExistsPred2 e m).1 :), by rw [c μ m]⟩, fun μ m => ?_, fun s h μ m => ?_⟩
  · have := submodule_mem_lem_284 a.l.val_fld_388 a.l.val_fld_1226 a.l.val_fld_5166 (fun b => (IsConvexMeasureExistsPred2 e (polynomial_rings_exists_lem_388 artinGaloisDef_260 h₀ b m)).1) (by
      simp only [fun b => (IsConvexMeasureExistsPred2 e (polynomial_rings_exists_lem_388 artinGaloisDef_260 h₀ b m)).2.2.2]
      exact IsMatrixLinearLePred76 ((polynomial_rings_eq_lem_3418 artinGaloisDef_260 h₀ m).matrix_linear_prop_of_mvpoly_poly_lem_16 ((2 * I) • convexMeasureDef_652 e ℂ)))
      (fun b => matrix_linear_mem_lem_2748 e a.G.f.val_fld_574 a.l.val_fld_388 a.l.val_fld_5166 ((artinGaloisDef_260 n D μ₀ h₀).1 _ _ b.2 b.2).2 m) mvpolyPolyDef_182
    simpa only [fun b => c _ (polynomial_rings_exists_lem_388 artinGaloisDef_260 h₀ b m)] using this
  · have h' := (G D ℂ 2).neg_mem h
    obtain ⟨-, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := shift e a.G.f.val_fld_574 a.l.val_fld_388 a.l.val_fld_5166 artinGaloisDef_260 h₀ m h'
    rw [(((a.b.hB1 g r).1 _ (IsConvexMeasureExistsPred2 e (((artinGaloisDef_260 n D μ₀ h₀).2.1 μ m).1 _ h')).1).2.2.2 M k).1, (((a.b.hB1 g r).1 _ (IsConvexMeasureExistsPred2 e m).1).2.2.2 M k).1,
      p1, p2, core_arithmetic_ne_zero_lem_70, convex_measure_eq_lem_1498, map_neg, show ∀ X : AbelianHeightsNs14 (g + r) ℂ, artin_galois_le_lem_2234 (-X) = -artin_galois_le_lem_2234 X from fun _ => rfl, add_mulVec, neg_mulVec, dotProduct_add,
      dotProduct_neg, add_div, MatrixLinearNs2372.ex, mul_add, Complex.exp_add, ← mul_assoc, mul_comm]
    rfl
theorem polynomial_rings_eq_lem_4012 {θ} (h : θ ∈ B.D.IsNormAbsExistsPred8) : ArtinGaloisNs636 D μ₀ 0 fun μ => θ (e.σ μ).2 := by
  obtain ⟨ψ, p, q⟩ := ((x.matrix_linear_eq_lem_3836 B.D).2.1 θ h.1).2.1
  obtain ⟨C, N, b⟩ := h.2
  refine ⟨artin_galois_prop_lem_1672 (fun k => (combinatorics_graph_exists_of_mvpoly_poly_lem_4 e a.G.f.val_fld_574 a.l.val_fld_388 a.l.val_fld_5166 artinGaloisDef_260 h₀ x.ch x.aut).2 (LinearMap.proj k)) fun μ m =>
    ⟨p _ ⟨_, (IsConvexMeasureExistsPred2 e m).2.1, rfl⟩, (q _ (IsConvexMeasureExistsPred2 e m).2.1).symm⟩, fun μ m => ?_, fun s h μ m => ?_⟩
  · refine (((poly_coeff_mem_of_mvpoly_lem 1).add (matrixDef_726 fun i => (polynomial_rings_eq_lem_3418 artinGaloisDef_260 h₀ m).matrix_linear_prop_of_mvpoly_poly_lem_16 (I • (mvpolyPolyMvpolyDef_106 ℂ e.α).mulVecLin) (LinearMap.proj i))).tensorPower C N).le fun t =>
      (b _ (IsConvexMeasureExistsPred2 e (polynomial_rings_exists_lem_388 artinGaloisDef_260 h₀ t m)).2.1).trans_eq ?_
    congr 3
    exact Eq.trans (by simp [Pi.norm_def, mvpoly_poly_eq_lem_10]) (congrArg _ (IsConvexMeasureExistsPred2 e (polynomial_rings_exists_lem_388 artinGaloisDef_260 h₀ t m)).2.2.1)
  · rw [(shift e a.G.f.val_fld_574 a.l.val_fld_388 a.l.val_fld_5166 artinGaloisDef_260 h₀ m ((G D ℂ 2).neg_mem h)).1, polynomial_rings_eq_lem_1404, one_mul]
theorem polynomial_rings_exists_lem_374 (M : ℕ) (k) : ∃ χ f, NormMatrixDetStruct D μ₀ 0 χ f ∧ ∀ μ F, IsFrame D μ₀ μ F → f F = OptimalSubvarieties.co M (e.σ μ).1 k :=
  ⟨_, (polynomial_rings_eq_lem_3322 artinGaloisDef_260 h₀ e a x M k).computable_eq_lem_4 artinGaloisDef_260 h₀⟩
theorem polynomial_rings_exists_lem_294 {θ} (h : θ ∈ B.D.IsNormAbsExistsPred8) : ∃ f, NormMatrixDetStruct D μ₀ 0 0 f ∧ ∀ μ F, IsFrame D μ₀ μ F → f F = θ (e.σ μ).2 :=
  (polynomial_rings_eq_lem_4012 artinGaloisDef_260 h₀ e a x h).computable_eq_lem_4 artinGaloisDef_260 h₀
omit h₀ in
theorem core_arithmetic_eq_lem_3772 : IsMatrixExistsPred140 := fun g => ⟨1, one_pos, fun M _ _ r 𝔲 𝒟 _ B κ _ θ 𝒯 b n D μ₀ e Γ h₀ _ W ⟨T, s, h_step_hyp_40694⟩ => ⟨T, fun F m => by
  classical
  obtain ⟨k, P, hP, -, rfl⟩ := s m
  obtain ⟨χ, G, t⟩ : ∃ χ : Fin 𝒟.n × κ → IsPolynomialRingsEqPred490 n ℚ, (∀ i, ArtinGaloisNs636 D μ₀ (χ i) fun μ => CoreArithmeticNs3622.artin_galois_exists_lem_240 𝒟.θ θ (e.σ μ) i) ∧
      ∀ y ∈ D.u, ∀ i j, χ i ⬝ᵥ y = χ j ⬝ᵥ y := by
    refine ⟨_, fun i => (ArtinGaloisNs636.prod_eq_lem_2 (polynomial_rings_eq_lem_3322 artinGaloisDef_260 h₀ e a x M) (𝒟.α i.1) _).mul (polynomial_rings_eq_lem_4012 artinGaloisDef_260 h₀ e a x (b.artin_galois_prop_lem_1672 i.2)), fun y m i j => ?_⟩
    obtain ⟨S, hS, q⟩ := ((a.l.val_fld_388 g r).2.2.1 𝔲 _).1 ((e.IsMatrixSumEqPred2.2 _).2 ⟨y, m, rfl⟩)
    have := fun v => convex_measure_eq_lem_1498 e v y
    simp only [matrix_eq_lem_1438, matrix_linear_eq_lem_12174, q, core_arithmetic_eq_lem_17528] at this
    simp only [add_zero, sum_dotProduct, smul_dotProduct, this]
    simp only [nsmul_eq_mul, ← mul_div_assoc, mul_neg, ← Finset.sum_div, Finset.sum_neg_distrib]
    exact congrArg (-· / 2) ((𝒟.hom _ _).2 S hS)
  let ι := fun β : Fin 𝒟.n × κ →₀ ℕ => 0 + ∑ i ∈ β.support, β i • χ i
  choose f p q using fun c => (ArtinGaloisNs636.core_arithmetic_prop_lem_8 (χ := c) (P.support.filter (ι · = c))
    (φ := fun β μ => P.coeff β * ∏ i ∈ β.support, CoreArithmeticNs3622.artin_galois_exists_lem_240 𝒟.θ θ (e.σ μ) i ^ β i) fun β m => by
      rw [← (Finset.mem_filter.1 m).2]; exact (ArtinGaloisNs636.c _).mul (ArtinGaloisNs636.prod_eq_lem_2 G β β.support)).computable_eq_lem_4 artinGaloisDef_260 h₀
  refine ⟨0, P.support.image ι, f, fun c m => ⟨p c, fun c' m' y u => ?_⟩, fun μ F h => ?_⟩
  · obtain ⟨τ, z⟩ : ∃ τ, ∀ i, χ i ⬝ᵥ y = τ := (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => t y u i j⟩
    suffices ∀ c ∈ P.support.image ι, c ⬝ᵥ y = k • τ from (this c m).trans (this c' m').symm
    refine Finset.forall_mem_image.2 fun β m => ?_
    simp only [ι, zero_add, sum_dotProduct, smul_dotProduct, z, ← Finset.sum_smul, ← hP.degree_eq_sum_deg_support m]
  · simp only [fun c => q c μ F h]
    rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem ι m, MvPolynomial.eval_eq], h_step_hyp_40694⟩⟩
end MixedShimura.MatrixLinearNs746
