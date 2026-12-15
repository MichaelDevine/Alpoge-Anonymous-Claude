import Proofs.MatrixLinear.CoreArithmeticNs1206PolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.CoreArithmeticNs1206
open Matrix MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv IsFinrankEqZeroPred ContainsSpecialLinear matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 IsSumEqZeroPred4 IsArtinGaloisExistsPred334 CoreArithmeticNs812 AbelianHeightsNs314 CoreArithmeticNs1252 ConvexMeasureNs58 IsValExistsPred)
open Filter Topology Complex PureShimura.L
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {M p j : ℕ} {c y : IsPolynomialRingsEqPred490 D.n ℝ} {V : ValuationSubring ℂ} {ξ : IsPolynomialRingsEqPred490 D.n ℂ}

theorem matrix_linear_eq_lem_2138 (h : y ∈ D.X) : D.pm y * D.artinGaloisDef_152 y = -I • D.pm y ∧ D.pm y * D.pm y = D.pm y := by
  have a : D.pm y * D.artinGaloisDef_152 y = -I • D.pm y := by
    rw [PolynomialRingsNs280.pm, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, ← sq, show D.artinGaloisDef_152 y ^ (2 + 1) = -D.artinGaloisDef_152 y from matrix_linear_eq_lem_2648 (connectedComponentIn_subset _ _ h)]
    match_scalars <;> ring_nf
    simp; norm_num
  refine ⟨a, ?_⟩
  nth_rw 2 [PolynomialRingsNs280.pm]
  rw [mul_smul_comm, mul_sub, mul_smul_comm, sq, ← mul_assoc, a, smul_mul_assoc, a]
  match_scalars; ring_nf; simp
theorem matrix_linear_eq_lem_3300 {f : T.R} (d : T.PolynomialRingsNs64 j f) : D.ComplexAnalyticNs154 fun y => T.ev (o.sec y) f :=
  let ⟨_, a, b⟩ := T.val_lt_lem_294 f
  let ⟨M, M0, h⟩ := (o.op _).1 a
  ((o.polynomial_rings_iff_lem_218 M j _ M0).2 ⟨1, 1, fun _ => f, fun _ => ⟨d, fun a γ k e => b a (h a γ k e)⟩, by simp⟩).1.1
theorem matrix_linear_eq_lem_7164 (u0 : IsArtinGaloisEqPred1428) (G : ArtinGaloisNs636 m V p) {a I} (k : a ∈ m.χ) {γ : ℂ → T.X} (u : T.ev (γ 0) (complexAnalyticDef_2 m a I) ≠ 0)
    (h : ∀ j f, T.PolynomialRingsNs64 j f → DifferentiableAt ℂ (fun s => T.ev (γ s) f) 0) (z : ∀ b, deriv (fun s => T.ev (γ s) (m.z (I b))) 0 = 0) (f : T.R) :
    deriv (fun s => T.ev (γ s) f) 0 = 0 := by
  have d : ∀ f, DifferentiableAt ℂ (fun s => T.ev (γ s) f) 0 := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.matrixLinearDef_1292 f
    simp only [map_sum]
    exact .fun_sum fun j _ => h j _ (a j)
  letI : Module T.R ℂ := Module.compHom ℂ (T.ev (γ 0) : T.R →+* ℂ)
  obtain ⟨N, z⟩ := (u0 T m V p G a k I ℂ).1 (AddMonoidHom.mk' (fun f => deriv (fun s => T.ev (γ s) f) 0) fun f g => by
      simp only [map_add, deriv_fun_add (d f) (d g)]) (fun f g => by
      show deriv _ _ = T.ev (γ 0) f * deriv _ _ + T.ev (γ 0) g * deriv _ _
      simp only [map_mul, deriv_fun_mul (d f) (d g)]; ring)
    (fun a => show deriv _ _ = 0 by simp only [AlgHom.commutes, deriv_const]) z f
  exact (mul_eq_zero.1 z).resolve_left fun t => u (pow_eq_zero_iff'.1 ((map_pow (T.ev (γ 0)) _ N).symm.trans t)).1
theorem prodDef_104 (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (is : Is o 1 C M m) {w} (a : D.ArtinGaloisNs2220 w) {γ : ℂ → T.X} (e : ∀ᶠ t in 𝓝 0, o.pr (γ t) = w t)
    (h : ∀ i, HasDerivAt (fun s => T.ev (γ s) (m.z i)) 0 0) (i) : deriv (fun t => D.co D.y₀ (w t) i) 0 = 0 := by
  obtain ⟨n, ε, v, -⟩ := is.prodDef_104
  have B := (C.base M M0 LinearRecurrenceNs110).1
  obtain ⟨i₀, i0⟩ := prod_ne_zero_lem_6 m (γ 0)
  have d := fun k => (diff_eq_lem_52 (B.artin_galois_prop_lem_1672 k).1 a.2.1 (diff_eq_lem_36 a)).hasDerivAt
  simp only [show ∀ y, mvpoly_poly_eq_lem_4 (D' := D) 1 y = y from fun y => (congrArg (· *ᵥ y) matrix_eq_lem_870).trans (one_mulVec y), Fin.prod_univ_succ] at v
  have z : C.θ M (w 0) (ε i₀ 0) ≠ 0 := let ⟨_, v⟩ := v (γ 0); e.self_of_nhds ▸ left_ne_zero_of_mul (right_ne_zero_of_mul (v i₀ ▸ i0))
  refine B.core_arithmetic_eq_lem_19028 w a (deriv (fun t => C.θ M (w t) (ε i₀ 0)) 0 / C.θ M (w 0) (ε i₀ 0)) (fun k => ?_) i
  have q : (fun s => T.ev (γ s) (m.z i₀) * C.θ M (w s) k) =ᶠ[𝓝 0]
      fun s => T.ev (γ s) (m.z (ε.symm (Fin.cons k (Fin.tail (ε i₀))))) * C.θ M (w s) (ε i₀ 0) := e.mono fun s e => by
    obtain ⟨u, v⟩ := v (γ s)
    simp only [v, e, ε.apply_symm_apply, Fin.cons_zero, Fin.cons_succ, Fin.tail]; ring
  have q0 := q.self_of_nhds
  have := ((h i₀).fun_mul (d k)).unique (((h _).fun_mul (d _)).congr_of_eventuallyEq q)
  rw [div_mul_eq_mul_div, eq_div_iff z]
  refine mul_left_cancel₀ i0 ?_
  linear_combination C.θ M (w 0) (ε i₀ 0) * this - deriv (fun t => C.θ M (w t) (ε i₀ 0)) 0 * q0
variable (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448)
include ch artinGaloisDef_260
theorem diff_eventually_lem_2 (h : y ∈ D.X) (k : c ∈ D.X) : N.MatrixLinearNs34 D (D.e2 (D.co y c)) := (artinGaloisDef_260 D).1 _ (((artinGaloisDef_260 D).2.2 _ h).2.1 _ (((ch D).1 _ h).2 c k).1)
theorem artin_galois_eq_lem_7100 (IsNormAbsLtPred : N.IsAbsExistsPred366) {y₁ y₂} (h₁ : y₁ ∈ D.X) (h₂ : y₂ ∈ D.X) (h : c ∈ D.X) : ∃ Ψ : IsPolynomialRingsEqPred490 D.n ℂ → IsPolynomialRingsEqPred490 D.n ℂ, ∀ᶠ ξ in 𝓝 (D.co y₁ c),
    DifferentiableAt ℂ Ψ ξ ∧ ∀ x ∈ D.X, D.co y₁ x = ξ → D.co y₂ x = Ψ ξ := by
  have k := ((ch D).1 _ h₁).2
  have u := fun x => diff_eventually_lem_2 ch artinGaloisDef_260 (c := x) h₁
  obtain ⟨Φ, matrix_linear_eq_lem_6810, -, ev⟩ := IsNormAbsLtPred D _ h₂ _ h
  have i := mul_nonsing_inv _ (u _ h).1
  have i' := MatrixLinearNs2814.core_arithmetic_eq_lem_90 (u _ h).2 i
  generalize (D.e2 (D.co y₁ c))⁻¹ = B at i i'
  have d : Differentiable ℂ fun ξ i j => (D.e2 ξ * B) i j := differentiable_pi.2 fun i => differentiable_pi.2 fun j => by
    simp only [PolynomialRingsNs280.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  refine ⟨Φ ∘ fun ξ i j => (D.e2 ξ * B) i j, ((d.continuous.tendsto _).eventually (Eq.mpr (congrArg (Filter.Eventually _ <| 𝓝 ·) i)
    (matrix_linear_eq_lem_6810.eventually_analyticAt.and (ev _ self_mem_nhdsWithin)))).mono fun ξ e => ⟨e.1.differentiableAt.comp ξ (d ξ), ?_⟩⟩
  rintro x b rfl
  have g : N.MatrixLinearNs34 D (D.e2 (D.co y₁ x) * B) := ⟨det_mul _ B ▸ (u _ b).1.mul (isUnit_det_of_left_inverse i), MatrixLinearNs2814.mul (u _ b).2 i'⟩
  obtain ⟨y, -, e1, e2⟩ := e.2 g
  exact (congrArg _ ((((artinGaloisDef_260 D).2.2 _ h).2.2.2 _ y g e1).1 x (((((artinGaloisDef_260 D).2.2 _ h₁).2.2.2 _ _ (u _ h) (k _ h).2.1).2.1 _ _ g).2 (by
    rw [mul_assoc, mul_eq_one_comm.1 i, mul_one]; exact (k _ b).2.1)))).trans e2
theorem poly_eq_lem_2 (IsNormAbsLtPred : N.IsAbsExistsPred366) (h : c ∈ D.X) : ∃ Λ : IsPolynomialRingsEqPred490 D.n ℂ →L[ℂ] IsPolynomialRingsEqPred490 D.n ℂ, ∀ ξ, D.pm c *ᵥ ξ = ξ → ξ ≠ 0 → Λ ξ ≠ 0 ∧ ∃ (r : ℂ) (w : _), r ≠ 0 ∧ D.ArtinGaloisNs2220 w ∧
    w 0 = c ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, D.co c (w t) = (t * r) • ξ) ∧ HasDerivAt (fun t => D.co D.y₀ (w t)) (r • Λ ξ) 0 := by
  have m0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have c0 : D.co c c = 0 := by simp [PolynomialRingsNs280.co, PolynomialRingsNs280.pm, PolynomialRingsNs280.artinGaloisDef_152, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, matrix_linear_eq_zero_lem_986]
  obtain ⟨Ψ, a⟩ := artin_galois_eq_lem_7100 ch artinGaloisDef_260 IsNormAbsLtPred h m0 h
  obtain ⟨h_step_hyp_19362, a'⟩ := artin_galois_eq_lem_7100 ch artinGaloisDef_260 IsNormAbsLtPred m0 h h
  have k := ((ch D).1 _ h).2
  have n := (k c h).2.2.2 _ self_mem_nhdsWithin
  rw [c0] at a n
  refine ⟨fderiv ℂ Ψ 0, fun ξ e z => ?_⟩
  have l : Tendsto (fun t : ℂ => t • ξ) (𝓝 0) (𝓝 0) := (continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℂ ξ)
  obtain ⟨r, abelianHeightsDef_526, b⟩ := Metric.eventually_nhds_iff_ball.1 ((l.eventually a).and ((tendsto_nhdsWithin_iff.2 ⟨l, .of_forall fun t =>
    show D.pm c *ᵥ t • ξ = t • ξ by rw [mulVec_smul, e]⟩).eventually n))
  replace b := fun t (u : t ∈ Metric.ball (0 : ℂ) 1) => b (t * r) (by simpa [abs_of_pos abelianHeightsDef_526, abelianHeightsDef_526] using u)
  choose! w abelianHeightsDef_260 complexAnalyticDef_38 using fun t u => (b t u).2
  have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have B := Metric.ball_mem_nhds (0 : ℂ) one_pos
  have r1 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 abelianHeightsDef_526.ne'
  have polynomial_rings_lt_lem_158 : w 0 = c := (((artinGaloisDef_260 D).2.2 _ h).2.2.2 _ c (diff_eventually_lem_2 ch artinGaloisDef_260 h h) (k c h).2.1).1 _ (by
    rw [c0.trans ((complexAnalyticDef_38 0 o).trans (by simp)).symm]; exact (k _ (abelianHeightsDef_260 0 o)).2.1)
  have s : ∀ t : ℂ, HasDerivAt (fun t : ℂ => (t * r) • ξ) ((r : ℂ) • ξ) t := fun t => (hasDerivAt_mul_const (r : ℂ)).smul_const ξ
  have q : ∀ t ∈ Metric.ball (0 : ℂ) 1, D.co D.y₀ (w t) = Ψ ((t * r) • ξ) := fun t u => (b t u).1.2 _ (abelianHeightsDef_260 t u) (complexAnalyticDef_38 t u)
  have d : HasDerivAt (fun t => D.co D.y₀ (w t)) ((r : ℂ) • fderiv ℂ Ψ 0 ξ) 0 := by
    simpa using ((b 0 o).1.1.hasFDerivAt.comp_hasDerivAt 0 (s 0)).congr_of_eventuallyEq (mem_of_superset B q)
  refine ⟨fun t => smul_ne_zero r1 z ?_, r, w, r1, ⟨differentiableOn_pi.1 fun t u =>
    (((b t u).1.1.comp t (s t).differentiableAt).differentiableWithinAt).congr q (q t u), abelianHeightsDef_260, 1 / 2, by norm_num, fun t =>
    smul_ne_zero (mul_ne_zero (by norm_num) r1) z ((complexAnalyticDef_38 (1 / 2) (by norm_num)).symm.trans (by rw [t, polynomial_rings_lt_lem_158, c0]))⟩, polynomial_rings_lt_lem_158, complexAnalyticDef_38, d⟩
  rw [← polynomial_rings_lt_lem_158] at a'
  refine ((s 0).unique ((a'.self_of_nhds.1.hasFDerivAt.comp_hasDerivAt 0 d).congr_of_eventuallyEq ?_)).trans (by simp [t])
  filter_upwards [d.continuousAt.tendsto.eventually a', B] with t u v
  exact (complexAnalyticDef_38 t v).symm.trans (polynomial_rings_lt_lem_158 ▸ u.2 _ (abelianHeightsDef_260 t v) rfl)

theorem matrix_linear_eq_lem_7194 (IsNormAbsLtPred : N.IsAbsExistsPred366) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (core_arithmetic_exists_lem_408 : ConvexMeasureNs1604.IsMatrixLinearEqPred664) (u0 : IsArtinGaloisEqPred1428) : IsSubmoduleNeZeroPred2 := by
  intro D C M T o m M0 LinearRecurrenceNs110 is c 𝔱 abs_lt_lem_418 a k J u
  have h := abs_lt_lem_418.1.1
  obtain ⟨p, V, G, -⟩ := core_arithmetic_exists_lem_998 (core_arithmetic_exists_lem_408 T m o.can.1) (core_arithmetic_exists_lem_408 T m o.can.1)
  obtain ⟨Λ, hΛ⟩ := poly_eq_lem_2 ch artinGaloisDef_260 IsNormAbsLtPred h
  choose φ h_mvpoly_poly_hyp_26 h_mem_hyp_3796 using fun i => matrix_linear_eq_lem_3300 (o := o) (m.matrix_linear_mem_lem_1776 i)
  have B := Metric.ball_mem_nhds (0 : ℂ) one_pos
  obtain ⟨d, hd⟩ : ∃ d : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] Fin (T.n + 1) → ℂ, ∀ w (r : ℂ) ξ, D.ArtinGaloisNs2220 w → w 0 = c → HasDerivAt (fun t => D.co D.y₀ (w t)) (r • Λ ξ) 0 →
      ∀ b, HasDerivAt (fun t => T.ev (o.sec (w t)) (m.z (J b))) (r * d ξ b) 0 :=
    ⟨LinearMap.pi fun b => (fderivWithin ℂ (φ (J b)) (D.co D.y₀ '' D.X) (D.co D.y₀ c)).toLinearMap ∘ₗ Λ.toLinearMap, by
      rintro w r ξ a rfl e b
      simpa using (((h_mvpoly_poly_hyp_26 (J b) _ ⟨_, h, rfl⟩).hasFDerivWithinAt.comp_hasDerivWithinAt 0 (e.hasDerivWithinAt (s := Metric.ball 0 1)) fun t u =>
        Set.mem_image_of_mem _ (a.2.1 t u)).hasDerivAt B).congr_of_eventuallyEq (mem_of_superset B fun t u => h_mem_hyp_3796 _ _ (a.2.1 t u))⟩
  have pp : ∀ η, D.pm c *ᵥ D.pm c *ᵥ η = D.pm c *ᵥ η := fun η => by rw [mulVec_mulVec, (matrix_linear_eq_lem_2138 h).2]
  generalize hW : Submodule.span ℂ (⋃ U, ⋃ _ : IsFinrankEqZeroPred c 𝔱 U, ArtinGaloisJoinNs c o m J U) = W
  have CoreArithmeticNs1616 : ∀ U, IsFinrankEqZeroPred c 𝔱 U → ∀ ξ ∈ ArtinGaloisJoinNs c o m J U, ξ ∈ W := fun U k ξ e => hW ▸ Submodule.subset_span (Set.mem_iUnion₂.2 ⟨U, k, e⟩)
  have CoreArithmeticNs3740 : ∀ x, d (D.pm c *ᵥ mvpoly_poly_eq_lem_10 (ad D.L ℝ c *ᵥ x)) ∈ W := fun x => abs_lt_lem_418.2.2.trans (iSup₂_le (a := (W.restrictScalars ℝ).comap
      ((d ∘ₗ (D.pm c).mulVecLin).restrictScalars ℝ ∘ₗ ofRealAm.toLinearMap.compLeft _)) fun U k x b => show d (D.pm c *ᵥ mvpoly_poly_eq_lem_10 x) ∈ W by
    by_cases z : D.pm c *ᵥ mvpoly_poly_eq_lem_10 x = 0
    · rw [z, map_zero]; exact zero_mem _
    obtain ⟨-, r, w, abelianHeightsDef_526, a, polynomial_rings_lt_lem_158, e, e'⟩ := hΛ _ (pp _) z
    have s : ∀ x ∈ matrixLinearDef_666 U, mvpoly_poly_eq_lem_10 x ∈ core_arithmetic_le_lem U := fun x m => convex_measure_iff_lem_52.2 fun φ => matrix_linear_iff_lem_1258.1 m (φ.comp (ofRealAm.toLinearMap.restrictScalars ℚ))
    have n := matrix_linear_mem_of_submodule_lem_232 k.1.1.2.2
    refine (W.smul_mem_iff abelianHeightsDef_526).1 (CoreArithmeticNs1616 U k _ (.inr ⟨w, a, polynomial_rings_lt_lem_158, fun t v => ((core_arithmetic_le_lem_6338 D U c k.1.1).2.2.2.2.2.1 _ (a.2.1 t v)).2
      (e t v ▸ Submodule.smul_mem _ _ ⟨?_, _, rfl⟩), funext fun b => (hd w r _ a polynomial_rings_lt_lem_158 e' b).deriv.symm⟩))
    simp only [PolynomialRingsNs280.pm, PolynomialRingsNs280.artinGaloisDef_152, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (s _ (n _ b))) (s _ (n _ (n _ b))))) ⟨x, rfl⟩
  have mvpoly_poly_eq_lem_1152 : ∀ y ∈ D.X, D.ArtinGaloisNs1668 ⊤ y := fun y h => ⟨h, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩
  let E := (LinearMap.toSpanSingleton ℂ _ fun b => T.ev (o.sec c) (m.z (J b))).coprod (d ∘ₗ (D.slice ⊤ c).subtype)
  have : Function.Surjective E := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_prod, (core_arithmetic_le_lem_6338 D ⊤ c (mvpoly_poly_eq_lem_1152 c h)).2.2.2.2.2.2.1, ((val_fld_3436 D ⊤ _ (mvpoly_poly_eq_lem_1152 _ (mem_connectedComponentIn D.mem))).1 c ⟨h, matrix_linear_mem_lem_2534⟩).2, PolynomialRingsNs280.finrankDef_12,
      show matrixLinearDef_666 ⊤ = ⊤ from eq_top_iff.2 fun _ _ => matrix_linear_mem_lem_2534, top_inf_eq, Module.finrank_self, Module.finrank_fin_fun, add_comm, o.can.2]; rfl)).1
    ((injective_iff_map_eq_zero E).2 (by
      rintro ⟨s, _, q, η, rfl⟩ e
      replace e : ∀ b, s * T.ev (o.sec c) (m.z (J b)) + d (D.pm c *ᵥ η) b = 0 := congrFun e
      have z : D.pm c *ᵥ η = 0 := by_contra fun z => by
        obtain ⟨n, r, w, abelianHeightsDef_526, a, rfl, -, e'⟩ := hΛ _ (pp _) z
        have x := (hasDerivAt_mul_const (x := 0) (r * s)).cexp
        have dg : ∀ j f, T.PolynomialRingsNs64 j f → DifferentiableAt ℂ (fun t => T.ev (Units.mk0 _ (exp_ne_zero (t * (r * s))) • o.sec (w t)) f) 0 := fun j f g => by
          simp only [show ∀ s y, T.ev (s • y) f = _ from g]
          exact (x.differentiableAt.fun_pow j).fun_mul (diff_eq_lem_52 (matrix_linear_eq_lem_3300 g) a.2.1 (diff_eq_lem_36 a))
        have := matrix_linear_eq_lem_7164 u0 G k (I := J) (by simpa using u) dg fun b => by
          simp only [schemes_curves_eq_lem_1672]
          exact (x.fun_mul (hd w r _ a rfl e' b)).deriv.trans (by simp; linear_combination r * e b)
        exact smul_ne_zero abelianHeightsDef_526 n (funext fun i => (hasDerivAt_pi.1 e' i).deriv.symm.trans (prodDef_104 M0 LinearRecurrenceNs110 is a
          (mem_of_superset B fun t v => (polynomial_rings_exists_lem_664 _ _).trans (o.sc _ (a.2.1 t v)).1) (fun i => this _ ▸ (dg 1 _ (m.matrix_linear_mem_lem_1776 i)).hasDerivAt) i))
      refine Prod.ext ((mul_eq_zero.1 (by simpa [z] using e 0)).resolve_right fun t => u (by simp [complexAnalyticDef_2, t])) (Subtype.ext z)))
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨⟨s, _, q, η, rfl⟩, rfl⟩ := this v
  refine add_mem (W.smul_mem s (CoreArithmeticNs1616 ⊥ ⟨⟨⟨h, fun _ _ _ b => ?_, fun _ b => ?_⟩, fun _ _ _ => bot_le⟩, fun _ _ _ b => ?_, by simp, fun _ b _ => b⟩ _
    (.inl rfl))) (show d (D.pm c *ᵥ η) ∈ W from ?_)
  · rw [b, mulVec_zero]; exact zero_mem _
  · rw [b, show matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]; exact zero_mem _
  · rw [b, mulVec_zero]; exact zero_mem _
  simp only [matrix_linear_eq_of_matrix_lem_1158, ← matrix_eq_lem_400, mulVec_mulVec, show D.pm c * ad D.L ℂ (mvpoly_poly_eq_lem_10 c) = _ from (matrix_linear_eq_lem_2138 h).1, smul_mulVec, map_smul,
    W.smul_mem_iff (neg_ne_zero.2 I_ne_zero)] at CoreArithmeticNs3740
  rw [show η = mvpoly_poly_eq_lem_10 (re ∘ η) + I • mvpoly_poly_eq_lem_10 (im ∘ η) from funext fun i => (re_add_im (η i)).symm.trans (congrArg _ (mul_comm _ _)), mulVec_add,
    mulVec_smul, map_add, map_smul]
  exact add_mem (CoreArithmeticNs3740 _) (W.smul_mem _ (CoreArithmeticNs3740 _))

end PureShimura.MatrixLinearNs832.CoreArithmeticNs1206
