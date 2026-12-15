import Proofs.PolynomialRings.MatrixLinearNs2350CoreArithmetic2
import Proofs.ComplexAnalytic.MatrixLinearNs2350MvpolyPolyCard
import Proofs.ArtinGalois.CoreArithmeticNs1418Abs436

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimuraBounds.MatrixLinearNs2350
open Matrix Complex PureShimura MixedShimura Filter Topology MixedShimura.CoreArithmeticNs3622 MixedShimura.L MixedShimura.ConvexMeasureNs386
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open OptimalSubvarieties (co matrixLinearDef_1370)
open OptimalSubvarieties.MatrixLinearNs1428 (absProdDef cardProdDef)
open MvPolynomial (eval aeval)
open CoreArithmeticNs1418 (PolynomialRingsNs232)
theorem mvpoly_poly_tot_deg_ne_zero_lem_38 (he : ∀ R, ∃ h, PureShimuraBounds.K.PolynomialRingsNs1070.ConvexMeasureNs32 ℂ R h) (fill : MatrixLinearNs2372.MvpolyPolyIdealStruct116) {G : ComplexAnalyticNs6.CoreArithmeticNs1034} {m : Type} [Fintype m] (U : ComplexAnalyticNs6.MatrixLinearNs1134 G m) {P} (zc : ComplexAnalyticNs6.IsMvpolyPolyPrimeEqPred U P)
    (hc : IsPreconnected U.Ω) {v₀} (m₀ : v₀ ∈ U.Ω) {Ψ} (t : ComplexAnalyticNs6.ArtinGaloisNs2378 U Ψ) : ∃ c, ∀ φ, CoreArithmeticNs1252 U.Ω U.x Ψ φ → ∀ v ∈ U.Ω, φ v ≠ 0 →
      ∃ R : MvPolynomial m ℂ, R.totalDegree ≤ c ∧ eval (U.x v) R ≠ 0 ∧ ∀ v' ∈ U.Ω, φ v' = 0 → eval (U.x v') R = 0 := by
  have cl : ∀ φ, CoreArithmeticNs1252 U.Ω U.x Ψ φ → ∃ P' : Ideal (MvPolynomial (Option m) ℂ), P'.IsPrime ∧
      MvPolynomial.zeroLocus ℂ P' = Set.range (matrixLinearDef_440 (U.Ω.domRestrict U.x) (U.Ω.domRestrict φ)) := fun φ ⟨p1, p2, C, core_arithmetic_ne_zero_lem_70⟩ => by
    obtain ⟨U', -, u1, core_arithmetic_eq_lem_20322, P', u, wittMvpolyPolyDef_84⟩ := ComplexAnalyticNs6.P.core_arithmetic_eq_lem_7616 fill G _ U P U.Γ φ zc hc le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance) p1
      (fun γ u v m => p2 v m _ (U.schemes_curves_eq_lem_248 γ u v m).1 (U.schemes_curves_eq_lem_248 γ u v m).2.symm) fun β xl => norm_iff_lem_88.1 (combinatorics_graph_le_lem_722
        ((ex matrix_linear_le_lem_32).smul_mem (norm_iff_lem_88.2 (t β xl)) (C : ℂ)) fun u _ m => (core_arithmetic_ne_zero_lem_70 _ (xl.2.1 m)).trans (by
          rw [Pi.smul_apply, norm_smul, norm_real]; gcongr; exact le_abs_self C))
    exact ⟨P', u, by rw [wittMvpolyPolyDef_84, u1, core_arithmetic_eq_lem_20322, Set.image_eq_range]; rfl⟩
  have off : ∀ φ, CoreArithmeticNs1252 U.Ω U.x Ψ φ → ∀ s (v : U.Ω), φ v ≠ s → matrixLinearDef_440 (U.Ω.domRestrict U.x) (fun _ => s) v ∉
      Set.range (matrixLinearDef_440 (U.Ω.domRestrict U.x) (U.Ω.domRestrict φ)) := fun φ p s v n ⟨v', e⟩ =>
    n ((p.2.1 _ v'.2 _ v.2 (funext fun j => congrFun e (some j))).trans (congrFun e none))
  obtain ⟨N, r⟩ := threeSiteGhzOrWittVar U.isOpen (y := U.x) (Ψ := Ψ) fun φ p => by
    obtain ⟨P', -, e⟩ := cl φ p
    obtain ⟨R, i, n⟩ : ∃ R ∈ P', _ := by
      simpa only [← e, MvPolynomial.mem_zeroLocus_iff, not_forall, exists_prop] using off φ p (φ v₀ + 1) ⟨v₀, m₀⟩ (by simp)
    exact ⟨_, R, le_rfl, fun v => e.ge ⟨v, rfl⟩ R i, _, _, n⟩
  refine (core_arithmetic_prop_lem_2 (U.Ω.domRestrict U.x) he N).imp fun c h φ p v i n => by_contra fun u => ?_
  obtain ⟨P', q, e⟩ := cl φ p
  refine off φ p 0 ⟨v, i⟩ n (h _ P' q e (r φ p) _ fun R d z => by_contra fun w => ?_)
  have ev : ∀ x, eval x (aeval (fun o => Option.elim o 0 MvPolynomial.X) R) = eval (fun o => Option.elim o 0 x) R := fun x =>
    (OptimalSubvarieties.matrix_linear_eq_lem_13820 _ _ _).trans (congrArg (eval · R) (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
  exact u ⟨_, (PureShimuraBounds.K.PolynomialRingsNs1070.tot_deg_le_of_mvpoly_poly_lem_108 (Option.rec (by simp) fun _ => (MvPolynomial.totalDegree_X _).le) R).trans d, (ev _).trans_ne w,
    fun v' i' y => (ev _).trans (by have := z ⟨v', i'⟩; rw [← y] at this ⊢; exact this)⟩
variable {n g r M : ℕ} {B : CoreArithmeticNs3622 g} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {𝔲 : OptimalSubvarieties.Sub r}
  (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (fx : ArtinGaloisStruct624) (im : IsNormAbsSumExistsPred2) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) (e : CoreArithmeticNs40 D μ₀ r B 𝔲) (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (deriv_norm_integral_le_lem_2 : MvpolyPolyStruct118) {Γ : Subgroup (matrixLinearDef_768 n)}
  (gp : e.IsComplexAnalyticIffPred M Γ) {c h_step_hyp_5426 h_step_hyp_7054} (tac_step_4 : OptimalSubvarieties.CoreArithmeticNs3170 g M c h_step_hyp_5426) (b : B.D.Base M θ h_step_hyp_7054) (k : ℕ) (s : Finset (IsPolynomialRingsEqPred490 n ℚ)) {G : ComplexAnalyticNs6.CoreArithmeticNs1034} {Φ π}
  (h : MatrixLinearNs556 M (e.σ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) G Φ π)
include artinGaloisDef_260 fx im h₀ a y deriv_norm_integral_le_lem_2 gp tac_step_4 b h in
theorem sum_exists_lem_312 (he : ∀ R, ∃ h, PureShimuraBounds.K.PolynomialRingsNs1070.ConvexMeasureNs32 ℂ R h) (surjDef_24 : MvpolyPolyStruct30) (M0 : 0 < M) {𝒯} (finrankDef_12 : MatrixLinearNs2372.F.ArtinGaloisNs80 (B.X r) (artin_galois_exists_lem_240 (co M) θ) 𝒯)
    (schemesCurvesDef_666 : MatrixLinearNs2372.F.Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (co M) θ)) (abelian_heights_le_lem_94 M (e.σ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀))) : ∀ᶠ d in atTop, ∀ f : IsPolynomialRingsEqPred490 n ℚ → MatrixLinearNs718 D μ₀ → ℂ,
      (∀ χ ∈ s, IsForm D μ₀ Γ k χ (f χ)) → ∀ p F, IsFrame D μ₀ p F → ∑ χ ∈ s, f χ F ≠ 0 → ∃ P, PolynomialRingsNs232 Set.univ d P ∧
        eval (artin_galois_exists_lem_240 (co M) θ (e.σ p)) P ≠ 0 ∧ ∀ μ F, IsFrame D μ₀ μ F → ∑ χ ∈ s, f χ F = 0 → eval (artin_galois_exists_lem_240 (co M) θ (e.σ μ)) P = 0 := by
  have X := fun μ m => h.im.2 ⟨μ, m, rfl⟩
  refine (eventually_all.2 fun c₀ => eventually_all.2 fun 𝒰 => eventually_imp_distrib_left.2 fun
    ⟨c0, U, o, p₀, m₀, h_eq_hyp_7248⟩ => ?_).mono fun d (u : ∀ c₀ 𝒰, (c₀ ∈ 𝒰 ∧ ∃ U, Loc θ Φ c₀ 𝒰 U ∧ ∃ p ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ p ∈ absProdDef (B.X r) (artin_galois_exists_lem_240 (co M) θ) 𝒰) →
      ∀ f, _ → ∀ p F, _ → _ → e.σ p ∈ absProdDef (B.X r) (artin_galois_exists_lem_240 (co M) θ) 𝒰 → _) f f1 p F m z =>
        let ⟨c₀, 𝒰, c0, core_arithmetic_eq_lem_16174, un⟩ := deriv_norm_eventually_lem a y surjDef_24 M0 tac_step_4 b finrankDef_12 (X p m.1)
        u c₀ 𝒰 ⟨c0, (un _ G Φ π h schemesCurvesDef_666).imp fun _ o => ⟨o, p, m.1, core_arithmetic_eq_lem_16174⟩⟩ f f1 p F m z core_arithmetic_eq_lem_16174
  have g1 : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ μ ∈ absProdDef (B.X r) (artin_galois_exists_lem_240 (co M) θ) 𝒰 → ∃ v ∈ U.Ω, Φ v = e.σ μ ∧ U.x v = cardProdDef (artin_galois_exists_lem_240 (co M) θ) c₀ 𝒰 (e.σ μ) :=
    fun μ m i => let ⟨v, l, l'⟩ := h.im.1.ge ⟨μ, m, rfl⟩
      ⟨v, o.om.ge ⟨l, l'.symm.subst (motive := (· ∈ _)) i⟩, l', (congrFun o.x v).trans (congrArg _ l')⟩
  obtain ⟨v₀, n₀, -⟩ := g1 p₀ m₀ h_eq_hyp_7248
  obtain ⟨P, zc⟩ := o.complex_analytic_exists_of_deriv_inj_lem ⟨v₀, n₀⟩
  obtain ⟨Ψ, t, q⟩ := analytic_norm_sum_iff_lem artinGaloisDef_260 fx im h₀ e a y deriv_norm_integral_le_lem_2 gp tac_step_4 b k s h c0 o
  obtain ⟨N, w⟩ := mvpoly_poly_tot_deg_ne_zero_lem_38 he a.G.f.val_fld_3952 U zc o.conn n₀ t
  refine (eventually_ge_atTop ((1 + 𝒰.card) * (N + 1))).mono fun d l f f1 p F m z core_arithmetic_eq_lem_16174 => ?_
  obtain ⟨φ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := q f f1
  obtain ⟨v, i, e1, e2⟩ := g1 p m.1 core_arithmetic_eq_lem_16174
  obtain ⟨R, r1, r2, matrix_linear_le_lem_238⟩ := w φ witt_subspace_eq_lem_336 v i (mt (core_arithmetic_exists_lem_182 v i p F m e1).1 z)
  obtain ⟨Q, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := mvpoly_poly_card_iff_lem_6 (B.X r) (artin_galois_exists_lem_240 (co M) θ) c0 r1
  refine ⟨Q, ⟨⟨_, l, mvpolyPolyDef_950⟩, fun _ => trivial⟩, (core_arithmetic_eq_lem_9840 _ core_arithmetic_eq_lem_16174.1).2 ⟨core_arithmetic_eq_lem_16174, e2 ▸ r2⟩, fun μ F m z => by_contra fun u => ?_⟩
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := (core_arithmetic_eq_lem_9840 _ (X μ m.1)).1 u
  obtain ⟨v, i, e1, e2⟩ := g1 μ m.1 u1
  exact core_arithmetic_eq_lem_20322 (e2 ▸ matrix_linear_le_lem_238 v i ((core_arithmetic_exists_lem_182 v i μ F m e1).2 z))
end MixedShimuraBounds.MatrixLinearNs2350
