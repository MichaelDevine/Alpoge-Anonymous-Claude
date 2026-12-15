import Proofs.CombinatoricsGraph.PolynomialRingsNs190ContEventuallySeparable
import Proofs.PolynomialRings.MatrixLinearNs116SplittingPolynomialRingsSplitting
import Proofs.CoreArithmetic.LinearRecurrenceNs130Sum462

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2.PolynomialRingsNs190
open MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

variable {B : Type} [TopologicalSpace B] {k d : ℕ} {U : MatrixLinearNs626 B 1} {u : B → Plane k d} {Δ : MvPolynomial (Fin 2) ℂ}
  {O : Set (Space2 2)} {O₁ : Set (Space2 1)} {σ : Fin U.deg_ne_lem → Space2 1 → B} {g : Fin U.deg_ne_lem → Fin k → Space2 2 → ℂ}

structure IsChart (u : B → Plane k d) (Δ : MvPolynomial (Fin 2) ℂ) (O : Set (Space2 2)) (O₁ : Set (Space2 1))
    (σ : Fin U.deg_ne_lem → Space2 1 → B) (g : Fin U.deg_ne_lem → Fin k → Space2 2 → ℂ) : Prop where
  isOpen : IsOpen O
  core_arithmetic_mem_lem_1252 : ∀ ζ ∈ O, ArtinGaloisStruct12 ζ ∈ O₁
  eval_ne : ∀ ζ ∈ O, MvPolynomial.eval ζ Δ ≠ 0
  deriv_sum_eq_of_analytic_lem : ∀ i, U.IsDiffOnDiffMemPred O₁ (σ i)
  bijOn : ∀ v ∈ O₁, BijOn (fun i => σ i v) univ (U.abs_le_lem_6 v)
  roots : ∀ i, ∀ ζ ∈ O, BijOn (fun j => g i j ζ) univ {Y | ((u (σ i (ArtinGaloisStruct12 ζ))).F (ζ 1)).IsRoot Y}
  differentiableOn : ∀ i j, DifferentiableOn ℂ (g i j) O

def matrix_linear_prop_lem_2 (σ : Fin U.deg_ne_lem → Space2 1 → B) (g : Fin U.deg_ne_lem → Fin k → Space2 2 → ℂ) (a : Fin U.deg_ne_lem × Fin k)
    (ζ : Space2 2) : B × ℂ × ℂ := (σ a.1 (ArtinGaloisStruct12 ζ), ζ 1, g a.1 a.2 ζ)

theorem polynomial_rings_eq_lem_3458 (l : CoreArithmeticNs134) (hu : ∀ p, U.ComplexAnalyticNs154 fun x => (u x).1 p) {τ : Space2 1 → B} (hτ : U.IsDiffOnDiffMemPred O₁ τ)
    {ξ : Space2 2} (hξ : ArtinGaloisStruct12 ξ ∈ O₁) (Y : ℂ) :
    AnalyticAt ℂ (fun v : Space2 2 × ℂ => ((u (τ (ArtinGaloisStruct12 v.1))).F (v.1 1)).eval v.2) (ξ, Y) := by
  have h1 : AnalyticAt ℂ (fun v : Space2 2 × ℂ => v.1 1) (ξ, Y) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt ξ).comp_of_eq analyticAt_fst rfl
  have h2 : ∀ p, AnalyticAt ℂ (fun v : Space2 2 × ℂ => (u (τ (ArtinGaloisStruct12 v.1))).1 p) (ξ, Y) := fun p =>
    (((l.core_arithmetic_eq_lem_13762.coreArithmeticDef_1122 1 O₁ hτ.1).1 _ (hu p O₁ τ hτ)).1 _ hξ).comp_of_eq
      ((cont_eq_lem_260 ξ).comp_of_eq analyticAt_fst rfl) rfl
  simp only [Plane.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul]
  exact ((analyticAt_snd.pow _).sub (h1.pow _)).add (Finset.analyticAt_fun_sum _ fun p _ =>
    ((h2 p).mul (h1.pow _)).mul (analyticAt_snd.pow _))

theorem polynomial_rings_exists_of_mvpoly_poly_lem_58 (l : CoreArithmeticNs134) (hk : 0 < k) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hu : ∀ p, U.ComplexAnalyticNs154 fun x => (u x).1 p)
    (hΔ : IsMvpolyPolySeparableNeZeroPred U u Δ) {ξ : Space2 2} (hξ : MvPolynomial.eval ξ Δ ≠ 0) :
    ∃ O O₁, ∃ (σ : Fin U.deg_ne_lem → Space2 1 → B) (g : Fin U.deg_ne_lem → Fin k → Space2 2 → ℂ), ξ ∈ O ∧ IsChart u Δ O O₁ σ g := by
  obtain ⟨h0, hs⟩ := hΔ ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := mvpoly_poly_ne_zero_lem_212 l.deriv_sum_eq_of_analytic_lem hU h0
  have hm := mem_ball_self (x := ArtinGaloisStruct12 ξ) hr
  choose g hg hroots using fun i => abs_eventually_of_separable_nat_deg_lem (P := fun ζ => (u (σ i (ArtinGaloisStruct12 ζ))).F (ζ 1))
    (polynomial_rings_eq_lem_3458 l hu (h1 i) hm) (fun ζ => LinearRecurrenceNs130.nat_deg_lt_lem_42 hk _ _) (fun ζ => LinearRecurrenceNs130.nat_deg_eq_lem_136 hk _ _)
    (hs _ ((h2 _ hm).mapsTo (mem_univ i)))
  obtain ⟨O, hO, hopen, h_mem_hyp_2202⟩ := _root_.eventually_nhds_iff.1
    ((mvpoly_poly_cont_eq_lem_2.continuousAt.eventually (ball_mem_nhds _ hr)).and
      (((mvpoly_poly_abs_exists_lem_8 Δ).eventually_mem hξ).and ((eventually_all.2 hroots).and
        (eventually_all.2 fun i => eventually_all.2 fun j => (hg i j).eventually_analyticAt))))
  exact ⟨O, _, σ, g, h_mem_hyp_2202, hopen, fun ζ h => (hO ζ h).1, fun ζ h => (hO ζ h).2.1, h1, h2,
    fun i ζ h => (hO ζ h).2.2.1 i, fun i j ζ h => ((hO ζ h).2.2.2 i j).differentiableAt.differentiableWithinAt⟩

omit [TopologicalSpace B] in
theorem cont_eq_lem_272 (z : B × ℂ × ℂ) : ArtinGaloisStruct12 ((mvpolyPolyAbsDef_24 U u Δ).p z) = U.p z.1 := linear_recurrence_eq_lem_70 _ _

theorem cont_eq_lem_4 (l : CoreArithmeticNs134) (hU : U.IsMvpolyPolyAbsNeZeroPred2) : ContinuousOn (mvpolyPolyAbsDef_24 U u Δ).p (mvpolyPolyAbsDef_24 U u Δ).Ω := by
  have h : ContinuousOn (fun z : B × ℂ × ℂ => U.p z.1) (mvpolyPolyAbsDef_24 U u Δ).Ω :=
    (l.deriv_sum_eq_of_analytic_lem 1 B U hU).1.comp continuous_fst.continuousOn fun z hz => hz.1
  exact continuousOn_pi.2 (Fin.forall_fin_two.2
    ⟨continuousOn_pi.1 h 0, (continuous_fst.comp continuous_snd).continuousOn⟩)

namespace IsChart

theorem polynomial_rings_eq_lem_7286 (h : IsChart u Δ O O₁ σ g) (a : Fin U.deg_ne_lem × Fin k) {ζ : Space2 2} (hζ : ζ ∈ O) :
    (mvpolyPolyAbsDef_24 U u Δ).p (matrix_linear_prop_lem_2 σ g a ζ) = ζ :=
  funext (Fin.forall_fin_two.2 ⟨congrFun ((h.deriv_sum_eq_of_analytic_lem a.1).2.2 _ (h.core_arithmetic_mem_lem_1252 ζ hζ)).2 0, rfl⟩)

theorem convex_measure_prop_of_mvpoly_poly_lem_4 (h : IsChart u Δ O O₁ σ g) (a : Fin U.deg_ne_lem × Fin k) : (mvpolyPolyAbsDef_24 U u Δ).IsDiffOnDiffMemPred O (matrix_linear_prop_lem_2 σ g a) := by
  refine ⟨h.isOpen, ((h.deriv_sum_eq_of_analytic_lem a.1).2.1.comp mvpoly_poly_cont_eq_lem_2.continuousOn h.core_arithmetic_mem_lem_1252).prodMk
    ((continuous_apply 1).continuousOn.prodMk (h.differentiableOn _ _).continuousOn), fun ζ hζ =>
      ⟨⟨((h.deriv_sum_eq_of_analytic_lem a.1).2.2 _ (h.core_arithmetic_mem_lem_1252 ζ hζ)).1, ?_, (h.roots a.1 ζ hζ).mapsTo (mem_univ a.2)⟩, h.polynomial_rings_eq_lem_7286 a hζ⟩⟩
  exact (congrArg (MvPolynomial.eval · Δ) (h.polynomial_rings_eq_lem_7286 a hζ)).trans_ne (h.eval_ne ζ hζ)

theorem polynomial_rings_exists_lem_370 (h : IsChart u Δ O O₁ σ g) {z : B × ℂ × ℂ} (hz : z ∈ (mvpolyPolyAbsDef_24 U u Δ).Ω)
    (hO : (mvpolyPolyAbsDef_24 U u Δ).p z ∈ O) {i : Fin U.deg_ne_lem} (hi : σ i (U.p z.1) = z.1) :
    ∃ j, matrix_linear_prop_lem_2 σ g (i, j) ((mvpolyPolyAbsDef_24 U u Δ).p z) = z := by
  obtain ⟨j, -, hj⟩ := (h.roots i _ hO).surjOn (show z.2.2 ∈ _ by
    rw [mem_ofPred_eq, cont_eq_lem_272, hi]
    exact hz.2.2)
  exact ⟨j, Prod.ext ((congrArg (σ i) (cont_eq_lem_272 z)).trans hi) (Prod.ext rfl hj)⟩

theorem polynomial_rings_eq_lem_2082 (h : IsChart u Δ O O₁ σ g) {ζ : Space2 2} (hζ : ζ ∈ O) :
    BijOn (fun a => matrix_linear_prop_lem_2 σ g a ζ) univ ((mvpolyPolyAbsDef_24 U u Δ).abs_le_lem_6 ζ) := by
  refine ⟨fun a _ => (h.convex_measure_prop_of_mvpoly_poly_lem_4 a).2.2 ζ hζ, ?_, ?_⟩
  · rintro ⟨i, j⟩ - ⟨i', j'⟩ - e
    obtain rfl : i = i' := (h.bijOn _ (h.core_arithmetic_mem_lem_1252 ζ hζ)).injOn (mem_univ i) (mem_univ i') (congrArg Prod.fst e)
    rw [(h.roots i ζ hζ).injOn (mem_univ j) (mem_univ j') (congrArg (fun z => z.2.2) e)]
  · rintro z ⟨hz, rfl⟩
    have hb := h.core_arithmetic_mem_lem_1252 _ hζ
    rw [cont_eq_lem_272] at hb
    obtain ⟨i, -, hi⟩ := (h.bijOn _ hb).surjOn (show z.1 ∈ U.abs_le_lem_6 (U.p z.1) from ⟨hz.1, rfl⟩)
    obtain ⟨j, hj⟩ := h.polynomial_rings_exists_lem_370 hz hζ hi
    exact ⟨(i, j), mem_univ _, hj⟩

theorem polynomial_rings_eventually_lem_6 (h : IsChart u Δ O O₁ σ g) (l : CoreArithmeticNs134) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (a : Fin U.deg_ne_lem × Fin k)
    {ζ : Space2 2} (hζ : ζ ∈ O) :
    ∀ᶠ z in 𝓝[(mvpolyPolyAbsDef_24 U u Δ).Ω] (matrix_linear_prop_lem_2 σ g a ζ), matrix_linear_prop_lem_2 σ g a ((mvpolyPolyAbsDef_24 U u Δ).p z) = z := by
  obtain ⟨i, j⟩ := a
  have h1 : Tendsto Prod.fst (𝓝[(mvpolyPolyAbsDef_24 U u Δ).Ω] (matrix_linear_prop_lem_2 σ g (i, j) ζ)) (𝓝[U.Ω] (σ i (ArtinGaloisStruct12 ζ))) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun z hz => hz.1
  have h2 : Tendsto (mvpolyPolyAbsDef_24 U u Δ).p (𝓝[(mvpolyPolyAbsDef_24 U u Δ).Ω] (matrix_linear_prop_lem_2 σ g (i, j) ζ)) (𝓝 ζ) := by
    have := cont_eq_lem_4 l hU _ ((h.convex_measure_prop_of_mvpoly_poly_lem_4 (i, j)).2.2 ζ hζ).1
    rwa [ContinuousWithinAt, h.polynomial_rings_eq_lem_7286 _ hζ] at this
  have h3 : ∀ᶠ z in 𝓝[(mvpolyPolyAbsDef_24 U u Δ).Ω] (matrix_linear_prop_lem_2 σ g (i, j) ζ), ∀ j', j' ≠ j →
      g i j' ((mvpolyPolyAbsDef_24 U u Δ).p z) ≠ z.2.2 := by
    refine eventually_all.2 fun j' => eventually_imp_distrib_left.2 fun hj => ?_
    refine ((((h.differentiableOn i j').continuousOn.continuousAt (h.isOpen.mem_nhds hζ)).tendsto.comp h2).prodMk_nhds
      (continuous_snd.comp continuous_snd).continuousWithinAt).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds fun e => hj ?_)
    exact (h.roots i ζ hζ).injOn (mem_univ j') (mem_univ j) e
  filter_upwards [self_mem_nhdsWithin, h1.eventually ((l.deriv_sum_eq_of_analytic_lem 1 B U hU).2.2.2.1 O₁ _ (h.deriv_sum_eq_of_analytic_lem i) _ (h.core_arithmetic_mem_lem_1252 ζ hζ)),
    h2.eventually (h.isOpen.mem_nhds hζ), h3] with z hz hi hO coeff_ne_zero_of_val_lem
  obtain ⟨j', hj'⟩ := h.polynomial_rings_exists_lem_370 hz hO hi
  obtain rfl : j' = j := by_contra fun hj => coeff_ne_zero_of_val_lem j' hj (congrArg (fun z => z.2.2) hj')
  exact hj'

end IsChart

variable (l : CoreArithmeticNs134) (hk : 0 < k) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hu : ∀ p, U.ComplexAnalyticNs154 fun x => (u x).1 p) (hΔ : IsMvpolyPolySeparableNeZeroPred U u Δ)
  (h₀ : Δ ≠ 0)
include l hk hU hu hΔ h₀

theorem polynomial_rings_eq_lem_1644 : (mvpolyPolyAbsDef_24 U u Δ).IsMvpolyPolyAbsNeZeroPred2 := by
  refine polynomial_rings_prop_of_mvpoly_poly_lem_564 h₀ (fun z hz => hz.2.1) (cont_eq_lem_4 l hU) fun ξ hξ => ?_
  obtain ⟨O, O₁, σ, g, h_mem_hyp_2202, h⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_58 l hk hU hu hΔ hξ
  exact ⟨_, inferInstance, O, matrix_linear_prop_lem_2 σ g, h.isOpen, h_mem_hyp_2202, h.convex_measure_prop_of_mvpoly_poly_lem_4, fun a ζ hζ => h.polynomial_rings_eventually_lem_6 l hU a hζ,
    fun ζ hζ => h.polynomial_rings_eq_lem_2082 hζ⟩

theorem polynomial_rings_prop_of_diff_on_diff_lem {F : B × ℂ × ℂ → ℂ} (hF : ∀ O O₁ (σ : Fin U.deg_ne_lem → Space2 1 → B) g a, IsChart u Δ O O₁ σ g →
    DifferentiableOn ℂ (F ∘ matrix_linear_prop_lem_2 σ g a) O) : (mvpolyPolyAbsDef_24 U u Δ).ComplexAnalyticNs154 F := by
  refine ((l.deriv_sum_eq_of_analytic_lem 2 _ _ (polynomial_rings_eq_lem_1644 l hk hU hu hΔ h₀)).2.2.2.2.1 F).2 fun z hz => ?_
  obtain ⟨O, O₁, σ, g, hO, h⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_58 l hk hU hu hΔ hz.2.1
  obtain ⟨a, -, ha⟩ := (h.polynomial_rings_eq_lem_2082 hO).surjOn (show z ∈ _ from ⟨hz, rfl⟩)
  exact ⟨O, matrix_linear_prop_lem_2 σ g a, h.convex_measure_prop_of_mvpoly_poly_lem_4 a, hO, ha, hF O O₁ σ g a h⟩

theorem polynomial_rings_eq_lem_4700 : (mvpolyPolyAbsDef_24 U u Δ).ComplexAnalyticNs154 fun z => z.2.2 :=
  polynomial_rings_prop_of_diff_on_diff_lem l hk hU hu hΔ h₀ fun _ _ _ _ a h => h.differentiableOn a.1 a.2

theorem polynomial_rings_eq_lem_4050 {f : B → ℂ} (hf : U.ComplexAnalyticNs154 f) : (mvpolyPolyAbsDef_24 U u Δ).ComplexAnalyticNs154 fun z => f z.1 :=
  polynomial_rings_prop_of_diff_on_diff_lem l hk hU hu hΔ h₀ fun _ _ _ _ a h => (hf _ _ (h.deriv_sum_eq_of_analytic_lem a.1)).comp
    (fun ζ _ => (cont_eq_lem_260 ζ).differentiableAt.differentiableWithinAt) h.core_arithmetic_mem_lem_1252

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2.PolynomialRingsNs190
