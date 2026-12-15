import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.Order
open Hyperbolic (Space2)

private lemma cont_mem_of_convex_lem {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [Nonempty Z] {n : ℕ}
    {Ω : Set X} {π : Z → X} (hπ : IsCoveringMapOn π Ω) (hsurj : ∀ x ∈ Ω, ∃ z, π z = x) {O : Set (Space2 n)}
    (hO : IsOpen O) (hc : Convex ℝ O) {σ : Space2 n → X} (hσ : ContinuousOn σ O) (h_mem_hyp_1556 : ∀ ξ ∈ O, σ ξ ∈ Ω) :
    ∃ τ : Space2 n → Z, ContinuousOn τ O ∧ ∀ ξ ∈ O, π (τ ξ) = σ ξ := by
  rcases O.eq_empty_or_nonempty with rfl | ⟨h_poly_hyp_58, h_step_hyp_19986⟩
  · exact ⟨fun _ => Classical.arbitrary Z, continuousOn_empty _, fun _ h => h.elim⟩
  have : ContractibleSpace O := hc.contractibleSpace ⟨h_poly_hyp_58, h_step_hyp_19986⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨z₀, hz₀⟩ := hsurj _ (h_mem_hyp_1556 h_poly_hyp_58 h_step_hyp_19986)
  let f : C(O, X) := ⟨O.domRestrict σ, hσ.domRestrict⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hπ.existsUnique_continuousMap_lifts f (a₀ := ⟨h_poly_hyp_58, h_step_hyp_19986⟩) hz₀ fun a => h_mem_hyp_1556 a a.2
  classical
  refine ⟨fun ξ => if h : ξ ∈ O then F ⟨ξ, h⟩ else z₀, ?_, fun ξ hξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext a
    simp [a.2]
  · simp only [hξ, dite_true]
    exact congrFun hF ⟨ξ, hξ⟩

private lemma polynomial_rings_eventually_of_cont_lem {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}
    {U : MatrixLinearNs626 X n} {π : Z → X} (hπ : IsCoveringMapOn π U.Ω) (hp : ContinuousOn U.p U.Ω)
    (hloc : ∀ O σ, U.IsDiffOnDiffMemPred O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x) {O : Set (Space2 n)}
    {τ : Space2 n → Z} (hτ : (U.pull π).IsDiffOnDiffMemPred O τ) {ξ : Space2 n} (hξ : ξ ∈ O) :
    ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z := by
  obtain ⟨hO, h_eq_hyp_2388, hτ⟩ := hτ
  have h₁ : π (τ ξ) ∈ U.Ω := (hτ ξ hξ).1
  have h₂ : U.p (π (τ ξ)) = ξ := (hτ ξ hξ).2
  have hσ : U.IsDiffOnDiffMemPred O (π ∘ τ) :=
    ⟨hO, hπ.continuousOn.comp h_eq_hyp_2388 fun ζ hζ => (hτ ζ hζ).1, fun ζ hζ => ⟨(hτ ζ hζ).1, (hτ ζ hζ).2⟩⟩
  obtain ⟨e, he, rfl⟩ := hπ.isLocalHomeomorphOn (τ ξ) h₁
  have h_ne_zero_hyp_1270 : Tendsto e (𝓝[e ⁻¹' U.Ω] (τ ξ)) (𝓝[U.Ω] (e (τ ξ))) :=
    (hπ.continuousAt h₁).continuousWithinAt.tendsto_nhdsWithin fun _ hz => hz
  have matrix_linear_exists_lem_288 : Tendsto U.p (𝓝[U.Ω] (e (τ ξ))) (𝓝 ξ) := by
    simpa [ContinuousWithinAt, h₂] using hp _ h₁
  have h_step_hyp_61398 : Tendsto (fun z => τ (U.p (e z))) (𝓝[e ⁻¹' U.Ω] (τ ξ)) (𝓝 (τ ξ)) :=
    ((h_eq_hyp_2388.continuousAt (hO.mem_nhds hξ)).tendsto).comp (matrix_linear_exists_lem_288.comp h_ne_zero_hyp_1270)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds he), h_step_hyp_61398 (e.open_source.mem_nhds he),
    h_ne_zero_hyp_1270.eventually (hloc O _ hσ ξ hξ), (matrix_linear_exists_lem_288.comp h_ne_zero_hyp_1270) (hO.mem_nhds hξ)] with z hz hz' h_step_hyp_19298 h_mem_hyp_2126
  exact e.injOn hz' hz h_step_hyp_19298

theorem polynomial_rings_eq_lem_5482 : IsWittSubspaceEqPred832 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 n X Z G _ _ _ _ U π hU hP
  obtain ⟨hpc, -, hsplit, hloc, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U hU
  have h_step_hyp_27034 : ∀ O τ, (U.pull π).IsDiffOnDiffMemPred O τ → U.IsDiffOnDiffMemPred O (π ∘ τ) := fun O τ ⟨hO, h_eq_hyp_2388, hτ⟩ =>
    ⟨hO, hP.covering.continuousOn.comp h_eq_hyp_2388 fun ζ hζ => (hτ ζ hζ).1, fun ζ hζ => ⟨(hτ ζ hζ).1, (hτ ζ hζ).2⟩⟩
  have h_not_hyp_46 : ∀ O τ (g : G), (U.pull π).IsDiffOnDiffMemPred O τ → (U.pull π).IsDiffOnDiffMemPred O fun ξ => g • τ ξ :=
    fun O τ g ⟨hO, h_eq_hyp_2388, hτ⟩ => ⟨hO, (hP.cont g).comp_continuousOn h_eq_hyp_2388, fun ζ hζ => by
      show π (g • τ ζ) ∈ U.Ω ∧ U.p (π (g • τ ζ)) = ζ
      rw [hP.inv]
      exact hτ ζ hζ⟩
  have hinv : ∀ O τ, (U.pull π).IsDiffOnDiffMemPred O τ → ∀ ξ ∈ O, ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z :=
    fun O τ hτ ξ hξ => polynomial_rings_eventually_of_cont_lem hP.covering hpc hloc hτ hξ
  have hlift : ∀ O : Set (Space2 n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
      ∃ τ : Fin U.deg_ne_lem → Space2 n → Z, (∀ i, (U.pull π).IsDiffOnDiffMemPred O (τ i)) ∧
        ∀ ξ ∈ O, BijOn (fun i => π (τ i ξ)) univ (U.abs_le_lem_6 ξ) := by
    intro O hO hc hΔ
    obtain ⟨σ, hσ, hbij⟩ := hsplit O hO hc hΔ
    rcases isEmpty_or_nonempty Z with IsConvexMeasureExistsPred82 | IsConvexMeasureExistsPred82
    · have h_step_hyp_61992 : U.Ω = ∅ := eq_empty_of_forall_notMem fun x hx => (hP.surj x hx).elim fun z _ => IsConvexMeasureExistsPred82.elim z
      have IsPolyCoeffNatDegLePred6 : U.deg_ne_lem = 0 := by simp [MatrixLinearNs626.deg_ne_lem, MatrixLinearNs626.abs_le_lem_6, h_step_hyp_61992]
      have : IsEmpty (Fin U.deg_ne_lem) := by rw [IsPolyCoeffNatDegLePred6]; infer_instance
      refine ⟨isEmptyElim, isEmptyElim, fun ξ _ => ?_⟩
      rw [MatrixLinearNs626.abs_le_lem_6, h_step_hyp_61992, empty_inter, univ_eq_empty_iff.mpr inferInstance]
      exact bijOn_empty _
    have h := fun i => cont_mem_of_convex_lem hP.covering hP.surj hO hc (hσ i).2.1 fun ξ hξ => ((hσ i).2.2 ξ hξ).1
    choose τ h_eq_hyp_2388 h_step_hyp_28554 using h
    refine ⟨τ, fun i => ⟨hO, h_eq_hyp_2388 i, fun ξ hξ => ?_⟩, fun ξ hξ => (hbij ξ hξ).congr fun i _ => (h_step_hyp_28554 i ξ hξ).symm⟩
    show π (τ i ξ) ∈ U.Ω ∧ U.p (π (τ i ξ)) = ξ
    rw [h_step_hyp_28554 i ξ hξ]
    exact (hσ i).2.2 ξ hξ
  refine ⟨hlift, fun O τ hτ => ⟨h_step_hyp_27034 O τ hτ, fun g => h_not_hyp_46 O τ g hτ, hinv O τ hτ⟩, fun z hz => ?_, ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) _ (hU.2.1 (π z) hz)
    obtain ⟨τ, hτ, hbij⟩ := hlift _ Metric.isOpen_ball (convex_ball _ r) fun ξ hξ => hball hξ
    obtain ⟨i, -, hi⟩ := (hbij _ (Metric.mem_ball_self hr)).surjOn ⟨hz, rfl⟩
    have hi' : π (τ i (U.p (π z))) = π z := hi
    obtain ⟨g, hg, -⟩ := hP.trans (τ i (U.p (π z))) z (by rw [hi']; exact hz) hi'.symm
    exact ⟨_, _, h_not_hyp_46 _ _ g (hτ i), Metric.mem_ball_self hr, hg⟩
  · intro O τ O' τ' ξ hτ hτ' hξ h_step_hyp_30254 heq
    obtain ⟨g, hg, -⟩ := hP.trans (τ ξ) (τ' ξ) (hτ.2.2 ξ hξ).1 heq
    have h_mem_hyp_3232 := h_not_hyp_46 O τ g hτ
    have ht : Tendsto (fun ζ => g • τ ζ) (𝓝 ξ) (𝓝[π ⁻¹' U.Ω] (τ' ξ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hg ▸ (h_mem_hyp_3232.2.1.continuousAt (h_mem_hyp_3232.1.mem_nhds hξ)).tendsto, ?_⟩
      filter_upwards [h_mem_hyp_3232.1.mem_nhds hξ] with ζ hζ using (h_mem_hyp_3232.2.2 ζ hζ).1
    refine ⟨g, ?_⟩
    filter_upwards [ht.eventually (hinv O' τ' hτ' ξ h_step_hyp_30254), h_mem_hyp_3232.1.mem_nhds hξ] with ζ h₁ hζ
    have h₂ : U.p (π (g • τ ζ)) = ζ := (h_mem_hyp_3232.2.2 ζ hζ).2
    rwa [h₂] at h₁

end Arithmetic2.MilnorWood.Order
