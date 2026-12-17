import Proofs.General.AuxLemmas772

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Order
open AuxNs5459 (AuxStruct22)

private lemma continuous_eq_of_convex_lem {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [Nonempty Z] {n : ℕ}
    {Ω : Set X} {π : Z → X} (hπ : IsCoveringMapOn π Ω) (hsurj : ∀ x ∈ Ω, ∃ z, π z = x) {O : Set (AuxStruct22 n)}
    (hO : IsOpen O) (hc : Convex ℝ O) {σ : AuxStruct22 n → X} (hσ : ContinuousOn σ O) (h_step_19365 : ∀ ξ ∈ O, σ ξ ∈ Ω) :
    ∃ τ : AuxStruct22 n → Z, ContinuousOn τ O ∧ ∀ ξ ∈ O, π (τ ξ) = σ ξ := by
  rcases O.eq_empty_or_nonempty with rfl | ⟨h_step_30717, h_step_17685⟩
  · exact ⟨fun _ => Classical.arbitrary Z, continuousOn_empty _, fun _ h => h.elim⟩
  have : ContractibleSpace O := hc.contractibleSpace ⟨h_step_30717, h_step_17685⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨z₀, hz₀⟩ := hsurj _ (h_step_19365 h_step_30717 h_step_17685)
  let f : C(O, X) := ⟨O.domRestrict σ, hσ.domRestrict⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hπ.existsUnique_continuousMap_lifts f (a₀ := ⟨h_step_30717, h_step_17685⟩) hz₀ fun a => h_step_19365 a a.2
  classical
  refine ⟨fun ξ => if h : ξ ∈ O then F ⟨ξ, h⟩ else z₀, ?_, fun ξ hξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext a
    simp [a.2]
  · simp only [hξ, dite_true]
    exact congrFun hF ⟨ξ, hξ⟩

private lemma eventually_nhds_eq_of_continuous_lem_2 {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}
    {U : aux_sym_2191 X n} {π : Z → X} (hπ : IsCoveringMapOn π U.Ω) (hp : ContinuousOn U.p U.Ω)
    (hloc : ∀ O σ, U.auxDef_2664 O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x) {O : Set (AuxStruct22 n)}
    {τ : AuxStruct22 n → Z} (hτ : (U.pull π).auxDef_2664 O τ) {ξ : AuxStruct22 n} (hξ : ξ ∈ O) :
    ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z := by
  obtain ⟨hO, h_step_13612, hτ⟩ := hτ
  have h₁ : π (τ ξ) ∈ U.Ω := (hτ ξ hξ).1
  have h₂ : U.p (π (τ ξ)) = ξ := (hτ ξ hξ).2
  have hσ : U.auxDef_2664 O (π ∘ τ) :=
    ⟨hO, hπ.continuousOn.comp h_step_13612 fun ζ hζ => (hτ ζ hζ).1, fun ζ hζ => ⟨(hτ ζ hζ).1, (hτ ζ hζ).2⟩⟩
  obtain ⟨e, he, rfl⟩ := hπ.isLocalHomeomorphOn (τ ξ) h₁
  have h_step_35391 : Tendsto e (𝓝[e ⁻¹' U.Ω] (τ ξ)) (𝓝[U.Ω] (e (τ ξ))) :=
    (hπ.continuousAt h₁).continuousWithinAt.tendsto_nhdsWithin fun _ hz => hz
  have aux_sym_2202 : Tendsto U.p (𝓝[U.Ω] (e (τ ξ))) (𝓝 ξ) := by
    simpa [ContinuousWithinAt, h₂] using hp _ h₁
  have h_step_54331 : Tendsto (fun z => τ (U.p (e z))) (𝓝[e ⁻¹' U.Ω] (τ ξ)) (𝓝 (τ ξ)) :=
    ((h_step_13612.continuousAt (hO.mem_nhds hξ)).tendsto).comp (aux_sym_2202.comp h_step_35391)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds he), h_step_54331 (e.open_source.mem_nhds he),
    h_step_35391.eventually (hloc O _ hσ ξ hξ), (aux_sym_2202.comp h_step_35391) (hO.mem_nhds hξ)] with z hz hz' h_step_17063 h_step_27609
  exact e.injOn hz' hz h_step_17063

theorem aux_lem_24558 : auxDef_7281 := by
  intro aux_sym_8186 n X Z G _ _ _ _ U π hU hP
  obtain ⟨hpc, -, hsplit, hloc, -⟩ := aux_sym_8186.aux_sym_8886 n X U hU
  have h_step_23906 : ∀ O τ, (U.pull π).auxDef_2664 O τ → U.auxDef_2664 O (π ∘ τ) := fun O τ ⟨hO, h_step_13612, hτ⟩ =>
    ⟨hO, hP.covering.continuousOn.comp h_step_13612 fun ζ hζ => (hτ ζ hζ).1, fun ζ hζ => ⟨(hτ ζ hζ).1, (hτ ζ hζ).2⟩⟩
  have h_step_11660 : ∀ O τ (g : G), (U.pull π).auxDef_2664 O τ → (U.pull π).auxDef_2664 O fun ξ => g • τ ξ :=
    fun O τ g ⟨hO, h_step_13612, hτ⟩ => ⟨hO, (hP.cont g).comp_continuousOn h_step_13612, fun ζ hζ => by
      show π (g • τ ζ) ∈ U.Ω ∧ U.p (π (g • τ ζ)) = ζ
      rw [hP.inv]
      exact hτ ζ hζ⟩
  have hinv : ∀ O τ, (U.pull π).auxDef_2664 O τ → ∀ ξ ∈ O, ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z :=
    fun O τ hτ ξ hξ => eventually_nhds_eq_of_continuous_lem_2 hP.covering hpc hloc hτ hξ
  have hlift : ∀ O : Set (AuxStruct22 n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
      ∃ τ : Fin U.aux_sym_377 → AuxStruct22 n → Z, (∀ i, (U.pull π).auxDef_2664 O (τ i)) ∧
        ∀ ξ ∈ O, BijOn (fun i => π (τ i ξ)) univ (U.aux_sym_124 ξ) := by
    intro O hO hc hΔ
    obtain ⟨σ, hσ, hbij⟩ := hsplit O hO hc hΔ
    rcases isEmpty_or_nonempty Z with aux_sym_5944 | aux_sym_5944
    · have h_step_54887 : U.Ω = ∅ := eq_empty_of_forall_notMem fun x hx => (hP.surj x hx).elim fun z _ => aux_sym_5944.elim z
      have aux_sym_8921 : U.aux_sym_377 = 0 := by simp [aux_sym_2191.aux_sym_377, aux_sym_2191.aux_sym_124, h_step_54887]
      have : IsEmpty (Fin U.aux_sym_377) := by rw [aux_sym_8921]; infer_instance
      refine ⟨isEmptyElim, isEmptyElim, fun ξ _ => ?_⟩
      rw [aux_sym_2191.aux_sym_124, h_step_54887, empty_inter, univ_eq_empty_iff.mpr inferInstance]
      exact bijOn_empty _
    have h := fun i => continuous_eq_of_convex_lem hP.covering hP.surj hO hc (hσ i).2.1 fun ξ hξ => ((hσ i).2.2 ξ hξ).1
    choose τ h_step_13612 h_step_25239 using h
    refine ⟨τ, fun i => ⟨hO, h_step_13612 i, fun ξ hξ => ?_⟩, fun ξ hξ => (hbij ξ hξ).congr fun i _ => (h_step_25239 i ξ hξ).symm⟩
    show π (τ i ξ) ∈ U.Ω ∧ U.p (π (τ i ξ)) = ξ
    rw [h_step_25239 i ξ hξ]
    exact (hσ i).2.2 ξ hξ
  refine ⟨hlift, fun O τ hτ => ⟨h_step_23906 O τ hτ, fun g => h_step_11660 O τ g hτ, hinv O τ hτ⟩, fun z hz => ?_, ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) _ (hU.2.1 (π z) hz)
    obtain ⟨τ, hτ, hbij⟩ := hlift _ Metric.isOpen_ball (convex_ball _ r) fun ξ hξ => hball hξ
    obtain ⟨i, -, hi⟩ := (hbij _ (Metric.mem_ball_self hr)).surjOn ⟨hz, rfl⟩
    have hi' : π (τ i (U.p (π z))) = π z := hi
    obtain ⟨g, hg, -⟩ := hP.trans (τ i (U.p (π z))) z (by rw [hi']; exact hz) hi'.symm
    exact ⟨_, _, h_step_11660 _ _ g (hτ i), Metric.mem_ball_self hr, hg⟩
  · intro O τ O' τ' ξ hτ hτ' hξ h_step_26704 heq
    obtain ⟨g, hg, -⟩ := hP.trans (τ ξ) (τ' ξ) (hτ.2.2 ξ hξ).1 heq
    have h_step_41797 := h_step_11660 O τ g hτ
    have ht : Tendsto (fun ζ => g • τ ζ) (𝓝 ξ) (𝓝[π ⁻¹' U.Ω] (τ' ξ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hg ▸ (h_step_41797.2.1.continuousAt (h_step_41797.1.mem_nhds hξ)).tendsto, ?_⟩
      filter_upwards [h_step_41797.1.mem_nhds hξ] with ζ hζ using (h_step_41797.2.2 ζ hζ).1
    refine ⟨g, ?_⟩
    filter_upwards [ht.eventually (hinv O' τ' hτ' ξ h_step_26704), h_step_41797.1.mem_nhds hξ] with ζ h₁ hζ
    have h₂ : U.p (π (g • τ ζ)) = ζ := (h_step_41797.2.2 ζ hζ).2
    rwa [h₂] at h₁

end aux_sym_5167.aux_sym_7962.Order
