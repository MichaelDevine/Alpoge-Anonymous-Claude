import Proofs.General.AuxLemmas772

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Order
open AuxNs5459 (AuxStruct22)

private theorem aux_lem_26000 {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n}
    {O O' : Set (AuxStruct22 n)} {σ : AuxStruct22 n → X} (h : U.auxDef_2664 O σ) (h_step_27837 : IsOpen O') (hsub : O' ⊆ O) :
    U.auxDef_2664 O' σ :=
  ⟨h_step_27837, h.2.1.mono hsub, fun ξ hξ => h.2.2 ξ (hsub hξ)⟩

theorem AuxNs6184 : auxDef_946 := by
  classical
  intro hL hF n X Z G _ _ _ _ U π s hU hπ hs hz
  obtain ⟨z₀, h_step_13971, hz₀⟩ := hz
  obtain ⟨S1, -, -, aux_sym_448, -⟩ := hL.aux_sym_8886 n X U hU.1
  obtain ⟨aux_sym_5369, aux_sym_4354, aux_sym_10335, aux_sym_4995⟩ := hF n X Z G U π hU.1 hπ
  have ident : ∀ (B : Set (AuxStruct22 n)) (σ : AuxStruct22 n → Z) (g : G), IsPreconnected B → (U.pull π).auxDef_2664 B σ →
      ∀ ξ ∈ B, (∀ᶠ ζ in 𝓝 ξ, s (g • σ ζ) = 0) → ∀ ζ ∈ B, s (g • σ ζ) = 0 := by
    intro B σ g hB hσ ξ hξ aux_sym_398 ζ hζ
    have hd : DifferentiableOn ℂ (s ∘ fun ξ => g • σ ξ) B := hs B _ ((aux_sym_4354 B σ hσ).2.1 g)
    have han := ((hL.aux_sym_6007.aux_sym_4241 n B hσ.1).1 _ hd).1
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hB hξ aux_sym_398 hζ
  have transfer : ∀ (B B' : Set (AuxStruct22 n)) (σ σ' : AuxStruct22 n → Z) (ξ : AuxStruct22 n), IsPreconnected B →
      (U.pull π).auxDef_2664 B σ → (U.pull π).auxDef_2664 B' σ' → ξ ∈ B → ξ ∈ B' → π (σ' ξ) = π (σ ξ) →
      (∀ g : G, ∀ ζ ∈ B', s (g • σ' ζ) = 0) → ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0 := by
    intro B B' σ σ' ξ hB hσ hσ' hξ h_step_26704 heq aux_sym_6647 g
    obtain ⟨h, hh⟩ := aux_sym_4995 B σ B' σ' ξ hσ hσ' hξ h_step_26704 heq
    refine ident B σ g hB hσ ξ hξ ?_
    filter_upwards [hh, hσ'.1.mem_nhds h_step_26704] with ζ hζ h_step_35287
    have h0 := aux_sym_6647 (g * h⁻¹) ζ h_step_35287
    rwa [hζ, smul_smul, inv_mul_cancel_right] at h0
  have aux_sym_7565 : ∀ x ∈ U.Ω, ∃ (B : Set (AuxStruct22 n)) (σ : AuxStruct22 n → Z), Convex ℝ B ∧ (U.pull π).auxDef_2664 B σ ∧
      U.p x ∈ B ∧ π (σ (U.p x)) = x := by
    intro x hx
    obtain ⟨z, rfl⟩ := hπ.surj x hx
    obtain ⟨O, τ, hτ, hO, h_step_25136⟩ := aux_sym_10335 z hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hτ.1 _ hO
    exact ⟨Metric.ball (U.p (π z)) r, τ, convex_ball _ _, aux_lem_26000 hτ Metric.isOpen_ball hball,
      Metric.mem_ball_self hr, by rw [h_step_25136]⟩
  have aux_sym_3679 : ∀ (B : Set (AuxStruct22 n)) (σ : AuxStruct22 n → Z) (x : X), x ∈ U.Ω → (U.pull π).auxDef_2664 B σ → U.p x ∈ B →
      π (σ (U.p x)) = x → ∀ᶠ x' in 𝓝[U.Ω] x, U.p x' ∈ B ∧ π (σ (U.p x')) = x' := by
    intro B σ x hx hσ hB h_step_28580
    have h1 := aux_sym_448 B (π ∘ σ) (aux_sym_4354 B σ hσ).1 (U.p x) hB
    simp only [Function.comp_apply, h_step_28580] at h1
    filter_upwards [(S1 x hx).tendsto.eventually_mem (hσ.1.mem_nhds hB), h1] with x' h2 h3
    exact ⟨h2, h3⟩
  let aux_sym_8471 : X → Prop := fun x => ∃ (B : Set (AuxStruct22 n)) (σ : AuxStruct22 n → Z), Convex ℝ B ∧
    (U.pull π).auxDef_2664 B σ ∧ U.p x ∈ B ∧ π (σ (U.p x)) = x ∧ ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0
  have h_step_25458 : ∀ (x : X) (B : Set (AuxStruct22 n)) (σ : AuxStruct22 n → Z), Convex ℝ B → (U.pull π).auxDef_2664 B σ →
      U.p x ∈ B → π (σ (U.p x)) = x → (aux_sym_8471 x ↔ ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0) := by
    intro x B σ hBc hσ hB h_step_28580
    constructor
    · rintro ⟨B', σ', -, hσ', hB', h_step_47206, aux_sym_6647⟩
      exact transfer B B' σ σ' (U.p x) hBc.isPreconnected hσ hσ' hB hB' (h_step_47206.trans h_step_28580.symm) aux_sym_6647
    · exact fun h => ⟨B, σ, hBc, hσ, hB, h_step_28580, h⟩
  have locally : ∀ x ∈ U.Ω, ∀ᶠ x' in 𝓝[U.Ω] x, (aux_sym_8471 x' ↔ aux_sym_8471 x) := by
    intro x hx
    obtain ⟨B, σ, hBc, hσ, hB, h_step_28580⟩ := aux_sym_7565 x hx
    filter_upwards [aux_sym_3679 B σ x hx hσ hB h_step_28580] with x' hx'
    rw [h_step_25458 x' B σ hBc hσ hx'.1 hx'.2, h_step_25458 x B σ hBc hσ hB h_step_28580]
  have alive : ∀ x ∈ U.Ω, ¬aux_sym_8471 x := by
    have hcont : ContinuousOn (fun x => decide (aux_sym_8471 x)) U.Ω := by
      intro x hx
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
      filter_upwards [locally x hx] with x' hx'
      simp only [hx']
    have h_step_21368 : ¬aux_sym_8471 (π z₀) := by
      rintro ⟨B, σ, -, hσ, hB, h_step_28580, aux_sym_6647⟩
      obtain ⟨g, hg⟩ := (hπ.trans (σ (U.p (π z₀))) z₀ (hσ.2.2 _ hB).1 h_step_28580.symm).exists
      have h0 := aux_sym_6647 g _ hB
      rw [hg] at h0
      exact hz₀ h0
    intro x hx hd
    have h := hU.2.isPreconnected.constant hcont hx h_step_13971
    simp [hd, h_step_21368] at h
  obtain ⟨h_step_30717, h_step_17685⟩ : ∃ h_step_30717 : AuxStruct22 n, MvPolynomial.eval h_step_30717 U.Δ ≠ 0 := by
    by_contra h
    push Not at h
    exact hU.1.1 (MvPolynomial.funext fun ξ => by simp [h ξ])
  obtain ⟨B, h_step_1106, hBc, h_step_772, h_step_4796⟩ : ∃ B : Set (AuxStruct22 n), IsOpen B ∧ Convex ℝ B ∧ h_step_30717 ∈ B ∧
      ∀ ξ ∈ B, MvPolynomial.eval ξ U.Δ ≠ 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) h_step_30717 h_step_17685
    exact ⟨Metric.ball h_step_30717 r, Metric.isOpen_ball, convex_ball _ _, Metric.mem_ball_self hr, fun ξ hξ => hball hξ⟩
  obtain ⟨τ, hτ, hbij⟩ := aux_sym_5369 B h_step_1106 hBc h_step_4796
  have h_step_43947 : ∀ i, ∃ g : G, ∃ ζ ∈ B, s (g • τ i ζ) ≠ 0 := by
    intro i
    have hmem := (hτ i).2.2 h_step_30717 h_step_772
    have hp : U.p (π (τ i h_step_30717)) = h_step_30717 := hmem.2
    by_contra h
    push Not at h
    exact alive _ hmem.1 ⟨B, τ i, hBc, hτ i, by rw [hp]; exact h_step_772, by rw [hp], h⟩
  choose g hg using h_step_43947
  have hcont : ∀ i, ContinuousOn (fun ξ => s (g i • τ i ξ)) B := fun i =>
    (hs B _ ((aux_sym_4354 B (τ i) (hτ i)).2.1 (g i))).continuousOn
  have step : ∀ i (V : Set (AuxStruct22 n)), IsOpen V → V ⊆ B → V.Nonempty → ∃ ξ ∈ V, s (g i • τ i ξ) ≠ 0 := by
    intro i V hV h_step_12375 ⟨ξ, hξ⟩
    by_contra h
    push Not at h
    obtain ⟨ζ, hζ, aux_sym_8036⟩ := hg i
    exact aux_sym_8036 (ident B (τ i) (g i) hBc.isPreconnected (hτ i) ξ (h_step_12375 hξ)
      (Filter.eventually_of_mem (hV.mem_nhds hξ) h) ζ hζ)
  have dense : ∀ (S : Finset (Fin U.aux_sym_377)) (V : Set (AuxStruct22 n)), IsOpen V → V ⊆ B → V.Nonempty →
      ∃ ξ ∈ V, ∀ i ∈ S, s (g i • τ i ξ) ≠ 0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · exact fun V _ _ ⟨ξ, hξ⟩ => ⟨ξ, hξ, by simp⟩
    · intro a S _ ih V hV h_step_12375 h_step_30291
      have hV' : IsOpen (V ∩ (fun ξ => s (g a • τ a ξ)) ⁻¹' {0}ᶜ) :=
        ((hcont a).mono h_step_12375).isOpen_inter_preimage hV isOpen_compl_singleton
      obtain ⟨ξ₁, h_step_21120, h_step_37497⟩ := step a V hV h_step_12375 h_step_30291
      obtain ⟨ξ, ⟨h_step_27327, h_step_25038⟩, h_step_7438⟩ := ih _ hV' (inter_subset_left.trans h_step_12375) ⟨ξ₁, h_step_21120, h_step_37497⟩
      refine ⟨ξ, h_step_27327, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h_step_25038
      · exact h_step_7438 i hi
  refine ⟨{ξ ∈ B | ∀ i, s (g i • τ i ξ) ≠ 0}, ?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro ξ ⟨h_step_31367, hξ⟩
    have hB := h_step_1106.mem_nhds h_step_31367
    have aux_sym_398 : ∀ i, ∀ᶠ ζ in 𝓝 ξ, s (g i • τ i ζ) ≠ 0 := fun i =>
      ((hcont i).continuousAt hB).eventually_ne (hξ i)
    filter_upwards [hB, Filter.eventually_all.2 aux_sym_398] with ζ h1 h2 using ⟨h1, h2⟩
  · obtain ⟨ξ, hξ, h⟩ := dense Finset.univ B h_step_1106 subset_rfl ⟨h_step_30717, h_step_772⟩
    exact ⟨ξ, hξ, fun i => h i (Finset.mem_univ i)⟩
  · rintro ξ ⟨h_step_31367, hξ⟩
    refine ⟨h_step_4796 ξ h_step_31367, fun x hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := (hbij ξ h_step_31367).surjOn hx
    exact ⟨g i • τ i ξ, hπ.inv _ _, hξ i⟩

end aux_sym_5167.aux_sym_7962.Order
