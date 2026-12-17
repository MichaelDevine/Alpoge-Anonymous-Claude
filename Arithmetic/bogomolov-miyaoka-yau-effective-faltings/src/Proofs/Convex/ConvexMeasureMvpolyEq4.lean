import Proofs.Measure.MeasureMvpolyComplex10

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs1581
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n}

omit [TopologicalSpace X] in
private theorem card_eq_lem_199 {ι : Type} {τ : ι → X} {F : Set X} (h : BijOn τ univ F) : F.ncard = Nat.card ι := by
  rw [← h.image_eq, h.injOn.ncard_image, ncard_univ]

theorem eq_of_mvpoly_eval_lem_8 (hU : U.mvpolyEvalDef_9) (hc : IsPreconnected {ξ : AuxStruct22 n | MvPolynomial.eval ξ U.Δ ≠ 0}) {ξ : AuxStruct22 n}
    (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) : (U.aux_sym_124 ξ).ncard = U.aux_sym_377 := by
  have hcont : ContinuousOn (fun ζ => (U.aux_sym_124 ζ).ncard) {ζ : AuxStruct22 n | MvPolynomial.eval ζ U.Δ ≠ 0} := by
    intro ζ hζ
    obtain ⟨r, hr, σ, -, -, hσ⟩ := mvpoly_dist_ne_zero_lem hU hζ
    refine (continuousAt_const.congr (f := fun _ => Nat.card (U.aux_sym_124 ζ)) ?_).continuousWithinAt
    filter_upwards [ball_mem_nhds ζ hr] with η hη using (card_eq_lem_199 (hσ η hη)).symm
  refine le_antisymm (le_ciSup (f := fun ζ => (U.aux_sym_124 ζ).ncard) ⟨(U.aux_sym_124 ξ).ncard, ?_⟩ ξ) (ciSup_le ?_)
  all_goals
    have key : ∀ ζ, (U.aux_sym_124 ζ).ncard ≤ (U.aux_sym_124 ξ).ncard := fun ζ => by
      by_cases hζ : MvPolynomial.eval ζ U.Δ = 0
      · have : U.aux_sym_124 ζ = ∅ := eq_empty_of_forall_notMem fun x hx => hU.2.1 x hx.1 (by rw [hx.2]; exact hζ)
        simp [this]
      · exact (hc.constant hcont hζ hξ).le
  · rintro _ ⟨ζ, rfl⟩
    exact key ζ
  · exact key

theorem eq_of_convex_mvpoly_lem (hU : U.mvpolyEvalDef_9) {O : Set (AuxStruct22 n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) {x : X} (hx : x ∈ U.Ω) (hp : U.p x ∈ O) :
    ∃ σ, U.auxDef_2664 O σ ∧ σ (U.p x) = x ∧ ∀ σ', U.auxDef_2664 O σ' → σ' (U.p x) = x → EqOn σ' σ O := by
  classical
  have := hc.contractibleSpace ⟨_, hp⟩
  have := hO.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, hu⟩ := hU.2.2.1.existsUnique_continuousMap_lifts (A := O)
    ⟨Subtype.val, continuous_subtype_val⟩ (a₀ := ⟨_, hp⟩) (e₀ := ⟨x, hx⟩) rfl fun a => hΔ a a.2
  refine ⟨fun ξ => if h : ξ ∈ O then F ⟨ξ, h⟩ else x, ⟨hO, ?_, fun ξ hξ => ?_⟩, ?_, fun σ' h' e ξ hξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp F.continuous).congr fun a => ?_
    simp only [Function.comp_apply, domRestrict_apply, a.2, dite_true]
  · simp only [hξ, dite_true]
    exact ⟨(F _).2, congrFun hF ⟨ξ, hξ⟩⟩
  · simp only [hp, dite_true, hF0]
  · have := hu ⟨fun a => ⟨σ' a, (h'.2.2 a a.2).1⟩, (continuousOn_iff_continuous_domRestrict.1 h'.2.1).subtype_mk _⟩
      ⟨Subtype.ext e, funext fun a => (h'.2.2 a a.2).2⟩
    simp only [hξ, dite_true, ← this]
    rfl

theorem mem_of_convex_mvpoly_lem (hU : U.mvpolyEvalDef_9)
    (hd : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.aux_sym_124 ξ).ncard = U.aux_sym_377) {O : Set (AuxStruct22 n)} (hO : IsOpen O)
    (hc : Convex ℝ O) (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) : ∃ σ : Fin U.aux_sym_377 → AuxStruct22 n → X,
      (∀ i, U.auxDef_2664 O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (U.aux_sym_124 ξ) := by
  obtain ⟨h_step_30717, h_step_17685, h₀⟩ : ∃ h_step_30717, MvPolynomial.eval h_step_30717 U.Δ ≠ 0 ∧ (O.Nonempty → h_step_30717 ∈ O) := by
    rcases O.eq_empty_or_nonempty with rfl | ⟨ξ, hξ⟩
    · obtain ⟨ξ, hξ⟩ := eval_ne_zero_lem_2 hU.1
      exact ⟨ξ, hξ, fun h => absurd h not_nonempty_empty⟩
    · exact ⟨ξ, hΔ ξ hξ, fun _ => hξ⟩
  have := (hU.2.2.2 h_step_30717).to_subtype
  let e : Fin U.aux_sym_377 ≃ U.aux_sym_124 h_step_30717 := (Finite.equivFinOfCardEq (hd h_step_30717 h_step_17685)).symm
  rcases O.eq_empty_or_nonempty with rfl | aux_sym_8036
  · exact ⟨fun i _ => e i, fun i => ⟨hO, continuousOn_empty _, fun _ h => h.elim⟩, fun _ h => h.elim⟩
  have hp : ∀ i, U.p (e i) = h_step_30717 := fun i => (e i).2.2
  choose σ hσ h_step_41279 h_step_46868 using fun i => eq_of_convex_mvpoly_lem hU hO hc hΔ (e i).2.1 (by rw [hp]; exact h₀ aux_sym_8036)
  simp only [hp] at h_step_41279 h_step_46868
  refine ⟨σ, hσ, fun ξ hξ => ⟨fun i _ => (hσ i).2.2 ξ hξ, fun i _ j _ hij => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨hx, hq⟩ := (hσ i).2.2 ξ hξ
    obtain ⟨τ, -, -, hτ⟩ := eq_of_convex_mvpoly_lem hU hO hc hΔ hx (hq.symm ▸ hξ)
    rw [hq] at hτ
    have h1 := (hτ _ (hσ i) rfl (h₀ aux_sym_8036)).trans (hτ _ (hσ j) hij.symm (h₀ aux_sym_8036)).symm
    rw [h_step_41279, h_step_41279] at h1
    exact e.injective (Subtype.ext h1)
  · have hq : U.p x = ξ := hx.2
    obtain ⟨τ, hτ, h_step_2274, -⟩ := eq_of_convex_mvpoly_lem hU hO hc hΔ hx.1 (hq.symm ▸ hξ)
    obtain ⟨i, hi⟩ := e.surjective ⟨τ h_step_30717, hτ.2.2 h_step_30717 (h₀ aux_sym_8036)⟩
    refine ⟨i, mem_univ _, ?_⟩
    rw [hq] at h_step_2274
    exact (h_step_46868 i τ hτ (by rw [hi]) hξ).symm.trans h_step_2274

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs1581
