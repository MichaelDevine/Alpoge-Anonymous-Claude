import Proofs.PolynomialRings.ConvexMeasureNs464ContEq4

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs464
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}

omit [TopologicalSpace X] in
private theorem mvpoly_poly_card_ne_zero_lem_18 {ι : Type} {τ : ι → X} {F : Set X} (h : BijOn τ univ F) : F.ncard = Nat.card ι := by
  rw [← h.image_eq, h.injOn.ncard_image, ncard_univ]

theorem ncard_eq_of_mvpoly_poly_lem_2 (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hc : IsPreconnected {ξ : Space2 n | MvPolynomial.eval ξ U.Δ ≠ 0}) {ξ : Space2 n}
    (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) : (U.abs_le_lem_6 ξ).ncard = U.deg_ne_lem := by
  have hcont : ContinuousOn (fun ζ => (U.abs_le_lem_6 ζ).ncard) {ζ : Space2 n | MvPolynomial.eval ζ U.Δ ≠ 0} := by
    intro ζ hζ
    obtain ⟨r, hr, σ, -, -, hσ⟩ := mvpoly_poly_ne_zero_lem_114 hU hζ
    refine (continuousAt_const.congr (f := fun _ => Nat.card (U.abs_le_lem_6 ζ)) ?_).continuousWithinAt
    filter_upwards [ball_mem_nhds ζ hr] with η hη using (mvpoly_poly_card_ne_zero_lem_18 (hσ η hη)).symm
  refine le_antisymm (le_ciSup (f := fun ζ => (U.abs_le_lem_6 ζ).ncard) ⟨(U.abs_le_lem_6 ξ).ncard, ?_⟩ ξ) (ciSup_le ?_)
  all_goals
    have key : ∀ ζ, (U.abs_le_lem_6 ζ).ncard ≤ (U.abs_le_lem_6 ξ).ncard := fun ζ => by
      by_cases hζ : MvPolynomial.eval ζ U.Δ = 0
      · have : U.abs_le_lem_6 ζ = ∅ := eq_empty_of_forall_notMem fun x hx => hU.2.1 x hx.1 (by rw [hx.2]; exact hζ)
        simp [this]
      · exact (hc.constant hcont hζ hξ).le
  · rintro _ ⟨ζ, rfl⟩
    exact key ζ
  · exact key

theorem convex_measure_exists_of_mvpoly_poly_lem_2 (hU : U.IsMvpolyPolyAbsNeZeroPred2) {O : Set (Space2 n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) {x : X} (hx : x ∈ U.Ω) (hp : U.p x ∈ O) :
    ∃ σ, U.IsDiffOnDiffMemPred O σ ∧ σ (U.p x) = x ∧ ∀ σ', U.IsDiffOnDiffMemPred O σ' → σ' (U.p x) = x → EqOn σ' σ O := by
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

theorem convex_measure_mem_of_mvpoly_poly_lem (hU : U.IsMvpolyPolyAbsNeZeroPred2)
    (hd : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.abs_le_lem_6 ξ).ncard = U.deg_ne_lem) {O : Set (Space2 n)} (hO : IsOpen O)
    (hc : Convex ℝ O) (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) : ∃ σ : Fin U.deg_ne_lem → Space2 n → X,
      (∀ i, U.IsDiffOnDiffMemPred O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (U.abs_le_lem_6 ξ) := by
  obtain ⟨h_poly_hyp_58, h_step_hyp_19986, h₀⟩ : ∃ h_poly_hyp_58, MvPolynomial.eval h_poly_hyp_58 U.Δ ≠ 0 ∧ (O.Nonempty → h_poly_hyp_58 ∈ O) := by
    rcases O.eq_empty_or_nonempty with rfl | ⟨ξ, hξ⟩
    · obtain ⟨ξ, hξ⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 hU.1
      exact ⟨ξ, hξ, fun h => absurd h not_nonempty_empty⟩
    · exact ⟨ξ, hΔ ξ hξ, fun _ => hξ⟩
  have := (hU.2.2.2 h_poly_hyp_58).to_subtype
  let e : Fin U.deg_ne_lem ≃ U.abs_le_lem_6 h_poly_hyp_58 := (Finite.equivFinOfCardEq (hd h_poly_hyp_58 h_step_hyp_19986)).symm
  rcases O.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · exact ⟨fun i _ => e i, fun i => ⟨hO, continuousOn_empty _, fun _ h => h.elim⟩, fun _ h => h.elim⟩
  have hp : ∀ i, U.p (e i) = h_poly_hyp_58 := fun i => (e i).2.2
  choose σ hσ h_le_hyp_11494 h_step_hyp_52930 using fun i => convex_measure_exists_of_mvpoly_poly_lem_2 hU hO hc hΔ (e i).2.1 (by rw [hp]; exact h₀ coeff_ne_zero_of_val_lem)
  simp only [hp] at h_le_hyp_11494 h_step_hyp_52930
  refine ⟨σ, hσ, fun ξ hξ => ⟨fun i _ => (hσ i).2.2 ξ hξ, fun i _ j _ hij => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨hx, hq⟩ := (hσ i).2.2 ξ hξ
    obtain ⟨τ, -, -, hτ⟩ := convex_measure_exists_of_mvpoly_poly_lem_2 hU hO hc hΔ hx (hq.symm ▸ hξ)
    rw [hq] at hτ
    have h1 := (hτ _ (hσ i) rfl (h₀ coeff_ne_zero_of_val_lem)).trans (hτ _ (hσ j) hij.symm (h₀ coeff_ne_zero_of_val_lem)).symm
    rw [h_le_hyp_11494, h_le_hyp_11494] at h1
    exact e.injective (Subtype.ext h1)
  · have hq : U.p x = ξ := hx.2
    obtain ⟨τ, hτ, h_step_hyp_2630, -⟩ := convex_measure_exists_of_mvpoly_poly_lem_2 hU hO hc hΔ hx.1 (hq.symm ▸ hξ)
    obtain ⟨i, hi⟩ := e.surjective ⟨τ h_poly_hyp_58, hτ.2.2 h_poly_hyp_58 (h₀ coeff_ne_zero_of_val_lem)⟩
    refine ⟨i, mem_univ _, ?_⟩
    rw [hq] at h_step_hyp_2630
    exact (h_step_hyp_52930 i τ hτ (by rw [hi]) hξ).symm.trans h_step_hyp_2630

end Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs464
