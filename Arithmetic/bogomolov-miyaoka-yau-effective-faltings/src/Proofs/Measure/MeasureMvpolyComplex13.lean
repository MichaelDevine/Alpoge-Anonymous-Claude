import Proofs.Measure.MeasureMvpolyComplex8

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs329
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X]

theorem compact_of_mvpoly_eval_lem (sh : mvpolyComplexDerivDef_4) {n : ℕ} {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {K : Set (AuxStruct22 n)}
    (hK : IsCompact K) (hΔ : ∀ ξ ∈ K, MvPolynomial.eval ξ U.Δ ≠ 0) : IsCompact (U.Ω ∩ U.p ⁻¹' K) := by
  have key : ∀ ξ ∈ K, ∃ S ∈ 𝓝 ξ, IsCompact (U.Ω ∩ U.p ⁻¹' (S ∩ K)) := by
    intro ξ hξ
    obtain ⟨r, hr, σ, -, hσ, hb⟩ := mvpoly_dist_ne_zero_lem_2 sh hU (hΔ ξ hξ)
    have hs : closedBall ξ (r / 2) ∩ K ⊆ ball ξ r :=
      inter_subset_left.trans (closedBall_subset_ball (half_lt_self hr))
    refine ⟨closedBall ξ (r / 2), closedBall_mem_nhds ξ (half_pos hr), ?_⟩
    have e : U.Ω ∩ U.p ⁻¹' (closedBall ξ (r / 2) ∩ K) = ⋃ i, σ i '' (closedBall ξ (r / 2) ∩ K) := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => ?_)
      · obtain ⟨i, -, hi⟩ := (hb _ (hs hx.2)).surjOn (show x ∈ U.aux_sym_124 (U.p x) from ⟨hx.1, rfl⟩)
        exact mem_iUnion.2 ⟨i, _, hx.2, hi⟩
      · rintro _ ⟨ζ, hζ, rfl⟩
        have h := (hσ i).2.2 ζ (hs hζ)
        exact ⟨h.1, by rwa [mem_preimage, h.2]⟩
    rw [e]
    exact isCompact_iUnion fun i =>
      (hK.inter_left isClosed_closedBall).image_of_continuousOn ((hσ i).2.1.mono hs)
  choose! S hS hc using key
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover S hS
  have e : U.Ω ∩ U.p ⁻¹' K = ⋃ ξ ∈ t, U.Ω ∩ U.p ⁻¹' (S ξ ∩ K) := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun ξ _ x hx => ⟨hx.1, hx.2.2⟩)
    obtain ⟨ξ, hξ, h⟩ := mem_iUnion₂.1 (hcov hx.2)
    exact mem_iUnion₂.2 ⟨ξ, hξ, hx.1, h, hx.2⟩
  rw [e]
  exact t.isCompact_biUnion fun ξ hξ => hc ξ (ht ξ hξ)

theorem le_of_mvpoly_complex_lem (sh : mvpolyComplexDerivDef_4) {C : aux_sym_2191 X 1} (hC : C.mvpolyEvalDef_9) {K : Set ℂ} (hK : IsCompact K)
    (hΔ : ∀ z ∈ K, MvPolynomial.eval (fun _ => z) C.Δ ≠ 0) {G : X → ℝ} (hG : ContinuousOn G C.Ω) :
    ∃ c, ∀ z ∈ K, ∀ x ∈ C.aux_sym_124 (fun _ => z), |G x| ≤ c := by
  have hK' : IsCompact ((fun (z : ℂ) (_ : Fin 1) => z) '' K) := hK.image (continuous_pi fun _ => continuous_id)
  obtain ⟨c, hc⟩ := (compact_of_mvpoly_eval_lem sh hC hK' (forall_mem_image.2 hΔ)).exists_bound_of_continuousOn
    (hG.mono inter_subset_left)
  exact ⟨c, fun z hz x hx => hc x ⟨hx.1, z, hz, hx.2.symm⟩⟩

theorem le_of_complex_eventually_lem_4 (sh : mvpolyComplexDerivDef_4) {C : aux_sym_2191 X 1} (hC : C.mvpolyEvalDef_9) {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ} (h : C.mvpolyComplexContinuousDef β e σ r) {G : X → ℝ} (hG : ContinuousOn G C.Ω)
    (hb : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), G (σ i s) ≤ c) : ∃ c, ∀ x ∈ C.Ω, G x ≤ c := by
  choose c hc using hb
  have aux_sym_398 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (∀ i, complexNormDef_42 (e i) ρ ⊆ {s | G (σ i s) ≤ c i}) ∧ ρ ∈ Ioc 0 r :=
    (eventually_all.2 fun i => eventually_nhds_subset_of_complex_lem (h.2.2.1 i).1 (hc i)).and (Ioc_mem_nhdsGT h.1)
  obtain ⟨ρ, hρ, h_step_8417, hρr⟩ := aux_sym_398.exists
  obtain ⟨a, ha⟩ := le_of_mvpoly_complex_lem sh hC (compact_of_mvpoly_complex_lem C.Δ ρ)
    (fun z hz => mvpoly_eval_ne_zero_of_complex_lem_10 h_step_8417 hz) hG
  obtain ⟨b, hb⟩ := Finite.exists_le c
  refine ⟨max a b, fun x hx => ?_⟩
  have hf : x ∈ C.aux_sym_124 fun _ => C.p x 0 := ⟨hx, (aux_eq_lem_10858 _).symm⟩
  by_cases hz : C.p x 0 ∈ mvpolyComplexNormDef_12 C.Δ ρ
  · obtain ⟨w, hw, rfl⟩ := (complex_eq_lem_305 h h_step_8417 hρr hz).surjOn hf
    exact le_max_of_le_right ((hρ w.1 hw.1).trans (hb _))
  · exact le_max_of_le_left ((le_abs_self _).trans (ha _ hz x hf))

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs329
