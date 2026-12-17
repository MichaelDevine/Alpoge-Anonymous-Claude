import Proofs.Measure.MeasureMvpolyComplex10

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs1581
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n}

private theorem eventually_nhds_eq_lem_16 (hU : U.mvpolyEvalDef_9) {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → X}
    (h : U.auxDef_2664 O σ) {ξ : AuxStruct22 n} (hξ : ξ ∈ O) : ∀ᶠ x in 𝓝[U.Ω] (σ ξ), U.p x ∈ O ∧ σ (U.p x) = x := by
  refine Eventually.and ?_ (eventually_nhds_eq_lem_6 hU h hξ)
  exact (continuous_lem_2 hU _ (h.2.2 ξ hξ).1).eventually (h.1.mem_nhds ((h.2.2 ξ hξ).2.symm ▸ hξ))

private theorem ne_zero_of_complex_lem_77 (hU : U.mvpolyEvalDef_9) {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → X}
    (h : U.auxDef_2664 O σ) {ξ : AuxStruct22 n} (hξ : ξ ∈ O) {f : X → ℂ} (hx : σ ξ ∈ closure {x ∈ U.Ω | f x ≠ 0}) :
    ∃ ζ ∈ O, (f ∘ σ) ζ ≠ 0 := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  obtain ⟨y, hy, hy'⟩ := (((eventually_nhds_eq_lem_16 hU h hξ).filter_mono
    (nhdsWithin_mono _ (sep_subset _ fun x => f x ≠ 0))).and self_mem_nhdsWithin).exists
  exact ⟨U.p y, hy.1, by rw [Function.comp_apply, hy.2]; exact hy'.2⟩

theorem ne_zero_of_complex_lem_2 (aux_sym_9445 : AuxNs4989) (hU : U.mvpolyEvalDef_9) (hc : IsPreconnected U.Ω) {f : X → ℂ} (hf : U.aux_sym_8435 f)
    (aux_sym_8036 : ∃ x ∈ U.Ω, f x ≠ 0) : U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0} := by
  have := isPreconnected_iff_preconnectedSpace.1 hc
  obtain ⟨x₀, hx₀⟩ := aux_sym_8036
  have hopen : IsOpen (Subtype.val ⁻¹' closure {x ∈ U.Ω | f x ≠ 0} : Set U.Ω) := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨r, hr, σ, -, hσ, -⟩ := mvpoly_dist_ne_zero_lem hU (hU.2.1 x x.2)
    obtain ⟨hs, e⟩ := hσ ⟨x, x.2, rfl⟩
    have hm := mem_ball_self (x := U.p x) hr
    have hd := (aux_sym_9445 n _ _ isOpen_ball (convex_ball _ _).isPreconnected (hf _ _ hs)
      (ne_zero_of_complex_lem_77 hU hs hm (by rw [e]; exact hx))).1
    have aux_sym_398 := eventually_nhds_eq_lem_16 hU hs hm
    rw [e, nhdsWithin_eq_map_subtype_coe x.2] at aux_sym_398
    filter_upwards [mem_map.1 aux_sym_398] with y hy
    have h := ((hs.2.1 _ hy.1).mono (sep_subset _ _)).mem_closure (hd hy.1)
      (t := {x ∈ U.Ω | f x ≠ 0}) fun ζ hζ => ⟨(hs.2.2 ζ hζ.1).1, hζ.2⟩
    rwa [hy.2] at h
  have h := IsClopen.eq_univ ⟨isClosed_closure.preimage continuous_subtype_val, hopen⟩
    ⟨⟨x₀, hx₀.1⟩, subset_closure hx₀⟩
  exact fun x hx => h.ge (mem_univ (⟨x, hx⟩ : U.Ω))

theorem measure_eq_zero_of_complex_lem_3 (aux_sym_9445 : AuxNs4989) (hU : U.mvpolyEvalDef_9) {f : X → ℂ} (hf : U.aux_sym_8435 f)
    (hd : U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0}) : volume (U.p '' {x ∈ U.Ω | f x = 0}) = 0 := by
  refine measure_null_of_locally_null _ ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, σ, -, hσ, hb⟩ := mvpoly_dist_ne_zero_lem hU (hU.2.1 x hx.1)
  have := (hU.2.2.2 (U.p x)).to_subtype
  have hm := mem_ball_self (x := U.p x) hr
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds _ hr), measure_mono_null
    (t := ⋃ i, {ζ ∈ ball (U.p x) r | (f ∘ σ i) ζ = 0}) ?_ (measure_iUnion_null fun i => ?_)⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, hyb⟩
    obtain ⟨i, -, hi⟩ := (hb _ hyb).surjOn (show y ∈ U.aux_sym_124 (U.p y) from ⟨hy.1, rfl⟩)
    exact mem_iUnion.2 ⟨i, hyb, (congrArg f hi).trans hy.2⟩
  · exact (aux_sym_9445 n _ _ isOpen_ball (convex_ball _ _).isPreconnected (hf _ _ (hσ i).1)
      (ne_zero_of_complex_lem_77 hU (hσ i).1 hm (hd ((hσ i).1.2.2 _ hm).1))).2.1

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs1581
