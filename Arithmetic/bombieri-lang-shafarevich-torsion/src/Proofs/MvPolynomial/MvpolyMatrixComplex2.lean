import Proofs.MvPolynomial.MvpolyPolyMatrixIff4
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)

theorem aux_lem_32550 : auxDef_2287 := by
  intro aux_sym_725 aux_sym_10084 h_step_25615 h_step_23970 h_step_14660 g d e _ _ h D S Γ b o hc hH hS hD ho q q' hq hq'
  have aux_sym_3836 : aux_sym_8690 h S := ⟨fun p hp => (hc.mem p hp).1, aux_sym_10084 g d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := aux_sym_3836.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → AuxNs473 g e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := complex_dist_eq_of_mvpoly_lem aux_sym_725 hc hH (aux_sym_3836.1 p hp)
    obtain ⟨σ, h1, h2, h3⟩ := H p hp (mem_ball_self hr)
    have ht : Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [ball_mem_nhds _ hr] using h2⟩
      have := (continuousAt_id.prodMk (h1 _ (mem_ball_self hr)).continuousAt).tendsto
      simpa [h3] using this
    refine ⟨r, hr, σ, h1.continuousOn, h2, h3, ht, ?_⟩
    obtain ⟨W, hW, hinj⟩ := hc.inj p hp
    have hW' : S ∩ W ∈ 𝓝[S] p := inter_mem_nhdsWithin S hW
    have h5 : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hW', (ht.comp h5) hW'] with p' a1 a2
    exact congrArg Prod.snd (hinj a2 a1 rfl)
  let aux_sym_10736 : aux_sym_953 g d e → AuxNs473 g e → Prop := fun p aux_sym_1323 =>
    ∀ᶠ p' in 𝓝[S] p, JoinedIn (aux_sym_7136 S b (p'.1 - b) Set.univ) (1, p'.2) (0, aux_sym_1323)
  have A1 : ∀ p ∈ S, ∃ aux_sym_1323, aux_sym_10736 p aux_sym_1323 := by
    intro p hp
    obtain ⟨r, hr, σ, h1, h2, -, -, h5⟩ := sec p hp
    obtain ⟨aux_sym_1323, aux_sym_10106⟩ := h_step_14660 d _ h S b p.1 r σ aux_sym_3836 hb hr h1 h2
    refine ⟨aux_sym_1323, ?_⟩
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually aux_sym_10106] with p' a1 a2
    rwa [a1] at a2
  have aux_sym_8971 : ∀ p ∈ S, ∀ aux_sym_1323 aux_sym_1492, aux_sym_10736 p aux_sym_1323 → aux_sym_10736 p aux_sym_1492 → JoinedIn (aux_sym_7136 S b o Set.univ) (0, aux_sym_1323) (0, aux_sym_1492) := by
    intro p hp aux_sym_1323 aux_sym_1492 a1 a2
    obtain ⟨r, hr, σ, -, -, -, h4, -⟩ := sec p hp
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 ((h_step_23970 d D b b 1 hD0).2 p.1) _ (h4.eventually (a1.and a2))
    exact h_step_25615 d _ h D S b aux_sym_1323 aux_sym_1492 aux_sym_3836 hb hD _ _ hx' ho (hx.1.symm.trans hx.2)
  have aux_sym_705 : ∀ q, (b, q) ∈ S → aux_sym_10736 (b, q) q := by
    intro q hq
    obtain ⟨r, hr, σ, h1, h2, h3, -, h5⟩ := sec _ hq
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)]
      with p' a1 a2
    have hs : ∀ t : aux_decl_165, b + ((t : ℝ) : ℂ) • (p'.1 - b) ∈ ball b r := fun t =>
      (convex_ball b r).add_smul_sub_mem (mem_ball_self hr) a2 t.2
    refine JoinedIn.symm ⟨⟨⟨fun t => (((t : ℝ) : ℂ), σ (b + ((t : ℝ) : ℂ) • (p'.1 - b))), ?_⟩, ?_, ?_⟩,
      fun t => ⟨trivial, h2 _ (hs t)⟩⟩
    · exact Continuous.prodMk (by fun_prop) (h1.comp_continuous (by fun_prop) hs)
    · simpa using h3
    · simpa using a1
  refine hS.induction₂ (fun p p' => ∀ aux_sym_1323 aux_sym_1492, aux_sym_10736 p aux_sym_1323 → aux_sym_10736 p' aux_sym_1492 → JoinedIn (aux_sym_7136 S b o Set.univ) (0, aux_sym_1323) (0, aux_sym_1492))
    (fun x hx => ?_) (fun x y z _ hy _ h1 h2 aux_sym_1323 aux_sym_1492 a1 a2 => ?_) (fun x y _ _ h1 aux_sym_1323 aux_sym_1492 a1 a2 => (h1 _ _ a2 a1).symm)
    hq hq' q q' (aux_sym_705 q hq) (aux_sym_705 q' hq')
  · obtain ⟨q0, h0⟩ := A1 x hx
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y a0 hy aux_sym_1323 aux_sym_1492 a1 a2
    exact (aux_sym_8971 x hx _ _ a1 h0).trans (aux_sym_8971 y hy _ _ a0 a2)
  · obtain ⟨q0, h0⟩ := A1 y hy
    exact (h1 _ _ a1 h0).trans (h2 _ _ h0 a2)

end aux_sym_9078.aux_sym_6091
