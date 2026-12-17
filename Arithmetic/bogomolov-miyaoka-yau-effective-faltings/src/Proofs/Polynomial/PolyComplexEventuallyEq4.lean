import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology Metric Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs5779
open AuxNs896

private lemma complex_prod_eq_of_poly_lem_2 {d : ℕ} (b : Fin d → ℂ) (h_step_16576 : (aux_decl_332 b).Monic)
    (aux_sym_8921 : (aux_decl_332 b).natDegree = d) : ∃ y : Fin d → ℂ, aux_decl_332 b = ∏ i, (X - C (y i)) := by
  have hroots : Multiset.card (aux_decl_332 b).roots = (aux_decl_332 b).natDegree :=
    splits_iff_card_roots.1 (IsAlgClosed.splits _)
  have hlen : (aux_decl_332 b).roots.toList.length = d := by rw [Multiset.length_toList, hroots, aux_sym_8921]
  refine ⟨fun i => (aux_decl_332 b).roots.toList.getD i 0, ?_⟩
  have key : ∀ (l : List ℂ) (n : ℕ), l.length = n →
      ∏ i : Fin n, (X - C (l.getD i 0)) = (l.map fun a => X - C a).prod := by
    intro l n h
    subst h
    rw [← Fin.prod_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  rw [key _ _ hlen]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_step_16576 hroots,
    ← Multiset.coe_toList (aux_decl_332 b).roots]
  rw [Multiset.map_coe, Multiset.prod_coe]

private lemma complex_lem_232 (aux_sym_1774 : polyComplexEventuallyDef_2) (d : ℕ) :
    IsOpen {b : Fin d → ℂ | (aux_decl_332 b).Separable} := by
  have hinj : IsOpen {y : Fin d → ℂ | Function.Injective y} := by
    have : {y : Fin d → ℂ | Function.Injective y} = ⋂ i, ⋂ j, {y | y i = y j → i = j} := by
      ext y
      simp [Function.Injective]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  refine isOpen_iff_mem_nhds.2 fun b hb => ?_
  obtain ⟨h_step_16576, aux_sym_8921, -, -, h_step_42453⟩ := aux_sym_1774 d b
  obtain ⟨y, hy⟩ := complex_prod_eq_of_poly_lem_2 b h_step_16576 aux_sym_8921
  change (aux_decl_332 b).Separable at hb
  rw [hy, separable_prod_X_sub_C_iff] at hb
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hinj y hb
  filter_upwards [h_step_42453 y hy δ hδ] with b' ⟨y', hy', h_step_18966⟩
  rw [hy', separable_prod_X_sub_C_iff]
  exact hball (by rwa [mem_ball, dist_eq_norm])

private lemma eventually_nhds_ne_of_complex_lem_2 {s : Set ℂ} (hs : s.Finite) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, w ∉ s := by
  have : ∀ᶠ w in 𝓝 z, w ∉ s \ {z} :=
    (hs.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with w h1 h2
  exact fun hw => h1 ⟨hw, h2⟩

theorem aux_lem_17915 : auxDef_12292 := by
  intro aux_sym_1774 aux_sym_1261 aux_sym_6322 aux_sym_1866 aux_sym_695 k d Q A Ω v hR H x x' g hH hnorm
    hper h_step_5480 hx0 h_step_7790
  classical
  have hcov : IsCoveringMap A.π := isCoveringMap_iff_isCoveringMapOn_univ.2 A.principal.covering
  let W : Set (ℝ × ℂ) := {p | (H p).aux_sym_8606}
  have h_step_39023 : IsOpen W := by
    have : W = (fun p => (H p).2) ⁻¹' {b | (aux_decl_332 b).Separable} := by
      ext p
      exact Iff.intro (fun h => h.2) (fun h => And.intro (hnorm p) h)
    rw [this]
    exact (complex_lem_232 aux_sym_1774 (d + 2)).preimage (continuous_snd.comp hH)
  let S : ℝ → Set ℂ := fun θ => {l | (θ, l) ∈ W}
  obtain ⟨e, he, heH⟩ : ∃ e : ℝ → ℂ → aux_sym_8606 k (d + 2), (∀ θ l (h : l ∈ S θ), e θ l = ⟨H (θ, l), h⟩) ∧
      ∀ θ θ' l, H (θ, l) = H (θ', l) → e θ l = e θ' l := by
    refine ⟨fun θ l => if h : (H (θ, l)).aux_sym_8606 then ⟨H (θ, l), h⟩ else x 0, fun θ l h => ?_, fun θ θ' l h => ?_⟩
    · have h' : (H (θ, l)).aux_sym_8606 := h
      simp [h']
    · simp only [h]
  have hS0 : ∀ θ, (0 : ℂ) ∈ S θ := fun θ => by
    show (H (θ, 0)).aux_sym_8606
    rw [← (h_step_5480 θ).2.1]
    exact (x θ).2
  have hS1 : ∀ θ, (1 : ℂ) ∈ S θ := fun θ => by
    show (H (θ, 1)).aux_sym_8606
    rw [← (h_step_5480 θ).2.2]
    exact (x' θ).2
  have hex : ∀ θ, e θ 0 = x θ := fun θ => by
    rw [he θ 0 (hS0 θ)]
    exact Subtype.ext (h_step_5480 θ).2.1.symm
  have hex' : ∀ θ, e θ 1 = x' θ := fun θ => by
    rw [he θ 1 (hS1 θ)]
    exact Subtype.ext (h_step_5480 θ).2.2.symm
  have h_step_1987 : ∀ θ, IsPreconnected (S θ) := fun θ => by
    have : S θ = {l | ¬(H (θ, l)).aux_sym_8606}ᶜ := by
      ext l
      simp [S, W]
    rw [this]
    exact ((h_step_5480 θ).1.countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have h_step_42453 : ∀ θ z, ∀ᶠ l in 𝓝[≠] z, l ∈ S θ := fun θ z => by
    filter_upwards [eventually_nhds_ne_of_complex_lem_2 (h_step_5480 θ).1 z] with l hl
    show (H (θ, l)).aux_sym_8606
    simpa using hl
  have h_step_39866 : ContinuousOn (fun p : ℝ × ℂ => e p.1 p.2) W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict (fun p : ℝ × ℂ => e p.1 p.2) = fun p => ⟨H p.1, p.2⟩ := by
      funext p
      exact he p.1.1 p.1.2 p.2
    rw [this]
    exact (hH.comp continuous_subtype_val).subtype_mk _
  have aux_sym_10470 : ∀ θ, ContinuousOn (e θ) (S θ) := fun θ =>
    h_step_39866.comp (Continuous.prodMk_right θ).continuousOn
      (fun _ hl => hl : MapsTo (fun l : ℂ => (θ, l)) (S θ) W)
  have hxc : Continuous x := continuous_induced_rng.2 <| by
    have : Subtype.val ∘ x = fun θ => H (θ, 0) := funext fun θ => (h_step_5480 θ).2.1
    rw [this]
    exact hH.comp (Continuous.prodMk_left 0)
  have h_step_54887 : IsClopen Ω := hR.1
  have h_step_30220 : ∀ θ, x θ ∈ Ω := fun θ =>
    (isPreconnected_range hxc).subset_isClopen h_step_54887 ⟨x 0, mem_range_self 0, hx0⟩ (mem_range_self θ)
  have h_step_21531 : ∀ θ, ∀ l ∈ S θ, e θ l ∈ Ω := fun θ l hl =>
    ((h_step_1987 θ).image _ (aux_sym_10470 θ)).subset_isClopen h_step_54887
      ⟨e θ 0, mem_image_of_mem _ (hS0 θ), by rw [hex θ]; exact h_step_30220 θ⟩ (mem_image_of_mem _ hl)
  have h_step_36366 : ∀ θ, ∀ z ∈ univ \ S θ, AuxNs1947 A.G A.π (fun s => e θ (z + s)) (· = 1) := by
    intro θ z _
    obtain ⟨O, hO, hloc⟩ := aux_sym_695 k d Q A Ω v hR (H (θ, z)) (hnorm _)
    have h1 : ∀ᶠ l in 𝓝 z, H (θ, l) ∈ O :=
      (hH.comp (Continuous.prodMk_right θ)).continuousAt.preimage_mem_nhds hO
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (h_step_42453 θ z))
    unfold AuxNs1947
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ hε₂)] with r hr γ h_step_3152 h_step_356 g' hg'
    have hdist : ∀ φ : ℝ, dist (z + circleMap 0 r φ) z = r := fun φ => by
      rw [dist_eq_norm, add_sub_cancel_left, norm_circleMap_zero, abs_of_pos hr.1]
    have hmem : ∀ φ : ℝ, z + circleMap 0 r φ ∈ S θ := fun φ => by
      refine hb₂ ((hdist φ).trans_lt (hr.2.trans_le (min_le_right _ _))) ?_
      intro h
      have := hdist φ
      rw [h, dist_self] at this
      exact hr.1.ne this
    have h_step_56048 : Continuous fun φ => e θ (z + circleMap 0 r φ) :=
      (aux_sym_10470 θ).comp_continuous (continuous_const.add (continuous_circleMap 0 r)) hmem
    have hl : continuousDef A (fun φ => e θ (z + circleMap 0 r φ)) g' :=
      ((aux_sym_1261 _ A g').1 _ h_step_56048).1 γ h_step_3152 h_step_356 hg'
    refine hloc _ g' (h_step_21531 θ _ (hmem 0)) (fun φ => ?_) hl
    show (e θ (z + circleMap 0 r φ)).1 ∈ O
    rw [he θ _ (hmem φ)]
    exact hb₁ ((hdist φ).trans_lt (hr.2.trans_le (min_le_left _ _)))
  obtain ⟨γ, h_step_3152, h_step_356, h_step_9361⟩ := h_step_7790
  have hlift : ∀ θ, ∃ τ : ℂ → A.Z, ContinuousOn τ (S θ) ∧ τ 0 = γ θ ∧ ∀ s, A.π (τ s) = e θ s := by
    intro θ
    obtain ⟨-, hl⟩ := aux_sym_6322 (aux_sym_8606 k (d + 2)) A.Z A.G A.π (e θ) univ (S θ) A.principal isOpen_univ
      convex_univ (subset_univ _) (fun z _ => h_step_42453 θ z) (aux_sym_10470 θ) (h_step_36366 θ)
    exact hl 0 (γ θ) (by rw [h_step_356, hex])
  choose τ h_step_13612 h_step_31128 h_step_25239 using hlift
  have aux_sym_9871 : Continuous fun θ => τ θ 1 :=
    aux_sym_1866 ℝ (aux_sym_8606 k (d + 2)) A.Z A.π W (fun p => τ p.1 p.2) hcov h_step_39023
      (h_step_39866.congr fun p _ => h_step_25239 p.1 p.2) (fun θ => ⟨hS0 θ, hS1 θ, h_step_1987 θ, h_step_13612 θ⟩)
      (by convert h_step_3152 using 1; funext θ; exact h_step_31128 θ)
  have h_step_29437 : S (2 * Real.pi) = S 0 := by
    ext l
    show (H _).aux_sym_8606 ↔ (H _).aux_sym_8606
    rw [hper]
  have h_step_23950 : e (2 * Real.pi) = e 0 := funext fun l => heH _ _ l (hper l)
  have huniq : τ (2 * Real.pi) 1 = g • τ 0 1 := by
    have : PreconnectedSpace (S 0) := isPreconnected_iff_preconnectedSpace.1 (h_step_1987 0)
    have h1 : Continuous fun w : S 0 => τ (2 * Real.pi) w := by
      have := h_step_13612 (2 * Real.pi)
      rw [h_step_29437] at this
      exact continuousOn_iff_continuous_domRestrict.1 this
    have h2 : Continuous fun w : S 0 => g • τ 0 w :=
      (A.principal.cont g).comp (continuousOn_iff_continuous_domRestrict.1 (h_step_13612 0))
    have := hcov.eq_of_comp_eq h1 h2
      (funext fun w => by
        show A.π (τ (2 * Real.pi) w) = A.π (g • τ 0 w)
        rw [h_step_25239, A.principal.inv, h_step_25239, h_step_23950])
      ⟨0, hS0 0⟩ (by
        show τ (2 * Real.pi) 0 = g • τ 0 0
        rw [h_step_31128, h_step_31128, h_step_9361])
    exact congrFun this ⟨1, hS1 0⟩
  refine ⟨by rw [← hex' 0]; exact h_step_21531 0 1 (hS1 0), ?_⟩
  unfold continuousDef
  exact ⟨fun θ => τ θ 1, aux_sym_9871, fun θ => by rw [h_step_25239, hex'], huniq⟩

end aux_sym_5167.aux_sym_7962.AuxNs5779
