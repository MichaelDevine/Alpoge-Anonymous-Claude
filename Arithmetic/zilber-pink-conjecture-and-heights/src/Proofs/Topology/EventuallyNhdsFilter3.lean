import Mathlib
import Proofs.Convex.ConvexDerivationMvpoly

set_option autoImplicit false

namespace aux_sym_6671.aux_sym_7188

open Topology Filter Set

def continuousDef_6 {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : E → B) (V : Set B) (s : B → E) : Prop := ContinuousOn s V ∧ ∀ c ∈ V, p (s c) = c

theorem aux_eq_lem_6539 {E B : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace B]
    {p : E → B} {U V : Set B} (hloc : IsLocalHomeomorphOn p (p ⁻¹' U))
    (hVU : V ⊆ U) (hV : IsOpen V) (hVc : IsPreconnected V) {s s' : B → E}
    (hs : continuousDef_6 p V s) (hs' : continuousDef_6 p V s') {c₀ : B} (hc₀ : c₀ ∈ V) (h0 : s c₀ = s' c₀) :
    ∀ c ∈ V, s c = s' c := by
  set u := {c | ∀ᶠ c' in 𝓝 c, s c' = s' c'}
  set v := V ∩ (fun c => (s c, s' c)) ⁻¹' (Set.diagonal E)ᶜ
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have aux_sym_6589 : IsOpen v := (hs.1.prodMk hs'.1).isOpen_inter_preimage hV isClosed_diagonal.isOpen_compl
  have hcover : V ⊆ u ∪ v := by
    intro c hc
    by_cases heq : s c = s' c
    · left
      have hmem : s c ∈ p ⁻¹' U := by
        show p (s c) ∈ U
        rw [hs.2 c hc]; exact hVU hc
      obtain ⟨e, hxe, hpe⟩ := hloc (s c) hmem
      have h1 : ∀ᶠ c' in 𝓝 c, s c' ∈ e.source :=
        (hs.1.continuousAt (hV.mem_nhds hc)).preimage_mem_nhds (e.open_source.mem_nhds hxe)
      have h2 : ∀ᶠ c' in 𝓝 c, s' c' ∈ e.source :=
        (hs'.1.continuousAt (hV.mem_nhds hc)).preimage_mem_nhds (e.open_source.mem_nhds (heq ▸ hxe))
      filter_upwards [h1, h2, hV.mem_nhds hc] with c' h1 h2 h3
      apply e.injOn h1 h2
      rw [← hpe, hs.2 c' h3, hs'.2 c' h3]
    · right; exact ⟨hc, fun h => heq h⟩
  have hdisj : V ∩ (u ∩ v) = ∅ := by
    ext c
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨-, hcu, h_step_8070⟩
    exact h_step_8070.2 hcu.self_of_nhds
  rcases (isPreconnected_iff_subset_of_disjoint.1 hVc) u v hu aux_sym_6589 hcover hdisj with h | h
  · intro c hc; exact (h hc).self_of_nhds
  · exact absurd h0 (h hc₀).2

theorem of_continuous_lem_6 {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} {U V : Set B} (hp : Continuous p) (hloc : IsLocalHomeomorphOn p (p ⁻¹' U))
    (hVU : V ⊆ U) (hV : IsOpen V) {s : B → E} (hs : continuousDef_6 p V s) {W : Set B} (hWV : W ⊆ V)
    (hW : IsOpen W) : IsOpen (s '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨c, hc, rfl⟩
  have hmem : s c ∈ p ⁻¹' U := by
    show p (s c) ∈ U
    rw [hs.2 c (hWV hc)]; exact hVU (hWV hc)
  obtain ⟨e, hxe, hpe⟩ := hloc (s c) hmem
  have h_step_27837 : IsOpen (W ∩ (V ∩ s ⁻¹' e.source)) :=
    hW.inter (hs.1.isOpen_inter_preimage hV e.open_source)
  have hO : IsOpen (e.source ∩ p ⁻¹' (W ∩ (V ∩ s ⁻¹' e.source))) :=
    e.open_source.inter (h_step_27837.preimage hp)
  refine Filter.mem_of_superset (hO.mem_nhds ⟨hxe, ?_⟩) ?_
  · show p (s c) ∈ W ∩ (V ∩ s ⁻¹' e.source)
    rw [hs.2 c (hWV hc)]; exact ⟨hc, hWV hc, hxe⟩
  · rintro y ⟨hy, h_step_4077, hyV, aux_sym_3988⟩
    refine ⟨p y, h_step_4077, ?_⟩
    apply e.injOn aux_sym_3988 hy
    rw [← hpe, hs.2 _ hyV]

theorem of_eventually_nhds_lem_6 {E B : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace B] [T2Space B]
    [LocallyConnectedSpace B]
    (p : E → B) (U : Set B) (G : Set (E → E)) (hp : Continuous p) (hU : IsOpen U)
    (hloc : IsLocalHomeomorphOn p (p ⁻¹' U))
    (hG : ∀ g ∈ G, Continuous g ∧ ∀ x, p (g x) = p x)
    (hK : ∀ b ∈ U, ∃ K, IsCompact K ∧ ∀ᶠ b' in nhds b, ∀ x, p x = b' → ∃ g ∈ G, ∃ k ∈ K, x = g k) :
    IsCoveringMapOn p U := by
  intro b hb
  obtain ⟨K, hKc, aux_sym_398⟩ := hK b hb
  have h_step_54226 : ∀ e ∈ K ∩ p ⁻¹' {b}, e ∈ p ⁻¹' U := fun e he => by
    have h2 : p e = b := he.2
    show p e ∈ U
    rw [h2]; exact hb
  choose ch h_step_11202 h_step_31143 using hloc
  have hFc : IsCompact (K ∩ p ⁻¹' {b}) := hKc.inter_right (isClosed_singleton.preimage hp)
  have h_step_55963 : IsDiscrete (K ∩ p ⁻¹' {b}) :=
    IsDiscrete.of_openPartialHomeomorph p inter_subset_right
      (fun e he => ⟨ch e (h_step_54226 e he), h_step_11202 e (h_step_54226 e he), (h_step_31143 e (h_step_54226 e he)).symm⟩)
  have h_step_30989 : (K ∩ p ⁻¹' {b}).Finite := hFc.finite h_step_55963
  have : Finite ↥(K ∩ p ⁻¹' {b}) := h_step_30989.to_subtype
  set W := ⋃ k : ↥(K ∩ p ⁻¹' {b}), (ch k.1 (h_step_54226 k.1 k.2)).source with h_step_33335
  have h_step_51250 : IsOpen W := isOpen_iUnion fun k => (ch k.1 (h_step_54226 k.1 k.2)).open_source
  have hC : IsClosed (p '' (K \ W)) := ((hKc.diff h_step_51250).image hp).isClosed
  have h_step_30018 : b ∉ p '' (K \ W) := by
    rintro ⟨k, ⟨h_step_54400, h_step_4176⟩, hpk⟩
    apply h_step_4176
    exact mem_iUnion.2 ⟨⟨k, h_step_54400, hpk⟩, h_step_11202 k _⟩
  have h_step_21987 : ∀ k : ↥(K ∩ p ⁻¹' {b}), b ∈ (ch k.1 (h_step_54226 k.1 k.2)).target := by
    intro k
    have h1 := (ch k.1 (h_step_54226 k.1 k.2)).map_source (h_step_11202 k.1 (h_step_54226 k.1 k.2))
    rw [← h_step_31143 k.1 (h_step_54226 k.1 k.2)] at h1
    have h2 : p k.1 = b := k.2.2
    rwa [h2] at h1
  have hN : U ∩ (p '' (K \ W))ᶜ ∩ (⋂ k : ↥(K ∩ p ⁻¹' {b}), (ch k.1 (h_step_54226 k.1 k.2)).target) ∩
      {b' | ∀ x, p x = b' → ∃ g ∈ G, ∃ k ∈ K, x = g k} ∈ 𝓝 b :=
    inter_mem (inter_mem (inter_mem (hU.mem_nhds hb) (hC.isOpen_compl.mem_nhds h_step_30018))
      ((Filter.iInter_mem).2 fun k => (ch k.1 (h_step_54226 k.1 k.2)).open_target.mem_nhds (h_step_21987 k))) aux_sym_398
  obtain ⟨V, ⟨hVo, h_step_35645, h_step_32189⟩, h_step_45425⟩ := (LocallyConnectedSpace.open_connected_basis b).mem_iff.1 hN
  have hVU : V ⊆ U := fun c hc => (h_step_45425 hc).1.1.1
  have h_step_28353 : IsLocalHomeomorphOn p (p ⁻¹' U) := fun x hx => ⟨ch x hx, h_step_11202 x hx, h_step_31143 x hx⟩
  have h_step_6366 : ∀ x, p x ∈ V → ∃ s, continuousDef_6 p V s ∧ s (p x) = x := by
    intro x hx
    obtain ⟨⟨⟨-, hxC⟩, h_step_14262⟩, h_step_50430⟩ := h_step_45425 hx
    obtain ⟨g, hg, k, hk, rfl⟩ := h_step_50430 x rfl
    have hpk : p k = p (g k) := ((hG g hg).2 k).symm
    have h_step_4176 : k ∈ W := by
      by_contra h_step_4176
      exact hxC ⟨k, ⟨hk, h_step_4176⟩, hpk⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h_step_4176
    set e := ch j.1 (h_step_54226 j.1 j.2) with he
    have h_step_28709 : V ⊆ e.target := fun c hc => mem_iInter.1 (h_step_45425 hc).1.2 j
    refine ⟨fun c => g (e.symm c), ⟨(hG g hg).1.comp_continuousOn (e.continuousOn_symm.mono h_step_28709), ?_⟩, ?_⟩
    · intro c hc
      show p (g (e.symm c)) = c
      rw [(hG g hg).2, h_step_31143 j.1 (h_step_54226 j.1 j.2)]
      exact e.right_inv (h_step_28709 hc)
    · show g (e.symm (p (g k))) = g k
      rw [← hpk, h_step_31143 j.1 (h_step_54226 j.1 j.2), ← he, e.left_inv hj]
  have hdisc : DiscreteTopology ↥(p ⁻¹' {b}) :=
    (IsDiscrete.of_openPartialHomeomorph p (subset_refl (p ⁻¹' {b}))
      (fun e he => by
        have hmem : e ∈ p ⁻¹' U := by
          have h2 : p e = b := he
          show p e ∈ U
          rw [h2]; exact hb
        exact ⟨ch e hmem, h_step_11202 e hmem, (h_step_31143 e hmem).symm⟩)).to_subtype
  rcases isEmpty_or_nonempty ↥(p ⁻¹' {b}) with hemp | aux_sym_8036
  · refine IsEvenlyCovered.of_preimage_eq_empty _ (hVo.mem_nhds h_step_35645) ?_
    ext x
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨s, hs, -⟩ := h_step_6366 x hx
    exact hemp.false ⟨s b, hs.2 b h_step_35645⟩
  · have hσ : ∀ i : ↥(p ⁻¹' {b}), ∃ s, continuousDef_6 p V s ∧ s b = i.1 := fun i => by
      have h2 : p i.1 = b := i.2
      obtain ⟨s, hs, hsi⟩ := h_step_6366 i.1 (by rw [h2]; exact h_step_35645)
      exact ⟨s, hs, by rw [h2] at hsi; exact hsi⟩
    choose σ h_step_34880 h_step_20271 using hσ
    have : Nonempty (B → E) := ⟨fun _ => (Classical.arbitrary ↥(p ⁻¹' {b})).1⟩
    have h_step_5657 : ∀ i {W' : Set B}, W' ⊆ V → p ⁻¹' W' ∩ σ i '' V = σ i '' W' := by
      intro i W' hW'
      ext y
      constructor
      · rintro ⟨hy, c, hc, rfl⟩
        have : p (σ i c) = c := (h_step_34880 i).2 c hc
        exact ⟨c, by rw [mem_preimage, this] at hy; exact hy, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        refine ⟨?_, c, hW' hc, rfl⟩
        rw [mem_preimage, (h_step_34880 i).2 c (hW' hc)]; exact hc
    have h_step_44515 : ∀ i j : ↥(p ⁻¹' {b}), ∀ c ∈ V, ∀ c' ∈ V, σ i c = σ j c' → i = j := by
      intro i j c hc c' hc' h
      have hcc : c = c' := by
        have := congrArg p h
        rwa [(h_step_34880 i).2 c hc, (h_step_34880 j).2 c' hc'] at this
      subst hcc
      have := aux_eq_lem_6539 h_step_28353 hVU hVo h_step_32189.isPreconnected (h_step_34880 i) (h_step_34880 j) hc h b h_step_35645
      apply Subtype.ext
      rw [← h_step_20271 i, ← h_step_20271 j, this]
    let t := hVo.trivializationDiscrete (f := p) (fun i : ↥(p ⁻¹' {b}) => σ i '' V) V
      (fun i W' hW' => by
        rw [h_step_5657 i hW']
        constructor
        · intro h_step_35589
          exact of_continuous_lem_6 hp h_step_28353 hVU hVo (h_step_34880 i) hW' h_step_35589
        · intro hO
          have h1 := (h_step_34880 i).1.isOpen_inter_preimage hVo hO
          convert h1 using 1
          ext c
          constructor
          · intro hc; exact ⟨hW' hc, c, hc, rfl⟩
          · rintro ⟨hc, c', hc', hcc⟩
            have := congrArg p hcc
            rw [(h_step_34880 i).2 c' (hW' hc'), (h_step_34880 i).2 c hc] at this
            rw [← this]; exact hc'
            )
      (fun i => by
        rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ h
        have e1 := (h_step_34880 i).2 c hc
        have e2 := (h_step_34880 i).2 c' hc'
        rw [e1, e2] at h
        rw [h])
      (fun i c hc => ⟨σ i c, ⟨c, hc, rfl⟩, (h_step_34880 i).2 c hc⟩)
      (fun i j hij => by
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨c, hc, rfl⟩ ⟨c', hc', h⟩
        exact hij (h_step_44515 j i c' hc' c hc h).symm)
      (fun x hx => by
        obtain ⟨s, hs, hsx⟩ := h_step_6366 x hx
        set i : ↥(p ⁻¹' {b}) := ⟨s b, hs.2 b h_step_35645⟩
        have := aux_eq_lem_6539 h_step_28353 hVU hVo h_step_32189.isPreconnected hs (h_step_34880 i) h_step_35645 (h_step_20271 i).symm (p x) hx
        exact mem_iUnion.2 ⟨i, p x, hx, by rw [← this, hsx]⟩)
    exact IsEvenlyCovered.of_trivialization (t := t) h_step_35645


theorem aux_lem_28771 : auxDef_10081 := by
  intro E B _ _ _ _ _
  exact of_eventually_nhds_lem_6

end aux_sym_6671.aux_sym_7188
