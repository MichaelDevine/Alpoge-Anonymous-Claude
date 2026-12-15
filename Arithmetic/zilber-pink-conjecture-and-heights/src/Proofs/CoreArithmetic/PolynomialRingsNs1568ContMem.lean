import Mathlib
import Proofs.PolynomialRings.PolynomialRingsNs1568MvpolyPolyIdeal

set_option autoImplicit false

namespace PureShimura.PolynomialRingsNs1568

open Topology Filter Set

def IsContMemPred {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : E → B) (V : Set B) (s : B → E) : Prop := ContinuousOn s V ∧ ∀ c ∈ V, p (s c) = c

theorem core_arithmetic_mem_lem_542 {E B : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace B]
    {p : E → B} {U V : Set B} (hloc : IsLocalHomeomorphOn p (p ⁻¹' U))
    (hVU : V ⊆ U) (hV : IsOpen V) (hVc : IsPreconnected V) {s s' : B → E}
    (hs : IsContMemPred p V s) (hs' : IsContMemPred p V s') {c₀ : B} (hc₀ : c₀ ∈ V) (h0 : s c₀ = s' c₀) :
    ∀ c ∈ V, s c = s' c := by
  set u := {c | ∀ᶠ c' in 𝓝 c, s c' = s' c'}
  set v := V ∩ (fun c => (s c, s' c)) ⁻¹' (Set.diagonal E)ᶜ
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have core_arithmetic_eq_lem_15176 : IsOpen v := (hs.1.prodMk hs'.1).isOpen_inter_preimage hV isClosed_diagonal.isOpen_compl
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
    rintro ⟨-, hcu, h_exp_le_hyp_16⟩
    exact h_exp_le_hyp_16.2 hcu.self_of_nhds
  rcases (isPreconnected_iff_subset_of_disjoint.1 hVc) u v hu core_arithmetic_eq_lem_15176 hcover hdisj with h | h
  · intro c hc; exact (h hc).self_of_nhds
  · exact absurd h0 (h hc₀).2

theorem core_arithmetic_prop_of_cont_lem_2 {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} {U V : Set B} (hp : Continuous p) (hloc : IsLocalHomeomorphOn p (p ⁻¹' U))
    (hVU : V ⊆ U) (hV : IsOpen V) {s : B → E} (hs : IsContMemPred p V s) {W : Set B} (hWV : W ⊆ V)
    (hW : IsOpen W) : IsOpen (s '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨c, hc, rfl⟩
  have hmem : s c ∈ p ⁻¹' U := by
    show p (s c) ∈ U
    rw [hs.2 c (hWV hc)]; exact hVU (hWV hc)
  obtain ⟨e, hxe, hpe⟩ := hloc (s c) hmem
  have h_eq_hyp_4800 : IsOpen (W ∩ (V ∩ s ⁻¹' e.source)) :=
    hW.inter (hs.1.isOpen_inter_preimage hV e.open_source)
  have hO : IsOpen (e.source ∩ p ⁻¹' (W ∩ (V ∩ s ⁻¹' e.source))) :=
    e.open_source.inter (h_eq_hyp_4800.preimage hp)
  refine Filter.mem_of_superset (hO.mem_nhds ⟨hxe, ?_⟩) ?_
  · show p (s c) ∈ W ∩ (V ∩ s ⁻¹' e.source)
    rw [hs.2 c (hWV hc)]; exact ⟨hc, hWV hc, hxe⟩
  · rintro y ⟨hy, h_step_hyp_4652, hyV, core_arithmetic_eq_lem_9086⟩
    refine ⟨p y, h_step_hyp_4652, ?_⟩
    apply e.injOn core_arithmetic_eq_lem_9086 hy
    rw [← hpe, hs.2 _ hyV]

theorem core_arithmetic_prop_of_cont_compact_lem {E B : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace B] [T2Space B]
    [LocallyConnectedSpace B]
    (p : E → B) (U : Set B) (G : Set (E → E)) (hp : Continuous p) (hU : IsOpen U)
    (hloc : IsLocalHomeomorphOn p (p ⁻¹' U))
    (hG : ∀ g ∈ G, Continuous g ∧ ∀ x, p (g x) = p x)
    (hK : ∀ b ∈ U, ∃ K, IsCompact K ∧ ∀ᶠ b' in nhds b, ∀ x, p x = b' → ∃ g ∈ G, ∃ k ∈ K, x = g k) :
    IsCoveringMapOn p U := by
  intro b hb
  obtain ⟨K, hKc, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hK b hb
  have h_step_hyp_61286 : ∀ e ∈ K ∩ p ⁻¹' {b}, e ∈ p ⁻¹' U := fun e he => by
    have h2 : p e = b := he.2
    show p e ∈ U
    rw [h2]; exact hb
  choose ch h_le_hyp_3038 h_step_hyp_35330 using hloc
  have hFc : IsCompact (K ∩ p ⁻¹' {b}) := hKc.inter_right (isClosed_singleton.preimage hp)
  have h_diff_hyp_104 : IsDiscrete (K ∩ p ⁻¹' {b}) :=
    IsDiscrete.of_openPartialHomeomorph p inter_subset_right
      (fun e he => ⟨ch e (h_step_hyp_61286 e he), h_le_hyp_3038 e (h_step_hyp_61286 e he), (h_step_hyp_35330 e (h_step_hyp_61286 e he)).symm⟩)
  have h_step_hyp_35148 : (K ∩ p ⁻¹' {b}).Finite := hFc.finite h_diff_hyp_104
  have : Finite ↥(K ∩ p ⁻¹' {b}) := h_step_hyp_35148.to_subtype
  set W := ⋃ k : ↥(K ∩ p ⁻¹' {b}), (ch k.1 (h_step_hyp_61286 k.1 k.2)).source with h_eq_hyp_5796
  have h_eq_hyp_8942 : IsOpen W := isOpen_iUnion fun k => (ch k.1 (h_step_hyp_61286 k.1 k.2)).open_source
  have hC : IsClosed (p '' (K \ W)) := ((hKc.diff h_eq_hyp_8942).image hp).isClosed
  have h_mem_hyp_2310 : b ∉ p '' (K \ W) := by
    rintro ⟨k, ⟨h_le_hyp_14978, h_eq_hyp_678⟩, hpk⟩
    apply h_eq_hyp_678
    exact mem_iUnion.2 ⟨⟨k, h_le_hyp_14978, hpk⟩, h_le_hyp_3038 k _⟩
  have h_eq_hyp_3888 : ∀ k : ↥(K ∩ p ⁻¹' {b}), b ∈ (ch k.1 (h_step_hyp_61286 k.1 k.2)).target := by
    intro k
    have h1 := (ch k.1 (h_step_hyp_61286 k.1 k.2)).map_source (h_le_hyp_3038 k.1 (h_step_hyp_61286 k.1 k.2))
    rw [← h_step_hyp_35330 k.1 (h_step_hyp_61286 k.1 k.2)] at h1
    have h2 : p k.1 = b := k.2.2
    rwa [h2] at h1
  have hN : U ∩ (p '' (K \ W))ᶜ ∩ (⋂ k : ↥(K ∩ p ⁻¹' {b}), (ch k.1 (h_step_hyp_61286 k.1 k.2)).target) ∩
      {b' | ∀ x, p x = b' → ∃ g ∈ G, ∃ k ∈ K, x = g k} ∈ 𝓝 b :=
    inter_mem (inter_mem (inter_mem (hU.mem_nhds hb) (hC.isOpen_compl.mem_nhds h_mem_hyp_2310))
      ((Filter.iInter_mem).2 fun k => (ch k.1 (h_step_hyp_61286 k.1 k.2)).open_target.mem_nhds (h_eq_hyp_3888 k))) matrix_linear_eq_of_mvpoly_poly_lem_12
  obtain ⟨V, ⟨hVo, h_step_hyp_40382, h_step_hyp_36474⟩, h_finrank_le_hyp_134⟩ := (LocallyConnectedSpace.open_connected_basis b).mem_iff.1 hN
  have hVU : V ⊆ U := fun c hc => (h_finrank_le_hyp_134 hc).1.1.1
  have h_step_hyp_32146 : IsLocalHomeomorphOn p (p ⁻¹' U) := fun x hx => ⟨ch x hx, h_le_hyp_3038 x hx, h_step_hyp_35330 x hx⟩
  have h_step_hyp_7254 : ∀ x, p x ∈ V → ∃ s, IsContMemPred p V s ∧ s (p x) = x := by
    intro x hx
    obtain ⟨⟨⟨-, hxC⟩, h_step_hyp_16180⟩, h_step_hyp_56972⟩ := h_finrank_le_hyp_134 hx
    obtain ⟨g, hg, k, hk, rfl⟩ := h_step_hyp_56972 x rfl
    have hpk : p k = p (g k) := ((hG g hg).2 k).symm
    have h_eq_hyp_678 : k ∈ W := by
      by_contra h_eq_hyp_678
      exact hxC ⟨k, ⟨hk, h_eq_hyp_678⟩, hpk⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h_eq_hyp_678
    set e := ch j.1 (h_step_hyp_61286 j.1 j.2) with he
    have h_ne_hyp_236 : V ⊆ e.target := fun c hc => mem_iInter.1 (h_finrank_le_hyp_134 hc).1.2 j
    refine ⟨fun c => g (e.symm c), ⟨(hG g hg).1.comp_continuousOn (e.continuousOn_symm.mono h_ne_hyp_236), ?_⟩, ?_⟩
    · intro c hc
      show p (g (e.symm c)) = c
      rw [(hG g hg).2, h_step_hyp_35330 j.1 (h_step_hyp_61286 j.1 j.2)]
      exact e.right_inv (h_ne_hyp_236 hc)
    · show g (e.symm (p (g k))) = g k
      rw [← hpk, h_step_hyp_35330 j.1 (h_step_hyp_61286 j.1 j.2), ← he, e.left_inv hj]
  have hdisc : DiscreteTopology ↥(p ⁻¹' {b}) :=
    (IsDiscrete.of_openPartialHomeomorph p (subset_refl (p ⁻¹' {b}))
      (fun e he => by
        have hmem : e ∈ p ⁻¹' U := by
          have h2 : p e = b := he
          show p e ∈ U
          rw [h2]; exact hb
        exact ⟨ch e hmem, h_le_hyp_3038 e hmem, (h_step_hyp_35330 e hmem).symm⟩)).to_subtype
  rcases isEmpty_or_nonempty ↥(p ⁻¹' {b}) with hemp | coeff_ne_zero_of_val_lem
  · refine IsEvenlyCovered.of_preimage_eq_empty _ (hVo.mem_nhds h_step_hyp_40382) ?_
    ext x
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨s, hs, -⟩ := h_step_hyp_7254 x hx
    exact hemp.false ⟨s b, hs.2 b h_step_hyp_40382⟩
  · have hσ : ∀ i : ↥(p ⁻¹' {b}), ∃ s, IsContMemPred p V s ∧ s b = i.1 := fun i => by
      have h2 : p i.1 = b := i.2
      obtain ⟨s, hs, hsi⟩ := h_step_hyp_7254 i.1 (by rw [h2]; exact h_step_hyp_40382)
      exact ⟨s, hs, by rw [h2] at hsi; exact hsi⟩
    choose σ h_ne_zero_hyp_1246 h_step_hyp_22900 using hσ
    have : Nonempty (B → E) := ⟨fun _ => (Classical.arbitrary ↥(p ⁻¹' {b})).1⟩
    have h_step_hyp_6472 : ∀ i {W' : Set B}, W' ⊆ V → p ⁻¹' W' ∩ σ i '' V = σ i '' W' := by
      intro i W' hW'
      ext y
      constructor
      · rintro ⟨hy, c, hc, rfl⟩
        have : p (σ i c) = c := (h_ne_zero_hyp_1246 i).2 c hc
        exact ⟨c, by rw [mem_preimage, this] at hy; exact hy, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        refine ⟨?_, c, hW' hc, rfl⟩
        rw [mem_preimage, (h_ne_zero_hyp_1246 i).2 c (hW' hc)]; exact hc
    have h_step_hyp_50286 : ∀ i j : ↥(p ⁻¹' {b}), ∀ c ∈ V, ∀ c' ∈ V, σ i c = σ j c' → i = j := by
      intro i j c hc c' hc' h
      have hcc : c = c' := by
        have := congrArg p h
        rwa [(h_ne_zero_hyp_1246 i).2 c hc, (h_ne_zero_hyp_1246 j).2 c' hc'] at this
      subst hcc
      have := core_arithmetic_mem_lem_542 h_step_hyp_32146 hVU hVo h_step_hyp_36474.isPreconnected (h_ne_zero_hyp_1246 i) (h_ne_zero_hyp_1246 j) hc h b h_step_hyp_40382
      apply Subtype.ext
      rw [← h_step_hyp_22900 i, ← h_step_hyp_22900 j, this]
    let t := hVo.trivializationDiscrete (f := p) (fun i : ↥(p ⁻¹' {b}) => σ i '' V) V
      (fun i W' hW' => by
        rw [h_step_hyp_6472 i hW']
        constructor
        · intro h_step_hyp_40316
          exact core_arithmetic_prop_of_cont_lem_2 hp h_step_hyp_32146 hVU hVo (h_ne_zero_hyp_1246 i) hW' h_step_hyp_40316
        · intro hO
          have h1 := (h_ne_zero_hyp_1246 i).1.isOpen_inter_preimage hVo hO
          convert h1 using 1
          ext c
          constructor
          · intro hc; exact ⟨hW' hc, c, hc, rfl⟩
          · rintro ⟨hc, c', hc', hcc⟩
            have := congrArg p hcc
            rw [(h_ne_zero_hyp_1246 i).2 c' (hW' hc'), (h_ne_zero_hyp_1246 i).2 c hc] at this
            rw [← this]; exact hc'
            )
      (fun i => by
        rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ h
        have e1 := (h_ne_zero_hyp_1246 i).2 c hc
        have e2 := (h_ne_zero_hyp_1246 i).2 c' hc'
        rw [e1, e2] at h
        rw [h])
      (fun i c hc => ⟨σ i c, ⟨c, hc, rfl⟩, (h_ne_zero_hyp_1246 i).2 c hc⟩)
      (fun i j hij => by
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨c, hc, rfl⟩ ⟨c', hc', h⟩
        exact hij (h_step_hyp_50286 j i c' hc' c hc h).symm)
      (fun x hx => by
        obtain ⟨s, hs, hsx⟩ := h_step_hyp_7254 x hx
        set i : ↥(p ⁻¹' {b}) := ⟨s b, hs.2 b h_step_hyp_40382⟩
        have := core_arithmetic_mem_lem_542 h_step_hyp_32146 hVU hVo h_step_hyp_36474.isPreconnected hs (h_ne_zero_hyp_1246 i) h_step_hyp_40382 (h_step_hyp_22900 i).symm (p x) hx
        exact mem_iUnion.2 ⟨i, p x, hx, by rw [← this, hsx]⟩)
    exact IsEvenlyCovered.of_trivialization (t := t) h_step_hyp_40382


theorem core_arithmetic_eq_lem_22290 : IsPolynomialRingsExistsPred364 := by
  intro E B _ _ _ _ _
  exact core_arithmetic_prop_of_cont_compact_lem

end PureShimura.PolynomialRingsNs1568
