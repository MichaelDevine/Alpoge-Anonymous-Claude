import Proofs.PolynomialRings.MilnorWoodComp

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.Core

section Covering

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

private theorem polynomial_rings_prop_lem_132 [LocallyConnectedSpace B] {f : E → B}
    (hf : IsLocalHomeomorph f) : LocallyConnectedSpace E := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x W hW
  obtain ⟨e, hx, rfl⟩ := hf x
  have hWx : interior (W ∩ e.source) ∈ 𝓝 x :=
    interior_mem_nhds.2 (inter_mem hW (e.open_source.mem_nhds hx))
  have hT : IsOpen (e.target ∩ e.symm ⁻¹' interior (W ∩ e.source)) :=
    e.isOpen_inter_preimage_symm isOpen_interior
  have h_step_hyp_16180 : e x ∈ e.target ∩ e.symm ⁻¹' interior (W ∩ e.source) :=
    ⟨e.map_source hx, by rw [mem_preimage, e.left_inv hx]; exact mem_of_mem_nhds hWx⟩
  obtain ⟨V, h_mem_hyp_3372, hVo, hxV, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› (e x) _ (hT.mem_nhds h_step_hyp_16180)
  have h_ne_hyp_236 : V ⊆ e.target := h_mem_hyp_3372.trans inter_subset_left
  refine ⟨e.symm '' V, ?_, ?_, ⟨e x, hxV, e.left_inv hx⟩,
    hVc.image _ (e.continuousOn_symm.mono h_ne_hyp_236)⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (interior_subset (h_mem_hyp_3372 hu).2).1
  · rw [e.symm_image_eq_source_inter_preimage h_ne_hyp_236]
    exact e.isOpen_inter_preimage hVo

private theorem cont_mem_lem_2 [LocallyConnectedSpace B] {f : E → B}
    (hf : IsCoveringMap f) (b : B) :
    ∃ V : Set B, IsOpen V ∧ b ∈ V ∧ ∀ k, f k ∈ V → ∃ σ : B → E,
      ContinuousOn σ V ∧ ∀ v ∈ V, f (σ v) = v ∧ σ v ∈ connectedComponent k := by
  classical
  obtain ⟨-, W, h_step_hyp_63144, hW, -, H, hH⟩ := hf b
  obtain ⟨V, hVW, hV, h_step_hyp_40382, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› b W (hW.mem_nhds h_step_hyp_63144)
  refine ⟨V, hV, h_step_hyp_40382, fun k hk => ?_⟩
  let σ : B → E := fun u => if hu : u ∈ W then (H.symm (⟨u, hu⟩, (H ⟨k, hVW hk⟩).2)).1 else k
  have h_step_hyp_30960 : ContinuousOn σ W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict σ = fun u : W => (H.symm (u, (H ⟨k, hVW hk⟩).2)).1 := by
      funext u; simp [σ, Set.domRestrict, u.2]
    rw [this]; fun_prop
  have hfσ : ∀ u ∈ W, f (σ u) = u := fun u hu => by
    simp only [σ, hu, ↓reduceDIte]; rw [← hH]; simp
  have h_le_hyp_8620 : σ (f k) = k := by
    have hk' : H ⟨k, hVW hk⟩ = (⟨f k, hVW hk⟩, (H ⟨k, hVW hk⟩).2) := Prod.ext (Subtype.ext (hH _)) rfl
    simp only [σ, hVW hk, ↓reduceDIte]
    rw [← hk', H.symm_apply_apply]
  have hsub : σ '' V ⊆ connectedComponent k :=
    (hVc.isPreconnected.image σ (h_step_hyp_30960.mono hVW)).subset_connectedComponent ⟨f k, hk, h_le_hyp_8620⟩
  exact ⟨σ, h_step_hyp_30960.mono hVW, fun u hu => ⟨hfσ u (hVW hu), hsub (mem_image_of_mem _ hu)⟩⟩

private theorem polynomial_rings_eq_lem_6238 [ConnectedSpace B]
    [LocallyConnectedSpace B] {f : E → B} (hf : IsCoveringMap f) (e : E) :
    f '' connectedComponent e = univ := by
  have hopen : IsOpen (f '' connectedComponent e) := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨V, hV, h_mem_hyp_1920, h_exists_hyp_148⟩ := cont_mem_lem_2 hf (f k)
    obtain ⟨σ, -, hσ⟩ := h_exists_hyp_148 k h_mem_hyp_1920
    refine ⟨V, fun u hu => ⟨σ u, ?_, (hσ u hu).1⟩, hV, h_mem_hyp_1920⟩
    rw [connectedComponent_eq hk]; exact (hσ u hu).2
  have hclosed : IsClosed (f '' connectedComponent e) := by
    refine isClosed_of_closure_subset fun b hb => ?_
    obtain ⟨V, hV, h_step_hyp_40382, h_exists_hyp_148⟩ := cont_mem_lem_2 hf b
    obtain ⟨_, hu, k, hk, rfl⟩ := mem_closure_iff_nhds.1 hb V (hV.mem_nhds h_step_hyp_40382)
    obtain ⟨σ, -, hσ⟩ := h_exists_hyp_148 k hu
    refine ⟨σ b, ?_, (hσ b h_step_hyp_40382).1⟩
    rw [connectedComponent_eq hk]; exact (hσ b h_step_hyp_40382).2
  exact IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨f e, mem_image_of_mem _ mem_connectedComponent⟩

private theorem cont_eq_lem_204 [LocallyConnectedSpace B] {f : E → B}
    (hf : IsCoveringMap f) (e : E) (hsurj : f '' connectedComponent e = univ)
    (hinj : InjOn f (connectedComponent e)) : ∃ s : B → E, Continuous s ∧ ∀ b, f (s b) = b := by
  have hex : ∀ b, ∃ k ∈ connectedComponent e, f k = b := fun b => by
    have : b ∈ f '' connectedComponent e := hsurj ▸ mem_univ b
    exact this
  choose s hsK matrix_eq_lem_1888 using hex
  refine ⟨s, continuous_iff_continuousAt.2 fun b => ?_, matrix_eq_lem_1888⟩
  obtain ⟨V, hV, h_step_hyp_40382, h_exists_hyp_148⟩ := cont_mem_lem_2 hf b
  obtain ⟨σ, h_cont_hyp_160, hσ⟩ := h_exists_hyp_148 (s b) (by rw [matrix_eq_lem_1888]; exact h_step_hyp_40382)
  have heq : σ =ᶠ[𝓝 b] s := by
    filter_upwards [hV.mem_nhds h_step_hyp_40382] with u hu
    refine hinj ?_ (hsK u) (by rw [(hσ u hu).1, matrix_eq_lem_1888])
    rw [connectedComponent_eq (hsK b)]; exact (hσ u hu).2
  exact (h_cont_hyp_160.continuousAt (hV.mem_nhds h_step_hyp_40382)).congr heq

end Covering

section Tower

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def polynomialRingsDef_1058 (A : TowerConstants X) (ι : Y → X) (g : A.G) (q : {q : Y × A.Z // ι q.1 = A.π q.2}) :
    {q : Y × A.Z // ι q.1 = A.π q.2} :=
  ⟨(q.1.1, g • q.1.2), by rw [A.principal.inv]; exact q.2⟩

private theorem cont_prop_lem_2 (A : TowerConstants X) (ι : Y → X) (g : A.G) :
    Continuous (polynomialRingsDef_1058 A ι g) :=
  Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
    ((A.principal.cont g).comp (continuous_snd.comp continuous_subtype_val))) _

end Tower

theorem polynomial_rings_eq_lem_1674 : IsPolynomialRingsEqPred782 := by
  intro l v linear_recurrence_eq_zero_of_submodule_matrix_lem_4 n N X Y _ _ A U C ι hA hC hι hmaps absDef_164 hnc
  classical
  set F := polynomialRingsDef_812 ι A.π with hF
  have h_step_hyp_22148 : IsCoveringMapOn F C.Ω :=
    (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 1 0 Y A.Z X C ι A.π univ hι (mapsTo_univ _ _) A.principal.covering).1
  set f := C.Ω.restrictPreimage F with h_step_hyp_24744
  have hf : IsCoveringMap f := h_step_hyp_22148.isCoveringMap_restrictPreimage
  have h_step_hyp_6358 : ∀ e, ((f e : C.Ω) : Y) = e.1.1.1 := fun e => rfl
  have : ConnectedSpace C.Ω := isConnected_iff_connectedSpace.1 hC.2
  have : LocallyConnectedSpace C.Ω := by
    have h1 := hC.1.2.2.1.isLocalHomeomorphOn
    have h2 : (C.Ω.domRestrict C.p) ⁻¹' {ξ | MvPolynomial.eval ξ C.Δ ≠ 0} = univ :=
      eq_univ_of_forall fun y => hC.1.2.1 y.1 y.2
    rw [h2, ← isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] at h1
    exact polynomial_rings_prop_lem_132 h1
  let act : A.G → (F ⁻¹' C.Ω) → (F ⁻¹' C.Ω) := fun g e => ⟨polynomialRingsDef_1058 A ι g e.1, e.2⟩
  have h_cont_hyp_168 : ∀ g, Continuous (act g) := fun g =>
    Continuous.subtype_mk ((cont_prop_lem_2 A ι g).comp continuous_subtype_val) _
  have h_step_hyp_11558 : ∀ g g' e, act (g * g') e = act g (act g' e) := fun g g' e =>
    Subtype.ext (Subtype.ext (Prod.ext rfl (mul_smul g g' _)))
  have h_step_hyp_11112 : ∀ e, act 1 e = e := fun e => Subtype.ext (Subtype.ext (Prod.ext rfl (one_smul _ _)))
  have h_mem_hyp_596 : ∀ g e e', e' ∈ connectedComponent e → act g e' ∈ connectedComponent (act g e) :=
    fun g e e' matrix_linear_eq_zero_lem_1192 => (isPreconnected_connectedComponent.image _ (h_cont_hyp_168 g).continuousOn
      |>.subset_connectedComponent (mem_image_of_mem _ mem_connectedComponent)) (mem_image_of_mem _ matrix_linear_eq_zero_lem_1192)
  have h_det_ne_zero_hyp_38 : ∀ e e', f e = f e' → ∃ g, act g e = e' := by
    intro e e' hee
    have hy : e.1.1.1 = e'.1.1.1 := by rw [← h_step_hyp_6358, ← h_step_hyp_6358, hee]
    obtain ⟨g, hg, -⟩ := A.principal.trans e.1.1.2 e'.1.1.2 trivial (by rw [← e'.1.2, ← e.1.2, hy])
    exact ⟨g, Subtype.ext (Subtype.ext (Prod.ext hy hg))⟩
  obtain ⟨y₀, hy₀⟩ := hC.2.nonempty
  obtain ⟨z₀, hz₀⟩ := A.principal.surj (ι y₀) trivial
  let e₀ : F ⁻¹' C.Ω := ⟨⟨(y₀, z₀), hz₀.symm⟩, hy₀⟩
  have hsurj := polynomial_rings_eq_lem_6238 hf e₀
  obtain ⟨h, h_step_hyp_26740, hh⟩ : ∃ h : A.G, h ≠ 1 ∧ act h e₀ ∈ connectedComponent e₀ := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    have hinj : InjOn f (connectedComponent e₀) := by
      intro e he e' matrix_linear_eq_zero_lem_1192 hee
      obtain ⟨g, rfl⟩ := h_det_ne_zero_hyp_38 e e' hee
      by_cases hg : g = 1
      · rw [hg, h_step_hyp_11112]
      · refine absurd ?_ (hcon g hg)
        have h1 : e₀ ∈ connectedComponent e := by
          rw [← connectedComponent_eq he]; exact mem_connectedComponent
        have h2 := h_mem_hyp_596 g e e₀ h1
        rwa [← connectedComponent_eq matrix_linear_eq_zero_lem_1192] at h2
    obtain ⟨s, hs, matrix_eq_lem_1888⟩ := cont_eq_lem_204 hf e₀ hsurj hinj
    have hsy : ∀ b, (s b).1.1.1 = b.1 := fun b => by rw [← h_step_hyp_6358, matrix_eq_lem_1888]
    let ι' : Y → A.Z := fun y => if hy : y ∈ C.Ω then (s ⟨y, hy⟩).1.1.2
      else (A.principal.surj (ι y) trivial).choose
    have h_step_hyp_33522 : ∀ y, A.π (ι' y) = ι y := by
      intro y
      by_cases hy : y ∈ C.Ω
      · simp only [ι', hy, ↓reduceDIte]
        rw [← (s ⟨y, hy⟩).1.2, hsy]
      · simp only [ι', hy, ↓reduceDIte]
        exact (A.principal.surj (ι y) trivial).choose_spec
    have hcont : ContinuousOn ι' C.Ω := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : C.Ω.domRestrict ι' = fun b => (s b).1.1.2 := by
        funext b; simp [ι', Set.domRestrict, b.2]
      rw [this]
      exact continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp hs))
    have h_eq_hyp_9734 : (fun y => U.p (A.π (ι' y))) = fun y => U.p (ι y) := funext fun y => by rw [h_step_hyp_33522]
    obtain ⟨ξ, hξ⟩ := hA Y C ι' hC hcont (fun y hy => by simpa [h_step_hyp_33522] using hmaps hy)
      (fun i => by simpa [h_step_hyp_33522] using absDef_164 i)
    exact hnc ⟨ξ, fun y hy => by rw [← h_step_hyp_33522]; exact hξ y hy⟩
  have hstab : ∀ e, ∃ g : A.G, ∀ a : ℕ, act ((g * h * g⁻¹) ^ a) e ∈ connectedComponent e := by
    intro e
    obtain ⟨q, hq, h_step_hyp_14030⟩ : ∃ q ∈ connectedComponent e₀, f q = f e := by
      have : f e ∈ f '' connectedComponent e₀ := hsurj ▸ mem_univ _
      exact this
    obtain ⟨g, rfl⟩ := h_det_ne_zero_hyp_38 q e h_step_hyp_14030
    refine ⟨g, fun a => ?_⟩
    have h_ideal_hyp_76 : act h q ∈ connectedComponent q := by
      have h1 := h_mem_hyp_596 h e₀ q hq
      rwa [← connectedComponent_eq hh, connectedComponent_eq hq] at h1
    have matrix_linear_le_lem_796 : act (g * h * g⁻¹) (act g q) ∈ connectedComponent (act g q) := by
      rw [← h_step_hyp_11558, mul_assoc, inv_mul_cancel, mul_one, h_step_hyp_11558]
      exact h_mem_hyp_596 g q _ h_ideal_hyp_76
    induction a with
    | zero => rw [pow_zero, h_step_hyp_11112]; exact mem_connectedComponent
    | succ a ih =>
      rw [pow_succ', h_step_hyp_11558]
      have := h_mem_hyp_596 (g * h * g⁻¹) _ _ ih
      rwa [← connectedComponent_eq matrix_linear_le_lem_796] at this
  have htf : ∀ k, 0 < k → h ^ k ≠ 1 := fun k hk schemes_curves_mem_lem_272 => h_step_hyp_26740 (A.free h k hk schemes_curves_mem_lem_272)
  have h_le_hyp_13234 : ∀ᶠ j in atTop, ∀ k ∈ Finset.Icc 1 N, h ^ k ∉ A.N j :=
    (Finset.eventually_all _).2 fun k hk =>
      A.residual.2 _ (htf k (Finset.mem_Icc.1 hk).1)
  filter_upwards [h_le_hyp_13234] with j hj z hz
  have h_step_hyp_24042 := v X A j
  have hcov : C.AbelianHeightsNs8 (polynomialRingsDef_812 ι (A.proj j)) (A.N j).index :=
    (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 1 (A.N j).index Y (A.CoreArithmeticNs172 j) X C ι (A.proj j) univ hι (mapsTo_univ _ _)
      h_step_hyp_24042.2.2.1.isCoveringMapOn).2 fun t _ => (h_step_hyp_24042.2.1 0 ⟨univ, fun _ => 0, 0⟩).2 t trivial
  have h_step_hyp_12520 := (l.cover 1 Y _ C _ _ hC.1 hcov).1
  have h_eq_hyp_5732 := (l.deriv_sum_eq_of_analytic_lem 1 _ _ h_step_hyp_12520).2.2.2.2.2.2.2 z hz
  set ξ := C.p z.1.1 with h_step_hyp_45016
  have hξ : MvPolynomial.eval ξ C.Δ ≠ 0 := hC.1.2.1 z.1.1 hz
  have IsPolyCoeffNatDegLePred6 := (l.deriv_sum_eq_of_analytic_lem 1 _ _ h_eq_hyp_5732.1).2.1 ξ hξ
  have hfin := h_eq_hyp_5732.1.2.2.2 ξ
  obtain ⟨w, hw⟩ := Quotient.exists_rep z.1.2
  let e : F ⁻¹' C.Ω := ⟨⟨(z.1.1, w), by rw [z.2, ← hw]; rfl⟩, hz⟩
  obtain ⟨g, hg⟩ := hstab e
  set h' := g * h * g⁻¹
  let Φ : (F ⁻¹' C.Ω) → {q : Y × A.CoreArithmeticNs172 j // ι q.1 = A.proj j q.2} :=
    fun e => ⟨(e.1.1.1, Quotient.mk'' e.1.1.2), e.1.2⟩
  have hΦ : Continuous Φ := Continuous.subtype_mk ((continuous_fst.comp
    (continuous_subtype_val.comp continuous_subtype_val)).prodMk (continuous_quot_mk.comp
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))) _
  have h_step_hyp_17968 : Φ e = z := Subtype.ext (Prod.ext rfl hw)
  have himage : Φ '' connectedComponent e ⊆ connectedComponentIn
      (polynomialRingsDef_812 ι (A.proj j) ⁻¹' C.Ω) z :=
    (isPreconnected_connectedComponent.image Φ hΦ.continuousOn).subset_connectedComponentIn
      ⟨e, mem_connectedComponent, h_step_hyp_17968⟩ (by rintro _ ⟨e', -, rfl⟩; exact e'.2)
  let matrix_linear_nonempty_lem_12 : Fin (N + 1) → {q : Y × A.CoreArithmeticNs172 j // ι q.1 = A.proj j q.2} :=
    fun a => Φ (act (h' ^ (a : ℕ)) e)
  have h_mem_hyp_2430 : range matrix_linear_nonempty_lem_12 ⊆ ((C.pull (polynomialRingsDef_812 ι (A.proj j))).comp z).abs_le_lem_6 ξ := by
    rintro _ ⟨a, rfl⟩
    exact ⟨himage (mem_image_of_mem _ (hg a)), rfl⟩
  have coeff_ne_zero_of_val_lem : ∀ a b : ℕ, b < a → a ≤ N → Φ (act (h' ^ a) e) ≠ Φ (act (h' ^ b) e) := by
    intro a b hba haN heq
    obtain ⟨k, rfl⟩ : ∃ k, a = k + b := ⟨a - b, by omega⟩
    have hq : (Quotient.mk'' ((h' ^ (k + b)) • w) : A.CoreArithmeticNs172 j) = Quotient.mk'' ((h' ^ b) • w) :=
      congrArg (fun q => q.1.2) heq
    obtain ⟨m, hm⟩ := MulAction.orbitRel_apply.1 (Quotient.eq''.1 hq)
    have hm' : ((m : A.G) * h' ^ b) • w = h' ^ (k + b) • w := by
      rw [← smul_smul, ← Subgroup.smul_def]; exact hm
    have artin_galois_eq_lem_782 : (m : A.G) = h' ^ k := by
      have huniq := (A.principal.trans w ((h' ^ k * h' ^ b) • w) trivial (A.principal.inv _ _)).unique
        (by rw [hm', pow_add]) rfl
      exact mul_right_cancel huniq
    have hmem : h' ^ k ∈ A.N j := artin_galois_eq_lem_782 ▸ m.2
    rw [conj_pow] at hmem
    have := (A.residual.1 j).1.conj_mem _ hmem g⁻¹
    simp only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at this
    exact hj k (Finset.mem_Icc.2 ⟨by omega, by omega⟩) this
  have h_inj_hyp_60 : Function.Injective matrix_linear_nonempty_lem_12 := by
    intro a b hab
    rcases lt_trichotomy (a : ℕ) b with hlt | heq | hgt
    · exact absurd hab.symm (coeff_ne_zero_of_val_lem b a hlt (Nat.lt_succ_iff.1 b.2))
    · exact Fin.ext heq
    · exact absurd hab (coeff_ne_zero_of_val_lem a b hgt (Nat.lt_succ_iff.1 a.2))
  have hcard : N + 1 ≤ (((C.pull (polynomialRingsDef_812 ι (A.proj j))).comp z).abs_le_lem_6 ξ).ncard := by
    have := Set.ncard_le_ncard h_mem_hyp_2430 hfin
    rwa [Set.ncard_range_of_injective h_inj_hyp_60, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  exact lt_of_lt_of_le (Nat.lt_succ_self N) (hcard.trans_eq IsPolyCoeffNatDegLePred6)

end Arithmetic2.MilnorWood.Core
