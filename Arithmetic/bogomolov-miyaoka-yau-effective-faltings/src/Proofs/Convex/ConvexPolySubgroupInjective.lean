import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs5779.ConvexPolyNs

attribute [local instance] arrowAction

private lemma injective_of_complex_prod_lem {d : ℕ} {y : Fin d → ℂ}
    (hsep : (∏ i, (X - C (y i))).Separable) : Function.Injective y := by
  have hroots : (∏ i, (X - C (y i))).roots = Finset.univ.val.map y := by
    rw [Finset.prod_eq_multiset_prod,
      show (fun i => X - C (y i)) = (fun a : ℂ => X - C a) ∘ y from rfl, ← Multiset.map_map,
      roots_multiset_prod_X_sub_C]
  have hnd := nodup_roots hsep
  rw [hroots, Fin.univ_val_map, Multiset.coe_nodup] at hnd
  exact List.nodup_ofFn.mp hnd

private lemma eq_of_complex_prod_lem_4 {d : ℕ} {y z : Fin d → ℂ}
    (hsep : (∏ i, (X - C (y i))).Separable)
    (h : ∏ i, (X - C (y i)) = ∏ i, (X - C (z i))) : ∃ σ : Equiv.Perm (Fin d), z = y ∘ σ := by
  have hy := injective_of_complex_prod_lem hsep
  have hz := injective_of_complex_prod_lem (h ▸ hsep)
  have hmem : ∀ i, ∃ j, y j = z i := by
    intro i
    have h0 : (∏ j, (X - C (z j))).eval (z i) = 0 := by
      rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [← h, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, -, hj⟩ := h0
    simp only [eval_sub, eval_X, eval_C] at hj
    exact ⟨j, (sub_eq_zero.mp hj).symm⟩
  choose τ hτ using hmem
  have hτi : Function.Injective τ := fun i i' hii' => hz (by rw [← hτ, ← hτ, hii'])
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi), ?_⟩
  funext i
  simp [hτ]

private lemma aux_lem_19611 {d : ℕ} (h_step_14946 : polyComplexEventuallyDef_2) (b : Fin d → ℂ) :
    ∃ y : Fin d → ℂ, aux_decl_332 b = ∏ i, (X - C (y i)) := by
  obtain ⟨h_step_16576, aux_sym_8921, -⟩ := h_step_14946 d b
  have h_step_42239 := (IsAlgClosed.splits (aux_decl_332 b)).eq_prod_roots_of_monic h_step_16576
  have hcard : Multiset.card (aux_decl_332 b).roots = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, aux_sym_8921]
  obtain ⟨l, hl⟩ := Quot.exists_rep (aux_decl_332 b).roots
  have hlen : l.length = d := by rw [← hcard, ← hl]; rfl
  subst hlen
  refine ⟨l.get, ?_⟩
  rw [Finset.prod_eq_multiset_prod,
    show (fun i => X - C (l.get i)) = (fun a : ℂ => X - C a) ∘ l.get from rfl, ← Multiset.map_map,
    Fin.univ_val_map, List.ofFn_get, h_step_42239]
  congr
  exact hl.symm

private theorem complex_lem_381 (d : ℕ) :
    ContinuousConstSMul (Equiv.Perm (Fin d)) (Fin d → ℂ) :=
  ⟨fun _ => continuous_pi fun _ => continuous_apply _⟩

private theorem complex_lem_78 (d : ℕ) :
    ProperlyDiscontinuousSMul (Equiv.Perm (Fin d)) (Fin d → ℂ) :=
  ⟨fun _ _ => Set.toFinite _⟩

attribute [local instance] complex_lem_381 complex_lem_78

private lemma eq_of_complex_lem_284 {d : ℕ} {y : Fin d → ℂ} (hy : Function.Injective y) :
    MulAction.stabilizer (Equiv.Perm (Fin d)) y = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_
  rw [MulAction.mem_stabilizer_iff] at hσ
  have hinv : σ⁻¹ = 1 := Equiv.ext fun i => hy (congrFun hσ i)
  exact inv_eq_one.mp hinv

private lemma mem_of_complex_lem_136 {d : ℕ} (y : Fin d → ℂ) (σ : Equiv.Perm (Fin d)) :
    y ∘ σ ∈ MulAction.orbit (Equiv.Perm (Fin d)) y :=
  ⟨σ⁻¹, funext fun i => show y ((σ⁻¹)⁻¹ • i) = y (σ i) by rw [inv_inv]; rfl⟩

theorem complex_continuous_eq_of_convex_lem (h_step_14946 : polyComplexEventuallyDef_2) {d : ℕ} {Ω : Set ℂ} (h_step_54887 : Convex ℝ Ω)
    (h_step_25281 : IsOpen Ω) {c : ℂ → Fin d → ℂ} (hc : ContinuousOn c Ω)
    (hsep : ∀ w ∈ Ω, (aux_decl_332 (c w)).Separable) :
    ∃ F : ℂ → Fin d → ℂ, ContinuousOn F Ω ∧ ∀ w ∈ Ω, aux_decl_332 (c w) = ∏ i, (X - C (F w i)) := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | aux_sym_8036
  · exact ⟨0, continuousOn_empty _, fun _ h => h.elim⟩
  choose r hr using fun w => aux_lem_19611 h_step_14946 (c w)
  have h_step_32423 : ∀ w ∈ Ω, (∏ i, (X - C (r w i))).Separable := fun w hw => hr w ▸ hsep w hw
  let p : (Fin d → ℂ) → Quotient (MulAction.orbitRel (Equiv.Perm (Fin d)) (Fin d → ℂ)) :=
    Quotient.mk _
  have hp : Continuous p := continuous_quotient_mk'
  have aux_sym_5928 := isCoveringMapOn_quotientMk_of_properlyDiscontinuousSMul (G := Equiv.Perm (Fin d))
    (E := Fin d → ℂ)
  have : ContractibleSpace Ω := h_step_54887.contractibleSpace aux_sym_8036
  have : LocallyPathConnectedSpace Ω := h_step_25281.locallyPathConnectedSpace
  have hγ : Continuous fun w : Ω => p (r w) := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    intro U hU
    rw [Filter.mem_map]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hp.continuousAt.preimage_mem_nhds hU)
    have h_step_42453 := (h_step_14946 d (c w)).2.2.2.2 (r w) (hr w) δ hδ
    have h_step_19795 : ContinuousAt (fun w' : Ω => c w') w :=
      (hc.continuousAt (h_step_25281.mem_nhds w.2)).comp continuous_subtype_val.continuousAt
    filter_upwards [h_step_19795.eventually h_step_42453] with w' ⟨y', hy', hdist⟩
    obtain ⟨σ, hσ⟩ := eq_of_complex_prod_lem_4 (h_step_32423 w' w'.2) ((hr w').symm.trans hy')
    have hpy : p (r w') = p y' := by
      rw [hσ]; exact (Quotient.sound (mem_of_complex_lem_136 _ σ)).symm
    rw [Set.mem_preimage, hpy]
    exact hball (by rwa [Metric.mem_ball, dist_eq_norm])
  obtain ⟨w₀, hw₀⟩ := aux_sym_8036
  obtain ⟨F, ⟨-, hF⟩, -⟩ := aux_sym_5928.existsUnique_continuousMap_lifts ⟨_, hγ⟩ (a₀ := ⟨w₀, hw₀⟩)
    (e₀ := r w₀) rfl fun w =>
      ⟨r w, eq_of_complex_lem_284 (injective_of_complex_prod_lem (h_step_32423 w w.2)), rfl⟩
  refine ⟨fun w => if h : w ∈ Ω then F ⟨w, h⟩ else 0, ?_, fun w hw => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext w
    simp [Set.domRestrict]
  · have h_step_9403 : p (F ⟨w, hw⟩) = p (r w) := congrFun hF ⟨w, hw⟩
    obtain ⟨σ, hσ⟩ := Quotient.exact h_step_9403
    simp only [hw, ↓reduceDIte, ← hσ]
    rw [hr w]
    exact (Equiv.prod_comp σ⁻¹ fun i => X - C (r w i)).symm

theorem eq_of_complex_continuous_lem_2 {d : ℕ} {Ω : Set ℂ} (h_step_54887 : IsPreconnected Ω)
    {c F G : ℂ → Fin d → ℂ} (hF : ContinuousOn F Ω) (hG : ContinuousOn G Ω)
    (hsep : ∀ w ∈ Ω, (aux_decl_332 (c w)).Separable)
    (hFc : ∀ w ∈ Ω, aux_decl_332 (c w) = ∏ i, (X - C (F w i)))
    (h_step_32086 : ∀ w ∈ Ω, aux_decl_332 (c w) = ∏ i, (X - C (G w i))) :
    ∃ σ : Equiv.Perm (Fin d), ∀ w ∈ Ω, G w = F w ∘ σ := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact ⟨1, fun _ h => h.elim⟩
  have h_step_39653 : ∀ w ∈ Ω, (∏ i, (X - C (F w i))).Separable := fun w hw => hFc w hw ▸ hsep w hw
  have h_step_3546 : ∀ w ∈ Ω, ∃ σ : Equiv.Perm (Fin d), G w = F w ∘ σ := fun w hw =>
    eq_of_complex_prod_lem_4 (h_step_39653 w hw) ((hFc w hw).symm.trans (h_step_32086 w hw))
  let U : Equiv.Perm (Fin d) → Set ℂ := fun τ => {w | ∀ᶠ w' in 𝓝 w, w' ∈ Ω → G w' = F w' ∘ τ}
  have hUo : ∀ τ, IsOpen (U τ) := fun τ => isOpen_setOfPred_eventually_nhds
  have hcover : ∀ w ∈ Ω, ∃ τ, w ∈ U τ := by
    intro w hw
    obtain ⟨τ, hτ⟩ := h_step_3546 w hw
    refine ⟨τ, ?_⟩
    have hinj := injective_of_complex_prod_lem (h_step_39653 w hw)
    have h_step_54295 : ∀ τ' : Equiv.Perm (Fin d), τ' ≠ τ → ∀ᶠ w' in 𝓝[Ω] w, G w' ≠ F w' ∘ τ' := by
      intro τ' aux_sym_8036
      have hlim : Tendsto (fun w' => G w' - F w' ∘ τ') (𝓝[Ω] w) (𝓝 (G w - F w ∘ τ')) :=
        (hG w hw).sub
          (((continuous_pi fun i => continuous_apply (τ' i)).continuousAt).tendsto.comp (hF w hw))
      have h_step_10306 : G w - F w ∘ τ' ≠ 0 := by
        rw [sub_ne_zero, hτ]
        intro heq
        exact aux_sym_8036 (Equiv.ext fun i => hinj (congrFun heq i)).symm
      filter_upwards [hlim.eventually_ne h_step_10306] with w' hw' heq
      exact hw' (by rw [heq, sub_self])
    have aux_sym_3246 : ∀ᶠ w' in 𝓝[Ω] w, ∀ τ' : Equiv.Perm (Fin d), τ' ≠ τ → G w' ≠ F w' ∘ τ' :=
      Filter.eventually_all.2 fun τ' => by
        by_cases h : τ' = τ
        · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
        · filter_upwards [h_step_54295 τ' h] with w' hw' _ using hw'
    rw [eventually_nhdsWithin_iff] at aux_sym_3246
    filter_upwards [aux_sym_3246] with w' hw' h_step_444
    obtain ⟨τ', hτ'⟩ := h_step_3546 w' h_step_444
    by_cases h : τ' = τ
    · rw [hτ', h]
    · exact (hw' h_step_444 τ' h hτ').elim
  have huniq : ∀ w ∈ Ω, ∀ τ τ', w ∈ U τ → w ∈ U τ' → τ = τ' := by
    intro w hw τ τ' h h'
    have hinj := injective_of_complex_prod_lem (h_step_39653 w hw)
    exact Equiv.ext fun i => hinj (congrFun ((h.self_of_nhds hw).symm.trans (h'.self_of_nhds hw)) i)
  obtain ⟨τ₀, h_step_13602⟩ := hcover w₀ hw₀
  refine ⟨τ₀, fun w hw => ?_⟩
  have aux_sym_7472 : ∀ w ∈ Ω, w ∈ U τ₀ := by
    by_contra h_step_21078
    push Not at h_step_21078
    obtain ⟨w₁, hw₁, h_step_36508⟩ := h_step_21078
    obtain ⟨τ₁, hτ₁⟩ := hcover w₁ hw₁
    have aux_sym_8036 : τ₁ ≠ τ₀ := fun h => h_step_36508 (h ▸ hτ₁)
    have hsub : Ω ⊆ U τ₀ ∪ ⋃ τ ∈ {τ | τ ≠ τ₀}, U τ := by
      intro w hw
      obtain ⟨τ, hτ⟩ := hcover w hw
      by_cases h : τ = τ₀
      · exact Or.inl (h ▸ hτ)
      · exact Or.inr (mem_biUnion h hτ)
    obtain ⟨w, hw, h_step_49975, hwv⟩ := h_step_54887 (U τ₀) (⋃ τ ∈ {τ | τ ≠ τ₀}, U τ) (hUo τ₀)
      (isOpen_biUnion fun τ _ => hUo τ) hsub ⟨w₀, hw₀, h_step_13602⟩ ⟨w₁, hw₁, mem_biUnion aux_sym_8036 hτ₁⟩
    obtain ⟨τ, hτ, h_step_35803⟩ := mem_iUnion₂.mp hwv
    exact hτ (huniq w hw τ τ₀ h_step_35803 h_step_49975)
  exact (aux_sym_7472 w hw).self_of_nhds hw

end aux_sym_5167.aux_sym_7962.AuxNs5779.ConvexPolyNs
