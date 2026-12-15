import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology Polynomial

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140.CombinatoricsGraphNs116

attribute [local instance] arrowAction

private lemma inj_prop_of_separable_prod_lem {d : ℕ} {y : Fin d → ℂ}
    (hsep : (∏ i, (X - C (y i))).Separable) : Function.Injective y := by
  have hroots : (∏ i, (X - C (y i))).roots = Finset.univ.val.map y := by
    rw [Finset.prod_eq_multiset_prod,
      show (fun i => X - C (y i)) = (fun a : ℂ => X - C a) ∘ y from rfl, ← Multiset.map_map,
      roots_multiset_prod_X_sub_C]
  have hnd := nodup_roots hsep
  rw [hroots, Fin.univ_val_map, Multiset.coe_nodup] at hnd
  exact List.nodup_ofFn.mp hnd

private lemma combinatorics_graph_eq_of_prod_lem_10 {d : ℕ} {y z : Fin d → ℂ}
    (hsep : (∏ i, (X - C (y i))).Separable)
    (h : ∏ i, (X - C (y i)) = ∏ i, (X - C (z i))) : ∃ σ : Equiv.Perm (Fin d), z = y ∘ σ := by
  have hy := inj_prop_of_separable_prod_lem hsep
  have hz := inj_prop_of_separable_prod_lem (h ▸ hsep)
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

private lemma inj_prod_exists_lem {d : ℕ} (h_mem_hyp_1210 : IsAnalyticNatDegNormEventuallyPred) (b : Fin d → ℂ) :
    ∃ y : Fin d → ℂ, coeff_le_lem_2 b = ∏ i, (X - C (y i)) := by
  obtain ⟨h_step_hyp_18768, IsPolyCoeffNatDegLePred6, -⟩ := h_mem_hyp_1210 d b
  have h_step_hyp_47738 := (IsAlgClosed.splits (coeff_le_lem_2 b)).eq_prod_roots_of_monic h_step_hyp_18768
  have hcard : Multiset.card (coeff_le_lem_2 b).roots = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, IsPolyCoeffNatDegLePred6]
  obtain ⟨l, hl⟩ := Quot.exists_rep (coeff_le_lem_2 b).roots
  have hlen : l.length = d := by rw [← hcard, ← hl]; rfl
  subst hlen
  refine ⟨l.get, ?_⟩
  rw [Finset.prod_eq_multiset_prod,
    show (fun i => X - C (l.get i)) = (fun a : ℂ => X - C a) ∘ l.get from rfl, ← Multiset.map_map,
    Fin.univ_val_map, List.ofFn_get, h_step_hyp_47738]
  congr
  exact hl.symm

private theorem cont_prop_lem_100 (d : ℕ) :
    ContinuousConstSMul (Equiv.Perm (Fin d)) (Fin d → ℂ) :=
  ⟨fun _ => continuous_pi fun _ => continuous_apply _⟩

private theorem combinatorics_graph_prop_lem_316 (d : ℕ) :
    ProperlyDiscontinuousSMul (Equiv.Perm (Fin d)) (Fin d → ℂ) :=
  ⟨fun _ _ => Set.toFinite _⟩

attribute [local instance] cont_prop_lem_100 combinatorics_graph_prop_lem_316

private lemma combinatorics_graph_eq_of_inj_lem_12 {d : ℕ} {y : Fin d → ℂ} (hy : Function.Injective y) :
    MulAction.stabilizer (Equiv.Perm (Fin d)) y = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_
  rw [MulAction.mem_stabilizer_iff] at hσ
  have hinv : σ⁻¹ = 1 := Equiv.ext fun i => hy (congrFun hσ i)
  exact inv_eq_one.mp hinv

private lemma combinatorics_graph_mem_lem_278 {d : ℕ} (y : Fin d → ℂ) (σ : Equiv.Perm (Fin d)) :
    y ∘ σ ∈ MulAction.orbit (Equiv.Perm (Fin d)) y :=
  ⟨σ⁻¹, funext fun i => show y ((σ⁻¹)⁻¹ • i) = y (σ i) by rw [inv_inv]; rfl⟩

theorem cont_prod_mem_of_convex_lem (h_mem_hyp_1210 : IsAnalyticNatDegNormEventuallyPred) {d : ℕ} {Ω : Set ℂ} (h_step_hyp_61992 : Convex ℝ Ω)
    (h_step_hyp_28606 : IsOpen Ω) {c : ℂ → Fin d → ℂ} (hc : ContinuousOn c Ω)
    (hsep : ∀ w ∈ Ω, (coeff_le_lem_2 (c w)).Separable) :
    ∃ F : ℂ → Fin d → ℂ, ContinuousOn F Ω ∧ ∀ w ∈ Ω, coeff_le_lem_2 (c w) = ∏ i, (X - C (F w i)) := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · exact ⟨0, continuousOn_empty _, fun _ h => h.elim⟩
  choose r hr using fun w => inj_prod_exists_lem h_mem_hyp_1210 (c w)
  have h_mem_hyp_2516 : ∀ w ∈ Ω, (∏ i, (X - C (r w i))).Separable := fun w hw => hr w ▸ hsep w hw
  let p : (Fin d → ℂ) → Quotient (MulAction.orbitRel (Equiv.Perm (Fin d)) (Fin d → ℂ)) :=
    Quotient.mk _
  have hp : Continuous p := continuous_quotient_mk'
  have polynomial_rings_iff_lem_290 := isCoveringMapOn_quotientMk_of_properlyDiscontinuousSMul (G := Equiv.Perm (Fin d))
    (E := Fin d → ℂ)
  have : ContractibleSpace Ω := h_step_hyp_61992.contractibleSpace coeff_ne_zero_of_val_lem
  have : LocallyPathConnectedSpace Ω := h_step_hyp_28606.locallyPathConnectedSpace
  have hγ : Continuous fun w : Ω => p (r w) := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    intro U hU
    rw [Filter.mem_map]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hp.continuousAt.preimage_mem_nhds hU)
    have h_step_hyp_47996 := (h_mem_hyp_1210 d (c w)).2.2.2.2 (r w) (hr w) δ hδ
    have h_step_hyp_22396 : ContinuousAt (fun w' : Ω => c w') w :=
      (hc.continuousAt (h_step_hyp_28606.mem_nhds w.2)).comp continuous_subtype_val.continuousAt
    filter_upwards [h_step_hyp_22396.eventually h_step_hyp_47996] with w' ⟨y', hy', hdist⟩
    obtain ⟨σ, hσ⟩ := combinatorics_graph_eq_of_prod_lem_10 (h_mem_hyp_2516 w' w'.2) ((hr w').symm.trans hy')
    have hpy : p (r w') = p y' := by
      rw [hσ]; exact (Quotient.sound (combinatorics_graph_mem_lem_278 _ σ)).symm
    rw [Set.mem_preimage, hpy]
    exact hball (by rwa [Metric.mem_ball, dist_eq_norm])
  obtain ⟨w₀, hw₀⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨F, ⟨-, hF⟩, -⟩ := polynomial_rings_iff_lem_290.existsUnique_continuousMap_lifts ⟨_, hγ⟩ (a₀ := ⟨w₀, hw₀⟩)
    (e₀ := r w₀) rfl fun w =>
      ⟨r w, combinatorics_graph_eq_of_inj_lem_12 (inj_prop_of_separable_prod_lem (h_mem_hyp_2516 w w.2)), rfl⟩
  refine ⟨fun w => if h : w ∈ Ω then F ⟨w, h⟩ else 0, ?_, fun w hw => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext w
    simp [Set.domRestrict]
  · have h_step_hyp_10708 : p (F ⟨w, hw⟩) = p (r w) := congrFun hF ⟨w, hw⟩
    obtain ⟨σ, hσ⟩ := Quotient.exact h_step_hyp_10708
    simp only [hw, ↓reduceDIte, ← hσ]
    rw [hr w]
    exact (Equiv.prod_comp σ⁻¹ fun i => X - C (r w i)).symm

theorem combinatorics_graph_mem_of_cont_separable_lem {d : ℕ} {Ω : Set ℂ} (h_step_hyp_61992 : IsPreconnected Ω)
    {c F G : ℂ → Fin d → ℂ} (hF : ContinuousOn F Ω) (hG : ContinuousOn G Ω)
    (hsep : ∀ w ∈ Ω, (coeff_le_lem_2 (c w)).Separable)
    (hFc : ∀ w ∈ Ω, coeff_le_lem_2 (c w) = ∏ i, (X - C (F w i)))
    (h_cont_hyp_150 : ∀ w ∈ Ω, coeff_le_lem_2 (c w) = ∏ i, (X - C (G w i))) :
    ∃ σ : Equiv.Perm (Fin d), ∀ w ∈ Ω, G w = F w ∘ σ := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact ⟨1, fun _ h => h.elim⟩
  have h_eq_hyp_6914 : ∀ w ∈ Ω, (∏ i, (X - C (F w i))).Separable := fun w hw => hFc w hw ▸ hsep w hw
  have h_step_hyp_4030 : ∀ w ∈ Ω, ∃ σ : Equiv.Perm (Fin d), G w = F w ∘ σ := fun w hw =>
    combinatorics_graph_eq_of_prod_lem_10 (h_eq_hyp_6914 w hw) ((hFc w hw).symm.trans (h_cont_hyp_150 w hw))
  let U : Equiv.Perm (Fin d) → Set ℂ := fun τ => {w | ∀ᶠ w' in 𝓝 w, w' ∈ Ω → G w' = F w' ∘ τ}
  have hUo : ∀ τ, IsOpen (U τ) := fun τ => isOpen_setOfPred_eventually_nhds
  have hcover : ∀ w ∈ Ω, ∃ τ, w ∈ U τ := by
    intro w hw
    obtain ⟨τ, hτ⟩ := h_step_hyp_4030 w hw
    refine ⟨τ, ?_⟩
    have hinj := inj_prop_of_separable_prod_lem (h_eq_hyp_6914 w hw)
    have h_norm_le_hyp_172 : ∀ τ' : Equiv.Perm (Fin d), τ' ≠ τ → ∀ᶠ w' in 𝓝[Ω] w, G w' ≠ F w' ∘ τ' := by
      intro τ' coeff_ne_zero_of_val_lem
      have hlim : Tendsto (fun w' => G w' - F w' ∘ τ') (𝓝[Ω] w) (𝓝 (G w - F w ∘ τ')) :=
        (hG w hw).sub
          (((continuous_pi fun i => continuous_apply (τ' i)).continuousAt).tendsto.comp (hF w hw))
      have h_step_hyp_11710 : G w - F w ∘ τ' ≠ 0 := by
        rw [sub_ne_zero, hτ]
        intro heq
        exact coeff_ne_zero_of_val_lem (Equiv.ext fun i => hinj (congrFun heq i)).symm
      filter_upwards [hlim.eventually_ne h_step_hyp_11710] with w' hw' heq
      exact hw' (by rw [heq, sub_self])
    have core_arithmetic_eq_lem_7230 : ∀ᶠ w' in 𝓝[Ω] w, ∀ τ' : Equiv.Perm (Fin d), τ' ≠ τ → G w' ≠ F w' ∘ τ' :=
      Filter.eventually_all.2 fun τ' => by
        by_cases h : τ' = τ
        · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
        · filter_upwards [h_norm_le_hyp_172 τ' h] with w' hw' _ using hw'
    rw [eventually_nhdsWithin_iff] at core_arithmetic_eq_lem_7230
    filter_upwards [core_arithmetic_eq_lem_7230] with w' hw' h_step_hyp_556
    obtain ⟨τ', hτ'⟩ := h_step_hyp_4030 w' h_step_hyp_556
    by_cases h : τ' = τ
    · rw [hτ', h]
    · exact (hw' h_step_hyp_556 τ' h hτ').elim
  have huniq : ∀ w ∈ Ω, ∀ τ τ', w ∈ U τ → w ∈ U τ' → τ = τ' := by
    intro w hw τ τ' h h'
    have hinj := inj_prop_of_separable_prod_lem (h_eq_hyp_6914 w hw)
    exact Equiv.ext fun i => hinj (congrFun ((h.self_of_nhds hw).symm.trans (h'.self_of_nhds hw)) i)
  obtain ⟨τ₀, h_step_hyp_15398⟩ := hcover w₀ hw₀
  refine ⟨τ₀, fun w hw => ?_⟩
  have core_arithmetic_prop_lem_2620 : ∀ w ∈ Ω, w ∈ U τ₀ := by
    by_contra h_step_hyp_23802
    push Not at h_step_hyp_23802
    obtain ⟨w₁, hw₁, h_step_hyp_41362⟩ := h_step_hyp_23802
    obtain ⟨τ₁, hτ₁⟩ := hcover w₁ hw₁
    have coeff_ne_zero_of_val_lem : τ₁ ≠ τ₀ := fun h => h_step_hyp_41362 (h ▸ hτ₁)
    have hsub : Ω ⊆ U τ₀ ∪ ⋃ τ ∈ {τ | τ ≠ τ₀}, U τ := by
      intro w hw
      obtain ⟨τ, hτ⟩ := hcover w hw
      by_cases h : τ = τ₀
      · exact Or.inl (h ▸ hτ)
      · exact Or.inr (mem_biUnion h hτ)
    obtain ⟨w, hw, h_step_hyp_56472, hwv⟩ := h_step_hyp_61992 (U τ₀) (⋃ τ ∈ {τ | τ ≠ τ₀}, U τ) (hUo τ₀)
      (isOpen_biUnion fun τ _ => hUo τ) hsub ⟨w₀, hw₀, h_step_hyp_15398⟩ ⟨w₁, hw₁, mem_biUnion coeff_ne_zero_of_val_lem hτ₁⟩
    obtain ⟨τ, hτ, h_lt_hyp_1484⟩ := mem_iUnion₂.mp hwv
    exact hτ (huniq w hw τ τ₀ h_lt_hyp_1484 h_step_hyp_56472)
  exact (core_arithmetic_prop_lem_2620 w hw).self_of_nhds hw

end Arithmetic2.MilnorWood.LinearRecurrenceNs140.CombinatoricsGraphNs116
