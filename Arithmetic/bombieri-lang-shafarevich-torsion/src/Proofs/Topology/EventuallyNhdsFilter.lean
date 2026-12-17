import Proofs.Measure.MeasurableMeasureIntegral20

noncomputable section
open Filter Topology
open scoped ContDiff
namespace aux_sym_7646.aux_sym_8701

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma aux_sym_8961.aux_sym_229 {K : Set E} (hK : IsClosed K) {g : E → F} (h1 : ∀ y ∈ K, ContDiffAt ℝ ∞ g y) (h0 : ∀ y ∉ K, g y = 0) :
    ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun y => by
  by_cases h : y ∈ K
  · exact h1 y h
  · exact contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem (hK.isOpen_compl.mem_nhds h) h0)

lemma aux_sym_8961.aux_sym_9169 [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) : ∃ (K' : Set E) (φ : E → ℝ),
    IsCompact K' ∧ K' ⊆ U ∧ ContDiff ℝ ∞ φ ∧ (∀ y ∉ K', φ y = 0) ∧ ∀ y ∈ K, φ y = 1 := by
  have := FiniteDimensional.proper_real E
  obtain ⟨L, h1, h2, h3⟩ := exists_compact_between hK hU h
  obtain ⟨a, a1, a2, a3⟩ := (isOpen_interior (s := L)).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := hK.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have ha : ∀ y, a y = 0 ↔ y ∉ interior L := fun y => by rw [← a1, Function.mem_support, not_not]
  have hb : ∀ y, b y = 0 ↔ y ∈ K := fun y => by rw [← Set.notMem_compl_iff, ← aux_sym_8407, Function.mem_support, not_not]
  refine ⟨L, fun y => a y / (a y + b y), h1, h3, a2.div (a2.add aux_sym_6691) fun y e => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (a3 ⟨y, rfl⟩).1 (aux_sym_5404 ⟨y, rfl⟩).1).1 e
    exact (ha y).1 e1 (h2 ((hb y).1 e2))
  · simp only [(ha y).2 fun h => hy (interior_subset h), zero_div]
  · simp only [(hb y).2 hy, add_zero]
    exact div_self fun e => (ha y).1 e (h2 hy)

lemma aux_sym_8961.aux_decl_365 [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (c : M → OpenPartialHomeomorph M E) (U : M → Set E) (h1 : ∀ x, x ∈ (c x).source) (h2 : ∀ x, U x ∈ 𝓝 (c x x))
    (h3 : ∀ x x', ∀ z ∈ (c x).source ∩ (c x').source, ContDiffAt ℝ ∞ (c x' ∘ (c x).symm) (c x z)) :
    ∃ (m : ℕ) (x : Fin m → M) (K : Fin m → Set E) (χ : Fin m → E → ℝ), (∀ l, K l ⊆ (c (x l)).target ∧ K l ⊆ U (x l) ∧
      IsCompact (K l) ∧ ContDiff ℝ ∞ (χ l) ∧ ∀ y ∉ K l, χ l y = 0) ∧
        ∀ z, ∑ l, (c (x l)).source.indicator (fun z => χ l (c (x l) z) ^ 2) z = 1 := by
  choose K φ aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 aux_sym_4183 using fun x => aux_sym_8961.aux_sym_9169 (isCompact_singleton (x := c x x))
    ((c x).open_target.inter (isOpen_interior (s := U x)))
    (Set.singleton_subset_iff.2 ⟨(c x).map_source (h1 x), mem_interior_iff_mem_nhds.2 (h2 x)⟩)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => {z | z ∈ (c x).source ∧ φ x (c x z) ≠ 0}) fun x =>
    Eventually.and ((c x).open_source.mem_nhds (h1 x)) (((aux_sym_3657 x).continuous.continuousAt.comp
      ((c x).continuousAt (h1 x))).eventually_ne ((aux_sym_4183 x _ rfl).trans_ne one_ne_zero))
  obtain ⟨m, x, hx⟩ : ∃ (m : ℕ) (x : Fin m → M), ∀ z, ∃ l, z ∈ (c (x l)).source ∧ φ (x l) (c (x l) z) ≠ 0 := by
    refine ⟨t.card, fun l => t.equivFin.symm l, fun z => ?_⟩
    obtain ⟨a, ha, h⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ z))
    exact ⟨t.equivFin ⟨a, ha⟩, by
      simp only [Equiv.symm_apply_apply]
      exact h⟩
  obtain ⟨S, hS⟩ : ∃ S : M → ℝ, ∀ z, S z = ∑ l, (c (x l)).source.indicator (fun z => φ (x l) (c (x l) z) ^ 2) z := ⟨_, fun _ => rfl⟩
  have hp : ∀ z, 0 < S z := fun z => by
    obtain ⟨l, h4, h5⟩ := hx z
    rw [hS]
    exact Finset.sum_pos' (fun l _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
      ⟨l, Finset.mem_univ l, by rw [Set.indicator_of_mem h4]; positivity⟩
  have hd : ∀ a, ∀ y ∈ (c a).target, ContDiffAt ℝ ∞ (fun y => S ((c a).symm y)) y := fun a y hy => by
    simp only [hS]
    refine ContDiffAt.sum fun l _ => ?_
    have hc := (c a).continuousAt_symm hy
    by_cases h : (c a).symm y ∈ (c (x l)).source
    · have h4 := h3 a (x l) _ ⟨(c a).map_target hy, h⟩
      rw [(c a).right_inv hy] at h4
      refine (((aux_sym_3657 (x l)).contDiffAt.comp y h4).pow 2).congr_of_eventuallyEq ?_
      filter_upwards [hc.eventually_mem ((c (x l)).open_source.mem_nhds h)] with y' hy'
      exact Set.indicator_of_mem hy' _
    · have h4 := ((aux_sym_5336 (x l)).image_of_continuousOn ((c (x l)).continuousOn_symm.mono fun y hy => (aux_sym_5555 _ hy).1)).isClosed
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hc.eventually_mem (h4.isOpen_compl.mem_nhds fun ⟨w, h5, aux_sym_10106⟩ =>
        h (aux_sym_10106 ▸ (c (x l)).map_target (aux_sym_5555 _ h5).1))] with y' hy'
      exact Set.indicator_apply_eq_zero.2 fun h5 => by
        rw [aux_sym_9236 _ _ fun aux_sym_10106 => hy' ⟨_, aux_sym_10106, (c (x l)).left_inv h5⟩, zero_pow two_ne_zero]
  refine ⟨m, x, fun l => K (x l), fun l y => φ (x l) y / √(S ((c (x l)).symm y)), fun l => ?_, fun z => ?_⟩
  · have h0 : ∀ y ∉ K (x l), φ (x l) y / √(S ((c (x l)).symm y)) = 0 := fun y hy => by rw [aux_sym_9236 _ y hy, zero_div]
    exact ⟨fun y hy => (aux_sym_5555 _ hy).1, fun y hy => interior_subset (aux_sym_5555 _ hy).2, aux_sym_5336 _, aux_sym_8961.aux_sym_229 (aux_sym_5336 _).isClosed (fun y hy =>
      (aux_sym_3657 _).contDiffAt.div ((hd _ y (aux_sym_5555 _ hy).1).sqrt (hp _).ne') (Real.sqrt_pos.2 (hp _)).ne') h0, h0⟩
  · rw [← div_self (hp z).ne']
    nth_rw 1 [hS z]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : z ∈ (c (x l)).source
    · simp only [Set.indicator_of_mem h, (c (x l)).left_inv h, div_pow, Real.sq_sqrt (hp z).le]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_div]

lemma aux_sym_8961.aux_sym_8406 {F' F'' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
    {K U : Set E} {f : E → F} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (β : F' →L[ℝ] F →L[ℝ] F'') {χ : E → F'} (h1 : ContDiff ℝ ∞ χ) (h0 : ∀ y ∉ K, χ y = 0) :
    ContDiff ℝ ∞ (fun y => β (χ y) (f y)) ∧ ∀ y ∉ K, β (χ y) (f y) = 0 := by
  have h2 : ∀ y ∉ K, β (χ y) (f y) = 0 := fun y hy => by rw [h0 y hy, map_zero]; rfl
  exact ⟨aux_sym_8961.aux_sym_229 hK.isClosed (fun y hy => (β.contDiff.comp h1).contDiffAt.clm_apply (hf.contDiffAt (hU.mem_nhds (h hy)))) h2, h2⟩
end

theorem aux_lem_20827 : AuxStruct51 → auxDef_5440 → nhdsCompactNormDef := by
  refine fun _ hC => ⟨fun n Z c U h => ?_, fun n F _ _ K U f hK hU h hf => ⟨?_, fun F' F'' _ _ _ _ β χ hχ =>
    ⟨hK, aux_sym_8961.aux_sym_8406 hK hU h hf β hχ.2.1 hχ.2.2⟩⟩⟩
  · obtain ⟨m, x, K, χ, h1, h2⟩ := aux_sym_8961.aux_decl_365 c U (fun x => (h x).2.1) (fun x => (h x).2.2) fun x x' z hz =>
      ((hC n Z).2.2.2.1 _ _ ((hC n Z).1 _ (h x).1).1 ((hC n Z).1 _ (h x').1).1 z hz).1
    exact ⟨m, x, K, χ, ⟨fun l => (h _).1, fun l => (h1 l).1, fun l => (h1 l).2.2, h2⟩, fun l => (h1 l).2.1⟩
  · obtain ⟨K', φ, h1, h2, h3, h4, h5⟩ := aux_sym_8961.aux_sym_9169 hK hU h
    exact ⟨K', fun y => φ y • f y, ⟨h1, aux_sym_8961.aux_sym_8406 h1 hU h2 hf (ContinuousLinearMap.lsmul ℝ ℝ) h3 h4⟩,
      fun y hy => by simp only [h5 y hy, one_smul]⟩

end aux_sym_7646.aux_sym_8701
