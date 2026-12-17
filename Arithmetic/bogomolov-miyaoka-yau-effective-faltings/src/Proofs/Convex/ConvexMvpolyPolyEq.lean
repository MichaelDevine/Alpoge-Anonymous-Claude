import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology Metric Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs5779

private theorem card_eq_of_complex_nhds_lem {ι : Type} [Fintype ι] (S : Set (ℂ × ℂ)) (D : ι → Set ℂ)
    (g : ι → ℂ → ℂ × ℂ) (hD : ∀ i, IsConnected (D i)) (hg : ∀ i, ContinuousOn (g i) (D i))
    (hmaps : ∀ i, MapsTo (g i) (D i) S) (hsurj : ∀ z ∈ S, ∃ i, z ∈ g i '' D i)
    (hdisj : ∀ i j, ∀ z ∈ g i '' D i, z ∈ g j '' D j → i = j)
    (hopen : ∀ i, ∀ z ∈ g i '' D i, ∃ M ∈ 𝓝 z, S ∩ M ⊆ g i '' D i) :
    Nat.card (ConnectedComponents S) = Fintype.card ι := by
  classical
  set A : ι → Set S := fun i => Subtype.val ⁻¹' (g i '' D i) with hA
  have h_step_14164 : ∀ i, Subtype.val '' A i = g i '' D i := fun i => by
    rw [hA, Subtype.image_preimage_coe]
    exact inter_eq_right.2 ((hmaps i).image_subset)
  have h_step_1257 : ∀ i, IsPreconnected (A i) := fun i => by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, h_step_14164]
    exact (hD i).isPreconnected.image _ (hg i)
  have hAopen : ∀ i, IsOpen (A i) := fun i => by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨M, hM, aux_sym_3059⟩ := hopen i z hz
    rw [mem_nhds_subtype]
    exact ⟨M, hM, fun w hw => aux_sym_3059 ⟨w.2, hw⟩⟩
  have hcover : ∀ z : S, ∃ i, z ∈ A i := fun z => hsurj z z.2
  have h_step_47280 : ∀ i, IsClosed (A i) := fun i => by
    have hcompl : (A i)ᶜ = ⋃ j ∈ ({i}ᶜ : Set ι), A j := by
      ext z
      simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop]
      constructor
      · intro hz
        obtain ⟨j, hj⟩ := hcover z
        exact ⟨j, fun h => hz (h ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hz
        exact hji (hdisj j i z hj hz)
    rw [← isOpen_compl_iff, hcompl]
    exact isOpen_biUnion fun j _ => hAopen j
  have aux_sym_8036 : ∀ i, (A i).Nonempty := fun i => by
    obtain ⟨s, hs⟩ := (hD i).nonempty
    exact ⟨⟨g i s, hmaps i hs⟩, mem_image_of_mem _ hs⟩
  choose a ha using aux_sym_8036
  let φ : ι → ConnectedComponents S := fun i => ConnectedComponents.mk (a i)
  have hbij : Function.Bijective φ := by
    constructor
    · intro i j hij
      have hcc := ConnectedComponents.coe_eq_coe.1 hij
      have h1 : a j ∈ connectedComponent (a i) := hcc ▸ mem_connectedComponent
      exact hdisj i j _ ((IsClopen.connectedComponent_subset ⟨h_step_47280 i, hAopen i⟩ (ha i)) h1) (ha j)
    · intro c
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨i, hi⟩ := hcover z
      exact ⟨i, ConnectedComponents.coe_eq_coe.2
        (connectedComponent_eq ((h_step_1257 i).subset_connectedComponent (ha i) hi))⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card]

private theorem nhds_of_complex_lem_8 (hP : aux_decl_857) {k d : ℕ} (hk : 0 < k) (u : AuxNs1909 k d) {z : ℂ × ℂ}
    (hsep : (u.F z.1).Separable) (aux_sym_5102 : (u.F z.1).IsRoot z.2) :
    ∃ M ∈ 𝓝 z, ∀ w ∈ M, ∀ w' ∈ M, w.1 = w'.1 → (u.F w.1).IsRoot w.2 → (u.F w'.1).IsRoot w'.2 → w = w' := by
  obtain ⟨hcov, -, -⟩ := hP k d hk
  let E := {z : (AuxNs1909 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2}
  let z0 : E := ⟨((u, z.1), z.2), aux_sym_5102⟩
  obtain ⟨e, he, hfe⟩ := hcov.isLocalHomeomorphOn z0 hsep
  obtain ⟨V, hV, h_step_44576⟩ := isOpen_induced_iff.1 e.open_source
  let ι : ℂ × ℂ → (AuxNs1909 k d × ℂ) × ℂ := fun w => ((u, w.1), w.2)
  have hι : Continuous ι := by fun_prop
  have h_step_18726 : ι z ∈ V := by
    have : z0 ∈ Subtype.val ⁻¹' V := h_step_44576 ▸ he
    exact this
  refine ⟨ι ⁻¹' V, hι.continuousAt.preimage_mem_nhds (hV.mem_nhds h_step_18726), ?_⟩
  intro w hw w' hw' h1 hr hr'
  have hw0 : (⟨ι w, hr⟩ : E) ∈ e.source := by rw [← h_step_44576]; exact hw
  have h_step_27701 : (⟨ι w', hr'⟩ : E) ∈ e.source := by rw [← h_step_44576]; exact hw'
  have heq := e.injOn hw0 h_step_27701 (by rw [← hfe]; simp [ι, h1])
  exact Prod.ext h1 (congrArg (fun x : E => x.1.2) heq)

private theorem aux_lem_30281 {e : ℕ} {ρ : ℝ} (he : 0 < e) (hρ : 0 < ρ) : IsConnected (complexNormDef_42 e ρ) := by
  have h_step_10179 : complexNormDef_42 e ρ = Complex.exp '' {z : ℂ | z.re < Real.log ρ / e} := by
    ext s
    constructor
    · rintro ⟨hs, h_step_3054⟩
      refine ⟨Complex.log s, ?_, Complex.exp_log hs⟩
      have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs
      show (Complex.log s).re < _
      rw [Complex.log_re]
      rw [lt_div_iff₀ (by exact_mod_cast he), mul_comm, ← Real.log_pow]
      exact Real.log_lt_log (pow_pos hpos e) h_step_3054
    · rintro ⟨z, hz, rfl⟩
      refine ⟨Complex.exp_ne_zero z, ?_⟩
      rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.lt_log_iff_exp_lt hρ]
      have := (lt_div_iff₀ (by exact_mod_cast he : (0 : ℝ) < e)).1 hz
      linarith
  rw [h_step_10179]
  exact ((convex_halfSpace_re_lt _).isConnected ⟨((Real.log ρ / e - 1 : ℝ) : ℂ), by simp⟩).image _
    Complex.continuous_exp.continuousOn

private theorem aux_lem_8349 (e : ℕ) (ρ : ℝ) : IsOpen (complexNormDef_42 e ρ) := by
  show IsOpen ({s : ℂ | s ≠ 0} ∩ {s : ℂ | ‖s‖ ^ e < ρ})
  exact isOpen_ne.inter (isOpen_lt (by fun_prop) continuous_const)

private theorem nhds_le_of_complex_lem (b : ℂ) {e : ℕ} {s : ℂ} (he : 0 < e) (hs : s ≠ 0) :
    𝓝 (b + s ^ e) ≤ map (fun t => b + t ^ e) (𝓝 s) := by
  have h := (hasStrictDerivAt_pow e s).const_add b
  exact (h.map_nhds_eq (mul_ne_zero (Nat.cast_ne_zero.2 he.ne') (pow_ne_zero _ hs))).ge

private theorem dist_mem_of_complex_lem_8 (b : ℂ) {e : ℕ} {ρ : ℝ} {s : ℂ} (hs : s ∈ complexNormDef_42 e ρ) : b + s ^ e ∈ ball b ρ \ {b} := by
  refine ⟨?_, fun h => pow_ne_zero e hs.1 ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_pow]
    exact hs.2
  · simpa using h

private theorem dist_card_eq_of_complex_lem_2 (hP : aux_decl_857) {k d : ℕ} (hk : 0 < k) (u : AuxNs1909 k d) (b : ℂ) {ρ : ℝ}
    {ι : Type} [Fintype ι] (e : ι → ℕ) (Y : ι → ℂ → ℂ) (he : ∀ i, 0 < e i) (hρ : 0 < ρ)
    (hsep : ∀ T ∈ ball b ρ \ {b}, (u.F T).Separable) (hY : ∀ i, ContinuousOn (Y i) (complexNormDef_42 (e i) ρ))
    (aux_sym_5102 : ∀ i, ∀ s ∈ complexNormDef_42 (e i) ρ, (u.F (b + s ^ e i)).IsRoot (Y i s))
    (hsurj : ∀ T ∈ ball b ρ \ {b}, ∀ y, (u.F T).IsRoot y →
      ∃ i, ∃ s ∈ complexNormDef_42 (e i) ρ, b + s ^ e i = T ∧ Y i s = y)
    (hinj : ∀ i j, ∀ s ∈ complexNormDef_42 (e i) ρ, ∀ t ∈ complexNormDef_42 (e j) ρ, b + s ^ e i = b + t ^ e j → Y i s = Y j t →
      i = j) :
    Nat.card (ConnectedComponents (u.aux_sym_5632 (ball b ρ \ {b}))) = Fintype.card ι := by
  have hT : ∀ i, ∀ s ∈ complexNormDef_42 (e i) ρ, b + s ^ e i ∈ ball b ρ \ {b} := fun i s hs => dist_mem_of_complex_lem_8 b hs
  let g : ι → ℂ → ℂ × ℂ := fun i s => (b + s ^ e i, Y i s)
  have hmaps : ∀ i, MapsTo (g i) (complexNormDef_42 (e i) ρ) (u.aux_sym_5632 (ball b ρ \ {b})) := fun i s hs =>
    ⟨hT i s hs, hsep _ (hT i s hs), aux_sym_5102 i s hs⟩
  refine card_eq_of_complex_nhds_lem _ (fun i => complexNormDef_42 (e i) ρ) g
    (fun i => aux_lem_30281 (he i) hρ)
    (fun i => (continuousOn_const.add (continuous_pow _).continuousOn).prodMk (hY i)) hmaps ?_ ?_ ?_
  · rintro ⟨T, y⟩ ⟨h_step_44532, -, hy⟩
    obtain ⟨i, s, hs, rfl, rfl⟩ := hsurj T h_step_44532 y hy
    exact ⟨i, s, hs, rfl⟩
  · rintro i j z ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    exact (hinj j i t ht s hs (congrArg Prod.fst hst) (congrArg Prod.snd hst)).symm
  · rintro i z ⟨s, hs, rfl⟩
    obtain ⟨-, h_step_3205, h_step_1347⟩ := hmaps i hs
    obtain ⟨M0, aux_sym_7333, h_step_12224⟩ := nhds_of_complex_lem_8 hP hk u h_step_3205 h_step_1347
    have aux_sym_8786 : ContinuousAt (g i) s :=
      ((continuousOn_const.add (continuous_pow _).continuousOn).prodMk (hY i)).continuousAt
        ((aux_lem_8349 _ _).mem_nhds hs)
    have hW : complexNormDef_42 (e i) ρ ∩ g i ⁻¹' M0 ∈ 𝓝 s :=
      inter_mem ((aux_lem_8349 _ _).mem_nhds hs) (aux_sym_8786.preimage_mem_nhds aux_sym_7333)
    have h_step_28984 : (fun t => b + t ^ e i) '' (complexNormDef_42 (e i) ρ ∩ g i ⁻¹' M0) ∈ 𝓝 (b + s ^ e i) :=
      nhds_le_of_complex_lem b (he i) hs.1 (image_mem_map hW)
    refine ⟨M0 ∩ Prod.fst ⁻¹' ((fun t => b + t ^ e i) '' (complexNormDef_42 (e i) ρ ∩ g i ⁻¹' M0)),
      inter_mem aux_sym_7333 (continuous_fst.continuousAt.preimage_mem_nhds h_step_28984), ?_⟩
    rintro w ⟨⟨-, -, hw⟩, h_step_43837, ⟨t, ⟨ht, h_step_14942⟩, hwt⟩⟩
    refine ⟨t, ht, (h_step_12224 _ h_step_14942 w h_step_43837 hwt (hmaps i ht).2.2 hw)⟩

theorem aux_lem_26159 : auxDef_392 := by
  intro hL hP k d u X _ C f l β e σ r hk hC hE hf hbij b
  have hr : 0 < r := hE.1
  obtain ⟨hmonic, hfin, -, -, -⟩ := (hP k d hk).2.2 u
  have h_step_23817 : ∀ x T, x ∈ C.Ω → C.p x 0 = T → x ∈ C.aux_sym_124 (fun _ => T) := fun x T hx hT =>
    ⟨hx, funext fun j => by rw [Fin.fin_one_eq_zero j]; exact hT⟩
  have h_step_31232 : ∀ T y, (u.F T).IsRoot y ↔ y ∈ (u.F T).rootSet ℂ := fun T y => by
    simp [mem_rootSet, (hmonic T).1.ne_zero, IsRoot.def]
  have h_step_21078 : ({T | ¬(u.F T).Separable} ∪ {T | ¬BijOn f (C.aux_sym_124 fun _ => T) ((u.F T).rootSet ℂ)}).Finite :=
    hfin.union (Filter.eventually_cofinite.1 hbij)
  have aux_sym_5944 : ({c | MvPolynomial.eval (fun _ => c) C.Δ = 0} ∩ ball b r).Subsingleton := by
    rintro c ⟨hc, hcb⟩ c' ⟨hc', h_step_14911⟩
    by_contra aux_sym_8036
    have h2 := (hE.2.1 c hc).2 c' hc' (fun h => aux_sym_8036 h.symm)
    rw [mem_ball, dist_eq_norm] at hcb h_step_14911
    have h3 : ‖c' - c‖ ≤ ‖c' - b‖ + ‖c - b‖ := by
      rw [show c' - c = (c' - b) - (c - b) by ring]
      exact norm_sub_le _ _
    linarith
  set K := (({T | ¬(u.F T).Separable} ∪ {T | ¬BijOn f (C.aux_sym_124 fun _ => T) ((u.F T).rootSet ℂ)}) ∪
    ({c | MvPolynomial.eval (fun _ => c) C.Δ = 0} ∩ ball b r)) \ {b}
  have hKf : K.Finite := Set.Finite.subset (h_step_21078.union aux_sym_5944.finite) sdiff_subset
  obtain ⟨ε, hε, h_step_1064⟩ := Metric.isOpen_iff.1 hKf.isClosed.isOpen_compl b (fun h => h.2 rfl)
  have h_step_4685 : 0 < min ε r := lt_min hε hr
  have h_step_52168 : ∀ T ∈ ball b (min ε r) \ {b}, (u.F T).Separable ∧
      BijOn f (C.aux_sym_124 fun _ => T) ((u.F T).rootSet ℂ) ∧ MvPolynomial.eval (fun _ => T) C.Δ ≠ 0 := by
    rintro T ⟨h_step_44532, h_step_9666⟩
    have hTK : T ∉ K := h_step_1064 (ball_subset_ball (min_le_left _ _) h_step_44532)
    have h_step_19766 : T ∈ ball b r := ball_subset_ball (min_le_right _ _) h_step_44532
    refine ⟨?_, ?_, ?_⟩
    · by_contra h
      exact hTK ⟨Or.inl (Or.inl h), h_step_9666⟩
    · by_contra h
      exact hTK ⟨Or.inl (Or.inr h), h_step_9666⟩
    · intro h
      exact hTK ⟨Or.inr ⟨h, h_step_19766⟩, h_step_9666⟩
  unfold AuxNs1909.complexEventuallyNhdsDef_29
  split_ifs with hb
  · filter_upwards [Ioo_mem_nhdsGT h_step_4685] with r' hr'
    have h_step_7474 : r' < r := lt_of_lt_of_le hr'.2 (min_le_right _ _)
    have hsub : ∀ T ∈ ball b r' \ {b}, T ∈ ball b (min ε r) \ {b} := fun T hT =>
      ⟨ball_subset_ball hr'.2.le hT.1, hT.2⟩
    have hdisc : ∀ i : Fin l, complexNormDef_42 (e i) r' ⊆ complexNormDef_42 (e i) r := fun i s hs => ⟨hs.1, hs.2.trans h_step_7474⟩
    have aux_sym_9899 : ∀ i : Fin l, β i = some b → ∀ s ∈ complexNormDef_42 (e i) r,
        σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = b + s ^ e i := fun i hi s hs => by
      have h := (hE.2.2.1 i).2.2.2 s hs
      rw [hi] at h
      exact h
    rw [← Fintype.card_subtype]
    refine dist_card_eq_of_complex_lem_2 hP hk u b (ι := {i // β i = some b}) (fun i => e i.1)
      (fun i s => f (σ i.1 s)) (fun i => (hE.2.2.1 i.1).1) hr'.1 (fun T hT => (h_step_52168 T (hsub T hT)).1)
      ?_ ?_ ?_ ?_
    · intro i
      exact hf.comp ((hE.2.2.1 i.1).2.2.1.mono (hdisc i.1))
        (fun s hs => ((hE.2.2.1 i.1).2.2.2 s (hdisc i.1 hs)).1)
    · rintro ⟨i, hi⟩ s hs
      obtain ⟨hx, hpx⟩ := aux_sym_9899 i hi s (hdisc i hs)
      exact (h_step_31232 _ _).2 ((h_step_52168 _ (hsub _ (dist_mem_of_complex_lem_8 b hs))).2.1.mapsTo (h_step_23817 _ _ hx hpx))
    · intro T hT y hy
      obtain ⟨x, hx, rfl⟩ := (h_step_52168 T (hsub T hT)).2.1.surjOn ((h_step_31232 _ _).1 hy)
      have hpx : C.p x 0 = T := by rw [show C.p x = fun _ => T from hx.2]
      have h_step_19766 : ‖T - b‖ < r := by rw [← dist_eq_norm]; exact lt_trans hT.1 h_step_7474
      obtain ⟨⟨i, s⟩, ⟨hs, hσ⟩, -⟩ := hE.2.2.2 x hx.1 (Or.inr ⟨b, hb, by rw [hpx]; exact h_step_19766⟩)
      have hpi := ((hE.2.2.1 i).2.2.2 s hs).2
      rw [hσ, hpx] at hpi
      have hβ : β i = some b := by
        cases aux_sym_6026 : β i with
        | none =>
          exfalso
          rw [aux_sym_6026] at hpi
          simp only [complexOptionDef_17, Option.elim] at hpi
          have hsn : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
          have h1 : r⁻¹ < ‖T‖ := by
            rw [hpi, norm_inv, norm_pow]
            exact (inv_lt_inv₀ hr hsn).2 hs.2
          have h2 := (hE.2.1 b hb).1
          have h3 : ‖T‖ ≤ ‖b‖ + ‖T - b‖ := by
            calc ‖T‖ = ‖b + (T - b)‖ := by rw [add_sub_cancel]
              _ ≤ _ := norm_add_le _ _
          linarith
        | some b' =>
          by_contra aux_sym_8036
          have h_step_26792 : b' ≠ b := fun h => aux_sym_8036 (h ▸ rfl)
          have h2 := (hE.2.1 b hb).2 b' ((hE.2.2.1 i).2.1 b' aux_sym_6026) h_step_26792
          rw [aux_sym_6026] at hpi
          simp only [complexOptionDef_17, Option.elim] at hpi
          have h3 : ‖T - b'‖ < r := by
            rw [hpi, add_sub_cancel_left, norm_pow]
            exact hs.2
          have h4 : ‖b' - b‖ ≤ ‖T - b‖ + ‖T - b'‖ := by
            rw [show b' - b = (T - b) - (T - b') by ring]
            exact norm_sub_le _ _
          linarith
      rw [hβ] at hpi
      simp only [complexOptionDef_17, Option.elim] at hpi
      refine ⟨⟨i, hβ⟩, s, ⟨hs.1, ?_⟩, hpi.symm, by simp [hσ]⟩
      have h := hT.1
      rw [mem_ball, dist_eq_norm, hpi, add_sub_cancel_left, norm_pow] at h
      exact h
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ s hs t ht hst h_step_28911
      obtain ⟨hx, hpx⟩ := aux_sym_9899 i hi s (hdisc i hs)
      obtain ⟨hx', h_step_1773⟩ := aux_sym_9899 j hj t (hdisc j ht)
      have hT := dist_mem_of_complex_lem_8 b hs
      have hxx := (h_step_52168 _ (hsub _ hT)).2.1.injOn (h_step_23817 _ _ hx hpx) (h_step_23817 _ _ hx' (h_step_1773.trans hst.symm)) h_step_28911
      have h_step_19766 : ‖C.p (σ i s) 0 - b‖ < r := by
        rw [hpx, add_sub_cancel_left, norm_pow]
        exact hs.2.trans h_step_7474
      obtain ⟨z, -, huniq⟩ := hE.2.2.2 (σ i s) hx (Or.inr ⟨b, hb, h_step_19766⟩)
      have h1 := huniq (i, s) ⟨hdisc i hs, rfl⟩
      have h2 := huniq (j, t) ⟨hdisc j ht, hxx.symm⟩
      exact Subtype.ext (congrArg Prod.fst (h2.trans h1.symm)).symm
  · obtain ⟨-, -, h_step_19393, -⟩ := hL.aux_sym_8886 1 X C hC
    set O : Set (Fin 1 → ℂ) := (fun ξ => ξ 0) ⁻¹' ball b (min ε r)
    have h_step_23690 : IsOpen O := isOpen_ball.preimage (continuous_apply 0)
    have h_step_45315 : Convex ℝ O := (convex_ball b (min ε r)).is_linear_preimage
      (f := fun ξ : Fin 1 → ℂ => ξ 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    have h_step_27492 : ∀ ξ ∈ O, MvPolynomial.eval ξ C.Δ ≠ 0 := by
      intro ξ hξ
      rw [show ξ = fun _ => ξ 0 from funext fun j => by rw [Fin.fin_one_eq_zero j]]
      by_cases h : ξ 0 = b
      · rw [h]
        exact hb
      · exact (h_step_52168 _ ⟨hξ, h⟩).2.2
    obtain ⟨τ, hτ, h_step_42421⟩ := h_step_19393 O h_step_23690 h_step_45315 h_step_27492
    have aux_sym_4786 : b + ((min ε r / 2 : ℝ) : ℂ) ∈ ball b (min ε r) \ {b} := by
      refine ⟨?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      · rw [mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero] at h
        linarith
    have aux_sym_8921 : C.aux_sym_377 = k := by
      have hcomp := (h_step_52168 _ aux_sym_4786).2.1.comp (h_step_42421 _ (show (fun _ : Fin 1 => _) ∈ O from aux_sym_4786.1))
      have h := Nat.card_congr (Set.BijOn.equiv _ hcomp)
      rw [Nat.card_univ, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card] at h
      rw [h, card_rootSet_eq_natDegree (h_step_52168 _ aux_sym_4786).1 (IsAlgClosed.splits _), (hmonic _).2]
    filter_upwards [Ioo_mem_nhdsGT h_step_4685] with r' hr'
    have hsub : ∀ T ∈ ball b r' \ {b}, T ∈ ball b (min ε r) \ {b} := fun T hT =>
      ⟨ball_subset_ball hr'.2.le hT.1, hT.2⟩
    have h_step_28739 : ∀ s ∈ complexNormDef_42 1 r', (fun _ : Fin 1 => b + s ^ 1) ∈ O := fun s hs =>
      (hsub _ (dist_mem_of_complex_lem_8 b hs)).1
    refine (dist_card_eq_of_complex_lem_2 hP hk u b (fun _ => 1) (fun i s => f (τ i fun _ => b + s ^ 1))
      (fun _ => one_pos) hr'.1 (fun T hT => (h_step_52168 T (hsub T hT)).1) ?_ ?_ ?_ ?_).trans
      (by rw [Fintype.card_fin, aux_sym_8921])
    · intro i
      exact hf.comp ((hτ i).2.1.comp (by fun_prop : Continuous fun s : ℂ => fun _ : Fin 1 => b + s ^ 1).continuousOn
        h_step_28739) (fun s hs => ((hτ i).2.2 _ (h_step_28739 s hs)).1)
    · intro i s hs
      obtain ⟨hx, hpx⟩ := (hτ i).2.2 _ (h_step_28739 s hs)
      exact (h_step_31232 _ _).2 ((h_step_52168 _ (hsub _ (dist_mem_of_complex_lem_8 b hs))).2.1.mapsTo ⟨hx, hpx⟩)
    · intro T hT y hy
      obtain ⟨x, hx, rfl⟩ := (h_step_52168 T (hsub T hT)).2.1.surjOn ((h_step_31232 _ _).1 hy)
      obtain ⟨i, -, rfl⟩ := (h_step_42421 _ (show (fun _ : Fin 1 => T) ∈ O from (hsub T hT).1)).surjOn hx
      have hs : T - b ∈ complexNormDef_42 1 r' := ⟨sub_ne_zero.2 hT.2, by rw [pow_one, ← dist_eq_norm]; exact hT.1⟩
      refine ⟨i, T - b, hs, by ring, ?_⟩
      show f (τ i fun _ => b + (T - b) ^ 1) = f (τ i fun _ => T)
      rw [pow_one, add_sub_cancel]
    · intro i j s hs t ht hst h_step_28911
      have hξ := h_step_28739 s hs
      have aux_sym_1270 : (fun _ : Fin 1 => b + t ^ 1) = fun _ => b + s ^ 1 := funext fun _ => hst.symm
      change f (τ i fun _ => b + s ^ 1) = f (τ j fun _ => b + t ^ 1) at h_step_28911
      rw [aux_sym_1270] at h_step_28911
      obtain ⟨hx, hpx⟩ := (hτ i).2.2 _ hξ
      obtain ⟨hx', h_step_1773⟩ := (hτ j).2.2 _ hξ
      have hxx := (h_step_52168 _ (hsub _ (dist_mem_of_complex_lem_8 b hs))).2.1.injOn ⟨hx, hpx⟩ ⟨hx', h_step_1773⟩ h_step_28911
      exact (h_step_42421 _ hξ).injOn (mem_univ i) (mem_univ j) hxx

end aux_sym_5167.aux_sym_7962.AuxNs5779
