module
public import Proofs.Topology.TendstoNhdsFilter28
public import Proofs.Measure.MeasureIntegrableIntegral61

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs1997
open aux_sym_1917 aux_sym_10343
set_option warn.classDefReducibility false

section AuxNs1889
variable {N N' : Type} [AuxClass N] [DecidableEq N] [AuxClass N'] [DecidableEq N'] {I : Finset N}
  {J : Finset N'} {x : aux_sym_1917 N} {A A' : auxDef_77 N' → auxDef_77 N}

def comapDef_3 (A : auxDef_77 N' → auxDef_77 N) (x : aux_sym_1917 N) : aux_sym_1917 N' := aux_sym_23 fun t => Setoid.comap A (x t)

omit [DecidableEq N] [DecidableEq N'] in
theorem aux_lem_427 (A : auxDef_77 N' → auxDef_77 N) : Monotone (Setoid.comap A : aux_sym_384 N → aux_sym_384 N') :=
  fun _ _ h _ _ hab => h hab

private theorem iff_of_finset_lem_29 {M : Type} [AuxClass M] {K : Finset M} {u v : auxDef_77 M} :
    aux_sym_3124 K u v ↔ (fun n : K => u n) = fun n : K => v n := Iff.rfl

omit [DecidableEq N] [DecidableEq N'] in
private theorem comap_eq_lem_26 (A : auxDef_77 N' → auxDef_77 N) : Setoid.comap A (⊤ : aux_sym_384 N) = ⊤ :=
  eq_top_iff.2 fun _ _ _ => trivial

omit [DecidableEq N] [DecidableEq N'] in
private theorem comap_eq_lem_35 {t : ℝ} (ht : 0 < t) : comapDef_3 A x t = Setoid.comap A (x t) :=
  aux_eq_lem_3446 _ ht

omit [DecidableEq N] in
theorem of_comap_lem_11 (h : x.AuxNs6217 I) (hA : aux_sym_3124 J ≤ Setoid.comap A (aux_sym_3124 I)) :
    (comapDef_3 A x).AuxNs423 ∧ (comapDef_3 A x).AuxNs6217 J :=
  aux_lem_12273 ((aux_lem_427 A).comp h.mono)
    ((h.finite.image _).subset (Set.range_comp (Setoid.comap A) x).le)
    (fun t => (h.left t).imp fun _ ⟨hε, hs⟩ =>
      ⟨hε, fun s hs' => congrArg (Setoid.comap A) (hs s hs')⟩)
    (h.high.imp fun _ ht => (congrArg _ ht).trans (comap_eq_lem_26 A))
    fun t ht => hA.trans (aux_lem_427 A (h.pos t ht))

theorem aux_eq_lem_10882 (I : Finset N) (b : (n : I) → Fin (AuxClass.size (n : N))) :
    (fun n : I => aux_sym_383 I b n) = b := by
  funext n
  simp [aux_sym_383]

theorem aux_iff_lem_939 {ω : auxDef_77 N} {b : (n : I) → Fin (AuxClass.size (n : N))} :
    aux_sym_3124 I ω (aux_sym_383 I b) ↔ (fun n : I => ω n) = b := by
  rw [iff_of_finset_lem_29, aux_eq_lem_10882]

theorem aux_lem_32711 (I : Finset N) (ω : auxDef_77 N) : aux_sym_3124 I ω (aux_sym_383 I fun n => ω n) :=
  aux_iff_lem_939.2 rfl

omit [DecidableEq N] in
theorem comap_eq_of_finset_lem_3 (J : Finset N') (A : auxDef_77 N' → auxDef_77 N) (Y : aux_sym_384 N) :
    aux_sym_6188 J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (aux_sym_383 J a)) :=
  (of_finset_lem_19 J _).trans (aux_eq_lem_11571 fun _ _ => by
    simp only [Quotient.eq]
    rfl)

omit [DecidableEq N] in
theorem comap_of_finset_lem (J : Finset N') (A A' : auxDef_77 N' → auxDef_77 N) (Y : aux_sym_384 N) :
    aux_sym_6188 J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - aux_sym_6188 J (Setoid.comap A' Y) =
      auxDef_8574 (fun a => Quotient.mk Y (A (aux_sym_383 J a))) fun a => Quotient.mk Y (A' (aux_sym_383 J a)) := by
  rw [comap_eq_of_finset_lem_3 J A' Y, of_finset_lem_19, auxDef_8574]
  congr 1
  exact aux_eq_lem_11571 fun _ _ => by
    simp only [Prod.ext_iff, Quotient.eq]
    rfl

theorem finset_comap_le_lem (I : Finset N) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : auxDef_77 N' → auxDef_77 N) (Y : aux_sym_384 N), Y.aux_sym_7508 I → finsetDef_295 J (fun ω => ¬ aux_sym_3124 I (A ω) (A' ω)) ≤ δ →
      aux_sym_10411 J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hF⟩ := finset_le_lem_23 (Fintype.card ((n : I) → Fin (AuxClass.size (n : N))))
    (pow_pos (half_pos hε) 2)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have key : ∀ B B' : auxDef_77 N' → auxDef_77 N, finsetDef_295 J (fun ω => ¬ aux_sym_3124 I (B ω) (B' ω)) ≤ δ →
      √(aux_sym_6188 J (Setoid.comap B Y ⊓ Setoid.comap B' Y) - aux_sym_6188 J (Setoid.comap B' Y)) ≤ ε / 2 := by
    intro B B' hB
    rw [comap_of_finset_lem, Real.sqrt_le_left (half_pos hε).le]
    exact (hF _ _ (Finset.univ.image fun b => Quotient.mk Y (aux_sym_383 I b))
      (Finset.card_image_le.trans_eq Finset.card_univ)
      (fun a => Finset.mem_image.2 ⟨fun n : I => B (aux_sym_383 J a) n, Finset.mem_univ _,
        (Quotient.sound (hY (aux_lem_32711 I _))).symm⟩)
      ((aux_le_lem_3747 fun _ h hf => h (Quotient.sound (hY hf))).trans hB))
  have h2 := key A' A ((aux_eq_lem_4678 fun _ => not_congr ⟨(aux_sym_3124 I).symm, (aux_sym_3124 I).symm⟩).trans_le hp)
  rw [inf_comm] at h2
  unfold aux_sym_10411
  linarith [key A A' hp]

theorem dist_le_lem_264 (m : AuxNs6375 N') (h : x.AuxNs6217 I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J : Finset N') (A A' : auxDef_77 N' → auxDef_77 N),
      aux_sym_3124 J ≤ Setoid.comap A (aux_sym_3124 I) → aux_sym_3124 J ≤ Setoid.comap A' (aux_sym_3124 I) →
      finsetDef_295 J (fun ω => ¬ aux_sym_3124 I (A ω) (A' ω)) ≤ δ →
      dist (m.F (comapDef_3 A x)) (m.F (comapDef_3 A' x)) ≤ ε := by
  obtain ⟨t₀, ht₀⟩ := h.high
  have hT : (0 : ℝ) < max t₀ 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, hg⟩ := finset_comap_le_lem (N' := N') I (div_pos hε hT)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  obtain ⟨c, o⟩ := of_comap_lem_11 h hA
  obtain ⟨c', o'⟩ := of_comap_lem_11 h hA'
  refine (dist_le_lem_3 m (T := max t₀ 1) (ε := ε / max t₀ 1) c c' o o' hT.le (fun t ht => ?_)
    fun t ht => ?_).trans_eq (by field_simp)
  · simp only [comap_eq_lem_35 (hT.trans ht), comap_eq_lem_26,
      top_unique (ht₀.symm.trans_le (h.mono ((le_max_left _ _).trans ht.le)))]
  · simp only [comap_eq_lem_35 ht]
    exact hg J A A' (x t) (h.pos t ht) hp

omit [DecidableEq N] [DecidableEq N'] in
theorem aux_eq_lem_15748 (A : auxDef_77 N' → auxDef_77 N) (g : Equiv.Perm (auxDef_77 N')) (x : aux_sym_1917 N) :
    (comapDef_3 A x).move g = comapDef_3 (A ∘ g.symm) x := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [aux_sym_1917.move, comapDef_3, aux_sym_23, ite_eq_left ht]
    exact eq_bot_iff.2 fun a b h => g.symm.injective h
  · simp only [aux_sym_1917.move, comapDef_3, aux_sym_23, ite_eq_right ht]
    rfl

theorem log_card_le_of_finset_lem_9 (J : Finset N') (A : auxDef_77 N' → auxDef_77 N) {Y : aux_sym_384 N} (hY : Y.aux_sym_7508 I) :
    aux_sym_6188 J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (AuxClass.size (n : N)))) := by
  rw [comap_eq_of_finset_lem_3]
  exact (aux_le_lem_4505 (Z := fun a => fun n : I => A (aux_sym_383 J a) n)
    fun a a' h => Quotient.sound (hY h)).trans (log_card_le_lem_38 _)

theorem integral_eq_lem_38 (hx : x.AuxNs423) (h : x.AuxNs6217 I) {x' : aux_sym_1917 N} (hx' : x'.AuxNs423) (h' : x'.AuxNs6217 I)
    {L : ℝ} (hL : ∀ t, 0 < t → aux_sym_6188 I (x t) ≤ L) :
    aux_sym_4755 I x x' = ∫ r in Set.Ioc 0 L, sSup (aux_sym_325 I x r) * sSup (aux_sym_325 I x' r) := by
  have off : ∀ M, ∀ r ∈ Set.Ioc 0 M \ Set.Ioc 0 (min L (aux_sym_6188 I (aux_sym_3124 I))),
      sSup (aux_sym_325 I x r) * sSup (aux_sym_325 I x' r) = 0 := fun M r hr => by
    rw [Set.eq_empty_of_forall_notMem (s := aux_sym_325 I x r) fun t ⟨ht, aux_sym_1417⟩ => hr.2 ⟨hr.1.1,
      le_min (aux_sym_1417.trans (hL t ht)) (aux_sym_1417.trans (le_of_finset_lem_111 I (h.pos t ht)))⟩, Real.sSup_empty, zero_mul]
  rw [aux_sym_4755, intervalIntegral.integral_of_le (le_of_finset_lem_73 _ _)]
  calc _ = ∫ r in Set.Ioc 0 (aux_sym_6188 I (aux_sym_3124 I)), sSup (aux_sym_325 I x r) * sSup (aux_sym_325 I x' r) :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr => by
          simp only [aux_lem_25330 hx h hr.1, aux_lem_25330 hx' h' hr.1]
    _ = _ := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Set.Ioc_subset_Ioc_right (min_le_right _ _)) (off _),
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Set.Ioc_subset_Ioc_right (min_le_left _ _)) (off _)]

theorem aux_lem_20163 (h : x.AuxNs6217 I) :
    AntitoneOn (fun r => sSup (aux_sym_325 I x r)) (Set.Ioi 0) := by
  intro r hr r' _ hrr'
  dsimp only
  rcases (aux_sym_325 I x r').eq_empty_or_nonempty with e | e
  · rw [e, Real.sSup_empty]
    exact aux_le_lem_8721 r
  · exact csSup_le_csSup (aux_lem_12913 h hr) e fun t ht => ⟨ht.1, hrr'.trans ht.2⟩

theorem aux_le_lem_6228 (h : Monotone x) {T : ℝ} (h₀ : 0 ≤ T) (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) :
    sSup (aux_sym_325 I x r) ≤ T :=
  Real.sSup_le (fun _ ht => aux_le_lem_4657 h hT hr ht) h₀

private def aux_sym_7309 (J : Finset N') (e : Equiv.Perm ((n : J) → Fin (AuxClass.size (n : N')))) :
    Equiv.Perm (auxDef_77 N') where
  toFun ω n := if hn : n ∈ J then e (fun m : J => ω m) ⟨n, hn⟩ else ω n
  invFun ω n := if hn : n ∈ J then e.symm (fun m : J => ω m) ⟨n, hn⟩ else ω n
  left_inv ω := funext fun n => by by_cases hn : n ∈ J <;> simp [hn]
  right_inv ω := funext fun n => by by_cases hn : n ∈ J <;> simp [hn]

private theorem aux_eq_lem_15770 (e : Equiv.Perm ((n : J) → Fin (AuxClass.size (n : N'))))
    (ω : auxDef_77 N') :
    (fun m : J => aux_sym_7309 J e ω m) = e fun m : J => ω m := funext fun m => dite_eq_left m.2

theorem sum_le_of_comap_lem (A : auxDef_77 N' → auxDef_77 N) (hA' : aux_sym_3124 J ≤ Setoid.comap A' (aux_sym_3124 I)) :
    ∃ h, Renaming h J ∧ finsetDef_295 J (fun ω => ¬ aux_sym_3124 I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (AuxClass.size (n : N)),
        |aux_sym_297 (fun a => (fun n : I => A (aux_sym_383 J a) n) = b) -
          aux_sym_297 fun a => (fun n : I => A' (aux_sym_383 J a) n) = b| := by
  obtain ⟨e, he⟩ := sum_le_lem_97 (fun a => fun n : I => A (aux_sym_383 J a) n)
    fun a => fun n : I => A' (aux_sym_383 J a) n
  refine ⟨aux_sym_7309 J e.symm, ⟨fun ω => AuxNs2836.aux_sym_8342.2 fun n hn => dite_eq_right hn, fun ω ω' hω =>
    iff_of_finset_lem_29.2 (by rw [aux_eq_lem_15770, aux_eq_lem_15770, iff_of_finset_lem_29.1 hω])⟩,
    (aux_eq_lem_4678 fun a => ?_).trans_le he⟩
  have h1 : aux_sym_3124 I (A' ((aux_sym_7309 J e.symm).symm (aux_sym_383 J a))) (A' (aux_sym_383 J (e a))) :=
    hA' (aux_iff_lem_939.2 ((aux_eq_lem_15770 e _).trans (congrArg e (aux_eq_lem_10882 J a))))
  dsimp only
  rw [iff_of_finset_lem_29, iff_of_finset_lem_29.1 h1, eq_comm]

private theorem aux_iff_lem_1190 {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) (u : auxDef_77 N)
    (b : (n : I) → Fin (AuxClass.size (n : N))) :
    (fun n : I => g.symm u n) = b ↔ (fun n : I => u n) = fun n : I => g (aux_sym_383 I b) n := by
  have key : ∀ v : auxDef_77 N, (fun n : I => v n) = fun n : I => g (aux_sym_383 I fun n : I => g.symm v n) n :=
    fun v => by
      have := hg.2 _ _ (aux_lem_32711 I (g.symm v))
      rwa [Equiv.apply_symm_apply] at this
  have inj : Function.Injective fun c => fun n : I => g (aux_sym_383 I c) n :=
    Finite.injective_iff_surjective.2 fun d => ⟨_, (key _).symm.trans (aux_eq_lem_10882 I d)⟩
  exact ⟨fun hb => hb ▸ key u, fun hu => inj ((key u).symm.trans hu)⟩
end AuxNs1889

variable {I : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247}

theorem aux_eq_lem_641 (k : ℕ) (x : aux_sym_1917 aux_sym_247) : x.pull k = comapDef_3 (aux_sym_247.approx k) x := rfl

theorem aux_lem_27637 (k : ℕ) (h : x.AuxNs6217 I) : (x.pull k).AuxNs423 ∧ (x.pull k).AuxNs6217 (aux_sym_247.aux_decl_424 k I) :=
  of_comap_lem_11 h (comap_le_lem_2 subset_rfl)

theorem tendsto_nhds_eq_of_finset_lem (I : Finset aux_sym_247) (b : (n : I) → Fin (AuxClass.size (n : aux_sym_247))) :
    Tendsto (fun k => aux_sym_297 fun a => (fun n : I => aux_sym_247.approx k (aux_sym_383 (aux_sym_247.aux_decl_424 k I) a) n) = b)
      atTop (𝓝 (1 / Fintype.card ((n : I) → Fin (AuxClass.size (n : aux_sym_247))))) := by
  simpa only [finsetDef_295, aux_iff_lem_939] using tendsto_nhds_of_finset_lem_6 I (aux_sym_383 I b)

theorem tendsto_nhds_eq_lem_2 {g : Equiv.Perm (auxDef_77 aux_sym_247)} (hg : Renaming g I)
    (b : (n : I) → Fin (AuxClass.size (n : aux_sym_247))) :
    Tendsto (fun k => aux_sym_297 fun a =>
        (fun n : I => g.symm (aux_sym_247.approx k (aux_sym_383 (aux_sym_247.aux_decl_424 k I) a)) n) = b)
      atTop (𝓝 (1 / Fintype.card ((n : I) → Fin (AuxClass.size (n : aux_sym_247))))) :=
  (tendsto_nhds_eq_of_finset_lem I fun n : I => g (aux_sym_383 I b) n).congr fun _ =>
    aux_eq_lem_4678 fun _ => (aux_iff_lem_1190 hg _ b).symm

theorem tendsto_nhds_lem_12 {Y : aux_sym_384 aux_sym_247} (hY : Y.aux_sym_7508 I) :
    Tendsto (fun k => aux_sym_6188 (aux_sym_247.aux_decl_424 k I) (Setoid.comap (aux_sym_247.approx k) Y)) atTop
      (𝓝 (aux_sym_6188 I Y)) := by
  rw [of_finset_lem_19]
  refine (tendsto_nhds_lem_220 (fun k (a : (n : aux_sym_247.aux_decl_424 k I) → Fin (AuxClass.size (n : auxDef_9505))) =>
    fun n : I => aux_sym_247.approx k (aux_sym_383 (aux_sym_247.aux_decl_424 k I) a) n) (tendsto_nhds_eq_of_finset_lem I)
    fun b => Quotient.mk Y (aux_sym_383 I b)).congr fun k => ?_
  rw [comap_eq_of_finset_lem_3]
  exact congrArg H <| funext fun _ => (Quotient.sound (hY (aux_lem_32711 I _))).symm

theorem eventually_filter_eq_lem_13 (h : x.AuxNs6217 I) {r : ℝ} (hr : r ∉ aux_sym_6188 I '' Set.range x) :
    ∀ᶠ k in atTop, aux_sym_325 (aux_sym_247.aux_decl_424 k I) (x.pull k) r = aux_sym_325 I x r := by
  have aux_sym_398 : ∀ Y ∈ Set.range x ∩ {Y | aux_sym_384.aux_sym_7508 Y I}, ∀ᶠ k in atTop,
      (r ≤ aux_sym_6188 (aux_sym_247.aux_decl_424 k I) (Setoid.comap (aux_sym_247.approx k) Y) ↔ r ≤ aux_sym_6188 I Y) := by
    rintro Y ⟨⟨t, rfl⟩, hY⟩
    rcases lt_or_gt_of_ne (fun e => hr ⟨x t, ⟨t, rfl⟩, e.symm⟩ : r ≠ aux_sym_6188 I (x t)) with hl | hl
    · exact ((tendsto_nhds_lem_12 hY).eventually (lt_mem_nhds hl)).mono fun k hk =>
        iff_of_true hk.le hl.le
    · exact ((tendsto_nhds_lem_12 hY).eventually (gt_mem_nhds hl)).mono fun k hk =>
        iff_of_false hk.not_ge hl.not_ge
  refine ((Filter.eventually_all_finite (h.finite.inter_of_left _)).2 aux_sym_398).mono fun k hk =>
    Set.ext fun t => ?_
  simp only [aux_sym_325, Set.mem_ofPred_eq]
  refine and_congr_right fun ht => ?_
  rw [aux_eq_lem_641, comap_eq_lem_35 ht]
  exact hk _ ⟨⟨t, rfl⟩, h.pos t ht⟩

theorem aux_lem_187 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩ := And.intro h.high h'.high
  exact ⟨max (max t t') 1, lt_max_of_lt_right one_pos,
    top_unique (ht.symm.trans_le (h.mono (by simp))),
    top_unique (ht'.symm.trans_le (h'.mono (by simp)))⟩

theorem tendsto_nhds_lem_35 (hx : x.AuxNs423) (hx' : x'.AuxNs423) (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) :
    Tendsto (fun k => aux_sym_4755 (aux_sym_247.aux_decl_424 k I) (x.pull k) (x'.pull k)) atTop
      (𝓝 (aux_sym_4755 I x x')) := by
  obtain ⟨T, hT, h_step_14262, h_step_25118⟩ := aux_lem_187 h h'
  set L := Real.log (Fintype.card ((n : I) → Fin (AuxClass.size (n : aux_sym_247))))
  have top : ∀ {y : aux_sym_1917 aux_sym_247}, y.AuxNs6217 I → y T = ⊤ → ∀ k r, 0 < r →
      ‖sSup (aux_sym_325 (aux_sym_247.aux_decl_424 k I) (y.pull k) r)‖ ≤ T := fun hy hyT k r hr => by
    rw [Real.norm_of_nonneg (aux_le_lem_8721 r)]
    exact aux_le_lem_6228 (aux_lem_27637 k hy).2.mono hT.le
      (by rw [aux_eq_lem_641, comap_eq_lem_35 hT, hyT, comap_eq_lem_26]) hr
  have aux_sym_8596 : ∀ {y : aux_sym_1917 auxDef_9505} {J : Finset auxDef_9505}, y.AuxNs6217 J →
      AEMeasurable (fun r => sSup (aux_sym_325 J y r)) (volume.restrict (Set.Ioc 0 L)) := fun hy =>
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((aux_lem_20163 hy).mono Set.Ioc_subset_Ioi_self)
  rw [integral_eq_lem_38 hx h hx' h' (L := L) fun t ht => log_card_le_of_finset_lem_9 I id (h.pos t ht)]
  refine Tendsto.congr (fun k => (integral_eq_lem_38 (aux_lem_27637 k h).1 (aux_lem_27637 k h).2
    (aux_lem_27637 k h').1 (aux_lem_27637 k h').2 (L := L) fun t ht => ?_).symm) ?_
  · rw [aux_eq_lem_641, comap_eq_lem_35 ht]
    exact log_card_le_of_finset_lem_9 _ _ (h.pos t ht)
  refine tendsto_integral_of_dominated_convergence (fun _ => T * T)
    (fun k => ((aux_sym_8596 (aux_lem_27637 k h).2).mul (aux_sym_8596 (aux_lem_27637 k h').2)).aestronglyMeasurable)
    (integrable_const _) (fun k => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_mul]
    exact mul_le_mul (top h h_step_14262 k r hr.1) (top h' h_step_25118 k r hr.1) (norm_nonneg _) hT.le
  · filter_upwards [ae_restrict_of_ae (((h.finite.image (aux_sym_6188 I)).union
      (h'.finite.image (aux_sym_6188 I))).countable.ae_notMem volume)] with r hr
    exact tendsto_const_nhds.congr' (((eventually_filter_eq_lem_13 h fun e => hr (Or.inl e)).and
      (eventually_filter_eq_lem_13 h' fun e => hr (Or.inr e))).mono fun k hk => by
        simp only [hk.1, hk.2])

theorem tendsto_nhds_exists_lem_14 {g : Equiv.Perm (auxDef_77 aux_sym_247)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (auxDef_77 auxDef_9505), (∀ k, Renaming (h k) (aux_sym_247.aux_decl_424 k I)) ∧
      Tendsto (fun k => finsetDef_295 (aux_sym_247.aux_decl_424 k I) fun ω =>
        ¬ aux_sym_3124 I (g.symm (aux_sym_247.approx k ω)) (aux_sym_247.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h hh hb using fun k => sum_le_of_comap_lem (J := aux_sym_247.aux_decl_424 k I) (I := I)
    (fun ω => g.symm (aux_sym_247.approx k ω)) (comap_le_lem_2 (k := k) subset_rfl)
  refine ⟨h, hh, squeeze_zero (fun k => aux_sym_9130 _) hb ?_⟩
  simpa only [sub_self, abs_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun b _ =>
    ((tendsto_nhds_eq_lem_2 hg b).sub (tendsto_nhds_eq_of_finset_lem I b)).abs

end aux_sym_4249.AuxNs1997
