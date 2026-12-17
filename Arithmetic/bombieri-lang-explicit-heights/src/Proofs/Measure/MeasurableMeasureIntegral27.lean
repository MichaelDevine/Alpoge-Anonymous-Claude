module

public import Proofs.Topology.TendstoNhdsFilter7
public import Proofs.Measure.MeasureIntegrableIntegral5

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
  fun _ _ h _ _ e => h e

omit [DecidableEq N] in
theorem of_comap_lem_11 (h : x.AuxNs6217 I) (hA : aux_sym_3124 J ≤ Setoid.comap A (aux_sym_3124 I)) :
    (comapDef_3 A x).AuxNs423 ∧ (comapDef_3 A x).AuxNs6217 J := by
  refine aux_lem_12273 ((aux_lem_427 A).comp h.mono) ?_ (fun t => ?_) (h.high.imp fun t ht => ?_)
    fun t ht => hA.trans (aux_lem_427 A (h.pos t ht))
  · have := h.finite.image (Setoid.comap A)
    rwa [← Set.range_comp] at this
  · obtain ⟨ε, hε, e⟩ := h.left t
    exact ⟨ε, hε, fun s hs => by rw [e s hs]⟩
  · rw [ht]; rfl

theorem aux_eq_lem_10882 (I : Finset N) (b : (n : I) → Fin (AuxClass.size (n : N))) :
    (fun n : I => aux_sym_383 I b n) = b := funext fun n => dite_eq_left n.2

theorem aux_iff_lem_939 {ω : auxDef_77 N} {b : (n : I) → Fin (AuxClass.size (n : N))} :
    aux_sym_3124 I ω (aux_sym_383 I b) ↔ (fun n : I => ω n) = b := by
  rw [aux_sym_3124, Setoid.ker_def, aux_eq_lem_10882]

theorem aux_lem_32711 (I : Finset N) (ω : auxDef_77 N) : aux_sym_3124 I ω (aux_sym_383 I fun n => ω n) :=
  aux_iff_lem_939.2 rfl

omit [DecidableEq N] in
theorem comap_eq_of_finset_lem_3 (J : Finset N') (A : auxDef_77 N' → auxDef_77 N) (Y : aux_sym_384 N) :
    aux_sym_6188 J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (aux_sym_383 J a)) := by
  rw [of_finset_lem_19]
  exact aux_eq_lem_11571 fun a b => Quotient.eq.trans (Quotient.eq (r := Setoid.comap A Y)).symm

omit [DecidableEq N] in
theorem comap_of_finset_lem (J : Finset N') (A A' : auxDef_77 N' → auxDef_77 N) (Y : aux_sym_384 N) :
    aux_sym_6188 J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - aux_sym_6188 J (Setoid.comap A' Y) =
      auxDef_8574 (fun a => Quotient.mk Y (A (aux_sym_383 J a))) fun a => Quotient.mk Y (A' (aux_sym_383 J a)) := by
  rw [auxDef_8574, comap_eq_of_finset_lem_3 J A', of_finset_lem_19]
  congr 1
  refine aux_eq_lem_11571 fun a b => ?_
  rw [Prod.mk.injEq, Quotient.eq, Quotient.eq, Quotient.eq]
  rfl

theorem finset_comap_le_lem (I : Finset N) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : auxDef_77 N' → auxDef_77 N) (Y : aux_sym_384 N), Y.aux_sym_7508 I → finsetDef_295 J (fun ω => ¬ aux_sym_3124 I (A ω) (A' ω)) ≤ δ →
      aux_sym_10411 J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, h⟩ := finset_le_lem_23 (Fintype.card ((n : I) → Fin (AuxClass.size (n : N))))
    (show 0 < (ε / 2) ^ 2 by positivity)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have aux_sym_8482 : ∀ A A' : auxDef_77 N' → auxDef_77 N, finsetDef_295 J (fun ω => ¬ aux_sym_3124 I (A ω) (A' ω)) ≤ δ →
      √(aux_sym_6188 J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - aux_sym_6188 J (Setoid.comap A' Y)) ≤ ε / 2 := by
    intro A A' hp
    rw [Real.sqrt_le_iff, comap_of_finset_lem]
    refine ⟨by positivity, h _ _ (Finset.univ.image fun b => Quotient.mk Y (aux_sym_383 I b)) Finset.card_image_le
      (fun a => Finset.mem_image.2 ⟨_, Finset.mem_univ _, (Quotient.sound (hY (aux_lem_32711 I _))).symm⟩)
      ((aux_le_lem_3747 fun a ne e => ne (Quotient.sound (hY e))).trans hp)⟩
  have h₁ := aux_sym_8482 A A' hp
  have h₂ := aux_sym_8482 A' A ((aux_le_lem_3747 fun a ne e => ne ((aux_sym_3124 I).symm e)).trans hp)
  rw [inf_comm] at h₂
  rw [aux_sym_10411]
  linarith

theorem dist_le_lem_264 (m : AuxNs6375 N') (h : x.AuxNs6217 I) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : auxDef_77 N' → auxDef_77 N), aux_sym_3124 J ≤ Setoid.comap A (aux_sym_3124 I) → aux_sym_3124 J ≤ Setoid.comap A' (aux_sym_3124 I) →
      finsetDef_295 J (fun ω => ¬ aux_sym_3124 I (A ω) (A' ω)) ≤ δ → dist (m.F (comapDef_3 A x)) (m.F (comapDef_3 A' x)) ≤ ε := by
  obtain ⟨T, hT⟩ := h.high
  have pos : 0 < max T 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, close⟩ := finset_comap_le_lem (N' := N') I (div_pos hε pos)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  rw [← mul_div_cancel₀ ε pos.ne']
  refine dist_le_lem_3 m (of_comap_lem_11 h hA).1 (of_comap_lem_11 h hA').1 (of_comap_lem_11 h hA).2 (of_comap_lem_11 h hA').2
    pos.le (fun t ht => ?_) fun t ht => ?_
  · have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h.mono ((le_max_left _ _).trans ht.le)))
    rw [comapDef_3, comapDef_3, aux_eq_lem_3446 _ (pos.trans ht), aux_eq_lem_3446 _ (pos.trans ht), this]
    rfl
  · rw [comapDef_3, comapDef_3, aux_eq_lem_3446 _ ht, aux_eq_lem_3446 _ ht]
    exact close J A A' _ (h.pos t ht) hp

omit [DecidableEq N] [DecidableEq N'] in
theorem aux_eq_lem_15748 (A : auxDef_77 N' → auxDef_77 N) (g : Equiv.Perm (auxDef_77 N')) (x : aux_sym_1917 N) :
    (comapDef_3 A x).move g = comapDef_3 (A ∘ g.symm) x := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp only [aux_sym_1917.move, comapDef_3, aux_sym_23, ht, ite_true]
    exact (AuxNs2836.auxDef_9082 g).map_bot
  · rw [aux_sym_1917.move, comapDef_3, comapDef_3, aux_eq_lem_3446 _ ht, aux_eq_lem_3446 _ ht]; rfl

theorem log_card_le_of_finset_lem_9 (J : Finset N') (A : auxDef_77 N' → auxDef_77 N) {Y : aux_sym_384 N} (hY : Y.aux_sym_7508 I) :
    aux_sym_6188 J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (AuxClass.size (n : N)))) := by
  rw [comap_eq_of_finset_lem_3]
  refine (aux_le_lem_4505 (Z := fun a (n : I) => A (aux_sym_383 J a) n) fun a b e => Quotient.sound (hY e)).trans ?_
  exact log_card_le_lem_38 _

theorem integral_eq_lem_38 (hx : x.AuxNs423) (h : x.AuxNs6217 I) {x' : aux_sym_1917 N} (hx' : x'.AuxNs423) (h' : x'.AuxNs6217 I) {L : ℝ}
    (hL : ∀ t, 0 < t → aux_sym_6188 I (x t) ≤ L) :
    aux_sym_4755 I x x' = ∫ r in Set.Ioc 0 L, sSup (aux_sym_325 I x r) * sSup (aux_sym_325 I x' r) := by
  have off : ∀ L : ℝ, (∀ t, 0 < t → aux_sym_6188 I (x t) ≤ L) →
      ∫ r in Set.Ioi 0, sSup (aux_sym_325 I x r) * sSup (aux_sym_325 I x' r) =
        ∫ r in Set.Ioc 0 L, sSup (aux_sym_325 I x r) * sSup (aux_sym_325 I x' r) := fun L hL => by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun r hr => ?_
    have lt : L < r := not_le.1 fun le => hr.2 ⟨hr.1, le⟩
    have : aux_sym_325 I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => ((hL t ht.1).trans_lt lt).not_ge ht.2
    simp [this]
  rw [← off L hL, off _ fun t ht => le_of_finset_lem_111 I (h.pos t ht), aux_sym_4755,
    intervalIntegral.integral_of_le (le_of_finset_lem_73 _ _)]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by
    simp only [aux_lem_25330 hx h hr.1, aux_lem_25330 hx' h' hr.1]

theorem aux_lem_20163 (h : x.AuxNs6217 I) : AntitoneOn (fun r => sSup (aux_sym_325 I x r)) (Set.Ioi 0) :=
  fun r hr _ _ le => Real.sSup_le
    (fun _ ht => le_csSup (aux_lem_12913 h hr) ⟨ht.1, le.trans ht.2⟩) (aux_le_lem_8721 r)

theorem aux_le_lem_6228 (h : Monotone x) {T : ℝ} (h₀ : 0 ≤ T) (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) :
    sSup (aux_sym_325 I x r) ≤ T := Real.sSup_le (fun _ ht => aux_le_lem_4657 h hT hr ht) h₀

theorem sum_le_of_comap_lem (A : auxDef_77 N' → auxDef_77 N) (hA' : aux_sym_3124 J ≤ Setoid.comap A' (aux_sym_3124 I)) :
    ∃ h, Renaming h J ∧ finsetDef_295 J (fun ω => ¬ aux_sym_3124 I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (AuxClass.size (n : N)), |aux_sym_297 (fun a => (fun n : I => A (aux_sym_383 J a) n) = b) -
        aux_sym_297 fun a => (fun n : I => A' (aux_sym_383 J a) n) = b| := by
  obtain ⟨e, he⟩ := sum_le_lem_97 (fun a (n : I) => A (aux_sym_383 J a) n) fun a (n : I) => A' (aux_sym_383 J a) n
  obtain ⟨h, aux_sym_9758, hh⟩ := aux_eq_lem_11958 J e
  have key : ∀ a, ¬ aux_sym_3124 I (A (aux_sym_383 J a)) (A' (h (aux_sym_383 J a))) →
      (fun n : I => A' (aux_sym_383 J (e a)) n) ≠ fun n : I => A (aux_sym_383 J a) n := fun a ne eq => by
    have h₁ : aux_sym_3124 J (h (aux_sym_383 J a)) (aux_sym_383 J (e a)) :=
      aux_iff_lem_939.2 (funext fun n => by rw [hh, aux_eq_lem_10882])
    have h₂ : aux_sym_3124 I (A' (aux_sym_383 J (e a))) (A (aux_sym_383 J a)) := eq
    exact ne ((aux_sym_3124 I).symm ((aux_sym_3124 I).trans (hA' h₁) h₂))
  exact ⟨h⁻¹, aux_sym_9758.aux_decl_130, (aux_le_lem_3747 key).trans he⟩
end AuxNs1889

variable {I : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247}

theorem aux_eq_lem_641 (k : ℕ) (x : aux_sym_1917 aux_sym_247) : x.pull k = comapDef_3 (aux_sym_247.approx k) x := rfl

theorem aux_lem_27637 (k : ℕ) (h : x.AuxNs6217 I) : (x.pull k).AuxNs423 ∧ (x.pull k).AuxNs6217 (aux_sym_247.aux_decl_424 k I) :=
  of_comap_lem_11 h (comap_le_lem_2 subset_rfl)

theorem tendsto_nhds_eq_of_finset_lem (I : Finset aux_sym_247) (b : (n : I) → Fin (AuxClass.size (n : aux_sym_247))) :
    Tendsto (fun k => aux_sym_297 fun a => (fun n : I => aux_sym_247.approx k (aux_sym_383 (aux_sym_247.aux_decl_424 k I) a) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (AuxClass.size (n : aux_sym_247))))) :=
  (tendsto_nhds_of_finset_lem_6 I (aux_sym_383 I b)).congr fun _ => aux_eq_lem_4678 fun _ => aux_iff_lem_939

theorem tendsto_nhds_eq_lem_2 {g : Equiv.Perm (auxDef_77 aux_sym_247)} (hg : Renaming g I)
    (b : (n : I) → Fin (AuxClass.size (n : aux_sym_247))) :
    Tendsto (fun k => aux_sym_297 fun a => (fun n : I => g.symm (aux_sym_247.approx k (aux_sym_383 (aux_sym_247.aux_decl_424 k I) a)) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (AuxClass.size (n : aux_sym_247))))) := by
  refine (tendsto_nhds_of_finset_lem_6 I (g (aux_sym_383 I b))).congr fun k => aux_eq_lem_4678 fun a => .trans ?_ aux_iff_lem_939
  exact ⟨fun e => by simpa using hg.aux_decl_130.2 _ _ e, fun e => by simpa using hg.2 _ _ e⟩

theorem tendsto_nhds_lem_12 {Y : aux_sym_384 aux_sym_247} (hY : Y.aux_sym_7508 I) :
    Tendsto (fun k => aux_sym_6188 (aux_sym_247.aux_decl_424 k I) (Setoid.comap (aux_sym_247.approx k) Y)) atTop (𝓝 (aux_sym_6188 I Y)) := by
  rw [of_finset_lem_19 I Y]
  refine (tendsto_nhds_lem_220 _ (tendsto_nhds_eq_of_finset_lem I) fun b => Quotient.mk Y (aux_sym_383 I b)).congr fun k => ?_
  rw [comap_eq_of_finset_lem_3]
  congr 1
  exact funext fun a => (Quotient.sound (hY (aux_lem_32711 I _))).symm

theorem eventually_filter_eq_lem_13 (h : x.AuxNs6217 I) {r : ℝ} (hr : r ∉ aux_sym_6188 I '' Set.range x) :
    ∀ᶠ k in atTop, aux_sym_325 (aux_sym_247.aux_decl_424 k I) (x.pull k) r = aux_sym_325 I x r := by
  have : ∀ Y ∈ Set.range x, ∀ᶠ k in atTop, aux_sym_384.aux_sym_7508 Y I →
      (r ≤ aux_sym_6188 (aux_sym_247.aux_decl_424 k I) (Setoid.comap (aux_sym_247.approx k) Y) ↔ r ≤ aux_sym_6188 I Y) := fun Y hY => by
    by_cases on : aux_sym_384.aux_sym_7508 Y I
    · rcases lt_or_gt_of_ne (show r ≠ aux_sym_6188 I Y from fun e => hr ⟨Y, hY, e.symm⟩) with lt | gt
      · exact ((tendsto_nhds_lem_12 on).eventually_const_lt lt).mono fun k hk _ => iff_of_true hk.le lt.le
      · exact ((tendsto_nhds_lem_12 on).eventually_lt_const gt).mono fun k hk _ =>
          iff_of_false hk.not_ge gt.not_ge
    · exact .of_forall fun k aux_sym_10396 => absurd aux_sym_10396 on
  refine ((eventually_all_finite h.finite).2 this).mono fun k hk => Set.ext fun t => ?_
  refine and_congr_right fun ht => ?_
  rw [aux_eq_lem_641, comapDef_3, aux_eq_lem_3446 _ ht]
  exact hk _ ⟨t, rfl⟩ (h.pos t ht)

theorem aux_lem_187 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨t, ht⟩ := h.high
  obtain ⟨t', ht'⟩ := h'.high
  refine ⟨max 1 (max t t'), lt_max_of_lt_left one_pos, top_le_iff.1 (ht.ge.trans (h.mono ?_)),
    top_le_iff.1 (ht'.ge.trans (h'.mono ?_))⟩ <;> simp

theorem tendsto_nhds_lem_35 (hx : x.AuxNs423) (hx' : x'.AuxNs423) (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) :
    Tendsto (fun k => aux_sym_4755 (aux_sym_247.aux_decl_424 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (aux_sym_4755 I x x')) := by
  set L := Real.log (Fintype.card ((n : I) → Fin (AuxClass.size (n : aux_sym_247))))
  obtain ⟨T, hT, top, top'⟩ := aux_lem_187 h h'
  have bound : ∀ {y : aux_sym_1917 aux_sym_247}, y.AuxNs6217 I → y T = ⊤ → ∀ k r, 0 < r →
      |sSup (aux_sym_325 (aux_sym_247.aux_decl_424 k I) (y.pull k) r)| ≤ T := fun hy e k r hr => by
    rw [abs_of_nonneg (aux_le_lem_8721 r)]
    exact aux_le_lem_6228 (aux_lem_27637 k hy).2.mono hT.le (by rw [aux_eq_lem_641, comapDef_3, aux_eq_lem_3446 _ hT, e]; rfl) hr
  have aux_sym_8596 : ∀ {y : aux_sym_1917 aux_sym_247}, y.AuxNs6217 I → ∀ k, AEStronglyMeasurable
      (fun r => sSup (aux_sym_325 (aux_sym_247.aux_decl_424 k I) (y.pull k) r)) (volume.restrict (Set.Ioc 0 L)) := fun hy k =>
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((aux_lem_20163 (aux_lem_27637 k hy).2).mono Set.Ioc_subset_Ioi_self)).aestronglyMeasurable
  rw [integral_eq_lem_38 (L := L) hx h hx' h' fun t ht => log_card_le_of_finset_lem_9 I id (h.pos t ht)]
  simp only [fun k => integral_eq_lem_38 (L := L) (aux_lem_27637 k h).1 (aux_lem_27637 k h).2 (aux_lem_27637 k h').1
    (aux_lem_27637 k h').2 fun t ht => by rw [aux_eq_lem_641, comapDef_3, aux_eq_lem_3446 _ ht]; exact log_card_le_of_finset_lem_9 _ _ (h.pos t ht)]
  refine tendsto_integral_of_dominated_convergence (fun _ => T * T) (fun k => (aux_sym_8596 h k).mul (aux_sym_8596 h' k))
    (integrableOn_const (by simp)) (fun k => ?_) ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bound h top k r hr.1) (bound h' top' k r hr.1) (abs_nonneg _) hT.le
  · have null := ((h.finite.image (aux_sym_6188 I)).union (h'.finite.image (aux_sym_6188 I))).countable.ae_notMem
      (volume.restrict (Set.Ioc 0 L))
    refine null.mono fun r hr => tendsto_const_nhds.congr' ?_
    rw [Set.mem_union, not_or] at hr
    filter_upwards [eventually_filter_eq_lem_13 h hr.1, eventually_filter_eq_lem_13 h' hr.2] with k e e'
    rw [e, e']

theorem tendsto_nhds_exists_lem_14 {g : Equiv.Perm (auxDef_77 aux_sym_247)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (auxDef_77 auxDef_9505), (∀ k, Renaming (h k) (aux_sym_247.aux_decl_424 k I)) ∧
      Tendsto (fun k => finsetDef_295 (aux_sym_247.aux_decl_424 k I) fun ω =>
        ¬ aux_sym_3124 I (g.symm (aux_sym_247.approx k ω)) (aux_sym_247.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h aux_sym_9758 le using fun k => sum_le_of_comap_lem (g.symm ∘ aux_sym_247.approx k)
    (comap_le_lem_2 (k := k) (I := I) subset_rfl)
  have lim := tendsto_finsetSum Finset.univ fun b _ =>
    ((tendsto_nhds_eq_lem_2 hg b).sub (tendsto_nhds_eq_of_finset_lem I b)).abs
  rw [sub_self, abs_zero, Finset.sum_const_zero] at lim
  exact ⟨h, aux_sym_9758, squeeze_zero (fun k => aux_sym_9130 _) le lim⟩

end aux_sym_4249.AuxNs1997
