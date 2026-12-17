import Proofs.Valuation.ValuationFinrankSubmoduleMem

noncomputable section
namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V Module IsLocalRing ValuationFinrankNs4
open scoped Classical

theorem aux_sym_103 (h : AuxStruct294) : Lift := by
  intro K L _ _ _ _ _ _ W hW f m Q ν c S hS aux_sym_10652 hd y hy
  obtain ⟨aux_sym_7635, aux_sym_4725, hV, -, -⟩ := h.basic K L W hW
  have aux_sym_5959 : ∀ V : AuxNs5 L W, aux_sym_6047 (ResidueField W) V.auxDef_206 := fun V => (hV V).1
  have hfin := (h.closure K L W hW f ν.tr).1
  have := hfin.fintype
  obtain ⟨hg, huniq, aux_sym_8921, -⟩ := h.exact K L W hW f m Q ν
  obtain ⟨e, -, h_step_26873, hind, hmem⟩ := h.lattice K L W hW f ν.tr (aux_sym_2217 c.D) inferInstance
  have he : ∀ i, e i ∈ aux_sym_2217 c.D ∧ ∀ V ∈ aux_decl_481 W f, e i ∈ V.V := fun i =>
    (hmem _).1 ⟨Pi.single i 1, fun j => by
      rw [Pi.single_apply]; split_ifs
      exacts [one_mem _, zero_mem _], by simp [Pi.single_apply]⟩
  have hgl : ∀ i, c.auxDef_9412 fun V => V.aux_sym_27 (e i) := fun i =>
    (((h.sections K L W hW f ν.tr).1 c).2 _ (he i).1 (he i).2).2
  have ht : ∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → b.1.aux_sym_27 (c.t (b.aux_decl_367 f)) ≠ 0 := fun b hb =>
    b.1.aux_iff_lem_786.2 (c.unit b hb)
  have pick : ∀ O : ν.N.image fun b => b.aux_decl_367 f, ∃ τ ∈ ν.N, ∃ σ ∈ ν.N, τ.aux_decl_367 f = O ∧ σ.aux_decl_367 f = O ∧ τ ≠ σ ∧
      τ.1 ∉ S := by
    rintro ⟨O, hO⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨b', hb', ne, eq⟩ := ν.pair b hb
    by_cases s : b.1 ∈ S
    · exact ⟨b', hb', b, hb, eq, rfl, ne, fun s' => ne (aux_sym_10652 _ hb' _ hb s' s eq)⟩
    · exact ⟨b, hb, b', hb', rfl, eq, ne.symm, s⟩
  choose τ h_step_33159 σ h_step_31814 h_step_49334 h_step_29950 ne τS using pick
  let val : ∀ b ∈ ν.N, (∀ V : aux_decl_481 W f, aux_sym_2217 (c.E V.1)) →ₗ[ResidueField W] ResidueField W := fun b hb =>
    aux_sym_42 (c.E b.1) b.2 _ (ht b (ν.on b hb)) (c.closed b (ν.on b hb)) ∘ₗ
      LinearMap.proj (φ := fun V : aux_decl_481 W f => aux_sym_2217 (c.E V.1)) ⟨b.1, ν.on b hb⟩
  let δ := LinearMap.pi fun O => val _ (h_step_33159 O) - val _ (h_step_31814 O)
  have ker : ∀ z (hz : c.auxDef_9412 z), δ (fun V => ⟨z V.1, hz.1 V.1 V.2⟩) = 0 := fun z hz => funext fun O =>
    sub_eq_zero.2 (hz.2 _ _ (ν.on _ (h_step_33159 O)) (ν.on _ (h_step_31814 O)) ((h_step_49334 O).trans (h_step_29950 O).symm))
  have surj : Function.Surjective δ := fun a => by
    let w : AuxNs364 L W → ResidueField W := Function.extend τ a 0
    have inj : Function.Injective τ := fun O O' e => Subtype.ext (by rw [← h_step_49334, e, h_step_49334])
    have aux_sym_3055 : ∀ O, w (τ O) = a O := inj.extend_apply a 0
    have aux_sym_6643 : ∀ b, (¬ ∃ O, τ O = b) → w b = 0 := fun b hb => Function.extend_apply' _ _ _ hb
    have : ∀ V : aux_decl_481 W f, ∃ z ∈ aux_sym_2217 (c.E V.1), ∀ P ∈ aux_sym_124 ν.N V.1,
        P.ev (z / V.1.aux_sym_27 (c.t (AuxNs364.aux_decl_367 ⟨V.1, P⟩ f))) = w ⟨V.1, P⟩ := fun V => by
      by_cases s : V.1 ∈ S
      · refine ⟨0, zero_mem _, fun P _ => ?_⟩
        rw [aux_sym_6643 _ fun ⟨O, e⟩ => τS O (by rw [e]; exact s)]
        exact P.aux_sym_4299 (by simp)
      · exact aux_sym_7059 h.aux_sym_5969 _ _ _ (fun P => ht ⟨V.1, P⟩ V.2) (fun P => c.closed ⟨V.1, P⟩ V.2)
          (le_trans (add_le_add_right (card_lem_101 ν V.1) _) (hd V.1 V.2 s)) fun P => w ⟨V.1, P⟩
    choose z hz hw using this
    refine ⟨fun V => ⟨z V, hz V⟩, funext fun O => ?_⟩
    have e1 := hw ⟨_, ν.on _ (h_step_33159 O)⟩ (τ O).2 (aux_iff_lem_755.2 (h_step_33159 O))
    have e2 := hw ⟨_, ν.on _ (h_step_31814 O)⟩ (σ O).2 (aux_iff_lem_755.2 (h_step_31814 O))
    have aux_sym_7858 := aux_sym_6643 (σ O) fun ⟨O', e⟩ => ne O (by
      rw [← e, show O' = O from Subtype.ext (by rw [← h_step_49334, e, h_step_29950])])
    exact (congrArg₂ (· - ·) (e1.trans (aux_sym_3055 O)) (e2.trans aux_sym_7858)).trans (sub_zero _)
  have card : ν.N.card ≤ 2 * Fintype.card (ν.N.image fun b => b.aux_decl_367 f) := by
    refine le_trans (Finset.card_le_card (t := Finset.univ.image τ ∪ Finset.univ.image σ) fun b hb => ?_)
      ((Finset.card_union_le _ _).trans (by
        rw [two_mul]; exact add_le_add Finset.card_image_le Finset.card_image_le))
    let O : ν.N.image fun b => b.aux_decl_367 f := ⟨b.aux_decl_367 f, Finset.mem_image_of_mem _ hb⟩
    rcases (huniq _ _ (ν.on _ (h_step_33159 O)) (ν.on _ (h_step_31814 O)) ((h_step_49334 O).trans (h_step_29950 O).symm) (ne O)).2 b (ν.on b hb) (h_step_49334 O)
      with e | e
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨O, Finset.mem_univ _, e.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨O, Finset.mem_univ _, e.symm⟩)
  have dim : finrank (ResidueField W) (∀ V : aux_decl_481 W f, aux_sym_2217 (c.E V.1)) ≤
      finrank K (aux_sym_2217 c.D) + Fintype.card (ν.N.image fun b => b.aux_decl_367 f) := by
    have e1 := aux_sym_2536 c.D
    have e2 := aux_sym_8921 c
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype] at e2 hg
    have aux_sym_7858 : ∑ V : aux_decl_481 W f, (2 * (aux_sym_284 (c.E V.1) : ℤ) + (2 * V.1.g - 2)) =
        ∑ V : aux_decl_481 W f, 2 * (c.E V.1).degree := Finset.sum_congr rfl fun V _ => by
      have := (h.aux_sym_5969 _ V.1.auxDef_206).1 (c.E V.1) (by
        by_cases s : V.1 ∈ S
        · have := (hS _ s).1
          rw [(hS _ s).2, map_zero]
          unfold AuxNs5.g at this
          omega
        · have := hd _ V.2 s
          unfold AuxNs5.g AuxNs6813.aux_decl_114 at this
          omega)
      unfold AuxNs5.g
      omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum] at aux_sym_7858
    rw [finrank_pi_fintype]
    unfold aux_sym_284 at e1 aux_sym_7858
    omega
  have := submodule_mem_of_finrank_lin_indep_lem δ surj (fun i V => ⟨V.1.aux_sym_27 (e i), (hgl i).1 V.1 V.2⟩)
    (LinearIndependent.of_comp (LinearMap.pi fun V : aux_decl_481 W f => (aux_sym_2217 (c.E V.1)).subtype ∘ₗ
      LinearMap.proj (φ := fun V : aux_decl_481 W f => aux_sym_2217 (c.E V.1)) V) hind) (fun i => ker _ (hgl i)) dim (ker y hy)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
  choose a' ha' using fun i => residue_surjective (a i)
  refine ⟨∑ i, (a' i : K) • e i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i).1, fun V hV => ?_⟩
  obtain ⟨e1, e2⟩ := sum_lem_128 V e (fun i => (he i).2 V hV) a'
  refine ⟨e1, e2.trans ?_⟩
  simpa [ha'] using congrArg Subtype.val (congrFun ha ⟨V, hV⟩)

end aux_sym_5167.AuxNs99
