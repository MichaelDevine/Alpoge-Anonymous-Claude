import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly91

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956 NumberField Module Height
open aux_sym_5167.AuxNs5216.AuxNs2106 aux_sym_5167.AuxNs5216.AuxNs5358

namespace aux_sym_5167.AuxNs4562

theorem intermediate_field_lem_37 {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (E : IntermediateField L K)
    (τ : Fin p → E) (hE : HasTrdeg2 L E p) (hτ : AlgebraicIndependent L fun a => (τ a : K)) (a : E) :
    IsAlgebraic (IntermediateField.adjoin L (Set.range fun a => (τ a : K))) (a : K) := by
  obtain ⟨s, hs⟩ := hE
  have h_step_20004 : AlgebraicIndependent L τ := AlgebraicIndependent.of_comp E.val hτ
  have hb : IsTranscendenceBasis L τ :=
    h_step_20004.isTranscendenceBasis_of_trdeg_le_of_finite hs.cardinalMk_eq_trdeg.ge
  have halg := hb.isAlgebraic_field.isAlgebraic a
  set B := IntermediateField.adjoin L (Set.range fun a => (τ a : K))
  have hmem : ∀ x : IntermediateField.adjoin L (Set.range τ), ((x : E) : K) ∈ B := fun x => by
    have h1 := (IntermediateField.map_mem_map (S := IntermediateField.adjoin L (Set.range τ)) (f := E.val)).2 x.2
    rwa [IntermediateField.adjoin_map, ← Set.range_comp] at h1
  let φ : IntermediateField.adjoin L (Set.range τ) →+* B :=
    (E.val.toRingHom.comp (algebraMap _ E)).codRestrict B hmem
  exact halg.ringHom_of_comp_eq φ E.val.toRingHom φ.injective (by ext; rfl)

theorem aux_lem_16324 : AuxNs340 → numberFieldPlaceFinrankDef_76 := by
  classical
  intro h_step_37416 L K _ _ _ _ X Δ p m E τ f T₀ hE h_step_23817
  set h_step_44369 : Fin p → K := fun a => (τ a : K) with h_step_48269
  set aux_sym_4889 : Fin (p + 1) → K := fun i => (f i : K) with hfK
  have h_step_51252 : Δ.auxDef_187.algHomDef_213 m h_step_44369 aux_sym_4889 := h_step_23817
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have aux_sym_1651 := AuxNs5216.aux_lem_11497 AuxNs5216.aux_lem_418 AuxNs5216.aux_lem_31142
  have h_step_17348 := AuxNs5216.aux_lem_27362 AuxNs5216.aux_lem_9668 AuxNs5216.AuxNs5391 aux_sym_1651
  obtain ⟨hτ, -, -⟩ := aux_sym_1651 L K X Δ.auxDef_187 p m h_step_44369 aux_sym_4889 h_step_51252
  obtain ⟨D, r', u, G, aux_sym_4746, S, C₁, hD, hu, h_step_41509, h_step_47733⟩ := h_step_17348 L K X Δ.auxDef_187 p m h_step_44369 aux_sym_4889 h_step_51252
  obtain ⟨aux_sym_706, hg⟩ := aux_sym_6290 Δ.auxDef_187 h_step_51252
  have hsub : IntermediateField.adjoin L (Set.range h_step_44369 ∪ Set.range aux_sym_4889) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (τ i).2
    · exact (f i).2
  let T₁ : Finset K := Finset.univ.image aux_sym_4889 ∪ T₀.image (fun a : E => (a : K)) ∪ aux_sym_4746
  obtain ⟨A₁, hA₁⟩ := h_step_37416 L K (Set.range h_step_44369) T₁
  obtain ⟨A₂, hA₂⟩ := h_step_37416 L K (Set.range h_step_44369 ∪ Set.range aux_sym_4889) aux_sym_4746
  set kf : IntermediateField ℚ L := IntermediateField.adjoin ℚ ((A₁ ∪ A₂ ∪ S : Finset L) : Set L) with hkf
  haveI : CharZero kf := charZero_of_injective_algebraMap (algebraMap ℚ kf).injective
  have hk : (⊤ : IntermediateField ℚ kf).FG :=
    IntermediateField.fg_top_iff.2 (IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_finset _))
  have h_step_41379 : ∀ a ∈ A₁ ∪ A₂ ∪ S, a ∈ kf := fun a ha => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.2 ha)
  have hrange : ∀ a ∈ A₁ ∪ A₂ ∪ S, a ∈ Set.range (algebraMap kf L) := fun a ha => ⟨⟨a, h_step_41379 a ha⟩, rfl⟩
  have h_step_49993 := hA₁ kf fun a ha => hrange a (by simp [ha])
  have h_step_41319 := hA₂ kf fun a ha => hrange a (by simp [ha])
  obtain ⟨r, t, ht⟩ := AuxNs5216.AuxNs2168.exists_of_intermediate_field_lem_7 hk
  have hinj : Function.Injective (algebraMap kf L) := (algebraMap kf L).injective
  have h_step_8701 : ∀ a : E, IsAlgebraic (IntermediateField.adjoin L (Set.range h_step_44369)) (a : K) :=
    intermediate_field_lem_37 E τ hE hτ
  have h_step_12606 : ∀ a ∈ T₁, a ∈ E := by
    intro a ha
    simp only [T₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with (⟨i, rfl⟩ | ⟨b, -, rfl⟩) | ha
    · exact (f i).2
    · exact b.2
    · exact hsub (h_step_41509 a ha)
  have h_step_14837 : ∀ a ∈ T₁, IsAlgebraic (IntermediateField.adjoin kf (Set.range h_step_44369)) a := fun a ha =>
    (h_step_49993 a ha).2 (h_step_8701 ⟨a, h_step_12606 a ha⟩)
  let D' : Fin p → Derivation kf K K := fun a => (D a).restrictScalars kf
  let S' : Finset kf := S.subtype (· ∈ kf)
  let h_step_15948 : Finset K := T₀.image (fun a : E => (a : K)) ∪ aux_sym_4746
  have h_step_21792 : h_step_15948 ⊆ T₁ := by
    intro a ha
    simp only [h_step_15948, T₁, Finset.mem_union] at ha ⊢
    tauto
  obtain ⟨G₀', h_step_35731, h_step_40331, hFH⟩ := aux_lem_19030 kf K p m r r' h_step_44369 aux_sym_4889 t D' u S' h_step_15948 hk ht
    (hτ.restrictScalars hinj) aux_sym_706 (hg.restrictScalars hinj)
    (fun i => h_step_14837 _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
    (fun a i => hD a i)
    (fun b => ⟨(hu b).1, fun i => (h_step_41319 _ ((hu b).2 i)).1 (h_step_41509 _ ((hu b).2 i))⟩)
    (fun a ha => h_step_14837 a (h_step_21792 ha))
  have h_step_55280 : IntermediateField.adjoin kf (Set.range h_step_44369 ∪ Set.range aux_sym_4889) ≤ E.restrictScalars kf := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (τ i).2
    · exact (f i).2
  have h_step_15866 : ∀ a ∈ G₀', a ∈ E := fun a ha =>
    (h_step_40331 a ha).elim (fun h => h_step_12606 a (h_step_21792 h)) fun h => h_step_55280 h
  refine ⟨r, fun i => (t i : L), G, G₀'.subtype (· ∈ E), ht.1.map' (f := kf.val) Subtype.val_injective,
    fun a ha => Finset.mem_subtype.2 (h_step_35731 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))),
    fun d => ?_⟩
  obtain ⟨C, hC⟩ := hFH C₁ d
  refine ⟨C, fun F _ _ z T hd h_step_31253 h_step_35498 hq h_step_52168 a ha => ?_⟩
  have hz : ∀ a ∈ G₀', a ∈ z.A := fun a ha => h_step_35498 ⟨a, h_step_15866 a ha⟩ (Finset.mem_subtype.2 ha)
  have hB : 0 ≤ ∑ c ∈ T, logHeight₁ c := Finset.sum_nonneg fun c _ => zero_le_logHeight₁ c
  have h_step_53826 : ∑ c ∈ S', logHeight₁ (z.val (algebraMap kf K c)) =
      ∑ c ∈ S, logHeight₁ (z.val (algebraMap L K c)) :=
    Finset.sum_subtype_of_mem (fun c => logHeight₁ (z.val (algebraMap L K c))) fun c hc => h_step_41379 c (by simp [hc])
  obtain ⟨a', b', hab⟩ := h_step_47733 F z T h_step_31253 (fun a ha => hz a (h_step_35731 (Finset.mem_union_right _ ha))) h_step_52168
  exact hC F z _ hd hB hz hq ⟨a', b', by rw [h_step_53826]; exact hab⟩ a (Finset.mem_subtype.1 ha)

end aux_sym_5167.AuxNs4562
