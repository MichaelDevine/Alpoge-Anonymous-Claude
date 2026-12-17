module
public import Proofs.Galois.GaloisIntermediateFieldNumberField31
public import Proofs.MvPolynomial.MvpolyIdealLocalizationIff
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyIff7

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial AuxNs3590

theorem aux_sym_1024 : AuxNs2887 := by
  intro S H hH
  classical
  obtain ⟨d, L, _, _, _, _, W, b, y, hb, hy, hW, h_step_9116, hd⟩ :=
    AuxNs2887.intermediate_field_le_lem_3 S (H : Set (S.G.AuxStruct13 S.E)) H.zero_mem
  have aux_sym_8036 : (S.aux_sym_2671 W).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have h1 : S.mvpolyAevalDef_87 (S.aux_sym_2671 W) W := (AuxNs1802.IntermediateFieldNumberFieldNs17.aux_iff_lem_537 S W W).2 fun _ _ _ h => h
    rw [hem] at h1
    have h2 := h1 (X b) 1 (isHomogeneous_X S.E b) (by simp)
    obtain ⟨u, hu, hrep⟩ := hy.aux_lem_11091 (AuxStruct13.aux_lem_21389 W)
    rw [hrep] at h2
    simp [hb.2.1, hu] at h2
  obtain ⟨p₀, hp₀⟩ := aux_sym_8036
  have h_step_36596 : p₀ ∈ H := AuxNs2887.aux_mem_lem_1322 S hH hW hp₀
  set Z := W + S.const L (-p₀) with h_step_28647
  have aux_sym_5944 : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) Z := AuxNs2887.aux_lem_31185 S H hW (H.neg_mem h_step_36596)
  have h0 : (0 : S.G.AuxStruct13 S.E) ∈ S.aux_sym_2671 Z := by
    have h := AuxNs1802.IntermediateFieldNumberFieldNs17.aux_lem_4870 S hp₀ (-p₀)
    rwa [show S.const S.E (-p₀) = -p₀ from S.G.aux_eq_lem_282 S.homogeneous (-p₀), add_neg_cancel] at h
  obtain ⟨b', y', hb', hy'⟩ := AuxStruct13.aux_exists_lem_557 S.homogeneous Z
  have h_step_29461 : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y')) := by
    obtain ⟨b'', v, h_step_30975, aux_sym_6589⟩ := AuxStruct13.aux_exists_lem_557 S.homogeneous (-W)
    have e1 := AuxNs5230.intermediate_field_le_lem_4 (E := S.E) S.G S.homogeneous aux_sym_6589 0
      (by rw [map_zero, zero_sub, neg_neg]; exact hy) hb.2.1
    have hv' : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (-p₀) - Z).AuxNs346 v := by
      have : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (-p₀) - Z = -W := by
        rw [h_step_28647]
        show S.const L (-p₀) - (W + S.const L (-p₀)) = -W
        abel
      rw [this]
      exact aux_sym_6589
    exact h_step_9116.trans (e1.trans (AuxNs5230.intermediate_field_le_lem_4 (E := S.E) S.G S.homogeneous hy' (-p₀) hv' h_step_30975.2.1))
  have hsub : ∀ z ∈ S.aux_sym_2671 Z, ∀ w ∈ S.aux_sym_2671 Z, ∀ c ∈ S.aux_sym_2671 Z, z + w - c ∈ S.aux_sym_2671 Z := fun z hz w hw c hc =>
    AuxNs2887.mem_of_intermediate_field_lem_2 S H hH hd aux_sym_5944 hy' hb' h_step_29461 aux_sym_5944 hz hw hc
  let H₀ : AddSubgroup (S.G.AuxStruct13 S.E) :=
    { carrier := S.aux_sym_2671 Z
      zero_mem' := h0
      add_mem' := fun {a c} ha hc => by simpa using hsub a ha c hc 0 h0
      neg_mem' := fun {a} ha => by simpa using hsub 0 h0 0 h0 a ha }
  have h_step_265 : S.aux_sym_2671 Z = H₀ := rfl
  obtain ⟨K₀, P₀, hgen, aux_sym_5060⟩ := AuxNs1802.IntermediateFieldNumberFieldNs17.aux_lem_2460 S Z
  refine ⟨H₀, fun p hp => AuxNs2887.aux_mem_lem_1322 S hH aux_sym_5944 hp, ?_,
    AuxNs2887.of_intermediate_field_lem_12 S H hH hd aux_sym_5944 hy' hb' h_step_29461 H₀ h_step_265, K₀, inferInstance, inferInstance,
    inferInstance, inferInstance, P₀, hgen, ?_⟩
  · obtain ⟨n, C, hcov, hC⟩ := AuxNs2887.aux_lem_19667 S (H : Set (S.G.AuxStruct13 S.E))
    have h_step_34840 : ∀ j, ∀ c ∈ C j, c ∈ H := fun j c hc => by
      obtain ⟨K, _, _, _, _, η, hη, h_step_40345⟩ := hC j
      exact AuxNs2887.aux_mem_lem_1322 S hH hη (h_step_40345 ▸ hc)
    have h_step_48370 : ∀ j, ∀ w ∈ C j, ∀ c ∈ C j, w - c ∈ H₀ := fun j w hw c hc => by
      obtain ⟨K, _, _, _, _, η, hη, h_step_40345⟩ := hC j
      rw [h_step_40345] at hw hc
      have := AuxNs2887.mem_of_intermediate_field_lem_2 S H hH hd aux_sym_5944 hy' hb' h_step_29461 hη h0 hw hc
      rwa [zero_add] at this
    let f : Fin n → ↥H ⧸ H₀.addSubgroupOf H := fun j =>
      if h : (C j).Nonempty then QuotientAddGroup.mk ⟨h.some, h_step_34840 j _ h.some_mem⟩ else 0
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨j, hj⟩ := hcov p p.2
      have aux_sym_8036 : (C j).Nonempty := ⟨p, hj⟩
      refine ⟨j, ?_⟩
      simp only [f, dif_pos aux_sym_8036]
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      have := h_step_48370 j p hj aux_sym_8036.some aux_sym_8036.some_mem
      simpa [neg_add_eq_sub] using this
    haveI : Finite (↥H ⧸ H₀.addSubgroupOf H) := Finite.of_surjective f hf
    exact AddSubgroup.finiteIndex_of_finite_quotient
  · rw [← AuxNs1802.IntermediateFieldNumberFieldNs17.eq_of_alg_hom_lem_17 S K₀.val P₀, aux_sym_5060]; exact h_step_265

end AuxNs3019.AuxNs3294
