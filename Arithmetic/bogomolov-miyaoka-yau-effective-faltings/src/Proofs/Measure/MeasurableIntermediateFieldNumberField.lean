import Proofs.General.AuxDefs35

noncomputable section

namespace aux_sym_5167.AuxNs2369



namespace AuxNs2993

open Polynomial IntermediateField

def aux_sym_7162 {F : Type} [Field F] (σ : F →+* ℂ) : Set ℂ :=
  {z | ∀ p : F[X], p.eval₂ σ z = 0 → p = 0}

theorem measurable_of_number_field_ring_hom_lem {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ) :
    MeasurableSet (aux_sym_7162 σ) := by
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable F[X] := Polynomial.toFinsupp_injective.countable
  have h : (aux_sym_7162 σ)ᶜ = ⋃ p : {p : F[X] // p ≠ 0}, {z | (p.1.map σ).IsRoot z} := by
    ext z
    simp only [aux_sym_7162, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion,
      IsRoot.def, eval_map]
    constructor
    · rintro ⟨p, hp, aux_sym_8036⟩
      exact ⟨⟨p, aux_sym_8036⟩, hp⟩
    · rintro ⟨⟨p, aux_sym_8036⟩, hp⟩
      exact ⟨p, hp, aux_sym_8036⟩
  rw [← compl_compl (aux_sym_7162 σ), h]
  refine MeasurableSet.compl (Set.Countable.measurableSet ?_)
  refine Set.countable_iUnion fun p => (Polynomial.finite_setOfPred_isRoot ?_).countable
  exact (Polynomial.map_ne_zero_iff σ.injective).2 p.2

theorem mem_of_ring_hom_complex_lem_19 {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ}
    (χ : AuxNs43 K σ) {t : K} (ht : Transcendental F t) : χ.1 t ∈ aux_sym_7162 σ := by
  intro p hp
  by_contra aux_sym_8036
  apply ht
  refine ⟨p, aux_sym_8036, ?_⟩
  have h : χ.1 (aeval t p) = p.eval₂ σ (χ.1 t) := by
    rw [aeval_def, hom_eval₂, χ.2]
  rw [hp] at h
  exact (injective_iff_map_eq_zero χ.1).1 χ.1.injective _ h

theorem eq_of_intermediate_field_ring_hom_lem_8 {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ} {t y : K}
    (h_step_40749 : IntermediateField.adjoin F {t, y} = ⊤) {χ χ' : AuxNs43 K σ}
    (ht : χ.1 t = χ'.1 t) (hy : χ.1 y = χ'.1 y) : χ = χ' := by
  let S : IntermediateField F K := (RingHom.eqLocusField χ.1 χ'.1).toIntermediateField
    fun x => by
      show χ.1 (algebraMap F K x) = χ'.1 (algebraMap F K x)
      rw [← RingHom.comp_apply, χ.2, ← RingHom.comp_apply, χ'.2]
  have hS : IntermediateField.adjoin F {t, y} ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact ht
    · exact hy
  apply Subtype.ext
  ext x
  have hx : x ∈ S := hS (h_step_40749 ▸ IntermediateField.mem_top)
  exact hx

theorem aux_sym_7565 (hB : AuxNs364) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (hK : auxDef_3164 F K) (σ : F →+* ℂ) {t y u s d aux_sym_8322 aux_sym_4711 : K} (ht : Transcendental F t)
    (h_step_40749 : IntermediateField.adjoin F {t, y} = ⊤) (hd : d ≠ 0)
    (hu : KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t)
    (hy : KaehlerDifferential.D F K y = aux_sym_8322 • KaehlerDifferential.D F K t)
    (hs : KaehlerDifferential.D F K s = aux_sym_4711 • KaehlerDifferential.D F K t)
    (χ₀ : AuxNs43 K σ) :
    ∃ (U V : Set ℂ) (aux_sym_10730 aux_sym_4002 fs : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ χ₀.1 t ∈ U ∧ χ₀.1 y ∈ V ∧
      ContinuousOn aux_sym_10730 U ∧ DifferentiableOn ℂ aux_sym_4002 U ∧ ContinuousOn fs U ∧ Set.InjOn aux_sym_4002 U ∧
      (∀ χ : AuxNs43 K σ, χ.1 t ∈ U → χ.1 y ∈ V → χ.1 y = aux_sym_10730 (χ.1 t) ∧
        χ.1 u = aux_sym_4002 (χ.1 t) ∧ χ.1 d = deriv aux_sym_4002 (χ.1 t) ∧ χ.1 s = fs (χ.1 t)) ∧
      ∀ z ∈ U, z ∈ aux_sym_7162 σ → ∃ χ : AuxNs43 K σ, χ.1 t = z ∧ χ.1 y ∈ V := by
  obtain ⟨aux_sym_4540, aux_sym_9435, f1, aux_sym_8118, hV1, aux_sym_799, hy1, hf1, h1, e1⟩ := hB F K hK σ t y y aux_sym_8322 χ₀ ht h_step_40749 hy
  obtain ⟨aux_sym_9513, aux_sym_5670, f2, aux_sym_3777, hV2, aux_sym_4050, hy2, hf2, h2, -⟩ := hB F K hK σ t y u d χ₀ ht h_step_40749 hu
  obtain ⟨aux_sym_8256, aux_sym_1518, aux_sym_2616, h_step_832, hV3, aux_sym_393, h_step_40754, h_step_39363, h3, -⟩ := hB F K hK σ t y s aux_sym_4711 χ₀ ht h_step_40749 hs
  have aux_sym_6653 : deriv f2 (χ₀.1 t) ≠ 0 := by
    rw [← (h2 χ₀ aux_sym_4050 hy2).2]
    exact (map_ne_zero_iff _ χ₀.1.injective).2 hd
  have hstrict := (hf2.analyticAt (aux_sym_3777.mem_nhds aux_sym_4050)).hasStrictDerivAt
  obtain ⟨W, h_step_33703, h_step_51250, h_step_25290⟩ := mem_nhds_iff.1 (hstrict.eventually_left_inverse aux_sym_6653)
  have hV : IsOpen (aux_sym_9435 ∩ aux_sym_5670 ∩ aux_sym_1518) := (hV1.inter hV2).inter hV3
  have hUo : IsOpen (aux_sym_4540 ∩ f1 ⁻¹' (aux_sym_9435 ∩ aux_sym_5670 ∩ aux_sym_1518) ∩ aux_sym_9513 ∩ aux_sym_8256 ∩ W) :=
    (((hf1.continuousOn.isOpen_inter_preimage aux_sym_8118 hV).inter aux_sym_3777).inter h_step_832).inter h_step_51250
  have h_step_33846 : f1 (χ₀.1 t) = χ₀.1 y := (h1 χ₀ aux_sym_799 hy1).1.symm
  refine ⟨aux_sym_4540 ∩ f1 ⁻¹' (aux_sym_9435 ∩ aux_sym_5670 ∩ aux_sym_1518) ∩ aux_sym_9513 ∩ aux_sym_8256 ∩ W, aux_sym_9435 ∩ aux_sym_5670 ∩ aux_sym_1518, f1, f2, aux_sym_2616, hUo, hV,
    ⟨⟨⟨⟨aux_sym_799, ?_⟩, aux_sym_4050⟩, aux_sym_393⟩, h_step_25290⟩, ⟨⟨hy1, hy2⟩, h_step_40754⟩,
    hf1.continuousOn.mono fun z hz => hz.1.1.1.1, hf2.mono fun z hz => hz.1.1.2,
    h_step_39363.continuousOn.mono fun z hz => hz.1.2, ?_, ?_, ?_⟩
  · show f1 (χ₀.1 t) ∈ aux_sym_9435 ∩ aux_sym_5670 ∩ aux_sym_1518
    rw [h_step_33846]
    exact ⟨⟨hy1, hy2⟩, h_step_40754⟩
  · intro a ha b hb hab
    have hA : hstrict.localInverse f2 _ _ aux_sym_6653 (f2 a) = a := h_step_33703 ha.2
    have hB' : hstrict.localInverse f2 _ _ aux_sym_6653 (f2 b) = b := h_step_33703 hb.2
    rw [← hA, hab, hB']
  · intro χ h_step_20209 h_step_12398
    exact ⟨(h1 χ h_step_20209.1.1.1.1 h_step_12398.1.1).1, (h2 χ h_step_20209.1.1.2 h_step_12398.1.2).1,
      (h2 χ h_step_20209.1.1.2 h_step_12398.1.2).2, (h3 χ h_step_20209.1.2 h_step_12398.2).1⟩
  · intro z hz hg
    obtain ⟨χ, h_step_20209, h_step_12398⟩ := e1 z hz.1.1.1.1 hg
    refine ⟨χ, h_step_20209, ?_⟩
    have : χ.1 y = f1 z := by
      rw [← h_step_20209]
      exact (h1 χ (h_step_20209 ▸ hz.1.1.1.1) h_step_12398).1
    rw [this]
    exact hz.1.1.1.2

end AuxNs2993

theorem AuxNs2993 : auxDef_10819 := by
  intro G hB F K _ _ _ _ hK σ t u s d ht hd hu
  classical
  obtain ⟨hfin, -, hbij⟩ := G.aux_sym_6575 F K hK.1
  have := hfin t ht
  have : Algebra.IsAlgebraic (IntermediateField.adjoin F {t}) K :=
    Algebra.IsAlgebraic.of_finite _ _
  have : CharZero (IntermediateField.adjoin F {t}) :=
    charZero_of_injective_algebraMap (algebraMap F (IntermediateField.adjoin F {t})).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin F {t}) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨y, hy⟩ := Field.exists_primitive_element (IntermediateField.adjoin F {t}) K
  have h_step_40749 : IntermediateField.adjoin F {t, y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_adjoin_simple, hy, IntermediateField.restrictScalars_top]
  have hsep := hbij t ⟨ht, inferInstance⟩
  obtain ⟨aux_sym_8322, hdy⟩ := hsep.2 (KaehlerDifferential.D F K y)
  obtain ⟨aux_sym_4711, hds⟩ := hsep.2 (KaehlerDifferential.D F K s)
  choose U V aux_sym_10730 aux_sym_4002 fs hUo hVo htU hyV hfy hfu aux_sym_6822 hinj aux_sym_1515 hex using
    fun χ₀ => AuxNs2993.aux_sym_7565 hB hK σ ht h_step_40749 hd hu hdy.symm hds.symm χ₀
  by_cases hE : IsEmpty (AuxNs43 K σ)
  · refine ⟨fun _ => ∅, fun _ => id, fun _ => id, fun _ => id,
      { toFun := fun χ => hE.elim χ, invFun := fun x => (Set.notMem_empty _ x.2.2).elim,
        left_inv := fun χ => hE.elim χ, right_inv := fun x => (Set.notMem_empty _ x.2.2).elim },
      fun n => ⟨MeasurableSet.empty, Set.injOn_empty _, continuousOn_empty _,
        continuousOn_empty _, fun z hz => (Set.notMem_empty _ hz).elim⟩, fun χ => hE.elim χ⟩
  rw [not_isEmpty_iff] at hE
  obtain ⟨T, h_step_13241, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun χ₀ => U χ₀ ×ˢ V χ₀)
    fun χ₀ => (hUo χ₀).prod (hVo χ₀)
  have hcov : ∀ χ : AuxNs43 K σ, ∃ χ₀ ∈ T, χ.1 t ∈ U χ₀ ∧ χ.1 y ∈ V χ₀ := by
    intro χ
    have h : (χ.1 t, χ.1 y) ∈ ⋃ χ₀, U χ₀ ×ˢ V χ₀ := Set.mem_iUnion.2 ⟨χ, htU χ, hyV χ⟩
    rw [← hTU] at h
    obtain ⟨i, h_step_53039, hi⟩ := Set.mem_iUnion₂.1 h
    exact ⟨i, h_step_53039, hi.1, hi.2⟩
  have h_step_9666 : T.Nonempty := by
    obtain ⟨χ⟩ := hE
    obtain ⟨χ₀, h, -⟩ := hcov χ
    exact ⟨χ₀, h⟩
  obtain ⟨g, hg⟩ := h_step_13241.exists_eq_range h_step_9666
  have hcov' : ∀ χ : AuxNs43 K σ, ∃ n, χ.1 t ∈ U (g n) ∧ χ.1 y ∈ V (g n) := by
    intro χ
    obtain ⟨χ₀, hT, h⟩ := hcov χ
    rw [hg] at hT
    obtain ⟨n, rfl⟩ := hT
    exact ⟨n, h⟩
  let M : ℕ → Set ℂ := fun n => {z | z ∈ U (g n) ∧ z ∈ AuxNs2993.aux_sym_7162 σ ∧
    ∀ k < n, ¬ (z ∈ U (g k) ∧ aux_sym_10730 (g n) z ∈ V (g k))}
  have hmem : ∀ χ : AuxNs43 K σ, χ.1 t ∈ M (Nat.find (hcov' χ)) := by
    intro χ
    have sp := Nat.find_spec (hcov' χ)
    refine ⟨sp.1, AuxNs2993.mem_of_ring_hom_complex_lem_19 χ ht,
      fun k hk h => Nat.find_min (hcov' χ) hk ⟨h.1, ?_⟩⟩
    rw [(aux_sym_1515 _ χ sp.1 sp.2).1]
    exact h.2
  let e : AuxNs43 K σ ≃ Σ n, M n :=
    { toFun := fun χ => ⟨Nat.find (hcov' χ), χ.1 t, hmem χ⟩
      invFun := fun x => Classical.choose (hex (g x.1) x.2.1 x.2.2.1 x.2.2.2.1)
      left_inv := by
        intro χ
        have sp := Nat.find_spec (hcov' χ)
        have hc := Classical.choose_spec
          (hex (g (Nat.find (hcov' χ))) (χ.1 t) (hmem χ).1 (hmem χ).2.1)
        refine AuxNs2993.eq_of_intermediate_field_ring_hom_lem_8 h_step_40749 hc.1 ?_
        have ht' : (Classical.choose
            (hex (g (Nat.find (hcov' χ))) (χ.1 t) (hmem χ).1 (hmem χ).2.1)).1 t ∈
            U (g (Nat.find (hcov' χ))) := by
          rw [hc.1]
          exact sp.1
        rw [(aux_sym_1515 _ _ ht' hc.2).1, hc.1, ← (aux_sym_1515 _ χ sp.1 sp.2).1]
      right_inv := by
        rintro ⟨n, z, hz⟩
        have hc := Classical.choose_spec (hex (g n) z hz.1 hz.2.1)
        set χ := Classical.choose (hex (g n) z hz.1 hz.2.1)
        have hP : χ.1 t ∈ U (g n) ∧ χ.1 y ∈ V (g n) := ⟨by rw [hc.1]; exact hz.1, hc.2⟩
        have h_step_35130 : Nat.find (hcov' χ) = n := by
          refine le_antisymm (Nat.find_min' _ hP) ?_
          by_contra hle
          have hlt := not_le.1 hle
          have sp := Nat.find_spec (hcov' χ)
          refine hz.2.2 _ hlt ⟨by rw [← hc.1]; exact sp.1, ?_⟩
          rw [← hc.1, ← (aux_sym_1515 _ χ hP.1 hP.2).1]
          exact sp.2
        exact Sigma.subtype_ext h_step_35130 hc.1 }
  refine ⟨M, fun n => aux_sym_4002 (g n), fun n => deriv (aux_sym_4002 (g n)), fun n => fs (g n), e, ?_, ?_⟩
  · intro n
    have hM : M n = U (g n) ∩ AuxNs2993.aux_sym_7162 σ ∩
        ⋂ k, ⋂ (_ : k < n), (U (g n) ∩ U (g k) ∩ aux_sym_10730 (g n) ⁻¹' V (g k))ᶜ := by
      ext z
      simp only [M, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_preimage]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, fun k hk h => c k hk ⟨h.1.2, h.2⟩⟩,
        fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, fun k hk h => c k hk ⟨⟨a, h.1⟩, h.2⟩⟩⟩
    refine ⟨?_, (hinj (g n)).mono fun z hz => hz.1, (aux_sym_6822 (g n)).mono fun z hz => hz.1,
      ((hfu (g n)).deriv (hUo (g n))).continuousOn.mono fun z hz => hz.1,
      fun z hz => ((hfu (g n)).differentiableAt ((hUo (g n)).mem_nhds hz.1)).hasDerivAt⟩
    rw [hM]
    refine ((hUo _).measurableSet.inter (AuxNs2993.measurable_of_number_field_ring_hom_lem σ)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.compl ?_)
    exact (((hfy _).mono Set.inter_subset_left).isOpen_inter_preimage
      ((hUo _).inter (hUo _)) (hVo _)).measurableSet
  · intro χ
    have sp := Nat.find_spec (hcov' χ)
    exact ⟨rfl, (aux_sym_1515 _ χ sp.1 sp.2).2⟩

end aux_sym_5167.AuxNs2369
