import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs3299
theorem of_subalgebra_lem_4 {R K : Type} [CommRing R] [Field K] [Algebra R K] (A : Subalgebra R K) :
    FaithfulSMul A K :=
  (faithfulSMul_iff_algebraMap_injective A K).2 Subtype.val_injective

end AuxNs3299

theorem AuxNs3299 : auxDef_4013 := by
  classical
  intro b sd va F _ _ C x j I hj hI h_step_3470
  obtain ⟨-, -, hgen, -⟩ := b.words' F C
  have ht : ∃ t, (j t).order = 1 := hj.1
  obtain ⟨aux_sym_3129, h_step_48840, h_step_26293⟩ := b.aux_sym_4383 F C.field C.aux_sym_2928 j hgen ht
  set n : ℕ := (-(j aux_sym_3129).order).toNat with hn
  have h_step_26621 : (j aux_sym_3129).order = -(n : ℤ) := by omega
  have aux_sym_1930 : 0 < n := by omega
  obtain ⟨aux_sym_6778, hfin, aux_sym_446⟩ := sd F C.field C.aux_sym_2928 j hgen ht aux_sym_3129 n h_step_48840 h_step_26621 aux_sym_1930
  have hfd : FiniteDimensional (IntermediateField.adjoin F {aux_sym_3129}) C.field :=
    Module.finite_of_finrank_pos (by omega)
  obtain ⟨-, h_step_37933, hden, -⟩ := b.closure F C.field aux_sym_3129 aux_sym_6778 hfd
  set A := integralClosure (Algebra.adjoin F {aux_sym_3129}) C.field with h_step_53407
  have hA : ∀ f, f ∈ A ↔ Field.laurentAlgHomDef_5 j f := fun f => aux_sym_446 f
  have : IsDedekindDomain A := h_step_37933
  have : FaithfulSMul A C.field := AuxNs3299.of_subalgebra_lem_4 A
  have hfr : IsFractionRing A C.field := by
    refine IsFractionRing.of_field (R := A) (K := C.field) (surj := fun z => ?_)
    obtain ⟨c, hc, hc0, hcz⟩ := hden z
    have h_step_54585 : c ∈ A := isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin F {aux_sym_3129}))
    refine ⟨⟨c * z, hcz⟩, ⟨c, h_step_54585⟩, ?_⟩
    change z = c * z / c
    field_simp
  have h_step_53332 := (b.aux_sym_2113 F C.field C.aux_sym_2928 j hgen ht).1
  have h_step_14177 : Function.Injective j := j.toRingHom.injective
  have h_step_7966 : ∀ s : A, j s.1 ∈ regularOff_2 j := fun s => (h_step_53332 _).2 ⟨s.1, (hA _).1 s.2, rfl⟩
  let φ : A →+* regularOff_2 j :=
    { toFun := fun s => ⟨j s.1, h_step_7966 s⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun s s' => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun s s' => Subtype.ext (by simp) }
  have hφ : ∀ s : A, (φ s).1 = j s.1 := fun s => rfl
  have hsurj : ∀ f (a : regularOff_2 j), j f = a.1 → ∃ s : A, s.1 = f ∧ φ s = a := by
    intro f a h
    obtain ⟨f', hf', h_step_15329⟩ := (h_step_53332 a.1).1 a.2
    have : f' = f := h_step_14177 (h_step_15329.trans h.symm)
    subst this
    exact ⟨⟨f', (hA _).2 hf'⟩, rfl, Subtype.ext h_step_15329⟩
  set J : Ideal A := I.comap φ with h_step_5234
  have h_step_35628 : J ≠ ⊥ := by
    intro aux_sym_5952
    apply hI
    rw [Submodule.eq_bot_iff] at aux_sym_5952 ⊢
    intro a ha
    obtain ⟨f, hf, aux_sym_8343⟩ := (h_step_53332 a.1).1 a.2
    obtain ⟨s, hs, hsa⟩ := hsurj f a aux_sym_8343
    have : s ∈ J := by rw [h_step_5234, Ideal.mem_comap, hsa]; exact ha
    rw [aux_sym_5952 s this, map_zero] at hsa
    exact hsa.symm
  have h_step_2027 : J.IsRadical := by
    intro s ⟨m, hm⟩
    rw [h_step_5234, Ideal.mem_comap] at hm ⊢
    exact h_step_3470 ⟨m, by simpa [map_pow] using hm⟩
  have h_step_47790 : ∀ s : A, s ∈ J ↔
      ∀ v : IsDedekindDomain.HeightOneSpectrum A, J ≤ v.asIdeal → s ∈ v.asIdeal := by
    intro s
    refine ⟨fun hs v aux_sym_6589 => aux_sym_6589 hs, fun H => h_step_2027 ?_⟩
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨h_step_15218, hp⟩
    have hp0 : p ≠ ⊥ := fun e => h_step_35628 (le_bot_iff.1 (e ▸ h_step_15218))
    exact H ⟨p, hp, hp0⟩ h_step_15218
  have hTfin : {v : IsDedekindDomain.HeightOneSpectrum A | J ≤ v.asIdeal}.Finite := by
    have := Ideal.finite_factors h_step_35628
    simpa only [Ideal.dvd_iff_le] using this
  let W : IsDedekindDomain.HeightOneSpectrum A → ValuationSubring C.field :=
    fun v => (v.valuation C.field).valuationSubring
  have h_step_40153 : ∀ v s, (s : A).1 ∈ W v := fun v s => v.valuation_le_one (K := C.field) s
  have aux_sym_3171 : ∀ v, Over F (W v) := fun v c => by
    have : algebraMap F C.field c ∈ A := (hA _).2 (fun P hP _ => hP c)
    exact h_step_40153 v ⟨_, this⟩
  have hlt : ∀ v (f : C.field), (W v).valuation f < 1 ↔ v.valuation C.field f < 1 := fun v f =>
    ((Valuation.isEquiv_valuation_valuationSubring (v.valuation C.field)).lt_one_iff_lt_one).symm
  have h_step_40230 : ∀ v, W v ≠ ⊤ := by
    intro v aux_sym_6589
    obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have h1 : v.valuation C.field s.1 < 1 := (v.valuation_lt_one_iff_mem (K := C.field) s).2 hs
    have h_step_52723 : s.1 ≠ 0 := fun e => hs0 (Subtype.ext e)
    have h2 : s.1⁻¹ ∈ W v := aux_sym_6589 ▸ ValuationSubring.mem_top _
    rw [Valuation.val_lt_one_iff _ h_step_52723] at h1
    exact absurd h2 (not_le.2 h1)
  obtain ⟨-, e, he⟩ := b.aux_sym_9771 F C
  let z : IsDedekindDomain.HeightOneSpectrum A → C.X := fun v => e.symm ⟨W v, aux_sym_3171 v⟩
  have hloc : ∀ v, (W v).toSubring = aux_sym_5398 (z v) := by
    intro v
    have := (he (z v)).1
    simp only [z, Equiv.apply_symm_apply] at this
    exact this
  have h_step_17180 : ∀ v f, AuxNs4283 (z v) f ↔ v.valuation C.field f < 1 := fun v f =>
    ((va F C (z v) (W v) (hloc v)).1 f).trans (hlt v f)
  have hclosed : ∀ v, IsClosed {z v} := fun v => (va F C (z v) (W v) (hloc v)).2.1.2 (h_step_40230 v)
  have aux_sym_8036 : ∀ v, z v ≠ x.aux_decl_415 := by
    intro v aux_sym_6589
    have h1 : aux_sym_3129 ∈ aux_sym_5398 (z v) := by
      rw [← hloc v]
      exact h_step_40153 v ⟨aux_sym_3129, (hA _).2 h_step_48840⟩
    rw [aux_sym_6589, ← hj.2] at h1
    omega
  have h_step_26588 : ∀ f (a : regularOff_2 j), j f = a.1 →
      (a ∈ I ↔ ∀ y ∈ hTfin.toFinset.image z, AuxNs4283 y f) := by
    intro f a h
    obtain ⟨s, aux_sym_9274, hsa⟩ := hsurj f a h
    have key : a ∈ I ↔ s ∈ J := by rw [h_step_5234, Ideal.mem_comap, hsa]
    rw [key, h_step_47790, Finset.forall_mem_image]
    refine forall_congr' fun v => ?_
    rw [Set.Finite.mem_toFinset, h_step_17180, ← aux_sym_9274]
    exact imp_congr_right fun _ => (v.valuation_lt_one_iff_mem (K := C.field) s).symm
  refine ⟨hTfin.toFinset.image z, ?_, ?_, h_step_26588⟩
  · intro y hy
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
    exact hclosed v
  · intro hx
    obtain ⟨v, -, aux_sym_6589⟩ := Finset.mem_image.1 hx
    exact aux_sym_8036 v aux_sym_6589

end aux_sym_5167.AuxNs2369
