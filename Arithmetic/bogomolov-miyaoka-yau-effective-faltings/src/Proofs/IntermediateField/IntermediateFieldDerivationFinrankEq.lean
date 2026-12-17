import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs4657

namespace IntermediateFieldDerivationNs45

open Module IntermediateField Cardinal

theorem alg_hom_eq_of_ring_hom_lem_6 {R S A : Type} [Field R] [Field S] [Field A] [Algebra S A]
    (e : R ≃+* S) :
    @Algebra.trdeg R A _ _ ((algebraMap S A).comp e.toRingHom).toAlgebra = Algebra.trdeg S A := by
  let _ : Algebra R A := ((algebraMap S A).comp e.toRingHom).toAlgebra
  have key : ∀ s : Set A,
      AlgebraicIndependent R ((↑) : s → A) ↔ AlgebraicIndependent S ((↑) : s → A) :=
    fun s =>
    (algebraicIndependent_ringHom_iff_of_comp_eq (x := ((↑) : s → A)) e (RingHom.id A)
      Function.injective_id rfl).symm
  apply le_antisymm
  · exact ciSup_le' fun s => ((key s.1).1 s.2).cardinalMk_le_trdeg
  · exact ciSup_le' fun s => ((key s.1).2 s.2).cardinalMk_le_trdeg

theorem alg_hom_lem_108 {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω] {ι : Type}
    [Finite ι] {b : ι → Ω} (hb : IsTranscendenceBasis ℂ b) (J : Set ι) :
    ∃ ψ : ℂ →+* Ω, (∀ c, algebraMap ℂ Ω c ∈ Set.range ψ) ∧
      (∀ i ∉ J, b i ∈ Set.range ψ) ∧
      @Algebra.trdeg ℂ Ω _ _ ψ.toAlgebra = #J := by
  classical
  let L : IntermediateField ℂ Ω := IntermediateField.adjoin ℂ (b '' Jᶜ)
  let K : IntermediateField L Ω := algebraicClosure L Ω
  have aux_sym_4237 : ∀ x ∈ L, x ∈ K := fun x hx => K.algebraMap_mem (⟨x, hx⟩ : L)
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed L
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℂ Ω).injective
  have : CharZero K := RingHom.charZero (algebraMap K Ω)
  have hcont : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  have h_step_54887 : #Ω ≤ #ℂ := by
    have h1 := IsAlgClosed.cardinal_le_max_transcendence_basis' b hb
    have h2 : #ι ≤ #ℂ := (Cardinal.lt_aleph0_of_finite ι).le.trans hcont.le
    calc #Ω ≤ max (max #ℂ #ι) ℵ₀ := h1
      _ = #ℂ := by rw [max_eq_left h2, max_eq_left hcont.le]
  have h_step_5514 : #K ≤ #Ω := Cardinal.mk_le_of_injective Subtype.val_injective
  have h_step_47433 : #ℂ ≤ #K :=
    Cardinal.mk_le_of_injective
      (f := fun c : ℂ => (⟨algebraMap ℂ Ω c, aux_sym_4237 _ (L.algebraMap_mem c)⟩ : K))
      fun c c' h => (algebraMap ℂ Ω).injective (congrArg Subtype.val h)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := ℂ) (L := K) hcont
    (Cardinal.eq.mp (le_antisymm h_step_47433 (h_step_5514.trans h_step_54887)))
  have hrange : ∀ x ∈ K, x ∈ Set.range ((algebraMap K Ω).comp e.toRingHom) := fun x hx =>
    ⟨e.symm ⟨x, hx⟩, by simp⟩
  refine ⟨(algebraMap K Ω).comp e.toRingHom, fun c => hrange _ (aux_sym_4237 _ (L.algebraMap_mem c)),
    fun i hi => hrange _ (aux_sym_4237 _ (IntermediateField.subset_adjoin ℂ _ ⟨i, hi, rfl⟩)), ?_⟩
  rw [alg_hom_eq_of_ring_hom_lem_6]
  have hKL : Algebra.trdeg K Ω = Algebra.trdeg L Ω := by
    have : FaithfulSMul L K :=
      (faithfulSMul_iff_algebraMap_injective L K).mpr (algebraMap L K).injective
    have : FaithfulSMul K Ω :=
      (faithfulSMul_iff_algebraMap_injective K Ω).mpr (algebraMap K Ω).injective
    have h := trdeg_add_eq L K (A := Ω)
    rwa [trdeg_eq_zero, zero_add] at h
  have h_step_25190 : Algebra.trdeg ℂ L + Algebra.trdeg L Ω = #J + #(Jᶜ : Set ι) := by
    have : FaithfulSMul ℂ L :=
      (faithfulSMul_iff_algebraMap_injective ℂ L).mpr (algebraMap ℂ L).injective
    have : FaithfulSMul L Ω :=
      (faithfulSMul_iff_algebraMap_injective L Ω).mpr (algebraMap L Ω).injective
    rw [trdeg_add_eq ℂ L (A := Ω), ← hb.cardinalMk_eq_trdeg, Cardinal.mk_sum_compl]
  have h_step_22516 : #(Jᶜ : Set ι) ≤ Algebra.trdeg ℂ L := by
    have hi : AlgebraicIndependent ℂ
        (fun i : (Jᶜ : Set ι) =>
          (⟨b i, IntermediateField.subset_adjoin ℂ _ ⟨i, i.2, rfl⟩⟩ : L)) :=
      AlgebraicIndependent.of_comp L.val (hb.1.comp _ Subtype.val_injective)
    exact hi.cardinalMk_le_trdeg
  have h_step_22545 : #J ≤ Algebra.trdeg L Ω := by
    have h := ((AlgebraicIndependent.iff_adjoin_image_compl J).mp hb.1).2
    have h' : AlgebraicIndependent L (fun j : J => b j) := by
      open scoped algebraAdjoinAdjoin in
      exact IntermediateField.algebraicIndependent_adjoin_iff.mpr h
    exact h'.cardinalMk_le_trdeg
  have hfin : #J + #(Jᶜ : Set ι) < ℵ₀ := by
    rw [Cardinal.mk_sum_compl]; exact Cardinal.lt_aleph0_of_finite ι
  obtain ⟨n1, h1⟩ := Cardinal.lt_aleph0.mp ((self_le_add_right _ _).trans_lt (h_step_25190 ▸ hfin))
  obtain ⟨aux_sym_6544, h2⟩ := Cardinal.lt_aleph0.mp ((self_le_add_left _ _).trans_lt (h_step_25190 ▸ hfin))
  obtain ⟨aux_sym_1186, h3⟩ := Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_of_finite J)
  obtain ⟨aux_sym_9071, h4⟩ := Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_of_finite (Jᶜ : Set ι))
  rw [hKL, h2, h3]
  rw [h1, h2, h3, h4] at h_step_25190
  rw [h1, h4] at h_step_22516
  rw [h2, h3] at h_step_22545
  norm_cast at h_step_25190 h_step_22516 h_step_22545 ⊢
  omega

theorem derivation_sum_lem (hD : auxDef_10453) {Ω : Type} [Field Ω] [Algebra ℂ Ω] {ι : Type}
    [Fintype ι] [DecidableEq ι] {b : ι → Ω} (hb : IsTranscendenceBasis ℂ b) :
    ∃ p : ι → Derivation ℤ Ω Ω,
      ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap ℂ Ω c) = 0) →
        d = ∑ i, d (b i) • p i := by
  have hU := (hD ℂ Ω).1 ι b hb 0
  choose p hp using fun i => (hU (fun j => if j = i then 1 else 0)).exists
  refine ⟨p, fun d hd => ?_⟩
  have h_step_34183 : ∀ x, (∑ i, d (b i) • p i) x = ∑ i, d (b i) * p i x := fun x => by
    change Derivation.coeFnAddMonoidHom (∑ i, d (b i) • p i) x = _
    rw [map_sum, Finset.sum_apply]
    rfl
  apply (hU fun j => d (b j)).unique
  · exact ⟨fun c => by simpa using hd c, fun j => rfl⟩
  · refine ⟨fun c => ?_, fun j => ?_⟩
    · rw [h_step_34183]
      simp [(hp _).1 c]
    · rw [h_step_34183]
      simp [(hp _).2 j]

theorem finrank_eq_lem_90 (hL : AuxNs2638) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
    [AuxNs699 Ω F] (X : Frame Ω F) (hg : 2 ≤ aux_sym_2928 Ω F) :
    finrank Ω (X.R 2 0) = 3 * aux_sym_2928 Ω F - 3 := by
  have aux_sym_8921 : ((2 : ℤ) • X.K + 0 : AuxNs84 Ω F).aux_sym_377 = 2 * (2 * (aux_sym_2928 Ω F : ℤ) - 2) := by
    rw [add_zero, AuxNs84.aux_lem_9692, hL.fld_1093 Ω F X]
  have h := hL.fld_1690 Ω F ((2 : ℤ) • X.K + 0) (by rw [aux_sym_8921]; omega)
  rw [aux_sym_8921] at h
  have h' : (finrank Ω (X.R 2 0) : ℤ) = 3 * aux_sym_2928 Ω F - 3 := by
    unfold Frame.R
    rw [h]
    ring
  omega

theorem aux_lem_6323 (hL : AuxNs2638) (hP : auxDef_126) (hD : auxDef_10453) {Ω F : Type} [Field Ω]
    [Field F] [Algebra ℂ Ω] [Algebra Ω F] [hc : AuxNs699 Ω F] (X : Frame Ω F)
    (hg : 2 ≤ aux_sym_2928 Ω F) (s : ℕ) (hs : Algebra.trdeg ℂ Ω = s)
    (aux_sym_6589 : ∀ q ∈ X.R 2 0,
      (∀ (d : Derivation ℤ Ω Ω) a, aux_sym_9993 d → AuxNs1031 d a → aux_sym_1211 X a q = 0) → q = 0) :
    ∃ ψ : ℂ →+* Ω, @Algebra.trdeg ℂ Ω _ _ ψ.toAlgebra = (3 * aux_sym_2928 Ω F - 3 : ℕ) ∧
      ∀ d : Derivation ℤ Ω Ω, (∀ c, d (ψ c) = 0) → Flat F d → d = 0 := by
  classical
  have : IsAlgClosed Ω := hc.fld_78
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℂ Ω
  have : Finite B := by
    have h := hB.cardinalMk_eq_trdeg
    rw [hs] at h
    exact Cardinal.lt_aleph0_iff_finite.mp (h ▸ Cardinal.natCast_lt_aleph0)
  have : Fintype B := Fintype.ofFinite B
  let b : B → Ω := (↑)
  obtain ⟨p, aux_sym_4200⟩ := derivation_sum_lem hD hB
  obtain ⟨-, θ, aux_sym_1427, aux_sym_10493, -⟩ := hP Ω F X
  let aux_sym_425 : B → Module.Dual Ω (X.R 2 0) := fun i => θ (p i)
  have h_step_44774 : ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap ℂ Ω c) = 0) →
      θ d = ∑ i, d (b i) • aux_sym_425 i := by
    intro d hd
    conv_lhs => rw [aux_sym_4200 d hd]
    rw [map_sum]
    simp only [map_smul]
    rfl
  let W : Submodule Ω (Module.Dual Ω (X.R 2 0)) := Submodule.span Ω (Set.range aux_sym_425)
  have aux_sym_8282 : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Submodule.mem_dualCoannihilator] at hq
    have hq' : ∀ i, aux_sym_425 i q = 0 := fun i => hq _ (Submodule.subset_span ⟨i, rfl⟩)
    have h0 := aux_sym_6589 q.1 q.2 fun d a hd ha => by
      rw [aux_sym_1427 d a ha q, h_step_44774 d hd]
      simp [hq']
    exact (Submodule.mem_bot Ω).mpr (Subtype.ext h0)
  have : FiniteDimensional Ω (X.R 2 0) := hL.fld_1753 Ω F _
  have hW : finrank Ω W = 3 * aux_sym_2928 Ω F - 3 := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw [aux_sym_8282, finrank_bot, add_zero, finrank_eq_lem_90 hL X hg] at h
    exact h
  obtain ⟨κ, a, ha, h_step_26873, hli⟩ := exists_linearIndependent' Ω aux_sym_425
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = 3 * aux_sym_2928 Ω F - 3 := by
    rw [← hW, ← finrank_span_eq_card hli, h_step_26873]
  obtain ⟨ψ, h_step_47796, h_step_10191, aux_sym_6778⟩ := alg_hom_lem_108 hB (Set.range a)
  refine ⟨ψ, ?_, fun d hd hfl => ?_⟩
  · rw [aux_sym_6778, Cardinal.mk_range_eq a ha, Cardinal.mk_fintype, hcard]
  have hdψ : ∀ x ∈ Set.range ψ, d x = 0 := by
    rintro _ ⟨c, rfl⟩
    exact hd c
  have h_step_49643 : ∀ c, d (algebraMap ℂ Ω c) = 0 := fun c => hdψ _ (h_step_47796 c)
  have hout : ∀ i ∉ Set.range a, d (b i) = 0 := fun i hi => hdψ _ (h_step_10191 i hi)
  have h_step_54337 : θ d = 0 := (aux_sym_10493 d).2 hfl
  have hsum : ∑ k, d (b (a k)) • (aux_sym_425 ∘ a) k = 0 := by
    rw [← h_step_54337, h_step_44774 d h_step_49643]
    exact Fintype.sum_of_injective a ha _ _ (fun i hi => by simp [hout i hi]) fun k => rfl
  have aux_sym_3246 : ∀ i, d (b i) = 0 := by
    intro i
    by_cases hi : i ∈ Set.range a
    · obtain ⟨k, rfl⟩ := hi
      exact Fintype.linearIndependent_iff.mp hli _ hsum k
    · exact hout i hi
  calc d = ∑ i, d (b i) • p i := aux_sym_4200 d h_step_49643
    _ = 0 := by simp only [aux_sym_3246, zero_smul, Finset.sum_const_zero]

end IntermediateFieldDerivationNs45

open IntermediateFieldDerivationNs45 in
theorem aux_lem_8701 : auxDef_2297 := by
  intro hL hP hD _ hV g hg
  obtain ⟨Ω, F, _, _, _, _, _, X, s, hgen, hs, aux_sym_6589⟩ := hV g hg
  subst hgen
  obtain ⟨ψ, aux_sym_6778, hfl⟩ := aux_lem_6323 hL hP hD X hg s hs aux_sym_6589
  exact ⟨Ω, F, _, _, ψ.toAlgebra, _, inferInstance, rfl, aux_sym_6778, hfl⟩

end aux_sym_5167.AuxNs6291.AuxNs4657
