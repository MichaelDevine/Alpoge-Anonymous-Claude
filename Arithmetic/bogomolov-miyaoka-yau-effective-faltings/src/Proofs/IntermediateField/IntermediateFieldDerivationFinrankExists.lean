import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs4657.IntermediateFieldDerivationNs54

open aux_sym_5167.AuxNs6291 IntermediateField Module Cardinal

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [AuxNs699 Ω F]

omit [Algebra ℂ Ω] in
theorem aux_exists_lem_296 : ∃ x : F, Transcendental Ω x := by
  obtain ⟨x, hx, -⟩ := AuxNs699.aux_sym_1031 (k := Ω) (F := F)
  exact ⟨x, hx⟩

omit [Algebra ℂ Ω] in
theorem of_ring_hom_alg_hom_lem_29 (i : Ω →+* Ω) (j : F ≃+* F)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (i c)) : AuxNs5990 i j.toRingHom := by
  obtain ⟨x, hx⟩ := aux_exists_lem_296 (Ω := Ω) (F := F)
  refine ⟨hj, ?_, ⟨j.symm x, by simpa using hx⟩⟩
  exact eq_top_iff.2 fun y _ => subset_adjoin _ _ ⟨j.symm y, by simp⟩

theorem eq_of_alg_hom_complex_lem_10 {μ : Ω} (hμ : μ ∈ aux_sym_3255 Ω F) (σ : Ω ≃ₐ[ℂ] Ω) (hσ : aux_sym_57 F (σ : Ω → Ω)) :
    σ μ = μ := by
  have := AuxNs699.fld_78 (k := Ω) (F := F)
  obtain ⟨j, hj⟩ := hσ
  exact (hμ Ω F (AlgHom.id ℂ Ω) σ.toAlgHom (RingEquiv.refl F).toRingHom j.toRingHom
    (of_ring_hom_alg_hom_lem_29 _ (RingEquiv.refl F) fun _ => rfl) (of_ring_hom_alg_hom_lem_29 _ j hj)).symm

theorem finset_lem_2 (h_step_5478 : auxDef_6647) (hS : intermediateFieldAlgHomDef_7) :
    ∃ s : Finset Ω, aux_sym_3255 Ω F ≤ adjoin ℂ (s : Set Ω) := by
  have := AuxNs699.fld_78 (k := Ω) (F := F)
  obtain ⟨s, hs⟩ := h_step_5478 Ω F 0
  refine ⟨s, fun μ hμ => (hS ℂ Ω (aux_sym_3255 Ω F) (adjoin ℂ (s : Set Ω))).2 inferInstance μ fun σ => ?_⟩
  obtain ⟨j, hj, -⟩ := hs σ.toRingEquiv fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩
  exact eq_of_alg_hom_complex_lem_10 hμ (σ.restrictScalars ℂ) ⟨j, hj⟩

omit [Algebra ℂ Ω] in
theorem aux_lem_30523 (hL : AuxNs2638) : Nonempty (Frame Ω F) := by
  obtain ⟨x, hx⟩ := aux_exists_lem_296 (Ω := Ω) (F := F)
  obtain ⟨D, hD⟩ := hL.aux_sym_4124 Ω F x fun c hc => hx (hc ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

omit [Algebra ℂ Ω] in
theorem finrank_eq_lem_90 (hL : AuxNs2638) (X : Frame Ω F) (hg : 2 ≤ aux_sym_2928 Ω F) :
    FiniteDimensional Ω (X.R 2 0) ∧ finrank Ω (X.R 2 0) = 3 * aux_sym_2928 Ω F - 3 := by
  have aux_sym_8921 : ((2 : ℤ) • X.K + 0 : AuxNs84 Ω F).aux_sym_377 = 2 * (2 * (aux_sym_2928 Ω F : ℤ) - 2) := by
    rw [add_zero, AuxNs84.aux_lem_9692, hL.fld_1093 Ω F X]
  refine ⟨hL.fld_1753 Ω F _, ?_⟩
  have h := hL.fld_1690 Ω F ((2 : ℤ) • X.K + 0) (by rw [aux_sym_8921]; omega)
  rw [aux_sym_8921] at h
  change finrank Ω (aux_sym_2217 Ω ((2 : ℤ) • X.K + 0)) = _
  omega

theorem aux_lem_11435 (hD : auxDef_10453) {n : ℕ} (μ : Fin n → Ω) (hμ : AlgebraicIndependent ℂ μ) :
    ∃ d : Fin n → Derivation ℤ Ω Ω, (∀ i, aux_sym_9993 (d i)) ∧
      ∀ i j, d i (μ j) = if j = i then 1 else 0 := by
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset (R := ℂ) hμ.to_subtype_range
  classical
  have key : ∀ i, ∃ d' : Derivation ℤ Ω Ω, aux_sym_9993 d' ∧ ∀ j, d' (μ j) = if j = i then 1 else 0 := by
    intro i
    obtain ⟨d', ⟨h0, h1⟩, -⟩ := (hD ℂ Ω).1 t (↑) ht 0 fun b => if (b : Ω) = μ i then 1 else 0
    refine ⟨d', fun c => by simpa using h0 c, fun j => ?_⟩
    rw [show μ j = ((⟨μ j, hst ⟨j, rfl⟩⟩ : t) : Ω) from rfl, h1]
    simp [hμ.injective.eq_iff, eq_comm]
  choose d hd using key
  exact ⟨d, fun i => (hd i).1, fun i j => (hd i).2 j⟩

theorem aux_lem_451 (hL : AuxNs2638) (hP : auxDef_126) (hD : auxDef_10453) (h_step_54861 : AuxNs3684) (hg : 2 ≤ aux_sym_2928 Ω F)
    {n : ℕ} (μ : Fin n → Ω) (hμ : AlgebraicIndependent ℂ μ) (hM : ∀ i, μ i ∈ aux_sym_3255 Ω F) :
    n ≤ 3 * aux_sym_2928 Ω F - 3 := by
  obtain ⟨X⟩ := aux_lem_30523 (Ω := Ω) (F := F) hL
  obtain ⟨hfin, hrank⟩ := finrank_eq_lem_90 hL X hg
  obtain ⟨-, θ, -, hθ, -, -⟩ := hP Ω F X
  obtain ⟨d, aux_sym_8385, h_step_35907⟩ := aux_lem_11435 hD μ hμ
  by_contra hn
  have hli : ¬ LinearIndependent Ω (fun i => θ (d i)) := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Module.finrank_linearMap, hrank, finrank_self] at this
    simp at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hli
  have aux_sym_10493 : Flat F (∑ j, c j • d j) := (hθ _).1 (by simpa [map_sum, map_smul] using hc)
  have h_step_497 : aux_sym_9993 (∑ j, c j • d j) := fun z => by
    simp [aux_sym_8385 _ z]
  have := h_step_54861 Ω F hg _ h_step_497 aux_sym_10493 (μ i) (hM i)
  simp [h_step_35907] at this
  exact hi this

theorem aux_le_lem_8484 (hL : AuxNs2638) (hP : auxDef_126) (hD : auxDef_10453) (h_step_54861 : AuxNs3684) (hg : 2 ≤ aux_sym_2928 Ω F) :
    Algebra.trdeg ℂ (aux_sym_3255 Ω F) ≤ (3 * aux_sym_2928 Ω F - 3 : ℕ) := by
  have : FaithfulSMul ℂ (aux_sym_3255 Ω F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap ℂ _).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℂ (aux_sym_3255 Ω F)
  rw [← hs.cardinalMk_eq_trdeg]
  by_contra h
  have h' : #(Fin (3 * aux_sym_2928 Ω F - 3 + 1)) ≤ #s := by
    rw [mk_fin, Nat.cast_succ, ← succ_natCast]
    exact Order.succ_le_of_lt (not_le.1 h)
  obtain ⟨e⟩ := (le_def _ _).1 h'
  have hind := (hs.1.comp e e.injective).map' (f := (aux_sym_3255 Ω F).val) Subtype.val_injective
  have := aux_lem_451 hL hP hD h_step_54861 hg _ hind fun i => (e i : aux_sym_3255 Ω F).2
  omega

end IntermediateFieldDerivationNs54

theorem aux_lem_21699 : auxDef_7859 := by
  intro hL hP hD h_step_5478 _ h_step_54861 hS Ω F _ _ _ _ _ hg
  obtain ⟨s, hs⟩ := IntermediateFieldDerivationNs54.finset_lem_2 (Ω := Ω) (F := F) h_step_5478 hS
  exact ⟨(hS ℂ Ω _ _).1 hs ⟨s, rfl⟩, IntermediateFieldDerivationNs54.aux_le_lem_8484 hL hP hD h_step_54861 hg⟩

end aux_sym_5167.AuxNs6291.AuxNs4657
