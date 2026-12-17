module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open aux_sym_5167.aux_sym_6953.Dual aux_sym_5167.aux_sym_6953.AuxNs4104
open scoped NNReal Cardinal

namespace IntermediateFieldValuationNs12

theorem aux_exists_lem_320 (K : Type) [Field K] [Algebra K ℂ] [Countable K] (g : ℕ) :
    ∃ t : Fin g → ℂ, AlgebraicIndependent K t := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K ℂ
  have : Infinite ι := by
    by_contra hfin
    have : Finite ι := not_infinite_iff_finite.mp hfin
    have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) ℂ := hx.isAlgebraic
    have hA : #(Algebra.adjoin K (Set.range x)) ≤ ℵ₀ := by
      rw [← Cardinal.mk_congr hx.1.aevalEquiv.toEquiv]
      refine MvPolynomial.cardinalMk_le_max.trans (max_le (max_le ?_ ?_) le_rfl)
      · exact Cardinal.mk_le_aleph0
      · exact Cardinal.mk_le_aleph0
    have hC := (Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin K (Set.range x)) ℂ).trans
      (max_le hA le_rfl)
    exact not_countable_complex (Cardinal.mk_le_aleph0_iff.mp (by simpa using hC)).to_set
  let e : Fin g ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  exact ⟨x ∘ e, hx.1.comp e e.injective⟩

variable {F : Type} [Field F] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 ℂ] {g : ℕ}

theorem alg_hom_complex_eq_lem_11 {T : Fin g → F} (hT : AuxNs146 aux_sym_7787 T) {t : Fin g → ℂ}
    (ht : AlgebraicIndependent aux_sym_7787 t) : ∃ a : F →ₐ[aux_sym_7787] ℂ, a ∘ T = t := by
  obtain ⟨hind, hfin⟩ := hT
  have : Algebra.IsAlgebraic (IntermediateField.adjoin aux_sym_7787 (Set.range T)) F := Algebra.IsAlgebraic.of_finite _ _
  let f : IntermediateField.adjoin aux_sym_7787 (Set.range T) →ₐ[aux_sym_7787] ℂ := (IntermediateField.val _).comp
    (ht.aevalEquivField.toAlgHom.comp hind.aevalEquivField.symm.toAlgHom)
  obtain ⟨a, ha⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := aux_sym_7787) (L := IntermediateField.adjoin aux_sym_7787 (Set.range T)) (M := ℂ) (E := F) f
  refine ⟨a, funext fun i => ?_⟩
  have hTi : T i ∈ IntermediateField.adjoin aux_sym_7787 (Set.range T) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  have hX : hind.aevalEquivField.symm ⟨T i, hTi⟩ =
      algebraMap (MvPolynomial (Fin g) aux_sym_7787) (FractionRing (MvPolynomial (Fin g) aux_sym_7787)) (MvPolynomial.X i) := by
    rw [AlgEquiv.symm_apply_eq]
    ext
    simp
  have := congrArg (fun φ => φ ⟨T i, hTi⟩) ha
  simp only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hX] at this
  exact (by simpa using this :
    AlgHom.domRestrict (IntermediateField.adjoin aux_sym_7787 (Set.range T)) a ⟨T i, hTi⟩ = t i)

end IntermediateFieldValuationNs12

theorem aux_lem_12378 : AuxStruct341 → valuationRingHomComplexDef → intermediateFieldValuationAlgHomDef_3 := by
  intro k extend _ F _ _ s v g T B w hT hB hw h_step_32377
  obtain ⟨t, ht⟩ := IntermediateFieldValuationNs12.aux_exists_lem_320 B g
  obtain ⟨a, ha⟩ := IntermediateFieldValuationNs12.alg_hom_complex_eq_lem_11 hT.frame.basis
    (ht.restrictScalars (algebraMap aux_sym_7787 B).injective)
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin aux_sym_7787 (Set.range T)) F := by
    have := hT.frame.basis.2
    have : Algebra.IsAlgebraic (IntermediateField.adjoin aux_sym_7787 (Set.range T)) F :=
      Algebra.IsAlgebraic.of_finite _ _
    infer_instance
  have hdis : AuxNs4104.AuxNs412 a B.val := fun n x hx =>
    k.aux_sym_6231 aux_sym_7787 F B ℂ a g T hsep (ha ▸ ht) n x hx
  obtain ⟨Φ, _, _, i₁, i₂, aux_sym_8200⟩ := (k.aux_sym_8998 F B).1 g T hT.frame.basis
  obtain ⟨l, hl₁, hl₂⟩ := ((k.aux_sym_8998 F B).2 ℂ a B.val).2.2 Φ i₁ i₂ aux_sym_8200 hdis
  have hu : valuationAlgHomNnrealDef s (aux_sym_6637 w B.val) := ⟨fun c => by simpa using hw c, fun y => h_step_32377 y y.2⟩
  obtain ⟨w₀, -, hw₁, hw₂, -⟩ := k.aux_sym_7636 F B Φ i₁ i₂ s g v (aux_sym_6637 w B.val) aux_sym_8200 ⟨T, hT⟩ hu
  obtain ⟨w', hw'⟩ := extend Φ (l : Φ →+* ℂ) w₀
  refine ⟨a, w', ha ▸ ht, fun y => ?_, fun y hy => ?_⟩
  · rw [← hl₁, ← hw₁]
    exact hw' (i₁ y)
  · have h := hw' (i₂ ⟨y, hy⟩)
    have h₂ := congrArg (fun u : Valuation B ℝ≥0 => u ⟨y, hy⟩) hw₂
    simp only [AlgHom.coe_toRingHom] at h h₂
    rw [← AlgHom.comp_apply, hl₂] at h
    exact h.trans h₂

end aux_sym_5167.aux_sym_6953.AuxNs108
