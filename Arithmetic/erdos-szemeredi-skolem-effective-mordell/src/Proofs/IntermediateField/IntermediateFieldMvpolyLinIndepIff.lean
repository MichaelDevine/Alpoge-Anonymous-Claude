module
public import Proofs.General.AuxDefs20
public import Proofs.IntermediateField.IntermediateFieldMvpolyLinIndepMem2
public import Proofs.LinearMap.LinIndepLinearMapRingHom

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual
open scoped NNReal ENNReal
open IntermediateField

variable {F E E' Ω Ω' : Type} [Field F] [Field E] [Field E'] [Field Ω] [Field Ω'] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 E]
  [Algebra aux_sym_7787 E'] [Algebra aux_sym_7787 Ω] [Algebra aux_sym_7787 Ω'] {g : ℕ}

public theorem lin_indep_sum_iff_of_alg_hom_lem {a : F →ₐ[aux_sym_7787] Ω} {b : E →ₐ[aux_sym_7787] Ω} : AuxNs412 a b ↔ ∀ (n : ℕ) (x : Fin n → F),
    LinearIndependent aux_sym_7787 x → ∀ y : Fin n → E, ∑ i, b (y i) * a (x i) = 0 → ∀ i, y i = 0 :=
  forall₃_congr fun _ _ _ => letI := (b : E →+* Ω).toAlgebra; Fintype.linearIndependent_iff

public theorem AuxNs412.comp {a : F →ₐ[aux_sym_7787] Ω} {b : E →ₐ[aux_sym_7787] Ω} (h : AuxNs412 a b) (k : E' →ₐ[aux_sym_7787] E) :
    AuxNs412 a (b.comp k) :=
  lin_indep_sum_iff_of_alg_hom_lem.2 fun n x hx y e i => by simpa using lin_indep_sum_iff_of_alg_hom_lem.1 h n x hx (k ∘ y) e i

public theorem AuxNs412.aux_lem_51 {a : F →ₐ[aux_sym_7787] Ω} {b : E →ₐ[aux_sym_7787] Ω} (l : Ω →ₐ[aux_sym_7787] Ω')
    (h : AuxNs412 (l.comp a) (l.comp b)) : AuxNs412 a b :=
  lin_indep_sum_iff_of_alg_hom_lem.2 fun n x hx y e => lin_indep_sum_iff_of_alg_hom_lem.1 h n x hx y (by simpa using congrArg l e)

private theorem of_alg_hom_lem_206 (hD : AuxNs4365) {c c' : F →ₐ[aux_sym_7787] Ω} {e : E →ₐ[aux_sym_7787] Ω} {T : Fin g → F}
    (hT : AuxNs146 aux_sym_7787 T) (p : ringHomAlgHomDef_68 c e) (top : adjoin aux_sym_7787 (Set.range c' ∪ Set.range e) = ⊤) : AuxNs412 c' e := by
  let _ := (e : E →+* Ω).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := aux_sym_7787) (S := E) (A := Ω) fun c => (e.commutes c).symm
  have := hT.2
  have ind : AlgebraicIndependent E (c ∘ T) := algebraicIndependent_iff.2 fun P hP => by
    have li := AuxNs1694.of_lin_indep_lem_7 c e p (AuxNs6533.lin_indep_lem_41 hT.1)
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at hP
    exact MvPolynomial.ext _ _ fun d => by_contra fun ne => ne (linearIndependent_iff'.1 li P.support P.coeff
      (by simpa [Algebra.smul_def] using hP) d (MvPolynomial.mem_support_iff.2 ne))
  let L := adjoin E (Set.range (c' ∘ T))
  have le : adjoin aux_sym_7787 (Set.range T) ≤ (L.restrictScalars aux_sym_7787).comap c' :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact subset_adjoin E _ ⟨i, rfl⟩)
  have alg : Algebra.IsAlgebraic L Ω := ⟨fun y => by
    have hy : y ∈ adjoin aux_sym_7787 (Set.range c' ∪ Set.range e) := top ▸ mem_top
    have aux_sym_2745 : ∀ z, e z ∈ algebraicClosure L Ω := fun z => (algebraicClosure L Ω).algebraMap_mem (algebraMap E L z)
    refine mem_algebraicClosure_iff.1 ((Subfield.closure_le (t := (algebraicClosure L Ω).toSubfield)).2 ?_ hy)
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact e.commutes z ▸ aux_sym_2745 _
    · exact mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral (R := adjoin aux_sym_7787 (Set.range T)) z).map_of_comp_eq
        (((c' : F →+* Ω).comp (algebraMap (adjoin aux_sym_7787 (Set.range T)) F)).codRestrict L fun t => le t.2)
        (c' : F →+* Ω) rfl)
    · exact aux_sym_2745 z⟩
  have := isAlgebraic_adjoin_iff_top.1 alg
  exact hD aux_sym_7787 F E Ω c' g T inferInstance
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite E (c' ∘ T) ind.cardinalMk_le_trdeg).1

public theorem aux_lem_7554 : auxDef_12244 := by
  intro _ hD hP F _ _ G _ g T E Ψ _ _ _ _ c e a hT p
  obtain ⟨d, top⟩ := ((hP F E).2 Ψ c e).2.1.1 p
  obtain ⟨c', e', d'⟩ := G.add c (e.comp a) (d.comp a)
  obtain ⟨ι, hι⟩ := G.neg
  have top' : adjoin aux_sym_7787 (Set.range c' ∪ Set.range e) = ⊤ := by
    let L := adjoin aux_sym_7787 (Set.range c' ∪ Set.range e)
    let c₁ : F →ₐ[aux_sym_7787] L := c'.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inl ⟨y, rfl⟩)
    let e₁ : E →ₐ[aux_sym_7787] L := e.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inr ⟨y, rfl⟩)
    obtain ⟨b, hb, -⟩ := G.add c₁ ((e₁.comp a).comp ι) (.aux_lem_51 L.val (d'.comp ι))
    have eq : L.val.comp b = c := G.injective _ _ (by
      rw [← G.map_pt, hb, map_add, G.map_pt, G.map_pt, show L.val.comp c₁ = c' from rfl,
        show L.val.comp ((e₁.comp a).comp ι) = (e.comp a).comp ι from rfl, ← G.map_pt (e.comp a), hι, map_neg, G.map_pt,
        AlgHom.comp_id, e', add_neg_cancel_right])
    refine eq_top_iff.2 (top ▸ adjoin_le_iff.2 ?_)
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    exacts [eq ▸ (b z).2, (e₁ z).2]
  have d₁ := of_alg_hom_lem_206 hD hT p top'
  obtain ⟨l, l₁, l₂⟩ := ((hP F E).2 Ψ c' e).2.2 Ψ c e p d₁
  have aux_sym_1139 : Function.Surjective l := fun y => by
    have : (⊤ : IntermediateField aux_sym_7787 Ψ) ≤ l.fieldRange := top' ▸ adjoin_le_iff.2 (by
      rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
      exacts [⟨c z, DFunLike.congr_fun l₁ z⟩, ⟨e z, DFunLike.congr_fun l₂ z⟩])
    exact this mem_top
  subst l₁
  exact ⟨.ofBijective l ⟨l.injective, aux_sym_1139⟩, DFunLike.congr_fun l₂, ((hP F E).2 Ψ _ e).2.1.2 ⟨d₁, top'⟩, e'⟩

end aux_sym_5167.aux_sym_6953.AuxNs4104
