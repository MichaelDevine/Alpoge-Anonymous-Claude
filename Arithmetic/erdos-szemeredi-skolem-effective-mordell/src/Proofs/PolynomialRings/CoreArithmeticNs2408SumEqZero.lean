module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.ArtinGalois.DualSuppProdMem
public import Proofs.MatrixLinear.DualMatrixLinearLin

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual
open scoped NNReal ENNReal
open IntermediateField

variable {F E E' Ω Ω' : Type} [Field F] [Field E] [Field E'] [Field Ω] [Field Ω'] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 E]
  [Algebra ArtinGaloisStruct462 E'] [Algebra ArtinGaloisStruct462 Ω] [Algebra ArtinGaloisStruct462 Ω'] {g : ℕ}

public theorem sum_eq_zero_of_lin_indep_lem {a : F →ₐ[ArtinGaloisStruct462] Ω} {b : E →ₐ[ArtinGaloisStruct462] Ω} : PolynomialRingsNs102 a b ↔ ∀ (n : ℕ) (x : Fin n → F),
    LinearIndependent ArtinGaloisStruct462 x → ∀ y : Fin n → E, ∑ i, b (y i) * a (x i) = 0 → ∀ i, y i = 0 :=
  forall₃_congr fun _ _ _ => letI := (b : E →+* Ω).toAlgebra; Fintype.linearIndependent_iff

public theorem PolynomialRingsNs102.comp {a : F →ₐ[ArtinGaloisStruct462] Ω} {b : E →ₐ[ArtinGaloisStruct462] Ω} (h : PolynomialRingsNs102 a b) (k : E' →ₐ[ArtinGaloisStruct462] E) :
    PolynomialRingsNs102 a (b.comp k) :=
  sum_eq_zero_of_lin_indep_lem.2 fun n x hx y e i => by simpa using sum_eq_zero_of_lin_indep_lem.1 h n x hx (k ∘ y) e i

public theorem PolynomialRingsNs102.matrix_linear_prop_of_mvpoly_poly_lem {a : F →ₐ[ArtinGaloisStruct462] Ω} {b : E →ₐ[ArtinGaloisStruct462] Ω} (l : Ω →ₐ[ArtinGaloisStruct462] Ω')
    (h : PolynomialRingsNs102 (l.comp a) (l.comp b)) : PolynomialRingsNs102 a b :=
  sum_eq_zero_of_lin_indep_lem.2 fun n x hx y e => sum_eq_zero_of_lin_indep_lem.1 h n x hx y (by simpa using congrArg l e)

private theorem polynomial_rings_prop_lem_1860 (hD : ArtinGaloisNs2030) {c c' : F →ₐ[ArtinGaloisStruct462] Ω} {e : E →ₐ[ArtinGaloisStruct462] Ω} {T : Fin g → F}
    (hT : LinearRecurrenceNs4 ArtinGaloisStruct462 T) (p : IsArtinGaloisPropPred150 c e) (top : adjoin ArtinGaloisStruct462 (Set.range c' ∪ Set.range e) = ⊤) : PolynomialRingsNs102 c' e := by
  let _ := (e : E →+* Ω).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := ArtinGaloisStruct462) (S := E) (A := Ω) fun c => (e.commutes c).symm
  have := hT.2
  have ind : AlgebraicIndependent E (c ∘ T) := algebraicIndependent_iff.2 fun P hP => by
    have li := MatrixLinearNs658.matrix_linear_prop_of_lin_indep_lem_16 c e p (ArtinGaloisNs2996.supp_prod_mem_of_lin_indep_lem hT.1)
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at hP
    exact MvPolynomial.ext _ _ fun d => by_contra fun ne => ne (linearIndependent_iff'.1 li P.support P.coeff
      (by simpa [Algebra.smul_def] using hP) d (MvPolynomial.mem_support_iff.2 ne))
  let L := adjoin E (Set.range (c' ∘ T))
  have le : adjoin ArtinGaloisStruct462 (Set.range T) ≤ (L.restrictScalars ArtinGaloisStruct462).comap c' :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact subset_adjoin E _ ⟨i, rfl⟩)
  have alg : Algebra.IsAlgebraic L Ω := ⟨fun y => by
    have hy : y ∈ adjoin ArtinGaloisStruct462 (Set.range c' ∪ Set.range e) := top ▸ mem_top
    have IsAbelianHeightsLePred24 : ∀ z, e z ∈ algebraicClosure L Ω := fun z => (algebraicClosure L Ω).algebraMap_mem (algebraMap E L z)
    refine mem_algebraicClosure_iff.1 ((Subfield.closure_le (t := (algebraicClosure L Ω).toSubfield)).2 ?_ hy)
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact e.commutes z ▸ IsAbelianHeightsLePred24 _
    · exact mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral (R := adjoin ArtinGaloisStruct462 (Set.range T)) z).map_of_comp_eq
        (((c' : F →+* Ω).comp (algebraMap (adjoin ArtinGaloisStruct462 (Set.range T)) F)).codRestrict L fun t => le t.2)
        (c' : F →+* Ω) rfl)
    · exact IsAbelianHeightsLePred24 z⟩
  have := isAlgebraic_adjoin_iff_top.1 alg
  exact hD ArtinGaloisStruct462 F E Ω c' g T inferInstance
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite E (c' ∘ T) ind.cardinalMk_le_trdeg).1

public theorem polynomial_rings_eq_lem_1608 : IsCoreArithmeticEqPred2614 := by
  intro _ hD hP F _ _ G _ g T E Ψ _ _ _ _ c e a hT p
  obtain ⟨d, top⟩ := ((hP F E).2 Ψ c e).2.1.1 p
  obtain ⟨c', e', d'⟩ := G.add c (e.comp a) (d.comp a)
  obtain ⟨ι, hι⟩ := G.neg
  have top' : adjoin ArtinGaloisStruct462 (Set.range c' ∪ Set.range e) = ⊤ := by
    let L := adjoin ArtinGaloisStruct462 (Set.range c' ∪ Set.range e)
    let c₁ : F →ₐ[ArtinGaloisStruct462] L := c'.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inl ⟨y, rfl⟩)
    let e₁ : E →ₐ[ArtinGaloisStruct462] L := e.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inr ⟨y, rfl⟩)
    obtain ⟨b, hb, -⟩ := G.add c₁ ((e₁.comp a).comp ι) (.matrix_linear_prop_of_mvpoly_poly_lem L.val (d'.comp ι))
    have eq : L.val.comp b = c := G.injective _ _ (by
      rw [← G.map_pt, hb, map_add, G.map_pt, G.map_pt, show L.val.comp c₁ = c' from rfl,
        show L.val.comp ((e₁.comp a).comp ι) = (e.comp a).comp ι from rfl, ← G.map_pt (e.comp a), hι, map_neg, G.map_pt,
        AlgHom.comp_id, e', add_neg_cancel_right])
    refine eq_top_iff.2 (top ▸ adjoin_le_iff.2 ?_)
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    exacts [eq ▸ (b z).2, (e₁ z).2]
  have d₁ := polynomial_rings_prop_lem_1860 hD hT p top'
  obtain ⟨l, l₁, l₂⟩ := ((hP F E).2 Ψ c' e).2.2 Ψ c e p d₁
  have combinatorics_graph_eq_lem_462 : Function.Surjective l := fun y => by
    have : (⊤ : IntermediateField ArtinGaloisStruct462 Ψ) ≤ l.fieldRange := top' ▸ adjoin_le_iff.2 (by
      rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
      exacts [⟨c z, DFunLike.congr_fun l₁ z⟩, ⟨e z, DFunLike.congr_fun l₂ z⟩])
    exact this mem_top
  subst l₁
  exact ⟨.ofBijective l ⟨l.injective, combinatorics_graph_eq_lem_462⟩, DFunLike.congr_fun l₂, ((hP F E).2 Ψ _ e).2.1.2 ⟨d₁, top'⟩, e'⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
