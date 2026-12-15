module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
open Arithmetic2.AbelianHeights.Dual Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open scoped NNReal Cardinal

namespace PolynomialRingsNs370

theorem polynomial_rings_prop_lem_1144 (K : Type) [Field K] [Algebra K ℂ] [Countable K] (g : ℕ) :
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

variable {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 ℂ] {g : ℕ}

theorem polynomial_rings_eq_lem_2474 {T : Fin g → F} (hT : LinearRecurrenceNs4 ArtinGaloisStruct462 T) {t : Fin g → ℂ}
    (ht : AlgebraicIndependent ArtinGaloisStruct462 t) : ∃ a : F →ₐ[ArtinGaloisStruct462] ℂ, a ∘ T = t := by
  obtain ⟨hind, hfin⟩ := hT
  have : Algebra.IsAlgebraic (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T)) F := Algebra.IsAlgebraic.of_finite _ _
  let f : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T) →ₐ[ArtinGaloisStruct462] ℂ := (IntermediateField.val _).comp
    (ht.aevalEquivField.toAlgHom.comp hind.aevalEquivField.symm.toAlgHom)
  obtain ⟨a, ha⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := ArtinGaloisStruct462) (L := IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T)) (M := ℂ) (E := F) f
  refine ⟨a, funext fun i => ?_⟩
  have hTi : T i ∈ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  have hX : hind.aevalEquivField.symm ⟨T i, hTi⟩ =
      algebraMap (MvPolynomial (Fin g) ArtinGaloisStruct462) (FractionRing (MvPolynomial (Fin g) ArtinGaloisStruct462)) (MvPolynomial.X i) := by
    rw [AlgEquiv.symm_apply_eq]
    ext
    simp
  have := congrArg (fun φ => φ ⟨T i, hTi⟩) ha
  simp only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hX] at this
  exact (by simpa using this :
    AlgHom.domRestrict (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T)) a ⟨T i, hTi⟩ = t i)

end PolynomialRingsNs370

theorem polynomial_rings_eq_lem_2738 : CoreArithmeticStruct526 → ArtinGaloisStruct112 → IsArtinGaloisExistsPred534 := by
  intro k extend _ F _ _ s v g T B w hT hB hw h_mem_hyp_2510
  obtain ⟨t, ht⟩ := PolynomialRingsNs370.polynomial_rings_prop_lem_1144 B g
  obtain ⟨a, ha⟩ := PolynomialRingsNs370.polynomial_rings_eq_lem_2474 hT.frame.basis
    (ht.restrictScalars (algebraMap ArtinGaloisStruct462 B).injective)
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T)) F := by
    have := hT.frame.basis.2
    have : Algebra.IsAlgebraic (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T)) F :=
      Algebra.IsAlgebraic.of_finite _ _
    infer_instance
  have hdis : CoreArithmeticNs2408.PolynomialRingsNs102 a B.val := fun n x hx =>
    k.core_arithmetic_eq_lem_14234 ArtinGaloisStruct462 F B ℂ a g T hsep (ha ▸ ht) n x hx
  obtain ⟨Φ, _, _, i₁, i₂, mvpoly_poly_tot_deg_le_lem_206⟩ := (k.core_arithmetic_eq_lem_20940 F B).1 g T hT.frame.basis
  obtain ⟨l, hl₁, hl₂⟩ := ((k.core_arithmetic_eq_lem_20940 F B).2 ℂ a B.val).2.2 Φ i₁ i₂ mvpoly_poly_tot_deg_le_lem_206 hdis
  have hu : IsArtinGaloisExistsPred20 s (mvpolyPolyDerivDef_50 w B.val) := ⟨fun c => by simpa using hw c, fun y => h_mem_hyp_2510 y y.2⟩
  obtain ⟨w₀, -, hw₁, hw₂, -⟩ := k.core_arithmetic_eq_lem_17700 F B Φ i₁ i₂ s g v (mvpolyPolyDerivDef_50 w B.val) mvpoly_poly_tot_deg_le_lem_206 ⟨T, hT⟩ hu
  obtain ⟨w', hw'⟩ := extend Φ (l : Φ →+* ℂ) w₀
  refine ⟨a, w', ha ▸ ht, fun y => ?_, fun y hy => ?_⟩
  · rw [← hl₁, ← hw₁]
    exact hw' (i₁ y)
  · have h := hw' (i₂ ⟨y, hy⟩)
    have h₂ := congrArg (fun u : Valuation B ℝ≥0 => u ⟨y, hy⟩) hw₂
    simp only [AlgHom.coe_toRingHom] at h h₂
    rw [← AlgHom.comp_apply, hl₂] at h
    exact h.trans h₂

end Arithmetic2.AbelianHeights.RelativeForm
