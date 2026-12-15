module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmetic2070
public import Proofs.ArtinGalois.CoreArithmeticNs70IdealNormIdeal
public import Proofs.ArtinGalois.CoreArithmeticNs70ArtinGaloisPrime
public import Proofs.ArtinGalois.CoreArithmeticNs70ArtinGaloisEq
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

@[expose] public section

namespace ArtinDedekindLSeries.WittSubspaceNs1140.ZetaLSeriesNs16

open NumberField NumberField.InfinitePlace Complex

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem artin_galois_iff_lem_348 (K' : Subgroup Gal(M/ℚ)) :
    artinGaloisDef_436 (IntermediateField.fixedField K') M = K' := by
  refine Eq.trans ?_ (IntermediateField.fixingSubgroup_fixedField K')
  ext σ
  change (∀ x : IntermediateField.fixedField K', σ (algebraMap _ M x) = algebraMap _ M x) ↔
    σ ∈ _root_.fixingSubgroup Gal(M/ℚ) ((IntermediateField.fixedField K' : Set M))
  rw [mem_fixingSubgroup_iff]
  exact ⟨fun h y hy => h ⟨y, hy⟩, fun h x => h x x.2⟩

theorem artin_galois_eq_lem_9696 {H H' : Subgroup Gal(M/ℚ)} (h : H = H') :
    artinGaloisDef_1276 H (1 : H →* ℂˣ) = artinGaloisDef_1276 H' (1 : H' →* ℂˣ) := by
  subst h
  rfl

theorem artin_galois_exists_of_inf_place_galois_lem {E : Type} [Field E] [NumberField E] [Algebra E M] [IsGalois E M]
    (v : {v : InfinitePlace E // v.IsReal}) :
    ∃ (φ : M →+* ℂ) (τ : Gal(M/E)), φ.comp (algebraMap E M) = v.1.embedding ∧
      ComplexEmbedding.IsConj φ τ := by
  have h1 := ComplexEmbedding.lift_comp_algebraMap M v.1.embedding
  have h2 : (ComplexEmbedding.conjugate (ComplexEmbedding.lift M v.1.embedding)).comp
      (algebraMap E M) = (ComplexEmbedding.lift M v.1.embedding).comp (algebraMap E M) := by
    rw [ComplexEmbedding.conjugate_comp, h1]
    exact ComplexEmbedding.isReal_iff.1 (isReal_iff.1 v.2)
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
    (ComplexEmbedding.lift M v.1.embedding)
    (ComplexEmbedding.conjugate (ComplexEmbedding.lift M v.1.embedding)) h2.symm
  exact ⟨_, σ.symm, h1, hσ.symm⟩

theorem DedekindZetaStruct (hR : InfPlaceGaloisIdealStruct) (K' : Subgroup Gal(M/ℚ)) (φ : M →+* ℂ)
    (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) :
    ∃ (M' : Type) (_ : Field M') (_ : NumberField M'),
      (∀ s : ℂ, 1 < s.re →
        Complex.exp (repSumDef (artinGaloisDef_1276 K' (1 : K' →* ℂˣ)) s) = dedekindZeta M' s) ∧
      ((nrRealPlaces M' + nrComplexPlaces M' : ℕ) : ℂ) =
        (artinGaloisDef_1276 K' (1 : K' →* ℂˣ) 1 + artinGaloisDef_1276 K' (1 : K' →* ℂˣ) τ) / 2 ∧
      ((nrComplexPlaces M' : ℕ) : ℂ) =
        (artinGaloisDef_1276 K' (1 : K' →* ℂˣ) 1 - artinGaloisDef_1276 K' (1 : K' →* ℂˣ) τ) / 2 := by
  refine ⟨IntermediateField.fixedField K', inferInstance, inferInstance, ?_⟩
  have hsub := artin_galois_iff_lem_348 K'
  have hind : artinGaloisDef_1276 K' (1 : K' →* ℂˣ) = combinatorics_graph_prop_lem_596 (artinGaloisDef_436 (IntermediateField.fixedField K') M)
      (galoisDef_2 (fun _ : Gal(M/IntermediateField.fixedField K') => (1 : ℂ))) := by
    rw [← artin_galois_eq_lem_9696 hsub]
    funext g
    simp only [artinGaloisDef_1276, MonoidHom.one_apply, Units.val_one]
    rfl
  obtain ⟨c, -, hc⟩ := hR (IntermediateField.fixedField K') M
    (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)
  have h_eq_hyp_6764 : c.inf_place_fld.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨φ', τ', hφ', hτ'⟩ := artin_galois_exists_of_inf_place_galois_lem (M := M) v
    exact (hc v φ' τ' hφ' hτ').1 core_arithmetic_eq_lem_15176 (MonoidHom.one_apply τ')
  have hch : artinGaloisDef_1276 (artinGaloisDef_436 (IntermediateField.fixedField K') M)
      (galoisDef_6 (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)) =
        artinGaloisDef_1276 K' (1 : K' →* ℂˣ) := by
    rw [show galoisDef_6 (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ) = 1 from
      MonoidHom.one_comp _]
    exact artin_galois_eq_lem_9696 hsub
  obtain ⟨g1, g2⟩ := CoreArithmeticNs70.card_eq_lem_154 (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)
    c hc φ τ hτ
  rw [h_eq_hyp_6764, Nat.sub_zero, hch] at g1
  rw [h_eq_hyp_6764, zero_add, hch] at g2
  refine ⟨fun s hs => ?_, g1, g2⟩
  rw [hind, CoreArithmeticNs70.artin_galois_prop_of_galois_lem_28 _ hs, CoreArithmeticNs70.dedekind_zeta_eq_of_galois_lem hs]

end ArtinDedekindLSeries.WittSubspaceNs1140.ZetaLSeriesNs16
