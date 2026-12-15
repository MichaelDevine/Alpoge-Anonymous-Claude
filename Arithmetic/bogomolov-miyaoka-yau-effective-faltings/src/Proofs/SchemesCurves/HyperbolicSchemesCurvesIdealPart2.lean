import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart3
import Proofs.SchemesCurves.SchemesCurvesNs640SchemesCurvesEqPart2
import Proofs.CombinatoricsGraph.SchemesCurvesNs640IdealEq98

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic2.V.SchemeSetting Arithmetic2.Hyperbolic.SchemesCurvesNs640

namespace Arithmetic2.Hyperbolic

theorem schemes_curves_prop_of_ideal_scheme_lem_110 (h_step_hyp_47444 : IdealStruct44) {k K : Type} [Field k] [Field K] [Algebra k K]
    (Y : ArtinGaloisNs80 k K) {X X' : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k))
    (η : Spec (CommRingCat.of K) ⟶ X) (π : X' ⟶ X) (J : X.IdealSheafData)
    (hR : ∃ ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X,
      (∀ b, IsOpenImmersion (ι b) ∧
        ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.artin_galois_eq_lem_7100 b))) ∧
        Spec.map (CommRingCat.ofHom (Y.artin_galois_eq_lem_7100 b).val.toRingHom) ≫ ι b = η) ∧
      (∀ x : X, ∃ b q, (ι b).base q = x) ∧
      ∀ b c (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
        (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.artin_galois_eq_lem_7100 b) ∉ q.asIdeal)
    (hπ : SchemesCurvesNs936.SchemesCurvesNs742 π J) (coeff_ne_zero_of_val_lem : Nonempty X') :
    ∃ (Y' : ArtinGaloisNs80 k K) (η' : Spec (CommRingCat.of K) ⟶ X'),
      (∃ ι' : ∀ b, Spec (CommRingCat.of (Y'.artin_galois_eq_lem_7100 b)) ⟶ X',
        (∀ b, IsOpenImmersion (ι' b) ∧
          ι' b ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y'.artin_galois_eq_lem_7100 b))) ∧
          Spec.map (CommRingCat.ofHom (Y'.artin_galois_eq_lem_7100 b).val.toRingHom) ≫ ι' b = η') ∧
        (∀ x : X', ∃ b q, (ι' b).base q = x) ∧
        ∀ b c (q : PrimeSpectrum (Y'.artin_galois_eq_lem_7100 b)), (∃ q', (ι' c).base q' = (ι' b).base q) ↔
          (⟨Y'.x c / Y'.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y'.artin_galois_eq_lem_7100 b) ∉ q.asIdeal) ∧
      η' ≫ π = η ∧ ∀ b', ∃ b, Y.artin_galois_eq_lem_7100 b ≤ Y'.artin_galois_eq_lem_7100 b' := by
  obtain ⟨ι, hι, hcov, h_mem_hyp_1504⟩ := hR
  have hopen : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.artin_galois_eq_lem_7100 b).val.toRingHom) ≫ ι b = η :=
    fun b => (hι b).2.2
  obtain ⟨R, e, g, a, hga⟩ :=
    h_step_hyp_47444 k K Y (fun b => idealIdealDef_8 J (ι b)) (schemes_curves_prop_of_ideal_prime_lem_22 ι hopen η hη h_mem_hyp_1504 J)
  have hne' : ∃ l, g l ≠ 0 := by
    obtain ⟨x'⟩ := coeff_ne_zero_of_val_lem
    obtain ⟨i, q, hq⟩ := hcov (π.base x')
    have := hopen i
    have hx : x' ∈ π ⁻¹ᵁ (ι i ''ᵁ ⊤) := ⟨q, trivial, hq⟩
    obtain ⟨l, -, -, -, -, -, hl⟩ := schemes_curves_exists_of_ideal_lem_18 hπ (hga i).2 hx
    refine ⟨l, fun h => hl (Subtype.ext ?_)⟩
    rw [(hga i).1 l, h, zero_div]
    rfl
  obtain ⟨G, hG⟩ := ideal_eq_lem_98 (fun b => idealIdealDef_8 J (ι b)) g a (fun b => (hga b).1)
    (fun b => (hga b).2) hne'
  refine ⟨G.convexMeasureDef_26,
    Spec.map (CommRingCat.ofHom (G.convexMeasureDef_26.artin_galois_eq_lem_7100 0).val.toRingHom) ≫ idealDef_230 hπ ι G hG 0,
    ⟨idealDef_230 hπ ι G hG, fun j => ⟨schemes_curves_prop_of_ideal_lem_106 hπ ι hopen G hG j,
      schemes_curves_eq_of_ideal_lem_84 hπ ι G hG (fun b => (hι b).2.1) j,
      schemes_curves_eq_of_ideal_lem_16 hπ ι η hη G hG j⟩,
    schemes_curves_exists_of_ideal_lem_20 hπ ι hopen G hG hcov, schemes_curves_prop_of_ideal_prime_lem_18 hπ ι hopen η hη h_mem_hyp_1504 G hG⟩,
    ?_, fun j => ⟨G.polynomialRingsDef_72 j, G.core_arithmetic_le_lem_1126 j⟩⟩
  rw [Category.assoc, schemes_curves_eq_of_ideal_lem_336, schemesCurvesDef_230, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  exact hη (G.polynomialRingsDef_72 0)

theorem schemes_curves_eq_lem_3294 : IsCoreArithmeticEqPred232 := by
  intro h_step_hyp_47444 k K _ _ _ Y X X' f π J hR hπ coeff_ne_zero_of_val_lem
  obtain ⟨ι, η, hR'⟩ := hR
  obtain ⟨Y', η', ⟨ι', hR''⟩, -, -⟩ := schemes_curves_prop_of_ideal_scheme_lem_110 h_step_hyp_47444 Y f η π J ⟨ι, hR'⟩ hπ coeff_ne_zero_of_val_lem
  exact ⟨Y', ι', η', hR''⟩

end Arithmetic2.Hyperbolic
