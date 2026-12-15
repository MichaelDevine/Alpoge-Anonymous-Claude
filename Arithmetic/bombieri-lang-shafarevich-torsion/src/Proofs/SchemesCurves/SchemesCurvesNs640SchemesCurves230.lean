import Proofs.SchemesCurves.SchemesCurvesNs640SchemesCurvesIdealPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3794Index

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.SchemesCurvesNs640

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}} {Y : ArtinGaloisNs80 k K}

def schemesCurvesDef_230 (ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X) (G : CoreArithmeticNs3794 Y)
    (j : Fin (G.convexMeasureDef_26.M + 1)) : Spec (CommRingCat.of (G.convexMeasureDef_26.artin_galois_eq_lem_7100 j)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (G.core_arithmetic_le_lem_1126 j)).toRingHom) ≫ ι (G.polynomialRingsDef_72 j)

theorem ideal_ne_zero_lem_10 (G : CoreArithmeticNs3794 Y) (i : Fin (Y.M + 1)) (l : Fin (G.R + 1)) : G.a i l ≠ 0 := fun h =>
  G.artin_galois_ne_zero_lem_818 i l (by rw [h]; rfl)

theorem schemes_curves_prop_of_ideal_lem_394 {J : X.IdealSheafData}
    (ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X) (G : CoreArithmeticNs3794 Y)
    (hG : ∀ b, idealIdealDef_8 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.convexMeasureDef_26.M + 1)) : SchemesCurvesNs936.SchemesCurvesNs714 (J.comap (schemesCurvesDef_230 ι G j)) := by
  refine schemes_curves_prop_of_ideal_lem_150 J (ι (G.polynomialRingsDef_72 j)) (G.a (G.polynomialRingsDef_72 j)) (hG _) _
    (G.coreArithmeticDef_208 j) ?_ ?_
  · intro h
    apply G.artin_galois_ne_zero_lem_818 (G.polynomialRingsDef_72 j) (G.coreArithmeticDef_208 j)
    have := congrArg Subtype.val h
    simpa using this
  · intro m
    refine ⟨⟨G.g m / G.g (G.coreArithmeticDef_208 j), G.core_arithmetic_mem_lem_460 j m⟩, Subtype.ext ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion,
      MulMemClass.coe_mul]
    rw [mul_comm]
    exact (G.core_arithmetic_ne_zero_lem_6 _ _ _).symm

def idealDef_230 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemesCurvesNs936.SchemesCurvesNs742 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X) (G : CoreArithmeticNs3794 Y)
    (hG : ∀ b, idealIdealDef_8 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.convexMeasureDef_26.M + 1)) : Spec (CommRingCat.of (G.convexMeasureDef_26.artin_galois_eq_lem_7100 j)) ⟶ X' :=
  (hπ.2 _ (schemesCurvesDef_230 ι G j) (schemes_curves_prop_of_ideal_lem_394 ι G hG j)).exists.choose

theorem schemes_curves_eq_of_ideal_lem_336 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemesCurvesNs936.SchemesCurvesNs742 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X) (G : CoreArithmeticNs3794 Y)
    (hG : ∀ b, idealIdealDef_8 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.convexMeasureDef_26.M + 1)) : idealDef_230 hπ ι G hG j ≫ π = schemesCurvesDef_230 ι G j :=
  (hπ.2 _ (schemesCurvesDef_230 ι G j) (schemes_curves_prop_of_ideal_lem_394 ι G hG j)).exists.choose_spec

theorem schemes_curves_prop_of_ideal_lem_106 {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : SchemesCurvesNs936.SchemesCurvesNs742 π J) (ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (G : CoreArithmeticNs3794 Y)
    (hG : ∀ b, idealIdealDef_8 J (ι b) = Ideal.span (Set.range (G.a b))) (j : Fin (G.convexMeasureDef_26.M + 1)) :
    IsOpenImmersion (idealDef_230 hπ ι G hG j) := by
  have := hopen (G.polynomialRingsDef_72 j)
  exact schemes_curves_prop_of_ideal_lem_264 hπ (G.core_arithmetic_le_lem_1126 j) (hG _) (fun m => G.g m / G.g (G.coreArithmeticDef_208 j))
    (G.core_arithmetic_mem_lem_460 j) (G.coreArithmeticDef_208 j) (fun m => G.core_arithmetic_ne_zero_lem_6 _ _ _) (G.core_arithmetic_mem_lem_54 j)
    (ideal_ne_zero_lem_10 G _ _) (schemes_curves_eq_of_ideal_lem_336 hπ ι G hG j)

theorem schemes_curves_prop_of_ideal_lem_180 {J : X.IdealSheafData}
    (ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.artin_galois_eq_lem_7100 b).val.toRingHom) ≫ ι b = η)
    (G : CoreArithmeticNs3794 Y) (hG : ∀ b, idealIdealDef_8 J (ι b) = Ideal.span (Set.range (G.a b))) :
    SchemesCurvesNs936.SchemesCurvesNs714 (J.comap η) := by
  rw [← hη 0]
  refine schemes_curves_prop_of_ideal_lem_150 J (ι 0) (G.a 0) (hG 0) _ 0 (G.artin_galois_ne_zero_lem_818 0 0) ?_
  intro m
  exact (isUnit_iff_ne_zero.mpr (G.artin_galois_ne_zero_lem_818 0 0)).dvd

theorem schemes_curves_eq_of_ideal_lem_16 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemesCurvesNs936.SchemesCurvesNs742 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.artin_galois_eq_lem_7100 b).val.toRingHom) ≫ ι b = η)
    (G : CoreArithmeticNs3794 Y) (hG : ∀ b, idealIdealDef_8 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.convexMeasureDef_26.M + 1)) :
    Spec.map (CommRingCat.ofHom (G.convexMeasureDef_26.artin_galois_eq_lem_7100 j).val.toRingHom) ≫ idealDef_230 hπ ι G hG j =
      Spec.map (CommRingCat.ofHom (G.convexMeasureDef_26.artin_galois_eq_lem_7100 0).val.toRingHom) ≫
        idealDef_230 hπ ι G hG 0 := by
  have key : ∀ j, (Spec.map (CommRingCat.ofHom (G.convexMeasureDef_26.artin_galois_eq_lem_7100 j).val.toRingHom) ≫
      idealDef_230 hπ ι G hG j) ≫ π = η := by
    intro j
    rw [Category.assoc, schemes_curves_eq_of_ideal_lem_336, schemesCurvesDef_230, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    exact hη (G.polynomialRingsDef_72 j)
  exact schemes_curves_eq_of_ideal_scheme_lem_46 hπ (schemes_curves_prop_of_ideal_lem_180 ι η hη G hG) (key j) (key 0)

theorem schemes_curves_eq_of_ideal_lem_84 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemesCurvesNs936.SchemesCurvesNs742 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X) (G : CoreArithmeticNs3794 Y)
    (hG : ∀ b, idealIdealDef_8 J (ι b) = Ideal.span (Set.range (G.a b)))
    {f : X ⟶ Spec (CommRingCat.of k)}
    (hf : ∀ b, ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.artin_galois_eq_lem_7100 b))))
    (j : Fin (G.convexMeasureDef_26.M + 1)) :
    idealDef_230 hπ ι G hG j ≫ π ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k (G.convexMeasureDef_26.artin_galois_eq_lem_7100 j))) := by
  rw [← Category.assoc, schemes_curves_eq_of_ideal_lem_336, schemesCurvesDef_230, Category.assoc, hf, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  rfl

theorem schemes_curves_exists_of_ideal_lem_20 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemesCurvesNs936.SchemesCurvesNs742 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X) (hopen : ∀ b, IsOpenImmersion (ι b))
    (G : CoreArithmeticNs3794 Y) (hG : ∀ b, idealIdealDef_8 J (ι b) = Ideal.span (Set.range (G.a b)))
    (hcov : ∀ x : X, ∃ b q, (ι b).base q = x) (x' : X') :
    ∃ j q, (idealDef_230 hπ ι G hG j).base q = x' := by
  have : ∀ b, IsOpenImmersion (ι b) := hopen
  obtain ⟨i, q, hq⟩ := hcov (π.base x')
  have hx : x' ∈ π ⁻¹ᵁ (ι i ''ᵁ ⊤) := ⟨q, trivial, hq⟩
  obtain ⟨l, W, h_analytic_hyp_30, hW, hxW, hC, -⟩ := schemes_curves_exists_of_ideal_lem_18 hπ (hG i) hx
  have tr : ∀ (i' : Fin (Y.M + 1)) (l' : Fin (G.R + 1)) (j : Fin (G.convexMeasureDef_26.M + 1))
      (_ : G.polynomialRingsDef_72 j = i') (_ : G.coreArithmeticDef_208 j = l') (hW' : W ≤ π ⁻¹ᵁ (ι i' ''ᵁ ⊤)),
      IsSchemesCurvesPropPred10 π (ι i') (G.a i') l' W hW' → ∃ q, (idealDef_230 hπ ι G hG j).base q = x' := by
    intro i' l' j hj1 hj2 hW' hC'
    subst hj1 hj2
    exact ⟨_, (schemes_curves_prop_of_ideal_lem_346 hπ (G.core_arithmetic_le_lem_1126 j) (hG _) _ (G.core_arithmetic_mem_lem_460 j) _
      (fun m => G.core_arithmetic_ne_zero_lem_6 _ _ _) (G.core_arithmetic_mem_lem_54 j) (ideal_ne_zero_lem_10 G _ _)
      (schemes_curves_eq_of_ideal_lem_336 hπ ι G hG j) h_analytic_hyp_30 hW' hC' hxW).choose_spec⟩
  exact ⟨_, tr i l (G.index (i, l)) (by simp) (by simp) hW hC⟩

end Arithmetic2.Hyperbolic.SchemesCurvesNs640
