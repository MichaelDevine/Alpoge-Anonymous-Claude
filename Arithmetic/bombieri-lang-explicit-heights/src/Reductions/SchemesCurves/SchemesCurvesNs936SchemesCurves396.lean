import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemePred12
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq484
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly92

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def schemesCurvesDef_396 (c d : ℕ) : Finset (Fin (c + d)) :=
  (Finset.univ : Finset (Fin c)).image (Fin.castAdd d)

theorem schemes_curves_eq_lem_1718 (c d : ℕ) :
    schemesCurvesDef_396 c d = (Finset.univ : Finset (Fin c)).image (Fin.castAdd d) := rfl

theorem inj_card_eq_lem (c d : ℕ) : (schemesCurvesDef_396 c d).card = c := by
  have hinj : Function.Injective (Fin.castAdd d : Fin c → Fin (c + d)) := by
    intro a b hab
    have core_arithmetic_eq_lem_15176 : ((Fin.castAdd d a : Fin (c + d)) : ℕ) = ((Fin.castAdd d b : Fin (c + d)) : ℕ) :=
      congrArg (fun z : Fin (c + d) => (z : ℕ)) hab
    exact Fin.ext core_arithmetic_eq_lem_15176
  rw [schemes_curves_eq_lem_1718, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin]

private theorem schemes_curves_mem_of_scheme_lem {X' : Scheme.{u}} (U : X'.Opens)
    (V : U.toScheme.Opens) (y : X') (hy : y ∈ U) (h : (⟨y, hy⟩ : ↥U) ∈ V) :
    y ∈ U.ι ''ᵁ V := by
  exact ⟨⟨y, hy⟩, h, rfl⟩

private theorem schemes_curves_eq_of_scheme_lem_456 {X' : Scheme.{u}} (U : X'.Opens) (V : U.toScheme.Opens) :
    Set.range ((V.ι ≫ U.ι).base) = (↑(U.ι ''ᵁ V) : Set ↥X') := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, w.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

private def schemesCurvesDef_830 (k : Type u) [Field k] (c : ℕ) :
    SchemesCurvesNs632 (schemesCurvesDef_378 k c) (⊤ : (schemeDef_144 k c).Opens) c where
  map := (⊤ : (schemeDef_144 k c).Opens).ι
  val_fld_5964 := rfl
  val_fld_5402 := inferInstance

private theorem schemes_curves_eq_lem_2898 (k : Type u) [Field k] (c : ℕ) :
    (schemesCurvesDef_830 k c).map = (⊤ : (schemeDef_144 k c).Opens).ι := rfl

private theorem schemes_curves_eq_lem_1254 (k : Type u) [Field k] (c : ℕ) :
    idealSchemeIdealDef_4 (idealDef_246 k c (Finset.univ : Finset (Fin c)))
      (⊤ : (schemeDef_144 k c).Opens) = (schemesCurvesDef_830 k c).mvpolyPolyIdealDef_54 Finset.univ := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, schemes_curves_eq_lem_2898]

theorem schemes_curves_eq_of_ideal_scheme_lem_420 {X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (U : X'.Opens) (V : U.toScheme.Opens) (n : ℕ)
    (ch : SchemesCurvesNs632 (U.ι ≫ p) V n) (D : X'.IdealSheafData) (S : Finset (Fin n))
    (h : idealSchemeIdealDef_4 (idealSchemeIdealDef_4 D U) V = ch.mvpolyPolyIdealDef_54 S) :
    ∃ ch' : SchemesCurvesNs632 p (U.ι ''ᵁ V) n, idealSchemeIdealDef_4 D (U.ι ''ᵁ V) = ch'.mvpolyPolyIdealDef_54 S := by
  have hr : Set.range ((U.ι ''ᵁ V).ι).base = Set.range ((V.ι ≫ U.ι).base) := by
    rw [Scheme.Opens.range_ι, ← schemes_curves_eq_of_scheme_lem_456]
  let φ : (U.ι ''ᵁ V).toScheme ≅ V.toScheme :=
    AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq ((U.ι ''ᵁ V).ι) (V.ι ≫ U.ι) hr
  have hfac : φ.hom ≫ (V.ι ≫ U.ι) = (U.ι ''ᵁ V).ι :=
    AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr
  have hcs : (φ.hom ≫ ch.map) ≫ schemesCurvesDef_378 k n = (U.ι ''ᵁ V).ι ≫ p := by
    calc (φ.hom ≫ ch.map) ≫ schemesCurvesDef_378 k n
        = φ.hom ≫ (ch.map ≫ schemesCurvesDef_378 k n) := Category.assoc _ _ _
      _ = φ.hom ≫ (V.ι ≫ (U.ι ≫ p)) := by rw [ch.val_fld_5964]
      _ = (φ.hom ≫ (V.ι ≫ U.ι)) ≫ p := by simp only [Category.assoc]
      _ = (U.ι ''ᵁ V).ι ≫ p := by rw [hfac]
  have : AlgebraicGeometry.Etale ch.map := ch.val_fld_5402
  have h_eq_hyp_322 : (D.comap U.ι).comap V.ι = (idealDef_246 k n S).comap ch.map := by
    rw [← schemes_curves_eq_of_ideal_scheme_lem_962, ← schemes_curves_eq_of_ideal_scheme_lem_962, h, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210]
  refine ⟨⟨φ.hom ≫ ch.map, hcs, inferInstance⟩, ?_⟩
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210]
  calc D.comap (U.ι ''ᵁ V).ι
      = ((D.comap U.ι).comap V.ι).comap φ.hom := by
        rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    _ = ((idealDef_246 k n S).comap ch.map).comap φ.hom := by rw [h_eq_hyp_322]
    _ = (idealDef_246 k n S).comap (φ.hom ≫ ch.map) := by
        rw [Scheme.IdealSheafData.comap_comp]

theorem scheme_exists_lem
    {X X' : Scheme.{u}} {k : Type u} [Field k] (p : X' ⟶ Spec (CommRingCat.of k))
    (τ : X ⟶ X') (c : ℕ) (U : X'.Opens) (q : U.toScheme ⟶ schemeDef_144 k c)
    [AlgebraicGeometry.Smooth q] (hq : q ≫ schemesCurvesDef_378 k c = U.ι ≫ p)
    (det_exists_lem_30 : idealSchemeIdealDef_4 τ.ker U =
      (idealDef_246 k c (Finset.univ : Finset (Fin c))).comap q)
    (x : X) (hx : τ.base x ∈ U) :
    ∃ (V : U.toScheme.Opens) (_ : IsAffineOpen V) (_ : (⟨τ.base x, hx⟩ : ↥U) ∈ V) (d : ℕ)
      (ch : SchemesCurvesNs632 (U.ι ≫ p) V (c + d)),
      idealSchemeIdealDef_4 (idealSchemeIdealDef_4 τ.ker U) V = ch.mvpolyPolyIdealDef_54 (schemesCurvesDef_396 c d) := by
  have : AlgebraicGeometry.Smooth (schemesCurvesDef_378 k c) := mvpoly_poly_eq_lem_1770 ..
  obtain ⟨V, hVU, d, ch, h_step_hyp_28078, hyV, h_step_hyp_46074⟩ :=
    schemes_curves_eq_lem_2452 (schemesCurvesDef_378 k c) q (schemesCurvesDef_830 k c)
      (⟨τ.base x, hx⟩ : ↥U) (by trivial)
  have h_step_hyp_61486 : (idealDef_246 k c (Finset.univ : Finset (Fin c))).ideal
      ⟨⊤, isAffineOpen_top (schemeDef_144 k c)⟩
      = Ideal.span ((schemesCurvesDef_830 k c).artinGaloisDef_50 ''
          ((Finset.univ : Finset (Fin c)) : Set (Fin c))) :=
    SchemesCurvesNs632.ideal_eq_lem_158 (schemesCurvesDef_830 k c) (isAffineOpen_top (schemeDef_144 k c))
      (idealDef_246 k c (Finset.univ : Finset (Fin c))) Finset.univ
      (schemes_curves_eq_lem_1254 k c)
  have h_step_hyp_40112 : (idealSchemeIdealDef_4 τ.ker U).ideal ⟨V, h_step_hyp_28078⟩
      = Ideal.span (ch.artinGaloisDef_50 ''
          ((schemesCurvesDef_396 c d : Finset (Fin (c + d))) : Set (Fin (c + d)))) := by
    rw [det_exists_lem_30,
      Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278
        (idealDef_246 k c (Finset.univ : Finset (Fin c))) q
        ⟨⊤, isAffineOpen_top (schemeDef_144 k c)⟩ ⟨V, h_step_hyp_28078⟩ hVU,
      h_step_hyp_61486, Ideal.map_span]
    congr 1
    rw [Set.image_image, schemes_curves_eq_lem_1718, Finset.coe_image, Set.image_image]
    exact Set.image_congr (fun j _ => (h_step_hyp_46074 j).symm)
  have hcs : ch.map ≫ schemesCurvesDef_378 k (c + d) = V.ι ≫ (U.ι ≫ p) := by
    rw [ch.val_fld_5964, hq]
  refine ⟨V, h_step_hyp_28078, hyV, d, ⟨ch.map, hcs, ch.val_fld_5402⟩, ?_⟩
  exact schemes_curves_eq_of_ideal_scheme_lem_210 h_step_hyp_28078 _ _ (schemesCurvesDef_396 c d) h_step_hyp_40112

theorem schemes_curves_prop_of_scheme_lem_556 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (τ : X ⟶ X') (c : ℕ)
    (h : ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (q : U.toScheme ⟶ schemeDef_144 k c),
      AlgebraicGeometry.Smooth q ∧ q ≫ schemesCurvesDef_378 k c = U.ι ≫ p ∧
        idealSchemeIdealDef_4 τ.ker U =
          (idealDef_246 k c (Finset.univ : Finset (Fin c))).comap q) :
    IsSchemePropPred12 p τ c := by
  intro x
  obtain ⟨U, hxU, q, h_step_hyp_41700, hqc, det_exists_lem_30⟩ := h x
  have := h_step_hyp_41700
  obtain ⟨V, h_step_hyp_28078, hxV, d, ch, hch⟩ :=
    scheme_exists_lem p τ c U q hqc det_exists_lem_30 x hxU
  obtain ⟨ch', h_eq_hyp_3726⟩ :=
    schemes_curves_eq_of_ideal_scheme_lem_420 p U V (c + d) ch τ.ker (schemesCurvesDef_396 c d) hch
  exact ⟨U.ι ''ᵁ V, schemes_curves_mem_of_scheme_lem U V (τ.base x) hxU hxV, c + d, ch',
    schemesCurvesDef_396 c d, inj_card_eq_lem c d, h_eq_hyp_3726⟩

end SchemesCurvesNs936

end
