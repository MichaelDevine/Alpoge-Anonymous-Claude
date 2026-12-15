import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs294
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart31
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIffPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves532
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart57
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936Card62
import Reductions.SchemesCurves.SchemesCurvesNs936Surj8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart73
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart62
import Reductions.SchemesCurves.SchemesCurvesNs936SumMem2000
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936Bij56
import Reductions.MatrixLinear.SchemesCurvesNs936SubmoduleIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_ideal_scheme_lem_232 {Y : Scheme.{u}} (A B : Y.IdealSheafData) (V : Y.affineOpens) :
    (A * B).ideal V = A.ideal V * B.ideal V := rfl

private theorem schemes_curves_eq_of_ideal_scheme_lem_1142 {Y : Scheme.{u}} (A : Y.IdealSheafData) (n : ℕ)
    (V : Y.affineOpens) : (A ^ n).ideal V = A.ideal V ^ n :=
  congrFun (Scheme.IdealSheafData.ideal_pow A n) V

private theorem ideal_eq_of_scheme_lem_6 {Y : Scheme.{u}} (V : Y.affineOpens) :
    (⊤ : Y.IdealSheafData).ideal V = ⊤ := by simp

private theorem ideal_eq_of_scheme_lem_20 {Y : Scheme.{u}} (V : Y.Opens) :
    idealSchemeIdealDef_4 (⊤ : Y.IdealSheafData) V = ⊤ := Scheme.IdealSheafData.comap_top _

private theorem schemes_curves_le_of_ideal_scheme_lem_68 {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : A ≤ B)
    (V : Y.affineOpens) : A.ideal V ≤ B.ideal V := h V

private theorem ideal_eq_lem_272 {R S : Type u} [CommRing R] [CommRing S] {F G : Type u}
    [FunLike F R S] [RingHomClass F R S] [FunLike G R S] [RingHomClass G R S]
    (f : F) (g : G) (h : ∀ x, f x = g x) (I : Ideal R) :
    Ideal.map f I = Ideal.map g I := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, h x]
    exact Ideal.mem_map_of_mem _ hx
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, ← h x]
    exact Ideal.mem_map_of_mem _ hx

private theorem schemes_curves_eq_of_ideal_scheme_lem_322 (k : Type u) [CommRing k]
    [IsNoetherianRing k] {Y : Scheme.{u}} {q q' : Y ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType q] [LocallyOfFiniteType q'] (h : q = q') (P : Y.IdealSheafData) (r : ℕ)
    (I : Y.IdealSheafData) :
    idealAbsDef_16 k q P r I = idealAbsDef_16 k q' P r I := by
  subst h
  rfl

theorem schemes_curves_le_of_ideal_scheme_lem_112 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (W : X.Opens)
    [IsIso (AlgebraicGeometry.morphismRestrict π W)] (x₁ : ↥X₁) (hx₁ : x₁ ∈ π ⁻¹ᵁ W)
    (a : ℕ) (P K : X.IdealSheafData) :
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W ∧
      ((idealAbsDef_16 k p P a K).comap π).ideal V =
        (idealAbsDef_16 k (π ≫ p) (P.comap π) a (K.comap π)).ideal V := by
  obtain ⟨⟨V, h_step_hyp_28078⟩, hxV, hVU⟩ :
      ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W := by
    apply AlgebraicGeometry.Scheme.schemes_curves_le_of_scheme_lem_50
    exact hx₁
  refine ⟨⟨V, h_step_hyp_28078⟩, hxV, hVU, ?_⟩
  have : IsOpenImmersion (π ∣_ W) := inferInstance
  have : LocallyOfFiniteType (W.ι ≫ p) := inferInstance
  have : LocallyOfFiniteType ((π ∣_ W) ≫ (W.ι ≫ p)) := inferInstance
  have : LocallyOfFiniteType ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) := inferInstance
  have hq : (π ∣_ W) ≫ (W.ι ≫ p) = (π ⁻¹ᵁ W).ι ≫ (π ≫ p) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
  have hP : (P.comap W.ι).comap (π ∣_ W) = (P.comap π).comap (π ⁻¹ᵁ W).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have hKc : (K.comap W.ι).comap (π ∣_ W) = (K.comap π).comap (π ⁻¹ᵁ W).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have e1 : ((idealAbsDef_16 k p P a K).comap π).comap (π ⁻¹ᵁ W).ι
      = ((idealAbsDef_16 k p P a K).comap W.ι).comap (π ∣_ W) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have e2 : ((idealAbsDef_16 k p P a K).comap W.ι).comap (π ∣_ W)
      = (idealAbsDef_16 k (W.ι ≫ p) (P.comap W.ι) a (K.comap W.ι)).comap (π ∣_ W) := by
    rw [schemes_curves_eq_of_ideal_lem_194 k p W.ι P K a]
  have matrix_linear_eq_lem_9940 : (idealAbsDef_16 k (W.ι ≫ p) (P.comap W.ι) a (K.comap W.ι)).comap (π ∣_ W)
      = idealAbsDef_16 k ((π ∣_ W) ≫ (W.ι ≫ p)) ((P.comap W.ι).comap (π ∣_ W)) a
          ((K.comap W.ι).comap (π ∣_ W)) :=
    schemes_curves_eq_of_ideal_lem_194 k (W.ι ≫ p) (π ∣_ W) (P.comap W.ι)
      (K.comap W.ι) a
  have matrix_linear_eq_lem_662 : idealAbsDef_16 k ((π ∣_ W) ≫ (W.ι ≫ p)) ((P.comap W.ι).comap (π ∣_ W)) a
        ((K.comap W.ι).comap (π ∣_ W))
      = idealAbsDef_16 k ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) ((P.comap π).comap (π ⁻¹ᵁ W).ι) a
          ((K.comap π).comap (π ⁻¹ᵁ W).ι) := by
    rw [hP, hKc]
    exact schemes_curves_eq_of_ideal_scheme_lem_322 k hq _ _ _
  have matrix_linear_eq_lem_8308 : (idealAbsDef_16 k (π ≫ p) (P.comap π) a (K.comap π)).comap (π ⁻¹ᵁ W).ι
      = idealAbsDef_16 k ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) ((P.comap π).comap (π ⁻¹ᵁ W).ι) a
          ((K.comap π).comap (π ⁻¹ᵁ W).ι) :=
    schemes_curves_eq_of_ideal_lem_194 k (π ≫ p) (π ⁻¹ᵁ W).ι (P.comap π) (K.comap π) a
  have h_eq_hyp_1326 : idealSchemeIdealDef_4 ((idealAbsDef_16 k p P a K).comap π) (π ⁻¹ᵁ W)
      = idealSchemeIdealDef_4 (idealAbsDef_16 k (π ≫ p) (P.comap π) a (K.comap π)) (π ⁻¹ᵁ W) :=
    e1.trans (e2.trans (matrix_linear_eq_lem_9940.trans (matrix_linear_eq_lem_662.trans matrix_linear_eq_lem_8308.symm)))
  exact schemes_curves_eq_of_ideal_scheme_lem_892 _ _ ⟨V, h_step_hyp_28078⟩ (SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_942 hVU h_eq_hyp_1326)

theorem schemes_curves_prop_of_ideal_supp_lem_2 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z H)]
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 p Z (H :: E)) (h_mem_hyp_2262 : H ≤ Z) (hπ : SchemesCurvesNs742 π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c)
    (x₁ : ↥X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := schemes_curves_prop_lem_546 h_step_hyp_59650 hπ
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      ((idealAbsDef_16 k p H a K).comap π).ideal V ≤
        (idealIdealSchemeDef_24 π Z ^ (c - a) *
            idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) a
              (idealIdealDef_22 π Z K c hπ hK)).ideal V := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (π ≫ p) := schemes_curves_prop_lem_546 h_step_hyp_59650 hπ
  obtain ⟨IsArtinGaloisEqPred1428, h_mem_hyp_3344, m, c0, S, aH, abs_le_lem_1766, h_diff_hyp, h_step_hyp_12796, h_step_hyp_45998, -, -, -, -⟩ :=
    h_step_hyp_59650.schemes_curves_exists_of_ideal_supp_lem_8 hx₁
  obtain ⟨⟨U, h_step_hyp_37136⟩, hxU, h_step_hyp_56798⟩ :
      ∃ V : X.affineOpens, π.base x₁ ∈ V.1 ∧ V.1 ≤ IsArtinGaloisEqPred1428 := by
    apply AlgebraicGeometry.Scheme.schemes_curves_le_of_scheme_lem_50
    exact h_mem_hyp_3344
  let c1 : SchemesCurvesNs632 p U m := c0.core_arithmetic_prop_of_inj_lem h_step_hyp_56798
  have val_fld_588 : idealSchemeIdealDef_4 Z U = c1.mvpolyPolyIdealDef_54 S :=
    schemes_curves_eq_of_ideal_lem_314 h_step_hyp_56798 c0 Z S h_diff_hyp
  have h_mem_hyp_3400 : x₁ ∈ π ⁻¹ᵁ U := hxU
  obtain ⟨s, hsS, h_step_hyp_55966⟩ := schemes_curves_exists_of_ideal_scheme_lem_2 π c1 S hπ val_fld_588 x₁ h_mem_hyp_3400
  let constantZero : SchemesCurvesNs294 π c1 S s := idealSchemeDef_106 π c1 S hπ val_fld_588 s hsS
  have h_mem_hyp_3826 : x₁ ∈ constantZero.domain := h_step_hyp_55966
  obtain ⟨matrix_linear_eq_zero_lem_172, h_step_hyp_34688, h_step_hyp_32748, h_step_hyp_39044⟩ := constantZero.schemes_curves_le_lem_66 x₁ h_mem_hyp_3826
  let B : SchemesCurvesNs294 π c1 S s := constantZero.submoduleSubmoduleDef matrix_linear_eq_zero_lem_172 h_step_hyp_34688
  have hdom : B.domain = matrix_linear_eq_zero_lem_172 := SchemesCurvesNs294.schemes_curves_eq_lem_3690 constantZero matrix_linear_eq_zero_lem_172 h_step_hyp_34688
  have h_step_hyp_57856 : IsAffineOpen B.domain := by rw [hdom]; exact h_step_hyp_32748
  have h_mem_hyp_2140 : x₁ ∈ B.domain := by rw [hdom]; exact h_step_hyp_39044
  have h_step_hyp_36184 : idealSchemeIdealDef_4 (idealIdealSchemeDef_24 π Z) B.domain = B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {s} :=
    B.schemes_curves_dvd_of_ideal_scheme_lem_2 Z hsS val_fld_588
  have h_step_hyp_32886 : (idealIdealSchemeDef_24 π Z).ideal ⟨B.domain, h_step_hyp_57856⟩
      = Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s} := by
    have h := SchemesCurvesNs632.ideal_eq_lem_158 B.artin_galois_eq_lem_7100 h_step_hyp_57856 (idealIdealSchemeDef_24 π Z) {s} h_step_hyp_36184
    simpa using h
  refine ⟨⟨B.domain, h_step_hyp_57856⟩, h_mem_hyp_2140, ?_⟩
  have prod_le_lem_128 : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z H) B.domain = ⊤ →
      ((idealAbsDef_16 k p H a K).comap π).ideal ⟨B.domain, h_step_hyp_57856⟩ ≤
        (idealIdealSchemeDef_24 π Z ^ (c - a) *
            idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) a
              (idealIdealDef_22 π Z K c hπ hK)).ideal ⟨B.domain, h_step_hyp_57856⟩ := by
    intro hST
    have h_step_hyp_18676 : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z H) B.domain
        = idealSchemeIdealDef_4 (⊤ : X₁.IdealSheafData) B.domain := by
      rw [hST, ideal_eq_of_scheme_lem_20]
    have h_eq_hyp_2270 : (idealIdealSchemeDef_4 π Z H).ideal ⟨B.domain, h_step_hyp_57856⟩ = ⊤ :=
      (schemes_curves_eq_of_ideal_scheme_lem_892 _ _ ⟨B.domain, h_step_hyp_57856⟩ h_step_hyp_18676).trans (ideal_eq_of_scheme_lem_6 _)
    have h1 : (idealAbsDef_16 k p H a K).ideal ⟨U, h_step_hyp_37136⟩ ≤
        (idealAbsDef_28 k p a K).ideal ⟨U, h_step_hyp_37136⟩ :=
      schemes_curves_le_of_ideal_scheme_lem_68 (schemes_curves_le_of_ideal_scheme_lem_148 k p H a K) _
    have h2 : ((idealAbsDef_16 k p H a K).comap π).ideal ⟨B.domain, h_step_hyp_57856⟩ ≤
        ((idealAbsDef_28 k p a K).comap π).ideal ⟨B.domain, h_step_hyp_57856⟩ := by
      rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 (idealAbsDef_16 k p H a K) π
          ⟨U, h_step_hyp_37136⟩ ⟨B.domain, h_step_hyp_57856⟩ B.prop_fld_1928,
        Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 (idealAbsDef_28 k p a K) π
          ⟨U, h_step_hyp_37136⟩ ⟨B.domain, h_step_hyp_57856⟩ B.prop_fld_1928]
      exact Ideal.map_mono h1
    have h3 := schemes_curves_prop_of_ideal_scheme_lem_556 k p π Z (H :: E) h_step_hyp_59650 hπ
      K c hK a ha
    refine le_trans h2 (le_trans (schemes_curves_le_of_ideal_scheme_lem_68 h3 ⟨B.domain, h_step_hyp_57856⟩) (le_of_eq ?_))
    rw [schemes_curves_eq_of_ideal_scheme_lem_232, schemes_curves_eq_of_ideal_scheme_lem_232, schemes_curves_eq_of_ideal_scheme_lem_544, schemes_curves_eq_of_ideal_scheme_lem_632,
      h_eq_hyp_2270, ideal_eq_lem_422]
  cases h_mem_hyp_4096 : aH with
  | none =>
      have h_le_hyp_1604 : idealSchemeIdealDef_4 H U = ⊤ := schemes_curves_eq_of_ideal_scheme_lem_806 H h_step_hyp_56798 (h_step_hyp_12796 h_mem_hyp_4096)
      exact prod_le_lem_128 (B.schemes_curves_eq_of_ideal_lem_508 Z H h_le_hyp_1604)
  | some t =>
      have h_le_hyp_1604 : idealSchemeIdealDef_4 H U = c1.mvpolyPolyIdealDef_54 {t} :=
        schemes_curves_eq_of_ideal_lem_314 h_step_hyp_56798 c0 H {t} (h_step_hyp_45998 t h_mem_hyp_4096)
      by_cases primeSpectrumIdealPrimeDef : t = s
      · subst primeSpectrumIdealPrimeDef
        exact prod_le_lem_128 (B.schemes_curves_eq_of_ideal_lem_218 Z H hsS val_fld_588 h_le_hyp_1604)
      · have htS : t ∈ S :=
          schemes_curves_mem_of_ideal_supp_lem_6 h_step_hyp_37136 c1 Z H S t h_mem_hyp_2262 h_le_hyp_1604 val_fld_588 (π.base x₁) hxU hx₁
        have h_step_hyp_56402 : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z H) B.domain = B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {t} :=
          B.schemes_curves_eq_of_ideal_lem_92 Z H hsS val_fld_588 t htS primeSpectrumIdealPrimeDef h_le_hyp_1604
        have h_step_hyp_16036 : H.ideal ⟨U, h_step_hyp_37136⟩ = Ideal.span {c1.artinGaloisDef_50 t} := by
          have h := SchemesCurvesNs632.ideal_eq_lem_158 c1 h_step_hyp_37136 H {t} h_le_hyp_1604
          simpa using h
        have h_step_hyp_22730 : (idealIdealSchemeDef_4 π Z H).ideal ⟨B.domain, h_step_hyp_57856⟩
            = Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 t} := by
          have h := SchemesCurvesNs632.ideal_eq_lem_158 B.artin_galois_eq_lem_7100 h_step_hyp_57856 (idealIdealSchemeDef_4 π Z H) {t} h_step_hyp_56402
          simpa using h
        let polynomial_rings_prop_of_matrix_det_lem_4 : Algebra k Γ(X, U) := schemesCurvesDef_540 k p U
        let prop_fld_1152 : Algebra k Γ(X₁, B.domain) := schemesCurvesDef_540 k (π ≫ p) B.domain
        have hcomm : ∀ r : k,
            (π.appLE U B.domain B.prop_fld_1928).hom (schemeDef_282 k p U r)
              = schemeDef_282 k (π ≫ p) B.domain r :=
          schemes_curves_eq_of_scheme_lem_148 k p π U B.domain B.prop_fld_1928
        let φ : Γ(X, U) →ₐ[k] Γ(X₁, B.domain) :=
          { toRingHom := (π.appLE U B.domain B.prop_fld_1928).hom
            commutes' := hcomm }
        have hφ : ∀ x, φ x = (π.appLE U B.domain B.prop_fld_1928).hom x := fun _ => rfl
        have h_step_hyp_8698 : ∀ I : Ideal Γ(X, U),
            Ideal.map φ I = Ideal.map (π.appLE U B.domain B.prop_fld_1928).hom I :=
          fun I => ideal_eq_lem_272 φ (π.appLE U B.domain B.prop_fld_1928).hom hφ I
        have h_step_hyp_57304 : ∀ i : ULift.{u} (Fin m),
            @SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i
              = c1.artinGaloisDef_50 i.down :=
          fun i => SchemesCurvesNs632.schemes_curves_eq_lem_2532 c1 i.down
        have h_step_hyp_59300 : ∀ i : ULift.{u} (Fin m),
            @SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _ B.artin_galois_eq_lem_7100.algebra i
              = B.artin_galois_eq_lem_7100.artinGaloisDef_50 i.down :=
          fun i => SchemesCurvesNs632.schemes_curves_eq_lem_2532 B.artin_galois_eq_lem_7100 i.down
        have h_step_hyp_28512 : @SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra
            (ULift.up t) = c1.artinGaloisDef_50 t := SchemesCurvesNs632.schemes_curves_eq_lem_2532 c1 t
        have h_step_hyp_13706 : @SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.artin_galois_eq_lem_7100.algebra (ULift.up t) = B.artin_galois_eq_lem_7100.artinGaloisDef_50 t :=
          SchemesCurvesNs632.schemes_curves_eq_lem_2532 B.artin_galois_eq_lem_7100 t
        have h_step_hyp_24664 : @SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.artin_galois_eq_lem_7100.algebra (ULift.up s) = B.artin_galois_eq_lem_7100.artinGaloisDef_50 s :=
          SchemesCurvesNs632.schemes_curves_eq_lem_2532 B.artin_galois_eq_lem_7100 s
        have core_arithmetic_prop_lem_2620 : ∀ i ∈ IsSchemesCurvesIffPred4 m S, i ≠ (ULift.up s : ULift.{u} (Fin m)) →
            φ (@SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i) =
              (@SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                  B.artin_galois_eq_lem_7100.algebra i) *
                (@SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                  B.artin_galois_eq_lem_7100.algebra (ULift.up s)) := by
          intro i hi coeff_ne_zero_of_val_lem
          rw [h_step_hyp_57304 i, h_step_hyp_59300 i, h_step_hyp_59300 (ULift.up s), hφ]
          exact B.schemes_curves_eq_lem_856 i.down (schemes_curves_mem_lem_158 hi)
            (fun h => coeff_ne_zero_of_val_lem (congrArg ULift.up h))
        have ideal_mem_lem_130 : φ (@SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra
              (ULift.up s))
            = @SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _ B.artin_galois_eq_lem_7100.algebra
              (ULift.up s) := by
          rw [h_step_hyp_57304 (ULift.up s), h_step_hyp_59300 (ULift.up s), hφ]
          exact B.schemes_curves_eq_lem_3006
        have hout : ∀ i ∉ IsSchemesCurvesIffPred4 m S,
            φ (@SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i) =
              @SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                B.artin_galois_eq_lem_7100.algebra i := by
          intro i hi
          rw [h_step_hyp_57304 i, h_step_hyp_59300 i, hφ]
          exact B.schemes_curves_eq_lem_2686 i.down (fun h => hi (schemes_curves_mem_lem_342 h))
        have hnzd : (@SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.artin_galois_eq_lem_7100.algebra (ULift.up s)) ∈ nonZeroDivisors Γ(X₁, B.domain) := by
          rw [h_step_hyp_24664]
          exact schemes_curves_mem_of_scheme_lem_6 h_step_hyp_57856 B.artin_galois_eq_lem_7100 s
        have matrix_eq_zero_lem_168 : Ideal.map φ (K.ideal ⟨U, h_step_hyp_37136⟩) ≤
            Ideal.span {(@SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                B.artin_galois_eq_lem_7100.algebra (ULift.up s)) ^ c} *
              (idealIdealDef_22 π Z K c hπ hK).ideal ⟨B.domain, h_step_hyp_57856⟩ := by
          rw [h_step_hyp_24664, h_step_hyp_8698]
          refine le_of_eq ?_
          rw [← Ideal.span_singleton_pow, ← h_step_hyp_32886, ← schemes_curves_eq_of_ideal_scheme_lem_1142, ← schemes_curves_eq_of_ideal_scheme_lem_232,
            schemes_curves_eq_of_ideal_lem_138 π Z K c hπ hK]
          exact (Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 K π ⟨U, h_step_hyp_37136⟩
            ⟨B.domain, h_step_hyp_57856⟩ B.prop_fld_1928).symm
        have key := @SchemesCurvesNs228.schemes_curves_prop_of_ideal_lem_226 k _ (ULift.{u} (Fin m))
          (Classical.decEq (ULift.{u} (Fin m)))
          Γ(X, U) _ (schemesCurvesDef_540 k p U) c1.algebra c1.mvpoly_poly_prop_lem
          (c1.mvpoly_poly_prop_lem_322 h_step_hyp_37136)
          Γ(X₁, B.domain) _ (schemesCurvesDef_540 k (π ≫ p) B.domain) B.artin_galois_eq_lem_7100.algebra
          B.artin_galois_eq_lem_7100.mvpoly_poly_prop_lem (B.artin_galois_eq_lem_7100.mvpoly_poly_prop_lem_322 h_step_hyp_57856)
          φ (IsSchemesCurvesIffPred4 m S) (ULift.up s) _
          core_arithmetic_prop_lem_2620 ideal_mem_lem_130 hout (schemes_curves_mem_lem_342 hsS) hnzd (ULift.up t) (schemes_curves_mem_lem_342 htS)
          (fun h => primeSpectrumIdealPrimeDef (congrArg ULift.down h))
          (K.ideal ⟨U, h_step_hyp_37136⟩) ((idealIdealDef_22 π Z K c hπ hK).ideal ⟨B.domain, h_step_hyp_57856⟩)
          c matrix_eq_zero_lem_168 a ha
        rw [h_step_hyp_28512, h_step_hyp_24664, h_step_hyp_13706, h_step_hyp_8698] at key
        rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 (idealAbsDef_16 k p H a K) π
            ⟨U, h_step_hyp_37136⟩ ⟨B.domain, h_step_hyp_57856⟩ B.prop_fld_1928,
          schemes_curves_eq_of_ideal_scheme_lem_544, h_step_hyp_16036, schemes_curves_eq_of_ideal_scheme_lem_232, schemes_curves_eq_of_ideal_scheme_lem_1142, h_step_hyp_32886,
          schemes_curves_eq_of_ideal_scheme_lem_544, h_step_hyp_22730, Ideal.span_singleton_pow]
        exact key

theorem schemes_curves_prop_of_ideal_scheme_lem_266 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z H)]
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 p Z (H :: E)) (h_mem_hyp_2262 : H ≤ Z) (hπ : SchemesCurvesNs742 π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := schemes_curves_prop_lem_546 h_step_hyp_59650 hπ
    (idealAbsDef_16 k p H a K).comap π ≤
      idealIdealSchemeDef_24 π Z ^ (c - a) *
        idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) a
          (idealIdealDef_22 π Z K c hπ hK) := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (π ≫ p) := schemes_curves_prop_lem_546 h_step_hyp_59650 hπ
  refine schemes_curves_le_of_ideal_scheme_lem_164 ?_
  intro y
  by_cases hy : π.base y ∈ Z.support
  · exact schemes_curves_prop_of_ideal_supp_lem_2 k p π Z H E h_step_hyp_59650 h_mem_hyp_2262 hπ K c hK a ha
      y hy
  · have : IsIso (π ∣_ Z.support.compl) :=
      schemes_curves_dvd_of_ideal_supp_lem hπ Z.support.compl (fun x hx => hx)
    have h_step_hyp_4652 : y ∈ π ⁻¹ᵁ Z.support.compl := hy
    obtain ⟨V, hyV, hVW, heq⟩ :=
      schemes_curves_le_of_ideal_scheme_lem_112 k p π Z.support.compl y h_step_hyp_4652 a H K
    have h_step_hyp_36966 : idealSchemeIdealDef_4 (idealIdealSchemeDef_24 π Z) V.1
        = idealSchemeIdealDef_4 (⊤ : X₁.IdealSheafData) V.1 := by
      rw [schemes_curves_eq_of_ideal_supp_lem_52 π Z V.1 hVW, ideal_eq_of_scheme_lem_20]
    have h_le_hyp_11556 : (idealIdealSchemeDef_24 π Z).ideal V = ⊤ :=
      (schemes_curves_eq_of_ideal_scheme_lem_892 _ _ V h_step_hyp_36966).trans (ideal_eq_of_scheme_lem_6 _)
    have h_step_hyp_21596 : (idealIdealSchemeDef_4 π Z H).ideal V = (H.comap π).ideal V :=
      schemes_curves_eq_of_ideal_scheme_lem_892 _ _ V
        (schemes_curves_eq_of_ideal_supp_lem_36 π Z H V.1 hVW)
    have h_eq_hyp_2144 : (idealIdealDef_22 π Z K c hπ hK).ideal V = (K.comap π).ideal V := by
      have h := congrArg (fun A : X₁.IdealSheafData => A.ideal V)
        (schemes_curves_eq_of_ideal_lem_138 π Z K c hπ hK)
      simp only [schemes_curves_eq_of_ideal_scheme_lem_232, schemes_curves_eq_of_ideal_scheme_lem_1142, h_le_hyp_11556] at h
      rw [← Ideal.one_eq_top, one_pow, one_mul] at h
      exact h
    have h_card_le_hyp_212 : (idealIdealSchemeDef_24 π Z ^ (c - a) *
          idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) a
            (idealIdealDef_22 π Z K c hπ hK)).ideal V
        = (idealAbsDef_16 k (π ≫ p) (H.comap π) a (K.comap π)).ideal V := by
      rw [schemes_curves_eq_of_ideal_scheme_lem_232, schemes_curves_eq_of_ideal_scheme_lem_1142, h_le_hyp_11556, ← Ideal.one_eq_top, one_pow, one_mul,
        schemes_curves_eq_of_ideal_scheme_lem_544, schemes_curves_eq_of_ideal_scheme_lem_544, h_step_hyp_21596, h_eq_hyp_2144]
    exact ⟨V, hyV, le_of_eq (heq.trans h_card_le_hyp_212.symm)⟩

theorem schemes_curves_prop_of_ideal_scheme_lem_252 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z H)]
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 p Z (H :: E)) (h_mem_hyp_2262 : H ≤ Z) (hπ : SchemesCurvesNs742 π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c)
    (h_mem_hyp_862 : idealAbsDef_16 k p H a K ≤ Z ^ (c - a)) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := schemes_curves_prop_lem_546 h_step_hyp_59650 hπ
    idealIdealDef_22 π Z (idealAbsDef_16 k p H a K) (c - a) hπ h_mem_hyp_862 ≤
      idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) a
        (idealIdealDef_22 π Z K c hπ hK) := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (π ≫ p) := schemes_curves_prop_lem_546 h_step_hyp_59650 hπ
  have h_step_hyp_22614 : SchemesCurvesNs714 (idealIdealSchemeDef_24 π Z) := hπ.1
  refine (h_step_hyp_22614.pow (c - a)).schemes_curves_le_of_ideal_lem_114 ?_
  rw [schemes_curves_eq_of_ideal_lem_138 π Z (idealAbsDef_16 k p H a K) (c - a) hπ h_mem_hyp_862]
  exact schemes_curves_prop_of_ideal_scheme_lem_266 k p π Z H E h_step_hyp_59650 h_mem_hyp_2262 hπ K c hK
    a ha

end SchemesCurvesNs936
