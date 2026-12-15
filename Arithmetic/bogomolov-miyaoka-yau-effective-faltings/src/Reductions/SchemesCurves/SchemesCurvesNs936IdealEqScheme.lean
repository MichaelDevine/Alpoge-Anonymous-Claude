import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs294
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart31
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves532
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart57
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936Card62
import Reductions.SchemesCurves.SchemesCurvesNs936Surj8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart73
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart62
import Reductions.SchemesCurves.SchemesCurvesNs936LatticeSchemesCurvesLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.MatrixLinear.SchemesCurvesNs936SubmoduleIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

private theorem ideal_eq_of_scheme_lem_128 {Y : Scheme.{u}} (U : Y.affineOpens) :
    (⊤ : Y.IdealSheafData).ideal U = ⊤ := by
  simp [Scheme.IdealSheafData.ideal_top]

private theorem schemes_curves_eq_of_ideal_scheme_lem_184 {Y : Scheme.{u}} (A : Y.IdealSheafData)
    (U : Y.affineOpens) : ∀ j : ℕ, (A ^ j).ideal U = A.ideal U ^ j :=
  fun j => congrFun (Scheme.IdealSheafData.ideal_pow A j) U

private theorem ideal_eq_of_scheme_lem_20 {Y : Scheme.{u}} (U : Y.Opens) :
    idealSchemeIdealDef_4 (⊤ : Y.IdealSheafData) U = ⊤ := by
  simp [schemes_curves_eq_of_ideal_scheme_lem_962]

private theorem schemes_curves_eq_of_ideal_scheme_lem_964 {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (h : idealSchemeIdealDef_4 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have h2 : idealSchemeIdealDef_4 D V = idealSchemeIdealDef_4 (⊤ : Y.IdealSheafData) V := by
    rw [ideal_eq_of_scheme_lem_20]
    exact h
  rw [schemes_curves_eq_of_ideal_scheme_lem_892 D ⊤ ⟨V, hV⟩ h2, ideal_eq_of_scheme_lem_128]

theorem schemes_curves_prop_of_ideal_scheme_lem_346
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 p Z (H :: E)) (h_mem_hyp_2262 : H ≤ Z) (hπ : SchemesCurvesNs742 π Z)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z H)]
    (A : X.IdealSheafData) (m : ℕ) (L : ℕ → X₁.IdealSheafData)
    (hL : ∀ l ≤ m,
      idealIdealSchemeDef_24 π Z ^ (m - l) * L l = (idealAbsDef_28 k p l A).comap π)
    (n : ℕ) (hn : n ≤ m) (x₁ : ↥X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := schemes_curves_prop_lem_546 h_step_hyp_59650 hπ
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      (idealAbsDef_28 k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) (n - l) (L l)).ideal V := by
  let hsmooth : AlgebraicGeometry.Smooth (π ≫ p) := schemes_curves_prop_lem_546 h_step_hyp_59650 hπ
  show ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      (idealAbsDef_28 k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) (n - l) (L l)).ideal V
  obtain ⟨U, hxU, mm, c, S, aH, a, hZU, h_step_hyp_55760, h_step_hyp_17506, -, -, -, -⟩ :=
    h_step_hyp_59650.schemes_curves_exists_of_ideal_supp_lem_8 hx₁
  obtain ⟨U', h_step_hyp_21480, h_eq_hyp_1782, h_step_hyp_53028, h_scheme_hyp_36, -⟩ := schemes_curves_exists_of_scheme_lem_24 p (π.base x₁) U hxU
  obtain ⟨h_le_hyp_6934, h_step_hyp_63086, h_step_hyp_16268⟩ : ∃ h_le_hyp_6934 : SchemesCurvesNs632 p U' mm, idealSchemeIdealDef_4 Z U' = h_le_hyp_6934.mvpolyPolyIdealDef_54 S ∧
      (idealSchemeIdealDef_4 H U' = ⊤ ∨ ∃ t : Fin mm, idealSchemeIdealDef_4 H U' = h_le_hyp_6934.mvpolyPolyIdealDef_54 {t}) := by
    refine ⟨c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028, schemes_curves_eq_of_ideal_lem_314 h_step_hyp_53028 c Z S hZU, ?_⟩
    cases h_mem_hyp_4096 : aH with
    | none => exact Or.inl (SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_806 H h_step_hyp_53028 (h_step_hyp_55760 h_mem_hyp_4096))
    | some t =>
        exact Or.inr ⟨t, schemes_curves_eq_of_ideal_lem_314 h_step_hyp_53028 c H {t} (h_step_hyp_17506 t h_mem_hyp_4096)⟩
  have h_mem_hyp_1474 : x₁ ∈ π ⁻¹ᵁ U' := h_eq_hyp_1782
  obtain ⟨s, hs, h_step_hyp_38070⟩ := schemes_curves_exists_of_ideal_scheme_lem_2 π h_le_hyp_6934 S hπ h_step_hyp_63086 x₁ h_mem_hyp_1474
  obtain ⟨B, h_step_hyp_57856, h_mem_hyp_2140⟩ : ∃ B : SchemesCurvesNs294 π h_le_hyp_6934 S s, IsAffineOpen B.domain ∧ x₁ ∈ B.domain := by
    obtain ⟨V, h_step_hyp_33630, h_step_hyp_28078, hxV⟩ :=
      (idealSchemeDef_106 π h_le_hyp_6934 S hπ h_step_hyp_63086 s hs).schemes_curves_le_lem_66 x₁ h_step_hyp_38070
    refine ⟨(idealSchemeDef_106 π h_le_hyp_6934 S hπ h_step_hyp_63086 s hs).submoduleSubmoduleDef V h_step_hyp_33630, ?_, ?_⟩
    · rw [SchemesCurvesNs294.schemes_curves_eq_lem_3690]
      exact h_step_hyp_28078
    · rw [SchemesCurvesNs294.schemes_curves_eq_lem_3690]
      exact hxV
  have h_mem_hyp_3830 : (idealIdealSchemeDef_4 π Z H).ideal ⟨B.domain, h_step_hyp_57856⟩ = ⊤ ∨
      ∃ t : Fin mm, (idealIdealSchemeDef_4 π Z H).ideal ⟨B.domain, h_step_hyp_57856⟩
          = Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 t} ∧ t ≠ s ∧ t ∈ S := by
    rcases h_step_hyp_16268 with h_step_hyp_776 | ⟨t, h_eq_hyp_7448⟩
    · exact Or.inl (schemes_curves_eq_of_ideal_scheme_lem_964 _ h_step_hyp_57856
        (B.schemes_curves_eq_of_ideal_lem_508 Z H h_step_hyp_776))
    · by_cases primeSpectrumIdealPrimeDef : t = s
      · subst primeSpectrumIdealPrimeDef
        exact Or.inl (schemes_curves_eq_of_ideal_scheme_lem_964 _ h_step_hyp_57856
          (B.schemes_curves_eq_of_ideal_lem_218 Z H hs h_step_hyp_63086 h_eq_hyp_7448))
      · have htS : t ∈ S :=
          schemes_curves_mem_of_ideal_supp_lem_6 h_scheme_hyp_36 h_le_hyp_6934 Z H S t h_mem_hyp_2262 h_eq_hyp_7448 h_step_hyp_63086
            (π.base x₁) h_eq_hyp_1782 hx₁
        refine Or.inr ⟨t, ?_, primeSpectrumIdealPrimeDef, htS⟩
        rw [B.artin_galois_eq_lem_7100.ideal_eq_lem_158 h_step_hyp_57856 _ {t}
          (B.schemes_curves_eq_of_ideal_lem_92 Z H hs h_step_hyp_63086 t htS primeSpectrumIdealPrimeDef h_eq_hyp_7448)]
        simp
  rcases h_mem_hyp_3830 with hP | ⟨t, hP, primeSpectrumIdealPrimeDef, htS⟩
  · refine ⟨⟨B.domain, h_step_hyp_57856⟩, h_mem_hyp_2140, ?_⟩
    refine le_trans ?_ (Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
      idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) (n - l) (L l)) 0
      (Nat.zero_le n)) _)
    rw [schemes_curves_eq_of_ideal_scheme_lem_632, schemes_curves_eq_of_ideal_scheme_lem_544, hP,
      ideal_eq_lem_422, Nat.sub_zero]
  · refine ⟨⟨B.domain, h_step_hyp_57856⟩, h_mem_hyp_2140, ?_⟩
    let h_step_hyp_3124 : Algebra k Γ(X, U') := schemesCurvesDef_540 k p U'
    let h_step_hyp_45316 : Algebra k Γ(X₁, B.domain) := schemesCurvesDef_540 k (π ≫ p) B.domain
    let h_step_hyp_29678 : Algebra (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') := h_le_hyp_6934.algebra
    let h_step_hyp_54382 : Algebra (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.artin_galois_eq_lem_7100.algebra
    have h_step_hyp_21586 : IsScalarTower k (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') :=
      h_le_hyp_6934.mvpoly_poly_prop_lem
    have h_step_hyp_52866 : IsScalarTower k (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.artin_galois_eq_lem_7100.mvpoly_poly_prop_lem
    have h_step_hyp_38820 : Algebra.FormallyEtale (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') :=
      h_le_hyp_6934.mvpoly_poly_prop_lem_322 h_scheme_hyp_36
    have h_step_hyp_6356 :
        Algebra.FormallyEtale (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.artin_galois_eq_lem_7100.mvpoly_poly_prop_lem_322 h_step_hyp_57856
    let h_step_hyp_32252 : DecidableEq (ULift.{u, 0} (Fin mm)) := Classical.decEq _
    have h_step_hyp_57304 : ∀ j : Fin mm,
        SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u, 0} (Fin mm)) Γ(X, U') ⟨j⟩ = h_le_hyp_6934.artinGaloisDef_50 j :=
      fun j => h_le_hyp_6934.schemes_curves_eq_lem_2532 j
    have h_step_hyp_63036 : ∀ j : Fin mm,
        SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨j⟩ = B.artin_galois_eq_lem_7100.artinGaloisDef_50 j :=
      fun j => B.artin_galois_eq_lem_7100.schemes_curves_eq_lem_2532 j
    have h_eq_hyp_8844 : B.domain ≤ π ⁻¹ᵁ U' := B.prop_fld_1928
    let φ : Γ(X, U') →ₐ[k] Γ(X₁, B.domain) :=
      { ((π.appLE U' B.domain h_eq_hyp_8844).hom) with
        commutes' := fun x => schemes_curves_eq_of_scheme_lem_148 k p π U' B.domain h_eq_hyp_8844 x }
    obtain ⟨T, h_mem_hyp_4026⟩ : ∃ T : Finset (ULift.{u, 0} (Fin mm)),
        ∀ i : ULift.{u, 0} (Fin mm), i ∈ T ↔ i.down ∈ S := by
      refine ⟨S.map ⟨ULift.up, fun x y hxy => by simpa using hxy⟩, fun i => ?_⟩
      constructor
      · intro hi
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 hi
        rw [← hji]
        exact hj
      · intro hi
        exact Finset.mem_map.2 ⟨i.down, hi, rfl⟩
    have h_sum_hyp_338 : (⟨s⟩ : ULift.{u, 0} (Fin mm)) ∈ T := (h_mem_hyp_4026 ⟨s⟩).2 hs
    have h_mem_hyp_2814 : (⟨t⟩ : ULift.{u, 0} (Fin mm)) ∈ T := (h_mem_hyp_4026 ⟨t⟩).2 htS
    have h_step_hyp_8682 : (⟨t⟩ : ULift.{u, 0} (Fin mm)) ≠ ⟨s⟩ := fun hh => primeSpectrumIdealPrimeDef (congrArg ULift.down hh)
    have core_arithmetic_prop_lem_2620 : ∀ i ∈ T, i ≠ (⟨s⟩ : ULift.{u, 0} (Fin mm)) →
        φ (SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u, 0} (Fin mm)) Γ(X, U') i) =
          SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) i *
            SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨s⟩ := by
      rintro ⟨i⟩ h_mem_hyp_4128 h_step_hyp_144
      rw [h_step_hyp_57304, h_step_hyp_63036, h_step_hyp_63036]
      exact B.schemes_curves_eq_lem_856 i ((h_mem_hyp_4026 ⟨i⟩).1 h_mem_hyp_4128) (fun hh => h_step_hyp_144 (congrArg ULift.up hh))
    have mvpoly_poly_supp_mem_lem_114 : φ (SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u, 0} (Fin mm)) Γ(X, U')
          (⟨s⟩ : ULift.{u, 0} (Fin mm))) =
        SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨s⟩ := by
      rw [h_step_hyp_57304, h_step_hyp_63036]
      exact B.schemes_curves_eq_lem_3006
    have hout : ∀ i ∉ T,
        φ (SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u, 0} (Fin mm)) Γ(X, U') i) =
          SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) i := by
      rintro ⟨i⟩ h_mem_hyp_4128
      rw [h_step_hyp_57304, h_step_hyp_63036]
      exact B.schemes_curves_eq_lem_2686 i (fun hh => h_mem_hyp_4128 ((h_mem_hyp_4026 ⟨i⟩).2 hh))
    have hnzd : SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
        (⟨s⟩ : ULift.{u, 0} (Fin mm)) ∈ nonZeroDivisors Γ(X₁, B.domain) := by
      rw [h_step_hyp_63036]
      exact schemes_curves_mem_of_scheme_lem_6 h_step_hyp_57856 B.artin_galois_eq_lem_7100 s
    have hE : (idealIdealSchemeDef_24 π Z).ideal ⟨B.domain, h_step_hyp_57856⟩
        = Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s} := by
      rw [B.artin_galois_eq_lem_7100.ideal_eq_lem_158 h_step_hyp_57856 _ {s} (B.schemes_curves_dvd_of_ideal_scheme_lem_2 Z hs h_step_hyp_63086)]
      simp
    have hL' : ∀ i ≤ m,
        Ideal.span {SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
            (⟨s⟩ : ULift.{u, 0} (Fin mm)) ^ (m - i)} * (L i).ideal ⟨B.domain, h_step_hyp_57856⟩ =
          Ideal.map φ (idealAbsDef_12 k i (A.ideal ⟨U', h_scheme_hyp_36⟩)) := by
      intro i hi
      have hmul : (idealIdealSchemeDef_24 π Z ^ (m - i) * L i).ideal ⟨B.domain, h_step_hyp_57856⟩ =
          (idealIdealSchemeDef_24 π Z ^ (m - i)).ideal ⟨B.domain, h_step_hyp_57856⟩ *
            (L i).ideal ⟨B.domain, h_step_hyp_57856⟩ := by
        simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      rw [h_step_hyp_63036, ← Ideal.span_singleton_pow, ← hE, ← schemes_curves_eq_of_ideal_scheme_lem_184, ← hmul,
        hL i hi,
        Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 _ π ⟨U', h_scheme_hyp_36⟩ ⟨B.domain, h_step_hyp_57856⟩ h_eq_hyp_8844,
        schemes_curves_eq_of_ideal_scheme_lem_632]
      rfl
    have key : idealAbsDef_12 k n ((L 0).ideal ⟨B.domain, h_step_hyp_57856⟩) ≤
        ⨆ i, ⨆ _ : i ≤ n, idealAbsDef_10 k
          (Ideal.span {SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
            (⟨t⟩ : ULift.{u, 0} (Fin mm))}) (n - i) ((L i).ideal ⟨B.domain, h_step_hyp_57856⟩) :=
      SchemesCurvesNs228.schemes_curves_prop_of_ideal_lem_102
        k (ULift.{u, 0} (Fin mm)) Γ(X, U') Γ(X₁, B.domain) φ T ⟨s⟩ ⟨t⟩
        h_sum_hyp_338 core_arithmetic_prop_lem_2620 mvpoly_poly_supp_mem_lem_114 hout hnzd h_mem_hyp_2814 h_step_hyp_8682 (A.ideal ⟨U', h_scheme_hyp_36⟩)
        (fun i => (L i).ideal ⟨B.domain, h_step_hyp_57856⟩) m hL' n hn
    rw [h_step_hyp_63036] at key
    rw [schemes_curves_eq_of_ideal_scheme_lem_632]
    refine le_trans key ?_
    refine iSup_le fun i => ?_
    refine iSup_le fun hi => ?_
    have core_arithmetic_eq_of_has_deriv_lem_2 : idealAbsDef_10 k (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 t}) (n - i)
          ((L i).ideal ⟨B.domain, h_step_hyp_57856⟩) =
        (idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) (n - i) (L i)).ideal
          ⟨B.domain, h_step_hyp_57856⟩ := by
      rw [schemes_curves_eq_of_ideal_scheme_lem_544, hP]
    rw [core_arithmetic_eq_of_has_deriv_lem_2]
    exact Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
      idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) (n - l) (L l)) i hi) _

theorem schemes_curves_prop_of_ideal_scheme_lem_14
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 p Z (H :: E)) (h_mem_hyp_2262 : H ≤ Z) (hπ : SchemesCurvesNs742 π Z)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z H)]
    (A : X.IdealSheafData) (m : ℕ) (L : ℕ → X₁.IdealSheafData)
    (hL : ∀ l ≤ m,
      idealIdealSchemeDef_24 π Z ^ (m - l) * L l = (idealAbsDef_28 k p l A).comap π)
    (n : ℕ) (hn : n ≤ m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := schemes_curves_prop_lem_546 h_step_hyp_59650 hπ
    idealAbsDef_28 k (π ≫ p) n (L 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) (n - l) (L l) := by
  let hsmooth : AlgebraicGeometry.Smooth (π ≫ p) := schemes_curves_prop_lem_546 h_step_hyp_59650 hπ
  show idealAbsDef_28 k (π ≫ p) n (L 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) (n - l) (L l)
  have main : ∀ y : ↥X₁, ∃ V : X₁.affineOpens, y ∈ V.1 ∧
      (idealAbsDef_28 k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) (n - l) (L l)).ideal V := by
    intro y
    by_cases hy : π.base y ∈ Z.support
    · exact schemes_curves_prop_of_ideal_scheme_lem_346
        k p π Z H E h_step_hyp_59650 h_mem_hyp_2262 hπ A m L hL n hn y hy
    · have h_step_hyp_4652 : y ∈ π ⁻¹ᵁ (Z.support.compl) := hy
      have : IsIso (π ∣_ (Z.support.compl)) :=
        schemes_curves_dvd_of_ideal_supp_lem hπ (Z.support.compl) (fun x hx => hx)
      obtain ⟨V, hyV, hVW, heq⟩ :=
        schemes_curves_prop_of_ideal_scheme_lem_562 k p π (Z.support.compl) y h_step_hyp_4652 n A
      refine ⟨V, hyV, ?_⟩
      have h_le_hyp_11556 : (idealIdealSchemeDef_24 π Z).ideal V = ⊤ :=
        schemes_curves_eq_of_ideal_scheme_lem_964 _ V.2
          (schemes_curves_eq_of_ideal_supp_lem_52 π Z (V : X₁.Opens) hVW)
      have h_step_hyp_53104 : ∀ l, l ≤ m →
          (L l).ideal V = ((idealAbsDef_28 k p l A).comap π).ideal V := by
        intro l hl
        have hx : (idealIdealSchemeDef_24 π Z ^ (m - l) * L l).ideal V
            = ((idealAbsDef_28 k p l A).comap π).ideal V := by rw [hL l hl]
        have hmul : (idealIdealSchemeDef_24 π Z ^ (m - l) * L l).ideal V
            = (idealIdealSchemeDef_24 π Z ^ (m - l)).ideal V * (L l).ideal V := by
          simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
        rw [hmul, schemes_curves_eq_of_ideal_scheme_lem_184, h_le_hyp_11556, Ideal.top_pow, Ideal.top_mul] at hx
        exact hx
      have h0 : (L 0).ideal V = (A.comap π).ideal V := by
        have h_step_hyp_49946 := h_step_hyp_53104 0 (Nat.zero_le m)
        rwa [schemes_curves_eq_of_ideal_scheme_lem_36] at h_step_hyp_49946
      have core_arithmetic_exists_lem_630 : (idealAbsDef_28 k (π ≫ p) n (L 0)).ideal V = (L n).ideal V := by
        rw [schemes_curves_eq_of_ideal_scheme_lem_632, h0,
          ← schemes_curves_eq_of_ideal_scheme_lem_632 k (π ≫ p) n (A.comap π) V, ← heq, ← h_step_hyp_53104 n hn]
      rw [core_arithmetic_exists_lem_630]
      have hmono := Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
        idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) (n - l) (L l)) n
        (le_refl n)) V
      rwa [Nat.sub_self, schemes_curves_eq_of_ideal_scheme_lem_418] at hmono
  exact schemes_curves_le_of_ideal_scheme_lem_164 main

end SchemesCurvesNs936
