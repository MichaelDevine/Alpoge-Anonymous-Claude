import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs48
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem ideal_iff_of_prime_lem {A B : CommRingCat.{u}} (ψ : A ⟶ B)
    (q : PrimeSpectrum B) (a : A) :
    a ∈ ((Spec.map ψ) q).asIdeal ↔ (ConcreteCategory.hom ψ) a ∈ q.asIdeal := Iff.rfl

private theorem ideal_prime_eq_lem_16 {A B : CommRingCat.{u}} (φ : A ⟶ B) [IsIso φ]
    (W : Set (PrimeSpectrum A)) :
    PrimeSpectrum.vanishingIdeal (⇑(Spec.map φ) ⁻¹' W)
      = Ideal.map (ConcreteCategory.hom φ) (PrimeSpectrum.vanishingIdeal W) := by
  have hinv : ∀ p : PrimeSpectrum (A : Type u),
      ((Spec.map φ) ((Spec.map (inv φ)) p) : PrimeSpectrum (A : Type u)) = p := by
    intro p
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro a
    constructor
    · intro hmem
      have h1 : (ConcreteCategory.hom (inv φ)) ((ConcreteCategory.hom φ) a) ∈ p.asIdeal :=
        (ideal_iff_of_prime_lem (inv φ) p _).mp ((ideal_iff_of_prime_lem φ _ a).mp hmem)
      rwa [IsIso.hom_inv_id_apply] at h1
    · intro hmem
      refine (ideal_iff_of_prime_lem φ _ a).mpr ?_
      refine (ideal_iff_of_prime_lem (inv φ) p _).mpr ?_
      rw [IsIso.hom_inv_id_apply]
      exact hmem
  apply le_antisymm
  · intro a ha
    rw [PrimeSpectrum.mem_vanishingIdeal] at ha
    have hmem : (ConcreteCategory.hom (inv φ)) a ∈ PrimeSpectrum.vanishingIdeal W := by
      rw [PrimeSpectrum.mem_vanishingIdeal]
      intro p hp
      have h1 : (Spec.map φ) ((Spec.map (inv φ)) p) ∈ W :=
        cast (congrArg (fun x : PrimeSpectrum (A : Type u) => x ∈ W) (hinv p)).symm hp
      exact (ideal_iff_of_prime_lem (inv φ) p a).mp (ha _ h1)
    have h3 : (ConcreteCategory.hom φ) ((ConcreteCategory.hom (inv φ)) a) = a := by
      rw [IsIso.inv_hom_id_apply]
    have h5 := Ideal.mem_map_of_mem (ConcreteCategory.hom φ) hmem
    rwa [h3] at h5
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [PrimeSpectrum.mem_vanishingIdeal] at ha
    rw [Ideal.mem_comap, PrimeSpectrum.mem_vanishingIdeal]
    intro q hq
    exact (ideal_iff_of_prime_lem φ q a).mp (ha _ hq)

private theorem ideal_prime_eq_of_scheme_lem_4 {Y Y' : Scheme.{u}} (ψ : Y' ⟶ Y) [IsIso ψ]
    (T : Set Y) (U : Y.affineOpens) (hV : IsAffineOpen (ψ ⁻¹ᵁ (U : Y.Opens))) :
    PrimeSpectrum.vanishingIdeal (⇑hV.fromSpec ⁻¹' (⇑ψ ⁻¹' T))
      = Ideal.map (ConcreteCategory.hom (ψ.app (U : Y.Opens)))
          (PrimeSpectrum.vanishingIdeal (⇑U.2.fromSpec ⁻¹' T)) := by
  have : IsIso (ψ.app (U : Y.Opens)) := inferInstance
  have hU : IsAffineOpen (U : Y.Opens) := U.2
  have happ : ψ.appLE (U : Y.Opens) (ψ ⁻¹ᵁ (U : Y.Opens)) le_rfl = ψ.app (U : Y.Opens) := by
    simp [Scheme.Hom.appLE]
  have hsq : Spec.map (ψ.app (U : Y.Opens)) ≫ hU.fromSpec = hV.fromSpec ≫ ψ := by
    rw [← happ]
    exact AlgebraicGeometry.IsAffineOpen.SpecMap_appLE_fromSpec ψ hU hV le_rfl
  have matrix_linear_exists_lem_288 : ∀ z, ψ (hV.fromSpec z) = hU.fromSpec ((Spec.map (ψ.app (U : Y.Opens))) z) := by
    intro z
    have h := congrArg
      (fun m : Spec Γ(Y', ψ ⁻¹ᵁ (U : Y.Opens)) ⟶ Y => ⇑m z) hsq
    simpa using h.symm
  refine Eq.trans ?_ (ideal_prime_eq_lem_16 (ψ.app (U : Y.Opens)) (⇑hU.fromSpec ⁻¹' T))
  exact congrArg PrimeSpectrum.vanishingIdeal
    (Set.ext fun z => iff_of_eq (congrArg (fun y => y ∈ T) (matrix_linear_exists_lem_288 z)))

private theorem ideal_mem_lem_114 {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) {a : R}
    (h : a ∈ IsLocalRing.maximalIdeal R) : e a ∈ IsLocalRing.maximalIdeal S := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h
  intro hu
  exact h (by simpa using hu.map (e.symm : S →+* R))

private theorem schemes_curves_eq_lem_1512 {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : Fin n → R)
    (h : IsSchemesCurvesPropPred R n x) :
    IsSchemesCurvesPropPred S n (fun i => e (x i)) := by
  obtain ⟨h_mem_hyp_2074, hdim⟩ := h
  have hle : Ideal.span (Set.range fun i => e (x i)) ≤ IsLocalRing.maximalIdeal S := by
    rw [Ideal.span_le]
    rintro z ⟨i, rfl⟩
    show e (x i) ∈ IsLocalRing.maximalIdeal S
    refine ideal_mem_lem_114 e ?_
    rw [← h_mem_hyp_2074]
    exact Ideal.subset_span ⟨i, rfl⟩
  have IsSumExistsPred28 : IsLocalRing.maximalIdeal S ≤ Ideal.span (Set.range fun i => e (x i)) := by
    intro y hy
    have h1 : Ideal.span (Set.range x)
        ≤ Ideal.comap (e : R →+* S) (Ideal.span (Set.range fun i => e (x i))) := by
      rw [Ideal.span_le]
      rintro z ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.coe_coe]
      exact Ideal.subset_span ⟨i, rfl⟩
    have h2 : e.symm y ∈ IsLocalRing.maximalIdeal R := ideal_mem_lem_114 e.symm hy
    have h3 : e.symm y ∈ Ideal.span (Set.range x) := by rw [h_mem_hyp_2074]; exact h2
    have h4 := h1 h3
    rw [Ideal.mem_comap] at h4
    simpa using h4
  exact ⟨le_antisymm hle IsSumExistsPred28, hdim.trans (ringKrullDim_eq_of_ringEquiv e)⟩

private theorem schemes_curves_prop_lem_1376 {R : Type u} [CommRing R] [IsLocalRing R]
    (n : ℕ) {x y : Fin n → R} (h : ∀ i, x i = y i) (hy : IsSchemesCurvesPropPred R n y) :
    IsSchemesCurvesPropPred R n x := by
  have hxy : x = y := funext h
  rw [hxy]
  exact hy

private theorem schemes_curves_eq_of_scheme_lem_24 {W Y Z T : Scheme.{u}} (a : W ≅ Y) (b : Z ≅ T)
    (p : W ⟶ Z) (q : Y ⟶ T) (hw : a.hom ≫ q = p ≫ b.hom) :
    a.inv ≫ p = q ≫ b.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem schemes_curves_eq_of_scheme_lem_1178 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) {i j : ℕ}
    (hij : i = j) : (eqToIso (congrArg s.IsAbsEqPred4 hij)).hom ≫ s.schemesCurvesDef_52 j = s.schemesCurvesDef_52 i := by
  subst hij
  simp

private theorem schemes_curves_le_of_scheme_lem_14 {X : Scheme.{u}} {B B' : SchemesCurvesNs174 X}
    (e : ∀ i : ℕ, i ≤ B.length → (B.IsAbsEqPred4 i ≅ B'.IsAbsEqPred4 i))
    (h0 : (e 0 (Nat.zero_le _)).hom ≫ B'.isoZero.hom = B.isoZero.hom)
    (core_arithmetic_exists_lem_630 : ∀ i : ℕ, ∀ hi : i < B.length,
        (e (i + 1) hi).hom ≫ B'.schemesCurvesDef_78 i = B.schemesCurvesDef_78 i ≫ (e i hi.le).hom) :
    ∀ (i : ℕ) (hi : i ≤ B.length), (e i hi).hom ≫ B'.schemesCurvesDef_52 i = B.schemesCurvesDef_52 i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [B'.schemes_curves_eq_lem_120, B.schemes_curves_eq_lem_120]
    exact h0
  | succ n ih =>
    intro hi
    have hn : n < B.length := hi
    rw [B'.schemes_curves_eq_lem_3602, B.schemes_curves_eq_lem_3602, ← Category.assoc]
    show ((e (n + 1) hn).hom ≫ B'.schemesCurvesDef_78 n) ≫ B'.schemesCurvesDef_52 n
      = B.schemesCurvesDef_78 n ≫ B.schemesCurvesDef_52 n
    rw [core_arithmetic_exists_lem_630 n hn, Category.assoc, ih hn.le]

private theorem supp_mem_of_ideal_lem_8 {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    (I : Z.IdealSheafData) {x : Y} (hx : x ∈ (I.comap g).support) : g x ∈ I.support := by
  have h := Scheme.IdealSheafData.support_comap I g
  rw [h] at hx
  exact hx

private theorem supp_mem_of_ideal_lem_28 {Y Z : Scheme.{u}} (g : Y ≅ Z) (I : Z.IdealSheafData)
    {x : Z} (hx : x ∈ I.support) : g.inv x ∈ (I.comap g.hom).support := by
  have hI : (I.comap g.hom).comap g.inv = I := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have hx' : x ∈ ((I.comap g.hom).comap g.inv).support := by rw [hI]; exact hx
  exact supp_mem_of_ideal_lem_8 g.inv (I.comap g.hom) hx'

private theorem schemes_curves_dvd_of_scheme_lem_12 {Y Z : Scheme.{u}} {f₁ f₂ : Y ⟶ Z} (hf : f₁ = f₂)
    (U : Z.Opens) (h : IsIso (f₁ ∣_ U)) : IsIso (f₂ ∣_ U) := by
  subst hf
  exact h

private theorem scheme_eq_lem_198 {Y Z : Scheme.{u}} (g : Y ≅ Z) : IsOpenMap (⇑g.hom) :=
  (Scheme.homeoOfIso g).isOpenMap

private theorem schemes_curves_prop_of_scheme_lem_124 {Y Y' X : Scheme.{u}} (g : Y ≅ Y') (p : Y ⟶ X)
    (S : TopologicalSpace.Closeds X) (hS : SchemesCurvesNs636 (idealSchemeDef_26 p S)) :
    SchemesCurvesNs636 (idealSchemeDef_26 (g.inv ≫ p) S) := by
  intro y'
  obtain ⟨hreg, U, hy, n, fs, J, h_step_hyp_57462, h_ideal_norm_ideal_le_hyp_10⟩ := hS (g.inv.base y')
  have hsi : IsIso (g.inv.stalkMap y') := inferInstance
  have hV : IsAffineOpen (g.inv ⁻¹ᵁ (U : Y.Opens)) := U.2.preimage_of_isIso g.inv
  have he : ∀ t, (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv t
      = (ConcreteCategory.hom (g.inv.stalkMap y')) t := fun _ => rfl
  have log_height_abs_le_lem : ∀ s : Γ(Y, (U : Y.Opens)),
      (ConcreteCategory.hom (Y'.presheaf.germ (g.inv ⁻¹ᵁ (U : Y.Opens)) y' hy))
          ((ConcreteCategory.hom (g.inv.app (U : Y.Opens))) s)
        = (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv
            ((ConcreteCategory.hom (Y.presheaf.germ (U : Y.Opens) (g.inv.base y') hy)) s) := by
    intro s
    rw [he]
    simp
  refine ⟨?_, ⟨g.inv ⁻¹ᵁ (U : Y.Opens), hV⟩, hy, n,
    fun i => (ConcreteCategory.hom (g.inv.app (U : Y.Opens))) (fs i), J, ?_, ?_⟩
  · have := hreg
    exact IsRegularLocalRing.of_ringEquiv (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv
  · refine schemes_curves_prop_lem_1376 n (fun i => log_height_abs_le_lem (fs i)) ?_
    exact schemes_curves_eq_lem_1512
      (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv n
      (fun i => (ConcreteCategory.hom
        (Y.presheaf.germ (U : Y.Opens) (g.inv.base y') hy)) (fs i)) h_step_hyp_57462
  · have h1 : (idealSchemeDef_26 (g.inv ≫ p) S).ideal ⟨g.inv ⁻¹ᵁ (U : Y.Opens), hV⟩
        = PrimeSpectrum.vanishingIdeal
            (⇑hV.fromSpec ⁻¹' (⇑(g.inv ≫ p) ⁻¹' (S : Set X))) := by
      simp [idealSchemeDef_26, Scheme.IdealSheafData.vanishingIdeal_ideal]
    have h2 : (idealSchemeDef_26 p S).ideal U
        = PrimeSpectrum.vanishingIdeal (⇑U.2.fromSpec ⁻¹' (⇑p ⁻¹' (S : Set X))) := by
      simp [idealSchemeDef_26, Scheme.IdealSheafData.vanishingIdeal_ideal]
    have hcomp : (⇑(g.inv ≫ p) ⁻¹' (S : Set X)) = ⇑g.inv ⁻¹' (⇑p ⁻¹' (S : Set X)) := by
      ext z
      simp
    rw [h1, hcomp, ideal_prime_eq_of_scheme_lem_4 g.inv (⇑p ⁻¹' (S : Set X)) U hV, ← h2, h_ideal_norm_ideal_le_hyp_10,
      Ideal.map_span]
    simp [map_prod]

theorem SchemesCurvesNs174.SchemesCurvesNs26.symm {X : Scheme.{u}} {B B' : SchemesCurvesNs174 X}
    (h : B.SchemesCurvesNs26 B') : B'.SchemesCurvesNs26 B := by
  obtain ⟨hL, e, h0, core_arithmetic_exists_lem_630, prop_fld_860⟩ := h
  have p1 : (e 0 (Nat.zero_le _)).inv ≫ B.isoZero.hom = B'.isoZero.hom := by
    rw [Iso.inv_comp_eq]
    exact h0.symm
  have p2 : ∀ (i : ℕ) (hi : i < B'.length),
      (e (i + 1) (by omega)).inv ≫ B.schemesCurvesDef_78 i
        = B'.schemesCurvesDef_78 i ≫ (e i (by omega)).inv := by
    intro i hi
    have hi' : i < B.length := by omega
    exact schemes_curves_eq_of_scheme_lem_24 (e (i + 1) hi') (e i hi'.le) (B.schemesCurvesDef_78 i)
      (B'.schemesCurvesDef_78 i) (core_arithmetic_exists_lem_630 i hi')
  have core_arithmetic_ne_zero_lem_70 : ∀ (i : ℕ) (hi : i < B'.length),
      (B.center i).comap (e i (by omega)).inv = B'.center i := by
    intro i hi
    have hi' : i < B.length := by omega
    rw [← prop_fld_860 i hi', ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  exact ⟨hL.symm, fun i hi => (e i (by omega)).symm, p1, p2, core_arithmetic_ne_zero_lem_70⟩

theorem SchemesCurvesNs174.SchemesCurvesNs26.trans {X : Scheme.{u}} {B B' B'' : SchemesCurvesNs174 X}
    (h : B.SchemesCurvesNs26 B') (h' : B'.SchemesCurvesNs26 B'') : B.SchemesCurvesNs26 B'' := by
  obtain ⟨hL, e, h0, core_arithmetic_exists_lem_630, prop_fld_860⟩ := h
  obtain ⟨hL', g, matrixLinearDef_936, matrix_linear_exists_lem_1490, h_step_hyp_45168⟩ := h'
  have p1 : ((e 0 (Nat.zero_le _)).hom ≫ (g 0 (Nat.zero_le _)).hom) ≫ B''.isoZero.hom
      = B.isoZero.hom := by
    rw [Category.assoc, matrixLinearDef_936, h0]
  have p2 : ∀ (i : ℕ) (hi : i < B.length),
      ((e (i + 1) hi).hom ≫ (g (i + 1) (by omega)).hom) ≫ B''.schemesCurvesDef_78 i
        = B.schemesCurvesDef_78 i ≫ ((e i hi.le).hom ≫ (g i (by omega)).hom) := by
    intro i hi
    have hi' : i < B'.length := by omega
    rw [Category.assoc, matrix_linear_exists_lem_1490 i hi', ← Category.assoc, core_arithmetic_exists_lem_630 i hi, Category.assoc]
  have core_arithmetic_ne_zero_lem_70 : ∀ (i : ℕ) (hi : i < B.length),
      (B''.center i).comap ((e i hi.le).hom ≫ (g i (by omega)).hom) = B.center i := by
    intro i hi
    have hi' : i < B'.length := by omega
    rw [Scheme.IdealSheafData.comap_comp, h_step_hyp_45168 i hi', prop_fld_860 i hi]
  exact ⟨hL.trans hL', fun i hi => (e i hi) ≪≫ (g i (by omega)), p1, p2, core_arithmetic_ne_zero_lem_70⟩

theorem SchemesCurvesNs174.SchemesCurvesNs26.schemes_curves_eq_of_scheme_lem_1158 {X : Scheme.{u}} {B B' : SchemesCurvesNs174 X}
    (h : B.SchemesCurvesNs26 B') :
    ∃ e : B.top ≅ B'.top, e.hom ≫ B'.schemesCurvesDef_12 = B.schemesCurvesDef_12 := by
  obtain ⟨hL, e, h0, core_arithmetic_exists_lem_630, _⟩ := h
  refine ⟨e B.length le_rfl ≪≫ eqToIso (congrArg B'.IsAbsEqPred4 hL), ?_⟩
  rw [SchemesCurvesNs174.scheme_le_lem_6, SchemesCurvesNs174.scheme_le_lem_6, Iso.trans_hom,
    Category.assoc, schemes_curves_eq_of_scheme_lem_1178 B' hL]
  exact schemes_curves_le_of_scheme_lem_14 e h0 core_arithmetic_exists_lem_630 B.length le_rfl

theorem SchemesCurvesNs48.core_arithmetic_prop_lem_14 (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    {B B' : SchemesCurvesNs174 X} (h : B.SchemesCurvesNs26 B') (hB : SchemesCurvesNs48 k X f B) :
    SchemesCurvesNs48 k X f B' := by
  obtain ⟨ε, hε⟩ := h.schemes_curves_eq_of_scheme_lem_1158
  obtain ⟨hs, hp, hiso, hd, hc, h_step_hyp_59650⟩ := hB
  have mvpoly_poly_coeff_eq_lem_106 : B'.schemesCurvesDef_12 = ε.inv ≫ B.schemesCurvesDef_12 := by
    rw [← hε, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have witt_subspace_eq_lem_336 : AlgebraicGeometry.Smooth (B'.schemesCurvesDef_12 ≫ f) := by
    have := hs
    rw [mvpoly_poly_coeff_eq_lem_106, Category.assoc]
    infer_instance
  have core_arithmetic_exists_lem_182 : AlgebraicGeometry.IsProper B'.schemesCurvesDef_12 := by
    have := hp
    rw [mvpoly_poly_coeff_eq_lem_106]
    infer_instance
  have matrix_linear_ne_zero_lem_334 : CategoryTheory.IsIso
      (AlgebraicGeometry.morphismRestrict B'.schemesCurvesDef_12 f.smoothLocus) := by
    have hres : IsIso (ε.hom ∣_ (B'.schemesCurvesDef_12 ⁻¹ᵁ f.smoothLocus)) := inferInstance
    have hA : IsIso (ε.hom ∣_ (B'.schemesCurvesDef_12 ⁻¹ᵁ f.smoothLocus) ≫ B'.schemesCurvesDef_12 ∣_ f.smoothLocus) := by
      have h0 : IsIso ((ε.hom ≫ B'.schemesCurvesDef_12) ∣_ f.smoothLocus) :=
        schemes_curves_dvd_of_scheme_lem_12 hε.symm f.smoothLocus hiso
      rw [AlgebraicGeometry.morphismRestrict_comp] at h0
      exact h0
    exact IsIso.of_isIso_comp_left (ε.hom ∣_ (B'.schemesCurvesDef_12 ⁻¹ᵁ f.smoothLocus))
      (B'.schemesCurvesDef_12 ∣_ f.smoothLocus)
  have core_arithmetic_exists_lem_1208 : Dense (⇑B'.schemesCurvesDef_12 ⁻¹' (f.smoothLocus : Set X)) := by
    have hpre : ⇑B'.schemesCurvesDef_12 ⁻¹' (f.smoothLocus : Set X)
        = ⇑ε.inv ⁻¹' (⇑B.schemesCurvesDef_12 ⁻¹' (f.smoothLocus : Set X)) := by
      rw [mvpoly_poly_coeff_eq_lem_106]
      ext x
      simp
    rw [hpre]
    exact hd.preimage (scheme_eq_lem_198 ε.symm)
  have polynomial_rings_eq_lem_2634 : B'.IsSuppSchemeLtPred4 ((schemeDef_152 f : TopologicalSpace.Closeds X) : Set X) := by
    obtain ⟨hL, h_step_hyp_37862, h0, core_arithmetic_exists_lem_630, prop_fld_860⟩ := h
    intro i hi x hx
    have hi' : i < B.length := by omega
    have hy := supp_mem_of_ideal_lem_28 (h_step_hyp_37862 i hi'.le) (B'.center i) hx
    rw [prop_fld_860 i hi'] at hy
    have matrix_linear_exists_lem_288 := hc i hi' _ hy
    have h_eq_hyp_322 : (h_step_hyp_37862 i hi'.le).hom ≫ B'.schemesCurvesDef_52 i = B.schemesCurvesDef_52 i :=
      schemes_curves_le_of_scheme_lem_14 h_step_hyp_37862 h0 core_arithmetic_exists_lem_630 i hi'.le
    have hinv : (h_step_hyp_37862 i hi'.le).inv ≫ B.schemesCurvesDef_52 i = B'.schemesCurvesDef_52 i := by
      rw [← h_eq_hyp_322, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have zmodDef_48 : B'.schemesCurvesDef_52 i x = B.schemesCurvesDef_52 i ((h_step_hyp_37862 i hi'.le).inv x) := by
      rw [← hinv]
      simp
    rw [zmodDef_48]
    exact matrix_linear_exists_lem_288
  have core_arithmetic_eq_lem_8902 : SchemesCurvesNs636 (idealSchemeDef_26 B'.schemesCurvesDef_12 (schemeDef_152 f)) := by
    rw [mvpoly_poly_coeff_eq_lem_106]
    exact schemes_curves_prop_of_scheme_lem_124 ε B.schemesCurvesDef_12 (schemeDef_152 f) h_step_hyp_59650
  exact ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩

end SchemesCurvesNs936

end
