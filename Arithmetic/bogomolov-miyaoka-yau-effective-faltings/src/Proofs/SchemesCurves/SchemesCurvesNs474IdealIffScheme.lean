import Proofs.SchemesCurves.SchemesCurvesNs474SchemesCurvesStruct270
noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting.SchemesCurvesNs474
open CategoryTheory AlgebraicGeometry SmoothCurve

lemma ideal_iff_of_scheme_lem_8 {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U) (y : U) (a : Γ(X, U)) :
    (y : X) ∈ X.basicOpen a ↔ a ∉ (hU.primeIdealOf y).asIdeal := by
  let p : Spec Γ(X, U) := hU.primeIdealOf y
  have hp : hU.fromSpec p = y := hU.fromSpec_primeIdealOf y
  rw [← hp]
  change p ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen a ↔ _
  rw [hU.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen _ _

lemma schemes_curves_mem_lem_258 {X : Scheme} [IsIntegral X] (W : X.Opens) (y : X) (hy : y ∈ W) : genericPoint X ∈ W :=
  ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr ⟨y, trivial, hy⟩

lemma schemes_curves_eq_of_scheme_lem_892 {X : Scheme} [IsIntegral X] (W : X.Opens) (y : X) (hy : y ∈ W) (g : Γ(X, W)) :
    algebraMap (X.presheaf.stalk y) X.functionField ((X.presheaf.germ W y hy).hom g) =
      (X.presheaf.germ W (genericPoint X) (schemes_curves_mem_lem_258 W y hy)).hom g :=
  TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hy ((genericPoint_spec X).specializes trivial) g

theorem artin_galois_eq_lem_7100 (matrix_linear_eq_lem_7804 : SchemesCurvesStruct166) {E A : Type} [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (C : SmoothCurve E) [Algebra A C.field] [IsScalarTower A E C.field] {𝒳 : Scheme.{0}}
    [IsIntegral 𝒳] (f : 𝒳 ⟶ Spec (.of A)) (e : 𝒳.functionField ≃+* C.field)
    (he : ∀ a, e (constants_2 f a) = algebraMap A C.field a) (U : 𝒳.Opens) (δ : Γ(𝒳, U) → Γ(𝒳, U))
    (hc : IsChart f U δ) (y : 𝒳) (hy : y ∈ U) :
    (f.stalkMap y).hom.FormallySmooth ↔ ∃ a, y ∈ 𝒳.basicOpen (δ a) := by
  obtain ⟨V, h, hU, hV, d, h_nat_deg_le_hyp_34, hd, -⟩ := hc
  let polynomial_rings_eq_lem_2682 : U := ⟨y, hy⟩
  have hfy : f y ∈ V := h hy
  let h_step_hyp_52774 : V := ⟨f y, hfy⟩
  let R := Γ(Spec (.of A), V)
  let B := Γ(𝒳, U)
  let S := 𝒳.presheaf.stalk (polynomial_rings_eq_lem_2682 : 𝒳)
  let CoreArithmeticNs3162 := (Spec (.of A)).presheaf.stalk (h_step_hyp_52774 : Spec (.of A))
  let ArtinGaloisNs1958 := Γ(Spec (.of A), ⊤)
  letI : Algebra R B := (f.appLE V U h).hom.toAlgebra
  letI : Algebra B S := (𝒳.presheaf.germ U y hy).hom.toAlgebra
  letI : Algebra R CoreArithmeticNs3162 := ((Spec (.of A)).presheaf.germ V (f y) hfy).hom.toAlgebra
  have : IsLocalization.AtPrime S (hU.primeIdealOf polynomial_rings_eq_lem_2682).asIdeal := hU.isLocalization_stalk polynomial_rings_eq_lem_2682
  have : IsLocalization.AtPrime CoreArithmeticNs3162 (hV.primeIdealOf h_step_hyp_52774).asIdeal := hV.isLocalization_stalk h_step_hyp_52774
  letI : Algebra CoreArithmeticNs3162 S := (f.stalkMap y).hom.toAlgebra
  letI : Algebra R S := ((algebraMap B S).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R CoreArithmeticNs3162 S := IsScalarTower.of_algebraMap_eq (fun r => by
    change (𝒳.presheaf.germ U y hy).hom ((f.appLE V U h).hom r) =
      (f.stalkMap y).hom (((Spec (.of A)).presheaf.germ V (f y) hfy).hom r)
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
      TopCat.Presheaf.germ_res_apply])
  letI : Algebra S C.field := (e.toRingHom.comp (algebraMap S 𝒳.functionField)).toAlgebra
  have : IsFractionRing S C.field :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors S) (AlgEquiv.ofRingEquiv (f := e) (fun _ => rfl))
  letI : Algebra CoreArithmeticNs3162 C.field := ((algebraMap S C.field).comp (algebraMap CoreArithmeticNs3162 S)).toAlgebra
  have : IsScalarTower CoreArithmeticNs3162 S C.field := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A ArtinGaloisNs1958 := (Scheme.ΓSpecIso (.of A)).inv.hom.toAlgebra
  letI : Algebra ArtinGaloisNs1958 CoreArithmeticNs3162 := ((Spec (.of A)).presheaf.germ ⊤ (f y) trivial).hom.toAlgebra
  letI : Algebra A CoreArithmeticNs3162 := ((algebraMap ArtinGaloisNs1958 CoreArithmeticNs3162).comp (algebraMap A ArtinGaloisNs1958)).toAlgebra
  have : IsScalarTower A ArtinGaloisNs1958 CoreArithmeticNs3162 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallyUnramified A ArtinGaloisNs1958 := Algebra.FormallyUnramified.of_surjective (Algebra.ofId A ArtinGaloisNs1958)
    (fun x => ⟨(Scheme.ΓSpecIso (.of A)).hom x, by
      change (Scheme.ΓSpecIso (.of A)).inv.hom ((Scheme.ΓSpecIso (.of A)).hom.hom x) = x
      simp⟩)
  have : IsLocalization.AtPrime CoreArithmeticNs3162 ((isAffineOpen_top (Spec (.of A))).primeIdealOf ⟨f y, trivial⟩).asIdeal :=
    (isAffineOpen_top (Spec (.of A))).isLocalization_stalk ⟨f y, trivial⟩
  have : Algebra.FormallyEtale ArtinGaloisNs1958 CoreArithmeticNs3162 := Algebra.FormallyEtale.of_isLocalization
    ((isAffineOpen_top (Spec (.of A))).primeIdealOf ⟨f y, trivial⟩).asIdeal.primeCompl
  have : Algebra.FormallyUnramified A CoreArithmeticNs3162 := Algebra.FormallyUnramified.comp A ArtinGaloisNs1958 CoreArithmeticNs3162
  have : IsScalarTower A CoreArithmeticNs3162 C.field := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [← he a]
    change e _ = e (algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField ((f.stalkMap y).hom
      (((Spec (.of A)).presheaf.germ ⊤ (f y) trivial).hom ((Scheme.ΓSpecIso (.of A)).inv.hom a))))
    have h1 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)) (Scheme.Hom.germ_stalkMap f ⊤ y trivial)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
    rw [h1]
    exact congrArg e (schemes_curves_eq_of_scheme_lem_892 (X := 𝒳) (f ⁻¹ᵁ ⊤) y trivial _).symm)
  have hE : Module.finrank C.field Ω[C.field⁄E] = 1 := by
    obtain ⟨-, ⟨t, ht⟩, hbij⟩ := matrix_linear_eq_lem_7804.IsMvpolyPolyExistsPred114 E C.field (matrix_linear_eq_lem_7804.val_fld_2422 E C).1
    exact finrank_eq_of_bij_lem E C.field t (hbij t ht)
  have key := matrix_linear_prop_of_matrix_lem A R CoreArithmeticNs3162 B S C.field E (hV.primeIdealOf h_step_hyp_52774).asIdeal.primeCompl (hU.primeIdealOf polynomial_rings_eq_lem_2682).asIdeal hE
    matrix_linear_eq_lem_7804.rank matrix_linear_eq_lem_7804.val_fld_3038 d hd
  refine key.trans ?_
  simp only [← h_nat_deg_le_hyp_34]
  exact exists_congr fun a => (ideal_iff_of_scheme_lem_8 hU polynomial_rings_eq_lem_2682 (d a)).symm

end Arithmetic2.Parshin.SchemeSetting.SchemesCurvesNs474
