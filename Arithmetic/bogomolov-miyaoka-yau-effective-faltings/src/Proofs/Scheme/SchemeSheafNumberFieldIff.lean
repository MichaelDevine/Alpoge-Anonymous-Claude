import Proofs.Derivation.DerivationKaehlerMvpoly18
noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs3286
open CategoryTheory AlgebraicGeometry AuxNs2369

lemma iff_of_scheme_lem_18 {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U) (y : U) (a : Γ(X, U)) :
    (y : X) ∈ X.basicOpen a ↔ a ∉ (hU.primeIdealOf y).asIdeal := by
  let p : Spec Γ(X, U) := hU.primeIdealOf y
  have hp : hU.fromSpec p = y := hU.fromSpec_primeIdealOf y
  rw [← hp]
  change p ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen a ↔ _
  rw [hU.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen _ _

lemma aux_sym_6306 {X : Scheme} [IsIntegral X] (W : X.Opens) (y : X) (hy : y ∈ W) : genericPoint X ∈ W :=
  ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr ⟨y, trivial, hy⟩

lemma alg_hom_of_scheme_lem_6 {X : Scheme} [IsIntegral X] (W : X.Opens) (y : X) (hy : y ∈ W) (g : Γ(X, W)) :
    algebraMap (X.presheaf.stalk y) X.functionField ((X.presheaf.germ W y hy).hom g) =
      (X.presheaf.germ W (genericPoint X) (aux_sym_6306 W y hy)).hom g :=
  TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hy ((genericPoint_spec X).specializes trivial) g

theorem aux_sym_7565 (aux_sym_6199 : AuxStruct205) {E A : Type} [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (C : AuxNs2369 E) [Algebra A C.field] [IsScalarTower A E C.field] {𝒳 : Scheme.{0}}
    [IsIntegral 𝒳] (f : 𝒳 ⟶ Spec (.of A)) (e : 𝒳.functionField ≃+* C.field)
    (he : ∀ a, e (aux_sym_391 f a) = algebraMap A C.field a) (U : 𝒳.Opens) (δ : Γ(𝒳, U) → Γ(𝒳, U))
    (hc : AuxStruct170 f U δ) (y : 𝒳) (hy : y ∈ U) :
    (f.stalkMap y).hom.FormallySmooth ↔ ∃ a, y ∈ 𝒳.basicOpen (δ a) := by
  obtain ⟨V, h, hU, hV, d, h_step_14344, hd, -⟩ := hc
  let aux_sym_4131 : U := ⟨y, hy⟩
  have hfy : f y ∈ V := h hy
  let h_step_46728 : V := ⟨f y, hfy⟩
  let R := Γ(Spec (.of A), V)
  let B := Γ(𝒳, U)
  let S := 𝒳.presheaf.stalk (aux_sym_4131 : 𝒳)
  let aux_sym_8586 := (Spec (.of A)).presheaf.stalk (h_step_46728 : Spec (.of A))
  let aux_sym_6738 := Γ(Spec (.of A), ⊤)
  letI : Algebra R B := (f.appLE V U h).hom.toAlgebra
  letI : Algebra B S := (𝒳.presheaf.germ U y hy).hom.toAlgebra
  letI : Algebra R aux_sym_8586 := ((Spec (.of A)).presheaf.germ V (f y) hfy).hom.toAlgebra
  have : IsLocalization.AtPrime S (hU.primeIdealOf aux_sym_4131).asIdeal := hU.isLocalization_stalk aux_sym_4131
  have : IsLocalization.AtPrime aux_sym_8586 (hV.primeIdealOf h_step_46728).asIdeal := hV.isLocalization_stalk h_step_46728
  letI : Algebra aux_sym_8586 S := (f.stalkMap y).hom.toAlgebra
  letI : Algebra R S := ((algebraMap B S).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R aux_sym_8586 S := IsScalarTower.of_algebraMap_eq (fun r => by
    change (𝒳.presheaf.germ U y hy).hom ((f.appLE V U h).hom r) =
      (f.stalkMap y).hom (((Spec (.of A)).presheaf.germ V (f y) hfy).hom r)
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
      TopCat.Presheaf.germ_res_apply])
  letI : Algebra S C.field := (e.toRingHom.comp (algebraMap S 𝒳.functionField)).toAlgebra
  have : IsFractionRing S C.field :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors S) (AlgEquiv.ofRingEquiv (f := e) (fun _ => rfl))
  letI : Algebra aux_sym_8586 C.field := ((algebraMap S C.field).comp (algebraMap aux_sym_8586 S)).toAlgebra
  have : IsScalarTower aux_sym_8586 S C.field := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A aux_sym_6738 := (Scheme.ΓSpecIso (.of A)).inv.hom.toAlgebra
  letI : Algebra aux_sym_6738 aux_sym_8586 := ((Spec (.of A)).presheaf.germ ⊤ (f y) trivial).hom.toAlgebra
  letI : Algebra A aux_sym_8586 := ((algebraMap aux_sym_6738 aux_sym_8586).comp (algebraMap A aux_sym_6738)).toAlgebra
  have : IsScalarTower A aux_sym_6738 aux_sym_8586 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallyUnramified A aux_sym_6738 := Algebra.FormallyUnramified.of_surjective (Algebra.ofId A aux_sym_6738)
    (fun x => ⟨(Scheme.ΓSpecIso (.of A)).hom x, by
      change (Scheme.ΓSpecIso (.of A)).inv.hom ((Scheme.ΓSpecIso (.of A)).hom.hom x) = x
      simp⟩)
  have : IsLocalization.AtPrime aux_sym_8586 ((isAffineOpen_top (Spec (.of A))).primeIdealOf ⟨f y, trivial⟩).asIdeal :=
    (isAffineOpen_top (Spec (.of A))).isLocalization_stalk ⟨f y, trivial⟩
  have : Algebra.FormallyEtale aux_sym_6738 aux_sym_8586 := Algebra.FormallyEtale.of_isLocalization
    ((isAffineOpen_top (Spec (.of A))).primeIdealOf ⟨f y, trivial⟩).asIdeal.primeCompl
  have : Algebra.FormallyUnramified A aux_sym_8586 := Algebra.FormallyUnramified.comp A aux_sym_6738 aux_sym_8586
  have : IsScalarTower A aux_sym_8586 C.field := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [← he a]
    change e _ = e (algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField ((f.stalkMap y).hom
      (((Spec (.of A)).presheaf.germ ⊤ (f y) trivial).hom ((Scheme.ΓSpecIso (.of A)).inv.hom a))))
    have h1 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)) (Scheme.Hom.germ_stalkMap f ⊤ y trivial)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
    rw [h1]
    exact congrArg e (alg_hom_of_scheme_lem_6 (X := 𝒳) (f ⁻¹ᵁ ⊤) y trivial _).symm)
  have hE : Module.finrank C.field Ω[C.field⁄E] = 1 := by
    obtain ⟨-, ⟨t, ht⟩, hbij⟩ := aux_sym_6199.aux_sym_4098 E C.field (aux_sym_6199.fld_1081 E C).1
    exact finrank_eq_lem_2 E C.field t (hbij t ht)
  have key := aux_sym_216 A R aux_sym_8586 B S C.field E (hV.primeIdealOf h_step_46728).asIdeal.primeCompl (hU.primeIdealOf aux_sym_4131).asIdeal hE
    aux_sym_6199.rank aux_sym_6199.fld_1360 d hd
  refine key.trans ?_
  simp only [← h_step_14344]
  exact exists_congr fun a => (iff_of_scheme_lem_18 hU aux_sym_4131 (d a)).symm

end aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs3286
