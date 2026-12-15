import Proofs.SchemesCurves.SemiabelianSpec

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

namespace Lang

variable {k : Type} [Field k]

lemma schemes_curves_eq_lem_1962 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (φ : R →ₐ[k] S) (ψ : S →ₐ[k] T) :
    specMap ψ ≫ specMap φ = specMap (ψ.comp φ) := by
  apply Over.OverMorphism.ext
  simp only [specMap, Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma schemes_curves_eq_lem_2186 [Fintype k] {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (ψ : R →ₐ[k] S) (m : ℕ) : convexMeasureDef_12 k S m ≫ specMap ψ = specMap ψ ≫ convexMeasureDef_12 k R m := by
  rw [convexMeasureDef_12, convexMeasureDef_12, schemes_curves_eq_lem_1962, schemes_curves_eq_lem_1962]
  congr 1
  ext a
  simp only [AlgHom.comp_apply]
  induction m generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [_root_.pow_succ, AlgHom.mul_apply, FiniteField.frobeniusAlgHom_apply, ← map_pow, ih]

lemma schemes_curves_eq_of_inj_lem_20 {A L R : Type} [CommRing A] [CommRing L] [CommRing R] (i : A →+* L)
    (hi : Injective i) (t : Spec (.of A) ⟶ Spec (.of R)) (a : R →+* A)
    (h : Spec.map (CommRingCat.ofHom i) ≫ t = Spec.map (CommRingCat.ofHom (i.comp a))) :
    t = Spec.map (CommRingCat.ofHom a) := by
  rw [← Spec.map_preimage t] at h ⊢
  rw [← Spec.map_comp, Spec.map_inj] at h
  rw [Spec.map_inj]
  ext r
  apply hi
  have := congr_arg (fun φ => φ.hom r) h
  simpa using this

lemma schemes_curves_mem_lem_126 {K : Type} [Field K] (O : ValuationSubring K) (y : K) (q : ℕ) (hq : 2 ≤ q)
    (h : y ^ q = y) : y ∈ O := by
  rcases O.mem_or_inv_mem y with hy | hy
  · exact hy
  · by_cases h0 : y = 0
    · rw [h0]; exact zero_mem O
    · have h2 : y * y ^ (q - 2) = 1 := by
        have h3 : y ^ (q - 2) * y * y = 1 * y := by
          rw [_root_.one_mul, ← _root_.pow_succ, ← _root_.pow_succ]
          convert h using 2
          omega
        rw [_root_.mul_comm]; exact mul_right_cancel₀ h0 h3
      rw [eq_inv_of_mul_eq_one_left h2, ← _root_.inv_pow]
      exact pow_mem hy _

end Lang

open Lang in
theorem schemes_curves_eq_lem_3002 : AbelianHeightsNs368 := by
  intro h_step_hyp_53692 h_step_hyp_58680 h_step_hyp_20206 k Ω _ _ _ _ _ B m P hm
  let X := B.toOver.left
  have hx : X.fromSpecStalk (genericPoint X) ≫ B.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k B.SchemesCurvesStruct8)) := by
    have h1 := AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv (CommRingCat.of k)
    calc X.fromSpecStalk _ ≫ B.toOver.hom
        = X.fromSpecStalk _ ≫ B.toOver.hom ≫ (Spec (.of k)).toSpecΓ ≫
            Spec.map (Scheme.ΓSpecIso _).inv := by rw [h1, Category.comp_id]
      _ = _ := by
        rw [Scheme.toSpecΓ_naturality_assoc, Scheme.fromSpecStalk_toSpecΓ_assoc, ← Spec.map_comp,
          ← Spec.map_comp]
        rfl
  let x : spec k B.SchemesCurvesStruct8 ⟶ B.toOver := Over.homMk (X.fromSpecStalk (genericPoint X)) hx
  obtain ⟨j, hj⟩ := h_step_hyp_20206 k B m x hm rfl

  obtain ⟨x0, linear_recurrence_eq_lem_96, hP⟩ : ∃ (x0 : X) (linear_recurrence_eq_lem_96 : X.presheaf.stalk x0 ⟶ CommRingCat.of Ω),
      Spec.map linear_recurrence_eq_lem_96 ≫ X.fromSpecStalk x0 = P.left :=
    ⟨_, _, Scheme.Spec_stalkClosedPointTo_fromSpecStalk P.left⟩
  let i : X.presheaf.stalk x0 →+* B.SchemesCurvesStruct8 :=
    algebraMap (X.presheaf.stalk x0) X.functionField
  have hi : Injective i := IsFractionRing.injective (X.presheaf.stalk x0) X.functionField
  have hiS : Spec.map (CommRingCat.ofHom i) ≫ X.fromSpecStalk x0 =
      X.fromSpecStalk (genericPoint X) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x0)
  obtain ⟨O, e, hO, he⟩ := h_step_hyp_53692 (X.presheaf.stalk x0) B.SchemesCurvesStruct8 Ω (j.toRingHom.comp i)
    linear_recurrence_eq_lem_96.hom (j.toRingHom.injective.comp hi)
  have hk : ∀ c : k, algebraMap k B.SchemesCurvesStruct8 c ∈ O := fun c =>
    schemes_curves_mem_lem_126 O _ (Fintype.card k) Fintype.one_lt_card
      (by rw [← map_pow, FiniteField.pow_card])
  let _ : Algebra k O := ((algebraMap k B.SchemesCurvesStruct8).codRestrict O hk).toAlgebra
  have _ : IsScalarTower k O B.SchemesCurvesStruct8 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨coreArithmeticDef_1672, hxt⟩ := (h_step_hyp_58680 k O B.SchemesCurvesStruct8 B.toOver B.proper).2 x
  let g : X.presheaf.stalk x0 →+* O := (j.toRingHom.comp i).codRestrict O hO
  have hgi : CommRingCat.ofHom g ≫ CommRingCat.ofHom (algebraMap O B.SchemesCurvesStruct8) =
      CommRingCat.ofHom i ≫ CommRingCat.ofHom (j : B.SchemesCurvesStruct8 →+* B.SchemesCurvesStruct8) := by
    ext a; rfl
  have hz : Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 ≫ B.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k O)) := by
    apply schemes_curves_eq_of_inj_lem_20 (algebraMap O B.SchemesCurvesStruct8) Subtype.val_injective
    rw [← Spec.map_comp_assoc, hgi, Spec.map_comp_assoc, reassoc_of% hiS, hx, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 2
    ext c
    exact j.commutes c

  let z : spec k O ⟶ B.toOver :=
    Over.homMk (Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0)
      ((Category.assoc _ _ _).trans hz)
  have hPz : Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 =
      P.left := by
    rw [← Spec.map_comp_assoc, ← hP]
    congr 2
    ext a
    exact he a
  have matrix_linear_eq_zero_lem_1192 : ∀ c, e (algebraMap k O c) = algebraMap k Ω c := by
    have h1 : Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom (algebraMap k O)) =
        Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
      calc _ = (Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom g) ≫
            X.fromSpecStalk x0) ≫ B.toOver.hom := by rw [← hz]; simp only [Category.assoc]
        _ = _ := by rw [hPz]; exact Over.w P
    rw [← Spec.map_comp, Spec.map_inj] at h1
    intro c
    exact congr_arg (fun φ => φ.hom c) h1
  let e' : O →ₐ[k] Ω := { e with commutes' := matrix_linear_eq_zero_lem_1192 }
  have h_step_hyp_22210 : specMap (IsScalarTower.toAlgHom k O B.SchemesCurvesStruct8) ≫ coreArithmeticDef_1672 = x := hxt
  have CoreArithmeticNs3744 : specMap (IsScalarTower.toAlgHom k O B.SchemesCurvesStruct8) ≫ z = specMap j ≫ x := by
    apply Over.OverMorphism.ext
    show Spec.map (CommRingCat.ofHom (algebraMap O B.SchemesCurvesStruct8)) ≫
        Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 =
      Spec.map (CommRingCat.ofHom (j : B.SchemesCurvesStruct8 →+* B.SchemesCurvesStruct8)) ≫
        X.fromSpecStalk (genericPoint X)
    rw [← hiS, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hgi]
  have E2 : specMap e' ≫ z = P := Over.OverMorphism.ext hPz
  have PolynomialRingsNs606 : convexMeasureDef_12 k O m ≫ coreArithmeticDef_1672 = z * coreArithmeticDef_1672 := by
    apply (h_step_hyp_58680 k O B.SchemesCurvesStruct8 B.toOver B.proper).1
    show specMap (IsScalarTower.toAlgHom k O B.SchemesCurvesStruct8) ≫ convexMeasureDef_12 k O m ≫ coreArithmeticDef_1672 =
      specMap (IsScalarTower.toAlgHom k O B.SchemesCurvesStruct8) ≫ (z * coreArithmeticDef_1672)
    rw [← Category.assoc, ← schemes_curves_eq_lem_2186, Category.assoc, h_step_hyp_22210, hj, MonObj.comp_mul, CoreArithmeticNs3744, h_step_hyp_22210]
  refine ⟨specMap e' ≫ coreArithmeticDef_1672, ?_⟩
  rw [← Category.assoc, schemes_curves_eq_lem_2186, Category.assoc, PolynomialRingsNs606, MonObj.comp_mul, E2]

end Arithmetic2.AbelianHeights.Semiabelian
