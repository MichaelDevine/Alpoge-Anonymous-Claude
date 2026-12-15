import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemeSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem scheme_eq_lem_76 {X : Scheme.{u}} {A B : (X.Opens)ᵒᵖ} (f g : A ⟶ B) : f = g := by
  apply Quiver.Hom.unop_inj
  apply Subsingleton.elim

private theorem schemes_curves_eq_of_scheme_lem_574 {X : Scheme.{u}} {A B : (X.Opens)ᵒᵖ} (f g : A ⟶ B) :
    X.presheaf.map f = X.presheaf.map g := by
  rw [scheme_eq_lem_76 f g]

private theorem scheme_eq_lem_178 {X : Scheme.{u}} {V W : X.Opens} (h : W ≤ V) :
    Scheme.Hom.appTop (X.homOfLE h) ≫ W.topIso.hom =
      V.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
  simp
  exact (X.presheaf.map_comp _ _).symm.trans
    ((schemes_curves_eq_of_scheme_lem_574 _ _).trans (X.presheaf.map_comp _ _))

private theorem scheme_prop_lem_46 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (V : X.Opens)
    (hV : IsAffineOpen V) :
    RingHom.Smooth (CommRingCat.Hom.hom
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (V.ι ≫ p))) := by
  have : IsAffine V.toScheme := hV
  have hfac : V.toScheme.isoSpec.hom ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (V.ι ≫ p)) =
        V.ι ≫ p := by
    rw [Scheme.isoSpec_hom, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality]
    simp
  have h3 := congrArg
    (fun f : V.toScheme ⟶ Spec (CommRingCat.of k) => V.toScheme.isoSpec.inv ≫ f) hfac
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h3
  have h2 : AlgebraicGeometry.Smooth
      (Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (V.ι ≫ p))) := by
    rw [h3]
    infer_instance
  exact AlgebraicGeometry.HasRingHomProperty.Spec_iff.mp h2

private theorem schemes_curves_exists_of_sum_scheme_lem {X : Scheme.{u}} {U : X.Opens}
    (x : X) (hx : x ∈ U) (s : Set Γ(X, U)) (hs : Ideal.span s = ⊤) :
    ∃ t ∈ s, x ∈ X.basicOpen t := by
  by_contra hcon
  push Not at hcon
  have : IsLocalRing (X.presheaf.stalk x) := inferInstance
  have h_eq_hyp_2426 : ∀ t ∈ s, t ∈ Ideal.comap (X.presheaf.germ U x hx).hom
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) := by
    intro t ht
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    refine hcon t ht ((X.mem_basicOpen t x hx).mpr ?_)
    exact hunit
  have hle := Ideal.span_le.mpr h_eq_hyp_2426
  rw [hs] at hle
  have h1 := hle (Submodule.mem_top : (1 : Γ(X, U)) ∈ ⊤)
  rw [Ideal.mem_comap, map_one] at h1
  exact (IsLocalRing.maximalIdeal.isMaximal (X.presheaf.stalk x)).ne_top
    ((Ideal.eq_top_iff_one _).mpr h1)

private theorem mvpoly_poly_exists_lem_168 {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
    {ι σ : Type} [Finite ι] [Finite σ] (P : Algebra.SubmersivePresentation k S ι σ) :
    ∃ (n : ℕ) (v : ULift.{u} (Fin n) → S),
      RingHom.Etale (MvPolynomial.eval₂Hom (algebraMap k S) v) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  obtain ⟨n, ⟨matrixLinearDef_936⟩⟩ := Finite.exists_equiv_fin ((Set.range P.map)ᶜ : Set ι)
  obtain ⟨e, he⟩ : ∃ e : σ ⊕ ULift.{u} (Fin n) ≃ ι, ∀ s, e (Sum.inl s) = P.map s :=
    ⟨(Equiv.sumCongr (Equiv.ofInjective P.map P.map_inj)
        ((matrixLinearDef_936.trans (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n).symm).symm)).trans
          (Equiv.Set.sumCompl (Set.range P.map)), fun s => rfl⟩
  refine ⟨n, fun t => P.val (e (Sum.inr t)), ?_⟩
  let : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) S :=
    (MvPolynomial.eval₂Hom (algebraMap k S) fun t => P.val (e (Sum.inr t))).toAlgebra
  have halg : ∀ z : MvPolynomial (ULift.{u} (Fin n)) k,
      algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) S z =
        MvPolynomial.eval₂Hom (algebraMap k S) (fun t => P.val (e (Sum.inr t))) z := fun _ => rfl
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) S := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [halg]
    simp
  obtain ⟨Φ, h_step_hyp_20656, h_eq_hyp_8904, h_card_le_hyp_326⟩ :
      ∃ Φ : MvPolynomial ι k →+* MvPolynomial σ (MvPolynomial (ULift.{u} (Fin n)) k),
        (∀ s, Φ (MvPolynomial.X (e (Sum.inl s))) = MvPolynomial.X s) ∧
        (∀ t, Φ (MvPolynomial.X (e (Sum.inr t))) = MvPolynomial.C (MvPolynomial.X t)) ∧
        (∀ a : k, Φ (MvPolynomial.C a) = MvPolynomial.C (MvPolynomial.C a)) := by
    refine ⟨((MvPolynomial.aeval (fun i => Sum.elim (fun s => MvPolynomial.X s)
        (fun t => MvPolynomial.C (MvPolynomial.X t)) (e.symm i)) :
          MvPolynomial ι k →ₐ[k] MvPolynomial σ (MvPolynomial (ULift.{u} (Fin n)) k))).toRingHom,
      ?_, ?_, ?_⟩
    · intro s; simp
    · intro t; simp
    · intro a
      simp [MvPolynomial.algebraMap_eq,
        IsScalarTower.algebraMap_apply k (MvPolynomial (ULift.{u} (Fin n)) k)
          (MvPolynomial σ (MvPolynomial (ULift.{u} (Fin n)) k))]
  have h_step_hyp_51070 : ∀ i : ι, (∃ s, i = e (Sum.inl s)) ∨ (∃ t, i = e (Sum.inr t)) := by
    intro i
    rcases h : e.symm i with s | t
    · exact Or.inl ⟨s, by rw [← h, e.apply_symm_apply]⟩
    · exact Or.inr ⟨t, by rw [← h, e.apply_symm_apply]⟩
  have h_surj_hyp_62 : Function.Surjective Φ := by
    intro z
    induction z using MvPolynomial.induction_on with
    | C q =>
        induction q using MvPolynomial.induction_on with
        | C a => exact ⟨MvPolynomial.C a, h_card_le_hyp_326 a⟩
        | add q₁ q₂ h₁ h₂ =>
            obtain ⟨x, hx⟩ := h₁
            obtain ⟨y, hy⟩ := h₂
            exact ⟨x + y, by rw [map_add, hx, hy, ← map_add]⟩
        | mul_X q t hq =>
            obtain ⟨x, hx⟩ := hq
            exact ⟨x * MvPolynomial.X (e (Sum.inr t)), by rw [map_mul, hx, h_eq_hyp_8904, ← map_mul]⟩
    | add z₁ z₂ h₁ h₂ =>
        obtain ⟨x, hx⟩ := h₁
        obtain ⟨y, hy⟩ := h₂
        exact ⟨x + y, by rw [map_add, hx, hy]⟩
    | mul_X z s hz =>
        obtain ⟨x, hx⟩ := hz
        exact ⟨x * MvPolynomial.X (e (Sum.inl s)), by rw [map_mul, hx, h_step_hyp_20656]⟩
  have hA : ∀ y : P.Ring, algebraMap P.Ring S y = MvPolynomial.aeval P.val y :=
    fun y => Algebra.Generators.algebraMap_apply _ y
  have h_step_hyp_21914 : ∀ i : ι,
      (MvPolynomial.aeval (fun s => P.val (e (Sum.inl s)))) (Φ (MvPolynomial.X i)) = P.val i := by
    intro i
    rcases h_step_hyp_51070 i with ⟨s, rfl⟩ | ⟨t, rfl⟩
    · rw [h_step_hyp_20656, MvPolynomial.aeval_X]
    · rw [h_eq_hyp_8904, MvPolynomial.aeval_C, halg]
      simp
  have hcomp : ∀ z : MvPolynomial ι k,
      (MvPolynomial.aeval (fun s => P.val (e (Sum.inl s)))) (Φ z) =
        MvPolynomial.aeval P.val z := by
    intro z
    induction z using MvPolynomial.induction_on with
    | C a =>
        rw [h_card_le_hyp_326, MvPolynomial.aeval_C, halg, MvPolynomial.aeval_C]
        simp
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X z i hz => simp only [map_mul, hz, h_step_hyp_21914, MvPolynomial.aeval_X]
  have h_step_hyp_32312 : ∀ (s : σ) (i : ι),
      MvPolynomial.pderiv s (Φ (MvPolynomial.X i)) =
        Φ (MvPolynomial.pderiv (P.map s) (MvPolynomial.X i)) := by
    intro s i
    rcases h_step_hyp_51070 i with ⟨s', rfl⟩ | ⟨t, rfl⟩
    · rw [h_step_hyp_20656, he]
      by_cases hss : s = s'
      · subst hss
        rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self, map_one]
      · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hss),
          MvPolynomial.pderiv_X_of_ne (fun hh => hss (P.map_inj hh).symm), map_zero]
    · have coeff_ne_zero_of_val_lem : e (Sum.inr t) ≠ P.map s := by
        intro hh
        have hsum : (Sum.inr t : σ ⊕ ULift.{u} (Fin n)) = Sum.inl s := by
          apply e.injective
          rw [hh, he]
        simp at hsum
      rw [h_eq_hyp_8904, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne coeff_ne_zero_of_val_lem, map_zero]
  have hpd : ∀ (s : σ) (q : MvPolynomial ι k),
      MvPolynomial.pderiv s (Φ q) = Φ (MvPolynomial.pderiv (P.map s) q) := by
    intro s q
    induction q using MvPolynomial.induction_on with
    | C a => rw [h_card_le_hyp_326, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
    | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X q i hq => simp only [map_mul, MvPolynomial.pderiv_mul, map_add, hq, h_step_hyp_32312]
  have h_surj_hyp_18 : Function.Surjective
      (MvPolynomial.aeval (R := MvPolynomial (ULift.{u} (Fin n)) k)
        (fun s => P.val (e (Sum.inl s)))) := by
    intro s
    exact ⟨Φ (P.σ' s), by rw [hcomp, P.aeval_val_σ']⟩
  let G : Algebra.Generators (MvPolynomial (ULift.{u} (Fin n)) k) S σ :=
    Algebra.Generators.ofSurjective (fun s => P.val (e (Sum.inl s))) h_surj_hyp_18
  have h_step_hyp_63052 : G.val = fun s => P.val (e (Sum.inl s)) := rfl
  have h_submodule_hyp_24 : Ideal.span (Set.range fun j => Φ (P.relation j)) = G.ker := by
    have h1 : (Set.range fun j => Φ (P.relation j)) = ⇑Φ '' Set.range P.relation :=
      Set.range_comp _ _
    have h2 : P.ker = Ideal.comap Φ G.ker := by
      rw [Algebra.Generators.ker_eq_ker_aeval_val, Algebra.Generators.ker_eq_ker_aeval_val]
      ext z
      simp only [Ideal.mem_comap, RingHom.mem_ker, h_step_hyp_63052, hcomp]
    rw [h1, ← Ideal.map_span, P.span_range_relation_eq_ker, h2,
      Ideal.map_comap_of_surjective Φ h_surj_hyp_62]
  obtain ⟨Q, h_step_hyp_29272, h_step_hyp_27498, h_step_hyp_53610⟩ :
      ∃ Q : Algebra.PreSubmersivePresentation (MvPolynomial (ULift.{u} (Fin n)) k) S σ σ,
        (∀ i, Q.map i = i) ∧ (∀ j, Q.relation j = Φ (P.relation j)) ∧
        (∀ z, algebraMap Q.Ring S z =
          MvPolynomial.aeval (fun s => P.val (e (Sum.inl s))) z) :=
    ⟨{ toGenerators := G
       relation := fun j => Φ (P.relation j)
       span_range_relation_eq_ker := h_submodule_hyp_24
       map := id
       map_inj := Function.injective_id },
      fun i => rfl, fun j => rfl, fun z => Algebra.Generators.algebraMap_apply G z⟩
  have h_eq_hyp_8270 : ∀ i j, Q.jacobiMatrix i j = Φ (P.jacobiMatrix i j) := by
    intro i j
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply,
      Algebra.PreSubmersivePresentation.jacobiMatrix_apply, h_step_hyp_29272, h_step_hyp_27498]
    exact hpd i (P.relation j)
  have diff_det_eq_of_matrix_lem_6 : Φ P.jacobiMatrix.det = Q.jacobiMatrix.det := by
    rw [RingHom.map_det Φ P.jacobiMatrix,
      show Q.jacobiMatrix = P.jacobiMatrix.map ⇑Φ from Matrix.ext fun i j => h_eq_hyp_8270 i j]
    rfl
  have h_step_hyp_5298 : Q.jacobian = P.jacobian := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
      Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, hA, h_step_hyp_53610, ← diff_det_eq_of_matrix_lem_6, hcomp]
  have hunit : IsUnit Q.jacobian := by
    rw [h_step_hyp_5298]
    exact P.jacobian_isUnit
  have : Algebra.IsStandardSmoothOfRelativeDimension 0
      (MvPolynomial (ULift.{u} (Fin n)) k) S := by
    refine ⟨σ, σ, inferInstance, inferInstance, ⟨Q, hunit⟩, ?_⟩
    simp [Algebra.Presentation.dimension]
  show Algebra.Etale (MvPolynomial (ULift.{u} (Fin n)) k) S
  infer_instance

private theorem schemes_curves_eq_of_scheme_lem_598 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    {V : X.Opens} (hVU : V ≤ U) :
    (X.homOfLE hVU ≫ c.map) ≫ schemesCurvesDef_378 k m = V.ι ≫ p := by
  rw [Category.assoc, c.val_fld_5964, ← Category.assoc, Scheme.homOfLE_ι]

private theorem schemes_curves_prop_of_scheme_lem_464 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    {V : X.Opens} (hVU : V ≤ U) :
    AlgebraicGeometry.Etale (X.homOfLE hVU ≫ c.map) := by
  have := c.val_fld_5402
  infer_instance

def SchemesCurvesNs632.core_arithmetic_prop_of_inj_lem {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    {V : X.Opens} (hVU : V ≤ U) : SchemesCurvesNs632 p V m where
  map := X.homOfLE hVU ≫ c.map
  val_fld_5964 := schemes_curves_eq_of_scheme_lem_598 c hVU
  val_fld_5402 := schemes_curves_prop_of_scheme_lem_464 c hVU

@[simp]
theorem SchemesCurvesNs632.matrix_linear_eq_of_submodule_matrix_lem {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    {V : X.Opens} (hVU : V ≤ U) :
    (c.core_arithmetic_prop_of_inj_lem hVU).map = X.homOfLE hVU ≫ c.map := rfl

private theorem schemes_curves_eq_of_scheme_lem_398 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) {m : ℕ}
    (v : ULift.{u} (Fin m) → U.toScheme.presheaf.obj (op ⊤)) :
    AffineSpace.homOfVector (U.ι ≫ p) v ≫ schemesCurvesDef_378 k m = U.ι ≫ p := by
  simp

def SchemesCurvesNs632.matrixLinearDef_706 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) {m : ℕ}
    (v : ULift.{u} (Fin m) → U.toScheme.presheaf.obj (op ⊤))
    (he : AlgebraicGeometry.Etale (AffineSpace.homOfVector (U.ι ≫ p) v)) :
    SchemesCurvesNs632 p U m where
  map := AffineSpace.homOfVector (U.ι ≫ p) v
  val_fld_5964 := schemes_curves_eq_of_scheme_lem_398 p U v
  val_fld_5402 := he

@[simp]
theorem SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_584 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) {m : ℕ}
    (v : ULift.{u} (Fin m) → U.toScheme.presheaf.obj (op ⊤))
    (he : AlgebraicGeometry.Etale (AffineSpace.homOfVector (U.ι ≫ p) v)) :
    (SchemesCurvesNs632.matrixLinearDef_706 p U v he).map = AffineSpace.homOfVector (U.ι ≫ p) v := rfl

theorem schemes_curves_exists_of_scheme_lem_12 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    ∃ (U : X.Opens) (m : ℕ), x ∈ U ∧ IsAffineOpen U ∧ Nonempty (SchemesCurvesNs632 p U m) := by
  classical
  obtain ⟨V, hxV, hV⟩ := Scheme.schemes_curves_mem_of_scheme_lem_38 (X := X) x
  have : IsAffine V.toScheme := hV
  set h_step_hyp_3688 : CommRingCat.of k ⟶ Γ(V.toScheme, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (V.ι ≫ p) with h_step_hyp_38626
  set h_mem_hyp_2670 : CommRingCat.of k ⟶ Γ(X, V) := h_step_hyp_3688 ≫ V.topIso.hom with h_step_hyp_48364
  have h_eq_hyp_9404 : RingHom.Smooth h_mem_hyp_2670.hom := by
    have h1 : RingHom.Smooth h_step_hyp_3688.hom := scheme_prop_lem_46 p V hV
    have h2 := RingHom.Smooth.respectsIso.left h_step_hyp_3688.hom V.topIso.commRingCatIsoToRingEquiv h1
    rw [h_step_hyp_48364, CommRingCat.hom_comp]
    exact h2
  obtain ⟨s, h_mem_hyp_2074, hloc⟩ := RingHom.Smooth.locally_isStandardSmooth h_eq_hyp_9404
  obtain ⟨t, primeSpectrumIdealPrimeDef, hxt⟩ := schemes_curves_exists_of_sum_scheme_lem x hxV s h_mem_hyp_2074
  have hUV : X.basicOpen t ≤ V := X.basicOpen_le t
  have hU : IsAffineOpen (X.basicOpen t) := hV.basicOpen t
  have : IsAffine (X.basicOpen t).toScheme := hU
  set h_step_hyp_26928 : CommRingCat.of k ⟶ Γ((X.basicOpen t).toScheme, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      Scheme.Hom.appTop ((X.basicOpen t).ι ≫ p) with h_step_hyp_12336
  set h_mem_hyp_3532 : CommRingCat.of k ⟶ Γ(X, X.basicOpen t) :=
    h_step_hyp_26928 ≫ (X.basicOpen t).topIso.hom with h_step_hyp_6844
  have h_step_hyp_57444 : h_mem_hyp_3532 = h_mem_hyp_2670 ≫ X.presheaf.map (homOfLE hUV).op := by
    have e1 : (X.basicOpen t).ι ≫ p = X.homOfLE hUV ≫ (V.ι ≫ p) := by
      rw [← Category.assoc, Scheme.homOfLE_ι]
    rw [h_step_hyp_6844, h_step_hyp_12336, e1, Scheme.Hom.comp_appTop, h_step_hyp_48364, h_step_hyp_38626]
    simp only [Category.assoc]
    rw [scheme_eq_lem_178]
  have h_step_hyp_8096 : RingHom.IsStandardSmooth h_mem_hyp_3532.hom := by
    have := hV.isLocalization_basicOpen t
    have h1 := RingHom.isStandardSmooth_respectsIso.left
      ((algebraMap Γ(X, V) (Localization.Away t)).comp h_mem_hyp_2670.hom)
      (IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t)
        Γ(X, X.basicOpen t)).toRingEquiv (hloc t primeSpectrumIdealPrimeDef)
    have h2 : (((IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t)
        Γ(X, X.basicOpen t)).toRingEquiv : Localization.Away t →+* Γ(X, X.basicOpen t)).comp
        ((algebraMap Γ(X, V) (Localization.Away t)).comp h_mem_hyp_2670.hom)) = h_mem_hyp_3532.hom := by
      rw [h_step_hyp_57444, CommRingCat.hom_comp]
      apply RingHom.ext
      intro a
      exact (IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t)
        Γ(X, X.basicOpen t)).commutes (h_mem_hyp_2670.hom a)
    rw [← h2]
    exact h1
  have h_step_hyp_22626 : RingHom.IsStandardSmooth h_step_hyp_26928.hom := by
    have h1 := RingHom.isStandardSmooth_respectsIso.left h_mem_hyp_3532.hom
      (X.basicOpen t).topIso.symm.commRingCatIsoToRingEquiv h_step_hyp_8096
    have h3 : h_step_hyp_26928 = h_mem_hyp_3532 ≫ (X.basicOpen t).topIso.inv := by
      rw [h_step_hyp_6844, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h2 : (((X.basicOpen t).topIso.symm.commRingCatIsoToRingEquiv :
        Γ(X, X.basicOpen t) →+* Γ((X.basicOpen t).toScheme, ⊤)).comp h_mem_hyp_3532.hom) = h_step_hyp_26928.hom := by
      rw [h3, CommRingCat.hom_comp]
      rfl
    rw [← h2]
    exact h1
  let : Algebra (CommRingCat.of k) Γ((X.basicOpen t).toScheme, ⊤) := h_step_hyp_26928.hom.toAlgebra
  have hAlg : Algebra.IsStandardSmooth (CommRingCat.of k) Γ((X.basicOpen t).toScheme, ⊤) :=
    h_step_hyp_22626
  obtain ⟨⟨ι, σ, hσ, hι, ⟨P⟩⟩⟩ := hAlg
  have : Finite σ := hσ
  have : Finite ι := hι
  obtain ⟨n, v, core_arithmetic_eq_lem_15176⟩ := mvpoly_poly_exists_lem_168 P
  set φ : CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) (CommRingCat.of k)) ⟶
      Γ((X.basicOpen t).toScheme, ⊤) :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom
      (algebraMap (CommRingCat.of k) Γ((X.basicOpen t).toScheme, ⊤)) v) with h_step_hyp_7710
  have : AlgebraicGeometry.Etale (Spec.map φ) :=
    AlgebraicGeometry.HasRingHomProperty.Spec_iff.mpr core_arithmetic_eq_lem_15176
  have h_step_hyp_47476 : CommRingCat.ofHom MvPolynomial.C ≫ φ = h_step_hyp_26928 := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    show MvPolynomial.eval₂
        (algebraMap (CommRingCat.of k) Γ((X.basicOpen t).toScheme, ⊤)) v (MvPolynomial.C a)
      = h_step_hyp_26928.hom a
    exact MvPolynomial.eval₂_C _ _ a
  have hcs : ((X.basicOpen t).toScheme.isoSpec.hom ≫ Spec.map φ ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of k)).inv) ≫
        schemesCurvesDef_378 k n = (X.basicOpen t).ι ≫ p := by
    rw [Category.assoc, Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp, h_step_hyp_47476,
      h_step_hyp_12336]
    rw [Scheme.isoSpec_hom, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality]
    simp
  exact ⟨X.basicOpen t, n, hxt, hU,
    ⟨⟨(X.basicOpen t).toScheme.isoSpec.hom ≫ Spec.map φ ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of k)).inv, hcs, inferInstance⟩⟩⟩

theorem schemes_curves_exists_of_scheme_lem_24 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X)
    (W : X.Opens) (hx : x ∈ W) :
    ∃ (U : X.Opens) (m : ℕ), x ∈ U ∧ U ≤ W ∧ IsAffineOpen U ∧ Nonempty (SchemesCurvesNs632 p U m) := by
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := schemes_curves_exists_of_scheme_lem_12 p x
  have h_mem_hyp_2562 : x ∈ (U ⊓ W : X.Opens) := ⟨hxU, hx⟩
  obtain ⟨f, h_val_hyp_300, hxf⟩ := hU.exists_basicOpen_le (⟨x, h_mem_hyp_2562⟩ : (U ⊓ W : X.Opens)) hxU
  have hle : X.basicOpen f ≤ U := X.basicOpen_le f
  exact ⟨X.basicOpen f, m, hxf, le_trans h_val_hyp_300 inf_le_right, hU.basicOpen f, ⟨c.core_arithmetic_prop_of_inj_lem hle⟩⟩

end SchemesCurvesNs936
