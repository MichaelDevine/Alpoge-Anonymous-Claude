import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.MatrixLinear.SchemesCurvesNs936MvpolyPolyMvpoly
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyNe
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly156
import Reductions.PolynomialRings.SchemesCurvesNs936MvpolyPoly1020
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly470
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def mvpolyPolyDef_562 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) : MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k :=
  (mvpolyPolyDef_1104 k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm (F j)

theorem schemes_curves_eq_lem_2706 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) :
    mvpolyPolyDef_1104 k (ULift.{u, 0} (Fin M ⊕ Fin n)) (mvpolyPolyDef_562 k M n q F j) = F j :=
  (mvpolyPolyDef_1104 k (ULift.{u, 0} (Fin M ⊕ Fin n))).apply_symm_apply (F j)

def schemesCurvesDef_728 (M n q : ℕ) (s : Fin q → Fin n) :
    ULift.{u, 0} (Fin M ⊕ Fin q) → ULift.{u, 0} (Fin M ⊕ Fin n) :=
  fun i =>
    ULift.up (Sum.elim (fun a : Fin M => Sum.inl a) (fun j : Fin q => Sum.inr (s j)) i.down)

theorem inj_prop_lem_42 (M n q : ℕ) (s : Fin q → Fin n) (hs : Function.Injective s) :
    Function.Injective (schemesCurvesDef_728.{u} M n q s) := by
  rintro ⟨x⟩ ⟨y⟩ h
  have h' : Sum.elim (fun a : Fin M => Sum.inl a) (fun j : Fin q => Sum.inr (s j)) x
      = Sum.elim (fun a : Fin M => Sum.inl a) (fun j : Fin q => Sum.inr (s j)) y :=
    congrArg ULift.down h
  have hxy : x = y := by
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have hab : a = b := by simpa using h'
        exact congrArg Sum.inl hab
      | inr j => simp at h'
    | inr i =>
      cases y with
      | inl b => simp at h'
      | inr j =>
        simp only [Sum.elim_inr, Sum.inr.injEq] at h'
        exact congrArg Sum.inr (hs h')
  exact congrArg ULift.up hxy

def mvpolyPolyMatrixDef_102 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Matrix (Fin q) (Fin q) (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) :=
  Matrix.of fun i j =>
    (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
      (mvpolyPolyDef_562 k M n q F j)

theorem mvpoly_poly_deriv_eq_lem_98 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) (i j : Fin q) :
    mvpolyPolyMatrixDef_102 k M n q F s i j =
      (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
        (mvpolyPolyDef_562 k M n q F j) := rfl

def mvpolyPolyDef_530 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤))) :
    ULift.{u, 0} (Fin M ⊕ Fin q) → MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k :=
  fun i =>
    Sum.elim
      (fun a : Fin M => MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)))
      (fun j : Fin q => mvpolyPolyDef_562 k M n q F j) i.down

theorem mvpoly_poly_eq_lem_1020 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (a : Fin M) :
    mvpolyPolyDef_530 k M n q F (ULift.up (Sum.inl a)) =
      MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)) := rfl

theorem schemes_curves_eq_lem_2114 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) :
    mvpolyPolyDef_530 k M n q F (ULift.up (Sum.inr j)) = mvpolyPolyDef_562 k M n q F j := rfl

private theorem det_eq_lem_274 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    (matrixDef_322 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s)).det =
      (mvpolyPolyMatrixDef_102 k M n q F s).det := by
  have mvpoly_poly_ideal_exists_lem_42 : ∀ x y : Fin M ⊕ Fin n,
      (ULift.up x : ULift.{u, 0} (Fin M ⊕ Fin n)) = ULift.up y → x = y :=
    fun _ _ h => congrArg ULift.down h
  have h_mem_hyp_3608 : ∀ i j : ULift.{u, 0} (Fin M ⊕ Fin n), i ≠ j →
      (MvPolynomial.pderiv i)
          (MvPolynomial.X j : MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) = 0 := by
    intro i j h
    simp [MvPolynomial.pderiv_X, Ne.symm h]
  have key :
      (matrixDef_322 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s)).submatrix
          ⇑(Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q))
          ⇑(Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q)) =
        Matrix.fromBlocks
          (1 : Matrix (Fin M) (Fin M) (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))
          (Matrix.of fun (a : Fin M) (j : Fin q) =>
            (MvPolynomial.pderiv (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)))
              (mvpolyPolyDef_562 k M n q F j))
          0 (mvpolyPolyMatrixDef_102 k M n q F s) := by
    apply Matrix.ext
    intro x y
    simp only [Matrix.submatrix_apply, mvpoly_poly_deriv_eq_lem_134]
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        show (MvPolynomial.pderiv (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)))
              (MvPolynomial.X (ULift.up (Sum.inl b) : ULift.{u, 0} (Fin M ⊕ Fin n))) =
            (1 : Matrix (Fin M) (Fin M) (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k)) a b
        by_cases h : a = b
        · subst h
          rw [MvPolynomial.pderiv_X_self, Matrix.one_apply_eq]
        · rw [Matrix.one_apply_ne h]
          exact h_mem_hyp_3608 _ _ fun hc => h (Sum.inl_injective (mvpoly_poly_ideal_exists_lem_42 _ _ hc))
      | inr j => rfl
    | inr i =>
      cases y with
      | inl b =>
        show (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
              (MvPolynomial.X (ULift.up (Sum.inl b) : ULift.{u, 0} (Fin M ⊕ Fin n))) = 0
        refine h_mem_hyp_3608 _ _ ?_
        intro hc
        have hc' := mvpoly_poly_ideal_exists_lem_42 _ _ hc
        simp at hc'
      | inr j => rfl
  have diff_det_eq_of_matrix_lem_6 := Matrix.det_submatrix_equiv_self
      (Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q))
      (matrixDef_322 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s))
  rw [key, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at diff_det_eq_of_matrix_lem_6
  exact diff_det_eq_of_matrix_lem_6.symm

theorem det_eq_lem_330 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    mvpolyPolyDef_1020 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s) =
      mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F) (mvpolyPolyMatrixDef_102 k M n q F s).det := by
  have h := det_eq_lem_274 k M n q F s
  show mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)
      (matrixDef_322 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s)).det =
    mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F) (mvpolyPolyMatrixDef_102 k M n q F s).det
  rw [h]

def schemesCurvesDef_670 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)) :=
  mvpolyPolyDef_1104 k (ULift.{u, 0} (Fin M ⊕ Fin n)) (mvpolyPolyMatrixDef_102 k M n q F s).det

theorem schemes_curves_eq_lem_1886 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    schemesCurvesDef_670 k M n q F s =
      mvpolyPolyDef_1104 k (ULift.{u, 0} (Fin M ⊕ Fin n))
        ((mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)).symm
          (mvpolyPolyDef_1020 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s))) := by
  have h := det_eq_lem_330 k M n q F s
  unfold schemesCurvesDef_670
  rw [h, AlgEquiv.symm_apply_apply]

def schemesCurvesDef_810 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (MvpolyPolyMvpolyStruct4 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s))) ⟶
      Spec (CommRingCat.of (MvpolyPolyMvpolyStruct24 (mvpolyPolyDef_530 k M n q F))) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (MvpolyPolyMvpolyStruct24 (mvpolyPolyDef_530 k M n q F))
      (MvpolyPolyMvpolyStruct4 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s))))

theorem schemes_curves_prop_lem_1292 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (schemesCurvesDef_810 k M n q F s) := by
  unfold schemesCurvesDef_810
  infer_instance

instance h_step_hyp_14286 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (schemesCurvesDef_810 k M n q F s) :=
  schemes_curves_prop_lem_1292 k M n q F s

def schemeDef_244 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (schemesCurvesDef_670 k M n q F s)).toScheme ⟶
      Spec (CommRingCat.of (MvpolyPolyMvpolyStruct24 (mvpolyPolyDef_530 k M n q F))) :=
  ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
      (schemesCurvesDef_670 k M n q F s)).ι ≫
    (mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
      Spec.map (CommRingCat.ofHom
        ((mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)).symm.toRingEquiv.toRingHom))

private def schemesCurvesDef_210 {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of A) :=
  Scheme.Spec.mapIso e.toCommRingCatIso.op

private theorem schemes_curves_prop_lem_956 {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
  refine ⟨(schemesCurvesDef_210 e).inv, ?_, ?_⟩
  · exact (schemesCurvesDef_210 e).hom_inv_id
  · exact (schemesCurvesDef_210 e).inv_hom_id

theorem schemes_curves_prop_lem_272 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (schemeDef_244 k M n q F s) := by
  have : IsIso (Spec.map (CommRingCat.ofHom
      ((mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)).symm.toRingEquiv.toRingHom))) :=
    schemes_curves_prop_lem_956 ((mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)).symm.toRingEquiv)
  unfold schemeDef_244
  infer_instance

instance h_step_hyp_33466 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (schemeDef_244 k M n q F s) :=
  schemes_curves_prop_lem_272 k M n q F s

private theorem schemes_curves_eq_of_scheme_lem_884 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : ↥X) :
    ⇑(f ≫ g).base x = ⇑g.base (⇑f.base x) := rfl

private theorem schemes_curves_eq_of_scheme_lem_420 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Set.range ⇑(f ≫ g).base = ⇑g.base '' Set.range ⇑f.base := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⇑f.base x, ⟨x, rfl⟩, (schemes_curves_eq_of_scheme_lem_884 f g x).symm⟩
  · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, schemes_curves_eq_of_scheme_lem_884 f g x⟩

private theorem schemes_curves_eq_of_scheme_lem_806 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (S : Set ↥X) :
    ⇑(f ≫ g).base '' S = ⇑g.base '' (⇑f.base '' S) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⇑f.base x, ⟨x, hx, rfl⟩, (schemes_curves_eq_of_scheme_lem_884 f g x).symm⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, schemes_curves_eq_of_scheme_lem_884 f g x⟩

private theorem schemes_curves_eq_of_scheme_lem_318 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    ⇑e.hom.base '' ((e.hom ⁻¹ᵁ U : X.Opens) : Set ↥X) = (U : Set ↥Y) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    refine ⟨⇑e.inv.base y, ?_, Scheme.inv_hom_apply e y⟩
    show ⇑e.hom.base (⇑e.inv.base y) ∈ (U : Set ↥Y)
    rw [Scheme.inv_hom_apply e y]
    exact hy

private theorem schemes_curves_eq_of_scheme_lem_342 {X Y : Scheme.{u}} (e : X ≅ Y) (U : X.Opens) :
    ⇑e.hom.base '' ((U : X.Opens) : Set ↥X) = ((e.inv ⁻¹ᵁ U : Y.Opens) : Set ↥Y) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show ⇑e.inv.base (⇑e.hom.base x) ∈ ((U : X.Opens) : Set ↥X)
    rw [Scheme.hom_inv_apply e x]
    exact hx
  · intro hy
    exact ⟨⇑e.inv.base y, hy, Scheme.inv_hom_apply e y⟩

private theorem prime_eq_lem_194 {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (a : A) :
    ⇑(Spec.map (CommRingCat.ofHom e.toRingHom)).base ''
        (PrimeSpectrum.basicOpen (e a) : Set (PrimeSpectrum B))
      = (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) := by
  have h2 : (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B))
      = (Spec (CommRingCat.of B)).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a)) := by
    have h2' : (Spec (CommRingCat.of B)).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a))
        = (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B)) :=
      basicOpen_eq_of_affine _
    exact h2'.symm
  have h3 : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ⁻¹ᵁ
        ((Spec (CommRingCat.of B)).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a)))
      = (Spec (CommRingCat.of A)).basicOpen
          ((Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom e.symm.toRingHom)))
            ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a))) :=
    Scheme.preimage_basicOpen (Spec.map (CommRingCat.ofHom e.symm.toRingHom)) _
  have h4 : (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom e.symm.toRingHom)))
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a))
      = (Scheme.ΓSpecIso (CommRingCat.of A)).inv ((e.symm.toRingHom) (e a)) :=
    (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom e.symm.toRingHom))) (e a)).symm
  have h5 : (e.symm.toRingHom) (e a) = a := by simp
  have core_arithmetic_eq_lem_23628 : (Spec (CommRingCat.of A)).basicOpen
               ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
      = (PrimeSpectrum.basicOpen a : Opens (PrimeSpectrum A)) :=
    basicOpen_eq_of_affine _
  have complex_analytic_eq_lem_858 : (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ⁻¹ᵁ
        (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B)))
      = (PrimeSpectrum.basicOpen a : Opens (PrimeSpectrum A)) := by
    rw [h2, h3, h4, h5]
    exact core_arithmetic_eq_lem_23628
  have h1 : ⇑(Spec.map (CommRingCat.ofHom e.toRingHom)).base ''
        (PrimeSpectrum.basicOpen (e a) : Set (PrimeSpectrum B))
      = ((Spec.map (CommRingCat.ofHom e.symm.toRingHom) ⁻¹ᵁ
          (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B))) :
          Set ↥(Spec (CommRingCat.of A))) :=
    schemes_curves_eq_of_scheme_lem_342 (schemesCurvesDef_210 e) (PrimeSpectrum.basicOpen (e a))
  exact h1.trans (congrArg (fun U : (Spec (CommRingCat.of A)).Opens =>
    (U : Set ↥(Spec (CommRingCat.of A)))) complex_analytic_eq_lem_858)

theorem schemes_curves_eq_lem_3772 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Set.range ⇑(schemesCurvesDef_810 k M n q F s).base =
      Set.range ⇑(schemeDef_244 k M n q F s).base := by
  have hL : Set.range ⇑(schemesCurvesDef_810 k M n q F s).base =
      (PrimeSpectrum.basicOpen
          (mvpolyPolyDef_1020 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s)) :
        Set (PrimeSpectrum (MvpolyPolyMvpolyStruct24 (mvpolyPolyDef_530 k M n q F)))) :=
    prime_eq_of_mvpoly_poly_lem_2 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s)
  have hR1 : Set.range ⇑(schemeDef_244 k M n q F s).base
      = ⇑((mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              ((mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)).symm.toRingEquiv.toRingHom))).base ''
          Set.range ⇑(((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (schemesCurvesDef_670 k M n q F s)).ι).base :=
    schemes_curves_eq_of_scheme_lem_420
      (((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (schemesCurvesDef_670 k M n q F s)).ι)
      ((mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
        Spec.map (CommRingCat.ofHom
          ((mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)).symm.toRingEquiv.toRingHom)))
  have hD : Set.range ⇑(((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (schemesCurvesDef_670 k M n q F s)).ι).base
      = (((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (schemesCurvesDef_670 k M n q F s) :
          (schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
          Set ↥(schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n)))) :=
    Scheme.Opens.range_ι _
  have h_step_hyp_16984 : (schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (schemesCurvesDef_670 k M n q F s)
      = (mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ⁻¹ᵁ
          (PrimeSpectrum.basicOpen (mvpolyPolyMatrixDef_102 k M n q F s).det) :=
    mvpoly_poly_prime_eq_lem_20 k (ULift.{u, 0} (Fin M ⊕ Fin n))
      (mvpolyPolyMatrixDef_102 k M n q F s).det
  have h_step_hyp_41692 : ⇑(mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom.base ''
        (((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (schemesCurvesDef_670 k M n q F s) :
          (schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
          Set ↥(schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))))
      = (PrimeSpectrum.basicOpen (mvpolyPolyMatrixDef_102 k M n q F s).det :
          Set (PrimeSpectrum (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))) := by
    rw [h_step_hyp_16984]
    exact schemes_curves_eq_of_scheme_lem_318 (mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin n)))
      (PrimeSpectrum.basicOpen (mvpolyPolyMatrixDef_102 k M n q F s).det)
  have diff_det_eq_of_matrix_lem_6 : (mvpolyPolyMatrixDef_102 k M n q F s).det
      = ((mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)).symm.toRingEquiv)
          (mvpolyPolyDef_1020 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s)) := by
    rw [det_eq_lem_330]
    simp
  have h_step_hyp_62432 : ⇑(Spec.map (CommRingCat.ofHom
        ((mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)).symm.toRingEquiv.toRingHom))).base ''
        (PrimeSpectrum.basicOpen (mvpolyPolyMatrixDef_102 k M n q F s).det :
          Set (PrimeSpectrum (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k)))
      = (PrimeSpectrum.basicOpen
            (mvpolyPolyDef_1020 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s)) :
          Set (PrimeSpectrum (MvpolyPolyMvpolyStruct24 (mvpolyPolyDef_530 k M n q F)))) := by
    rw [diff_det_eq_of_matrix_lem_6]
    exact prime_eq_lem_194 ((mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)).symm.toRingEquiv)
      (mvpolyPolyDef_1020 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s))
  have h_step_hyp_43790 : Set.range ⇑(schemeDef_244 k M n q F s).base
      = (PrimeSpectrum.basicOpen
            (mvpolyPolyDef_1020 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s)) :
          Set (PrimeSpectrum (MvpolyPolyMvpolyStruct24 (mvpolyPolyDef_530 k M n q F)))) := by
    rw [hR1, hD, schemes_curves_eq_of_scheme_lem_806, h_step_hyp_41692]
    exact h_step_hyp_62432
  exact hL.trans h_step_hyp_43790.symm

def schemeDef_32 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (MvpolyPolyMvpolyStruct4 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s))) ≅
      ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (schemesCurvesDef_670 k M n q F s)).toScheme :=
  IsOpenImmersion.isoOfRangeEq (schemesCurvesDef_810 k M n q F s) (schemeDef_244 k M n q F s)
    (schemes_curves_eq_lem_3772 k M n q F s)

theorem schemes_curves_eq_lem_1426 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    (schemeDef_32 k M n q F s).inv ≫ schemesCurvesDef_810 k M n q F s =
      schemeDef_244 k M n q F s := by
  exact IsOpenImmersion.isoOfRangeEq_inv_fac (schemesCurvesDef_810 k M n q F s)
    (schemeDef_244 k M n q F s) (schemes_curves_eq_lem_3772 k M n q F s)

def mvpolyPolyDef_1096 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (MvpolyPolyMvpolyStruct4 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s))) ⟶
      Spec (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
      (MvpolyPolyMvpolyStruct4 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s))))

private theorem mvpoly_poly_eq_lem_1826 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (i : ULift.{u, 0} (Fin M ⊕ Fin q)) :
    (((mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)).symm.toRingEquiv.toRingHom).comp
        (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
          (MvpolyPolyMvpolyStruct24 (mvpolyPolyDef_530 k M n q F)))) (MvPolynomial.X i)
      = mvpolyPolyDef_530 k M n q F i := by
  simp [mvpoly_poly_eq_lem_1902]

private theorem mvpoly_poly_eq_lem_1356 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤))) :
    ((((mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)).symm.toRingEquiv.toRingHom).comp
        (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
          (MvpolyPolyMvpolyStruct24 (mvpolyPolyDef_530 k M n q F)))).comp
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))
      = (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) := by
  ext c
  simp [mvpoly_poly_eq_lem_1902, MvPolynomial.algebraMap_eq]

private theorem scheme_eq_lem_70 {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (x : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (Scheme.Hom.appTop (a ≫ b)) x
      = (Scheme.Hom.appTop a) ((Scheme.Hom.appTop b) x) := rfl

theorem schemes_curves_eq_lem_578 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsMvpolyPolyNeZeroPred22 k M n q F
        ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
          (schemesCurvesDef_670 k M n q F s)) =
      (schemeDef_32 k M n q F s).inv ≫ mvpolyPolyDef_1096 k M n q F s ≫
        (mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv := by
  have matrix_linear_mem_lem_2216 : schemeDef_244 k M n q F s =
      ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
          (schemesCurvesDef_670 k M n q F s)).ι ≫
        (mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
          Spec.map (CommRingCat.ofHom
            ((mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)).symm.toRingEquiv.toRingHom)) := rfl
  have h1 : mvpolyPolyDef_1096 k M n q F s =
      schemesCurvesDef_810 k M n q F s ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
            (MvpolyPolyMvpolyStruct24 (mvpolyPolyDef_530 k M n q F)))) :=
    mvpoly_poly_eq_lem_1334 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s)
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ {Z : Scheme.{u}}
      (g : Spec (CommRingCat.of (MvpolyPolyMvpolyStruct24 (mvpolyPolyDef_530 k M n q F))) ⟶ Z),
      (schemeDef_32 k M n q F s).inv ≫ schemesCurvesDef_810 k M n q F s ≫ g
        = schemeDef_244 k M n q F s ≫ g := by
    intro Z g
    rw [← Category.assoc, schemes_curves_eq_lem_1426]
  have key : (schemeDef_32 k M n q F s).inv ≫ mvpolyPolyDef_1096 k M n q F s ≫
        (mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv
      = ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (schemesCurvesDef_670 k M n q F s)).ι ≫
          (mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (MvpolyPolyMvpolyStruct24 (mvpolyPolyDef_530 k M n q F))))) ≫
              (mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv := by
    rw [h1, Category.assoc, core_arithmetic_eq_of_has_deriv_lem_2, matrix_linear_mem_lem_2216, CommRingCat.ofHom_comp, Spec.map_comp]
    simp only [Category.assoc]
  have hτ : (mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv ≫
      schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin q))
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)) := by
    simp
  have hσ : (mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin n))).inv ≫
      schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin n))
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k)) := by
    simp
  have hA : (((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (schemesCurvesDef_670 k M n q F s)).ι ≫
          (mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (MvpolyPolyMvpolyStruct24 (mvpolyPolyDef_530 k M n q F))))) ≫
              (mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv) ≫
        schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin q))
      = ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (schemesCurvesDef_670 k M n q F s)).ι ≫
          schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin n)) := by
    simp only [Category.assoc]
    rw [hτ, ← Spec.map_comp, ← CommRingCat.ofHom_comp, mvpoly_poly_eq_lem_1356 k M n q F, ← hσ,
      Iso.hom_inv_id_assoc]
  have hB : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin q),
      (Scheme.Hom.appTop (IsMvpolyPolyNeZeroPred22 k M n q F
          ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (schemesCurvesDef_670 k M n q F s))))
        (AffineSpace.coord (Spec (CommRingCat.of k)) i)
      = (Scheme.Hom.appTop (((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (schemesCurvesDef_670 k M n q F s)).ι ≫
          (mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (MvpolyPolyMvpolyStruct24 (mvpolyPolyDef_530 k M n q F))))) ≫
              (mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    intro i
    have e1 : (Scheme.Hom.appTop (mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv)
          (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).inv
            (MvPolynomial.X i) := by
      have h : (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).hom
          ((Scheme.Hom.appTop (mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv)
            (AffineSpace.coord (Spec (CommRingCat.of k)) i))
          = MvPolynomial.X i :=
        (mvpoly_poly_scheme_eq_lem_38 k (ULift.{u, 0} (Fin M ⊕ Fin q))
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)).symm.trans
          (mvpoly_poly_eq_lem_1054 k (ULift.{u, 0} (Fin M ⊕ Fin q)) i)
      rw [← h, Iso.hom_inv_id_apply]
    have e2 : (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom
          (((mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)).symm.toRingEquiv.toRingHom).comp
            (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
              (MvpolyPolyMvpolyStruct24 (mvpolyPolyDef_530 k M n q F)))))))
          ((Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).inv
            (MvPolynomial.X i))
        = (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))).inv
            (mvpolyPolyDef_530 k M n q F i) := by
      rw [← mvpoly_poly_eq_lem_1826 k M n q F i]
      exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
          (((mvpolyPolyMvpolyDef_182 (mvpolyPolyDef_530 k M n q F)).symm.toRingEquiv.toRingHom).comp
            (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
              (MvpolyPolyMvpolyStruct24 (mvpolyPolyDef_530 k M n q F)))))))
        (MvPolynomial.X i)).symm
    have matrix_linear_eq_lem_9940 : (Scheme.Hom.appTop (mvpolyPolyDef_470 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom)
          ((Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))).inv
            (mvpolyPolyDef_530 k M n q F i))
        = mvpolyPolyDef_1104 k (ULift.{u, 0} (Fin M ⊕ Fin n)) (mvpolyPolyDef_530 k M n q F i) :=
      (mvpoly_poly_scheme_eq_lem_32 k (ULift.{u, 0} (Fin M ⊕ Fin n)) (mvpolyPolyDef_530 k M n q F i)).symm
    rw [scheme_eq_lem_70, scheme_eq_lem_70, scheme_eq_lem_70, e1, e2, matrix_linear_eq_lem_9940]
    obtain ⟨i⟩ := i
    cases i with
    | inl a =>
      rw [mvpoly_poly_eq_lem_1020, mvpoly_poly_eq_lem_1880]
      exact scheme_eq_lem_192 k M n q F _ a
    | inr j =>
      rw [schemes_curves_eq_lem_2114, schemes_curves_eq_lem_2706]
      exact scheme_eq_lem_240 k M n q F _ j
  rw [key]
  apply AffineSpace.hom_ext
  · exact (schemes_curves_eq_lem_3572 k M n q F _).trans hA.symm
  · exact hB

theorem schemes_curves_prop_of_inj_lem_24 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) (hs : Function.Injective s) :
    Smooth (IsMvpolyPolyNeZeroPred22 k M n q F
      ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (schemesCurvesDef_670 k M n q F s))) := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : Smooth (mvpolyPolyDef_1096 k M n q F s) :=
    mvpoly_poly_prop_lem_156 (mvpolyPolyDef_530 k M n q F) (schemesCurvesDef_728.{u} M n q s)
      (inj_prop_lem_42 M n q s hs)
  rw [schemes_curves_eq_lem_578 k M n q F s]
  infer_instance

end SchemesCurvesNs936

end
