import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeMod
import Reductions.MvPolynomial.MvpolyMatrixDet2
import Reductions.Scheme.SchemeIdealRingHom
import Reductions.Scheme.SchemeMvpolyLocalization
import Reductions.MvPolynomial.MvpolyDetLocalization
import Reductions.Scheme.SchemeMvpolyRingHom
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

def mvpolyDef_129 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) : MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k :=
  (mvpolyRingHomDef_12 k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm (F j)

theorem aux_eq_lem_11109 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) :
    mvpolyRingHomDef_12 k (ULift.{u, 0} (Fin M ⊕ Fin n)) (mvpolyDef_129 k M n q F j) = F j :=
  (mvpolyRingHomDef_12 k (ULift.{u, 0} (Fin M ⊕ Fin n))).apply_symm_apply (F j)

def auxDef_11562 (M n q : ℕ) (s : Fin q → Fin n) :
    ULift.{u, 0} (Fin M ⊕ Fin q) → ULift.{u, 0} (Fin M ⊕ Fin n) :=
  fun i =>
    ULift.up (Sum.elim (fun a : Fin M => Sum.inl a) (fun j : Fin q => Sum.inr (s j)) i.down)

theorem aux_injective_lem_84 (M n q : ℕ) (s : Fin q → Fin n) (hs : Function.Injective s) :
    Function.Injective (auxDef_11562.{u} M n q s) := by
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

def mvpolyMatrixDef_19 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Matrix (Fin q) (Fin q) (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) :=
  Matrix.of fun i j =>
    (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
      (mvpolyDef_129 k M n q F j)

theorem mvpoly_lem_98 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) (i j : Fin q) :
    mvpolyMatrixDef_19 k M n q F s i j =
      (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
        (mvpolyDef_129 k M n q F j) := rfl

def mvpolyDef_125 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤))) :
    ULift.{u, 0} (Fin M ⊕ Fin q) → MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k :=
  fun i =>
    Sum.elim
      (fun a : Fin M => MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)))
      (fun j : Fin q => mvpolyDef_129 k M n q F j) i.down

theorem mvpoly_lem_125 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (a : Fin M) :
    mvpolyDef_125 k M n q F (ULift.up (Sum.inl a)) =
      MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)) := rfl

theorem aux_eq_lem_8521 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) :
    mvpolyDef_125 k M n q F (ULift.up (Sum.inr j)) = mvpolyDef_129 k M n q F j := rfl

private theorem det_lem_47 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    (matrixDef_117 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s)).det =
      (mvpolyMatrixDef_19 k M n q F s).det := by
  have aux_sym_10764 : ∀ x y : Fin M ⊕ Fin n,
      (ULift.up x : ULift.{u, 0} (Fin M ⊕ Fin n)) = ULift.up y → x = y :=
    fun _ _ h => congrArg ULift.down h
  have h_step_46345 : ∀ i j : ULift.{u, 0} (Fin M ⊕ Fin n), i ≠ j →
      (MvPolynomial.pderiv i)
          (MvPolynomial.X j : MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) = 0 := by
    intro i j h
    simp [MvPolynomial.pderiv_X, Ne.symm h]
  have key :
      (matrixDef_117 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s)).submatrix
          ⇑(Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q))
          ⇑(Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q)) =
        Matrix.fromBlocks
          (1 : Matrix (Fin M) (Fin M) (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))
          (Matrix.of fun (a : Fin M) (j : Fin q) =>
            (MvPolynomial.pderiv (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)))
              (mvpolyDef_129 k M n q F j))
          0 (mvpolyMatrixDef_19 k M n q F s) := by
    apply Matrix.ext
    intro x y
    simp only [Matrix.submatrix_apply, mvpoly_eq_lem_96]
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
          exact h_step_46345 _ _ fun hc => h (Sum.inl_injective (aux_sym_10764 _ _ hc))
      | inr j => rfl
    | inr i =>
      cases y with
      | inl b =>
        show (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
              (MvPolynomial.X (ULift.up (Sum.inl b) : ULift.{u, 0} (Fin M ⊕ Fin n))) = 0
        refine h_step_46345 _ _ ?_
        intro hc
        have hc' := aux_sym_10764 _ _ hc
        simp at hc'
      | inr j => rfl
  have aux_sym_6395 := Matrix.det_submatrix_equiv_self
      (Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q))
      (matrixDef_117 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s))
  rw [key, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at aux_sym_6395
  exact aux_sym_6395.symm

theorem det_lem_56 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    mvpolyDetDef_8 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s) =
      mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F) (mvpolyMatrixDef_19 k M n q F s).det := by
  have h := det_lem_47 k M n q F s
  show mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)
      (matrixDef_117 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s)).det =
    mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F) (mvpolyMatrixDef_19 k M n q F s).det
  rw [h]

def detDef_16 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)) :=
  mvpolyRingHomDef_12 k (ULift.{u, 0} (Fin M ⊕ Fin n)) (mvpolyMatrixDef_19 k M n q F s).det

theorem aux_lem_15277 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    detDef_16 k M n q F s =
      mvpolyRingHomDef_12 k (ULift.{u, 0} (Fin M ⊕ Fin n))
        ((mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)).symm
          (mvpolyDetDef_8 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s))) := by
  have h := det_lem_56 k M n q F s
  unfold detDef_16
  rw [h, AlgEquiv.symm_apply_apply]

def schemeAlgHomDef_17 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (mvpolyLocalizationDef_3 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s))) ⟶
      Spec (CommRingCat.of (mvpolyDef_349 (mvpolyDef_125 k M n q F))) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (mvpolyDef_349 (mvpolyDef_125 k M n q F))
      (mvpolyLocalizationDef_3 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s))))

theorem scheme_lem_85 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (schemeAlgHomDef_17 k M n q F s) := by
  unfold schemeAlgHomDef_17
  infer_instance

instance h_step_12592 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (schemeAlgHomDef_17 k M n q F s) :=
  scheme_lem_85 k M n q F s

def schemeDef_246 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (detDef_16 k M n q F s)).toScheme ⟶
      Spec (CommRingCat.of (mvpolyDef_349 (mvpolyDef_125 k M n q F))) :=
  ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
      (detDef_16 k M n q F s)).ι ≫
    (schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
      Spec.map (CommRingCat.ofHom
        ((mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)).symm.toRingEquiv.toRingHom))

private def schemeRingHomDef_9 {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of A) :=
  Scheme.Spec.mapIso e.toCommRingCatIso.op

private theorem scheme_of_ring_hom_lem_2 {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
  refine ⟨(schemeRingHomDef_9 e).inv, ?_, ?_⟩
  · exact (schemeRingHomDef_9 e).hom_inv_id
  · exact (schemeRingHomDef_9 e).inv_hom_id

theorem scheme_lem_26 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (schemeDef_246 k M n q F s) := by
  have : IsIso (Spec.map (CommRingCat.ofHom
      ((mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)).symm.toRingEquiv.toRingHom))) :=
    scheme_of_ring_hom_lem_2 ((mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)).symm.toRingEquiv)
  unfold schemeDef_246
  infer_instance

instance h_step_29465 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (schemeDef_246 k M n q F s) :=
  scheme_lem_26 k M n q F s

private theorem eq_of_scheme_lem_399 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : ↥X) :
    ⇑(f ≫ g).base x = ⇑g.base (⇑f.base x) := rfl

private theorem eq_of_scheme_lem_198 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Set.range ⇑(f ≫ g).base = ⇑g.base '' Set.range ⇑f.base := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⇑f.base x, ⟨x, rfl⟩, (eq_of_scheme_lem_399 f g x).symm⟩
  · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, eq_of_scheme_lem_399 f g x⟩

private theorem eq_of_scheme_lem_367 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (S : Set ↥X) :
    ⇑(f ≫ g).base '' S = ⇑g.base '' (⇑f.base '' S) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⇑f.base x, ⟨x, hx, rfl⟩, (eq_of_scheme_lem_399 f g x).symm⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, eq_of_scheme_lem_399 f g x⟩

private theorem eq_of_scheme_lem_148 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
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

private theorem eq_of_scheme_lem_159 {X Y : Scheme.{u}} (e : X ≅ Y) (U : X.Opens) :
    ⇑e.hom.base '' ((U : X.Opens) : Set ↥X) = ((e.inv ⁻¹ᵁ U : Y.Opens) : Set ↥Y) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show ⇑e.inv.base (⇑e.hom.base x) ∈ ((U : X.Opens) : Set ↥X)
    rw [Scheme.hom_inv_apply e x]
    exact hx
  · intro hy
    exact ⟨⇑e.inv.base y, hy, Scheme.inv_hom_apply e y⟩

private theorem scheme_eq_of_ring_hom_lem_8 {A B : Type u} [CommRing A] [CommRing B]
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
  have aux_sym_10106 : (Spec (CommRingCat.of A)).basicOpen
               ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
      = (PrimeSpectrum.basicOpen a : Opens (PrimeSpectrum A)) :=
    basicOpen_eq_of_affine _
  have aux_sym_9255 : (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ⁻¹ᵁ
        (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B)))
      = (PrimeSpectrum.basicOpen a : Opens (PrimeSpectrum A)) := by
    rw [h2, h3, h4, h5]
    exact aux_sym_10106
  have h1 : ⇑(Spec.map (CommRingCat.ofHom e.toRingHom)).base ''
        (PrimeSpectrum.basicOpen (e a) : Set (PrimeSpectrum B))
      = ((Spec.map (CommRingCat.ofHom e.symm.toRingHom) ⁻¹ᵁ
          (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B))) :
          Set ↥(Spec (CommRingCat.of A))) :=
    eq_of_scheme_lem_159 (schemeRingHomDef_9 e) (PrimeSpectrum.basicOpen (e a))
  exact h1.trans (congrArg (fun U : (Spec (CommRingCat.of A)).Opens =>
    (U : Set ↥(Spec (CommRingCat.of A)))) aux_sym_9255)

theorem aux_lem_30746 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Set.range ⇑(schemeAlgHomDef_17 k M n q F s).base =
      Set.range ⇑(schemeDef_246 k M n q F s).base := by
  have hL : Set.range ⇑(schemeAlgHomDef_17 k M n q F s).base =
      (PrimeSpectrum.basicOpen
          (mvpolyDetDef_8 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s)) :
        Set (PrimeSpectrum (mvpolyDef_349 (mvpolyDef_125 k M n q F)))) :=
    scheme_alg_hom_of_mvpoly_lem_2 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s)
  have hR1 : Set.range ⇑(schemeDef_246 k M n q F s).base
      = ⇑((schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              ((mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)).symm.toRingEquiv.toRingHom))).base ''
          Set.range ⇑(((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (detDef_16 k M n q F s)).ι).base :=
    eq_of_scheme_lem_198
      (((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (detDef_16 k M n q F s)).ι)
      ((schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
        Spec.map (CommRingCat.ofHom
          ((mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)).symm.toRingEquiv.toRingHom)))
  have hD : Set.range ⇑(((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (detDef_16 k M n q F s)).ι).base
      = (((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (detDef_16 k M n q F s) :
          (schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
          Set ↥(schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n)))) :=
    Scheme.Opens.range_ι _
  have h_step_14971 : (schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (detDef_16 k M n q F s)
      = (schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ⁻¹ᵁ
          (PrimeSpectrum.basicOpen (mvpolyMatrixDef_19 k M n q F s).det) :=
    mvpoly_lem_254 k (ULift.{u, 0} (Fin M ⊕ Fin n))
      (mvpolyMatrixDef_19 k M n q F s).det
  have h_step_36779 : ⇑(schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom.base ''
        (((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (detDef_16 k M n q F s) :
          (schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
          Set ↥(schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))))
      = (PrimeSpectrum.basicOpen (mvpolyMatrixDef_19 k M n q F s).det :
          Set (PrimeSpectrum (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))) := by
    rw [h_step_14971]
    exact eq_of_scheme_lem_148 (schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin n)))
      (PrimeSpectrum.basicOpen (mvpolyMatrixDef_19 k M n q F s).det)
  have aux_sym_6395 : (mvpolyMatrixDef_19 k M n q F s).det
      = ((mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)).symm.toRingEquiv)
          (mvpolyDetDef_8 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s)) := by
    rw [det_lem_56]
    simp
  have h_step_55279 : ⇑(Spec.map (CommRingCat.ofHom
        ((mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)).symm.toRingEquiv.toRingHom))).base ''
        (PrimeSpectrum.basicOpen (mvpolyMatrixDef_19 k M n q F s).det :
          Set (PrimeSpectrum (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k)))
      = (PrimeSpectrum.basicOpen
            (mvpolyDetDef_8 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s)) :
          Set (PrimeSpectrum (mvpolyDef_349 (mvpolyDef_125 k M n q F)))) := by
    rw [aux_sym_6395]
    exact scheme_eq_of_ring_hom_lem_8 ((mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)).symm.toRingEquiv)
      (mvpolyDetDef_8 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s))
  have h_step_38689 : Set.range ⇑(schemeDef_246 k M n q F s).base
      = (PrimeSpectrum.basicOpen
            (mvpolyDetDef_8 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s)) :
          Set (PrimeSpectrum (mvpolyDef_349 (mvpolyDef_125 k M n q F)))) := by
    rw [hR1, hD, eq_of_scheme_lem_367, h_step_36779]
    exact h_step_55279
  exact hL.trans h_step_38689.symm

def schemeDef_37 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (mvpolyLocalizationDef_3 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s))) ≅
      ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (detDef_16 k M n q F s)).toScheme :=
  IsOpenImmersion.isoOfRangeEq (schemeAlgHomDef_17 k M n q F s) (schemeDef_246 k M n q F s)
    (aux_lem_30746 k M n q F s)

theorem aux_lem_11573 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    (schemeDef_37 k M n q F s).inv ≫ schemeAlgHomDef_17 k M n q F s =
      schemeDef_246 k M n q F s := by
  exact IsOpenImmersion.isoOfRangeEq_inv_fac (schemeAlgHomDef_17 k M n q F s)
    (schemeDef_246 k M n q F s) (aux_lem_30746 k M n q F s)

def schemeMvpolyAlgHomDef_2 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (mvpolyLocalizationDef_3 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s))) ⟶
      Spec (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
      (mvpolyLocalizationDef_3 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s))))

private theorem mvpoly_alg_hom_eq_lem_44 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (i : ULift.{u, 0} (Fin M ⊕ Fin q)) :
    (((mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)).symm.toRingEquiv.toRingHom).comp
        (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
          (mvpolyDef_349 (mvpolyDef_125 k M n q F)))) (MvPolynomial.X i)
      = mvpolyDef_125 k M n q F i := by
  simp [mvpoly_alg_hom_eq_lem_46]

private theorem mvpoly_ring_hom_eq_lem_13 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤))) :
    ((((mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)).symm.toRingEquiv.toRingHom).comp
        (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
          (mvpolyDef_349 (mvpolyDef_125 k M n q F)))).comp
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))
      = (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) := by
  ext c
  simp [mvpoly_alg_hom_eq_lem_46, MvPolynomial.algebraMap_eq]

private theorem eq_of_scheme_lem_103 {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (x : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (Scheme.Hom.appTop (a ≫ b)) x
      = (Scheme.Hom.appTop a) ((Scheme.Hom.appTop b) x) := rfl

theorem aux_lem_4907 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    auxDef_4252 k M n q F
        ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
          (detDef_16 k M n q F s)) =
      (schemeDef_37 k M n q F s).inv ≫ schemeMvpolyAlgHomDef_2 k M n q F s ≫
        (schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv := by
  have aux_sym_8786 : schemeDef_246 k M n q F s =
      ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
          (detDef_16 k M n q F s)).ι ≫
        (schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
          Spec.map (CommRingCat.ofHom
            ((mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)).symm.toRingEquiv.toRingHom)) := rfl
  have h1 : schemeMvpolyAlgHomDef_2 k M n q F s =
      schemeAlgHomDef_17 k M n q F s ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
            (mvpolyDef_349 (mvpolyDef_125 k M n q F)))) :=
    scheme_mvpoly_lem_15 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s)
  have aux_sym_8919 : ∀ {Z : Scheme.{u}}
      (g : Spec (CommRingCat.of (mvpolyDef_349 (mvpolyDef_125 k M n q F))) ⟶ Z),
      (schemeDef_37 k M n q F s).inv ≫ schemeAlgHomDef_17 k M n q F s ≫ g
        = schemeDef_246 k M n q F s ≫ g := by
    intro Z g
    rw [← Category.assoc, aux_lem_11573]
  have key : (schemeDef_37 k M n q F s).inv ≫ schemeMvpolyAlgHomDef_2 k M n q F s ≫
        (schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv
      = ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (detDef_16 k M n q F s)).ι ≫
          (schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (mvpolyDef_349 (mvpolyDef_125 k M n q F))))) ≫
              (schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv := by
    rw [h1, Category.assoc, aux_sym_8919, aux_sym_8786, CommRingCat.ofHom_comp, Spec.map_comp]
    simp only [Category.assoc]
  have hτ : (schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv ≫
      schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin q))
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)) := by
    simp
  have hσ : (schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).inv ≫
      schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin n))
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k)) := by
    simp
  have hA : (((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (detDef_16 k M n q F s)).ι ≫
          (schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (mvpolyDef_349 (mvpolyDef_125 k M n q F))))) ≫
              (schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv) ≫
        schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin q))
      = ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (detDef_16 k M n q F s)).ι ≫
          schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin n)) := by
    simp only [Category.assoc]
    rw [hτ, ← Spec.map_comp, ← CommRingCat.ofHom_comp, mvpoly_ring_hom_eq_lem_13 k M n q F, ← hσ,
      Iso.hom_inv_id_assoc]
  have hB : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin q),
      (Scheme.Hom.appTop (auxDef_4252 k M n q F
          ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (detDef_16 k M n q F s))))
        (AffineSpace.coord (Spec (CommRingCat.of k)) i)
      = (Scheme.Hom.appTop (((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (detDef_16 k M n q F s)).ι ≫
          (schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (mvpolyDef_349 (mvpolyDef_125 k M n q F))))) ≫
              (schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    intro i
    have e1 : (Scheme.Hom.appTop (schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv)
          (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).inv
            (MvPolynomial.X i) := by
      have h : (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).hom
          ((Scheme.Hom.appTop (schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv)
            (AffineSpace.coord (Spec (CommRingCat.of k)) i))
          = MvPolynomial.X i :=
        (scheme_mvpoly_lem_28 k (ULift.{u, 0} (Fin M ⊕ Fin q))
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)).symm.trans
          (scheme_mvpoly_lem_14 k (ULift.{u, 0} (Fin M ⊕ Fin q)) i)
      rw [← h, Iso.hom_inv_id_apply]
    have e2 : (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom
          (((mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)).symm.toRingEquiv.toRingHom).comp
            (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
              (mvpolyDef_349 (mvpolyDef_125 k M n q F)))))))
          ((Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).inv
            (MvPolynomial.X i))
        = (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))).inv
            (mvpolyDef_125 k M n q F i) := by
      rw [← mvpoly_alg_hom_eq_lem_44 k M n q F i]
      exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
          (((mvpolyAlgHomDef_14 (mvpolyDef_125 k M n q F)).symm.toRingEquiv.toRingHom).comp
            (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
              (mvpolyDef_349 (mvpolyDef_125 k M n q F)))))))
        (MvPolynomial.X i)).symm
    have aux_sym_7858 : (Scheme.Hom.appTop (schemeMvpolyDef_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom)
          ((Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))).inv
            (mvpolyDef_125 k M n q F i))
        = mvpolyRingHomDef_12 k (ULift.{u, 0} (Fin M ⊕ Fin n)) (mvpolyDef_125 k M n q F i) :=
      (scheme_mvpoly_lem_26 k (ULift.{u, 0} (Fin M ⊕ Fin n)) (mvpolyDef_125 k M n q F i)).symm
    rw [eq_of_scheme_lem_103, eq_of_scheme_lem_103, eq_of_scheme_lem_103, e1, e2, aux_sym_7858]
    obtain ⟨i⟩ := i
    cases i with
    | inl a =>
      rw [mvpoly_lem_125, scheme_mvpoly_eq_lem_10]
      exact scheme_lem_63 k M n q F _ a
    | inr j =>
      rw [aux_eq_lem_8521, aux_eq_lem_11109]
      exact scheme_lem_74 k M n q F _ j
  rw [key]
  apply AffineSpace.hom_ext
  · exact (aux_lem_29172 k M n q F _).trans hA.symm
  · exact hB

theorem aux_lem_25617 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) (hs : Function.Injective s) :
    Smooth (auxDef_4252 k M n q F
      ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (detDef_16 k M n q F s))) := by
  have aux_sym_4595 : Smooth (schemeMvpolyAlgHomDef_2 k M n q F s) :=
    scheme_mvpoly_lem_13 (mvpolyDef_125 k M n q F) (auxDef_11562.{u} M n q s)
      (aux_injective_lem_84 M n q s hs)
  rw [aux_lem_4907 k M n q F s]
  infer_instance

end AuxNs6572

end
