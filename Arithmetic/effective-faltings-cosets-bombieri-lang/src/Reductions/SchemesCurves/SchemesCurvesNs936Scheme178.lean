import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme284
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def schemeDef_178 (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') : Spec B' ⟶ A :=
  Spec.map σ ≫ A.isoSpec.inv

@[simp]
theorem scheme_eq_lem_62 (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
    {B' : CommRingCat.{u}} (σ : Γ(A, ⊤) ⟶ B') (s : Γ(A, ⊤)) :
    (schemeDef_178 A σ).appTop s = (Scheme.ΓSpecIso B').inv (σ s) := by
  have hcomp : schemeDef_178 A σ ≫ A.isoSpec.hom = Spec.map σ := by
    simp [schemeDef_178]
  have h : (Scheme.ΓSpecIso Γ(A, ⊤)).hom ≫ (schemeDef_178 A σ).appTop
      = (Spec.map σ).appTop := by
    rw [← Scheme.toSpecΓ_appTop, ← Scheme.isoSpec_hom, ← Scheme.Hom.comp_appTop, hcomp]
  have h3 : (schemeDef_178 A σ).appTop = σ ≫ (Scheme.ΓSpecIso B').inv := by
    rw [← cancel_epi (Scheme.ΓSpecIso Γ(A, ⊤)).hom, Scheme.ΓSpecIso_inv_naturality,
      Iso.hom_inv_id_assoc]
    exact h
  rw [h3, CommRingCat.comp_apply]

def schemeDef_176 (k : Type u) [Field k] (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
    (polynomial_rings_eq_lem_1446 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ schemeDef_222 k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B') :
    Spec B' ⟶ schemeDef_222 k (ULift.{u} (Fin M ⊕ Fin n)) :=
  AffineSpace.homOfVector (schemeDef_178 A σ ≫ polynomial_rings_eq_lem_1446)
    (fun i =>
      Sum.elim
        (fun a : Fin M =>
          (schemeDef_178 A σ ≫ e).appTop
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a)))
        (fun j : Fin n => (Scheme.ΓSpecIso B').inv (b j))
        i.down)

@[simp]
theorem schemes_curves_eq_of_scheme_lem_836 (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (polynomial_rings_eq_lem_1446 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ schemeDef_222 k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B') :
    schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b ≫ schemesCurvesDef_584 k (ULift.{u} (Fin M ⊕ Fin n)) =
      schemeDef_178 A σ ≫ polynomial_rings_eq_lem_1446 := by
  simp [schemeDef_176]

@[simp]
theorem schemes_curves_eq_of_scheme_lem_756 (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (polynomial_rings_eq_lem_1446 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ schemeDef_222 k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B') (a : Fin M) :
    (schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n))) =
      (schemeDef_178 A σ ≫ e).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a)) := by
  simp [schemeDef_176]

@[simp]
theorem scheme_eq_lem_68 (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (polynomial_rings_eq_lem_1446 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ schemeDef_222 k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B') (j : Fin n) :
    (schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n))) =
      (Scheme.ΓSpecIso B').inv (b j) := by
  simp [schemeDef_176]

theorem schemes_curves_eq_of_scheme_lem_1126 (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (polynomial_rings_eq_lem_1446 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ schemeDef_222 k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ schemesCurvesDef_584 k (ULift.{u} (Fin M)) = polynomial_rings_eq_lem_1446) :
    schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b ≫ schemesCurvesDef_216 k M n = schemeDef_178 A σ ≫ e := by
  refine AffineSpace.hom_ext ?_ ?_
  · simp [he]
  · rintro ⟨a⟩
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, schemes_curves_eq_lem_2366,
      schemes_curves_eq_of_scheme_lem_756]

theorem schemes_curves_prop_of_mvpoly_poly_lem_78 (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (polynomial_rings_eq_lem_1446 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ schemeDef_222 k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ schemesCurvesDef_584 k (ULift.{u} (Fin M)) = polynomial_rings_eq_lem_1446)
    (hgen : ∀ x : B', ∃ p : MvPolynomial (Fin n) Γ(A, ⊤),
      MvPolynomial.eval₂ σ.hom b p = x) :
    Function.Surjective ⇑((schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).appTop) := by
  have hsurj : Function.Surjective ⇑(e.appTop) :=
    (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine e).2
  have h_step_hyp_27034 : schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b ≫ schemesCurvesDef_216 k M n
      = schemeDef_178 A σ ≫ e := schemes_curves_eq_of_scheme_lem_1126 k A polynomial_rings_eq_lem_1446 M e σ n b he
  have h_step_hyp_7254 : ∀ s : Γ(A, ⊤), ∃ P, (schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).appTop P
      = (Scheme.ΓSpecIso B').inv (σ s) := by
    intro s
    obtain ⟨P, hPs⟩ := hsurj s
    refine ⟨(schemesCurvesDef_216 k M n).appTop P, ?_⟩
    have h2 := congrArg
      (fun g : Spec B' ⟶ schemeDef_222 k (ULift.{u} (Fin M)) => g.appTop P) h_step_hyp_27034
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h2
    rw [h2, hPs, scheme_eq_lem_62]
  have key : ∀ p : MvPolynomial (Fin n) Γ(A, ⊤), ∃ P,
      (schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).appTop P
        = (Scheme.ΓSpecIso B').inv (MvPolynomial.eval₂ σ.hom b p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C s =>
        obtain ⟨P, hP⟩ := h_step_hyp_7254 s
        refine ⟨P, ?_⟩
        rw [MvPolynomial.eval₂_C]
        exact hP
    | add p q hp hq =>
        obtain ⟨P, hP⟩ := hp
        obtain ⟨Q, hQ⟩ := hq
        refine ⟨P + Q, ?_⟩
        rw [map_add, MvPolynomial.eval₂_add, map_add, hP, hQ]
    | mul_X p j hp =>
        obtain ⟨P, hP⟩ := hp
        refine ⟨P * AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n)), ?_⟩
        rw [map_mul, hP, scheme_eq_lem_68, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_X, map_mul]
  intro y
  obtain ⟨p, hp⟩ := hgen ((Scheme.ΓSpecIso B').hom y)
  obtain ⟨P, hP⟩ := key p
  refine ⟨P, ?_⟩
  rw [hP, hp]
  simp

theorem schemes_curves_prop_of_mvpoly_poly_lem_110 (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (polynomial_rings_eq_lem_1446 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ schemeDef_222 k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ schemesCurvesDef_584 k (ULift.{u} (Fin M)) = polynomial_rings_eq_lem_1446)
    (hgen : ∀ x : B', ∃ p : MvPolynomial (Fin n) Γ(A, ⊤),
      MvPolynomial.eval₂ σ.hom b p = x) :
    AlgebraicGeometry.IsClosedImmersion (schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b) :=
  AlgebraicGeometry.IsClosedImmersion.of_surjective_of_isAffine _
    (schemes_curves_prop_of_mvpoly_poly_lem_78 k A polynomial_rings_eq_lem_1446 M e σ n b he hgen)

end SchemesCurvesNs936

end
