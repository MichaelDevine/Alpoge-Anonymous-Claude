import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeMvpolyEval
import Reductions.Scheme.SchemeMod7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

def auxDef_2944 (k : Type u) [Field k] (M n : ℕ) :
    MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤) →+*
      Γ(schemeDef_223 k (ULift.{u} (Fin M ⊕ Fin n)), ⊤) :=
  MvPolynomial.eval₂Hom ((schemeDef_57 k M n).appTop).hom
    (fun i : Fin n =>
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)))

@[simp]
theorem mvpoly_eq_lem_194 (k : Type u) [Field k] (M n : ℕ)
    (t : Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤)) :
    auxDef_2944 k M n (MvPolynomial.C t) = (schemeDef_57 k M n).appTop t := by
  simp [auxDef_2944]

@[simp]
theorem scheme_mvpoly_lem_22 (k : Type u) [Field k] (M n : ℕ) (i : Fin n) :
    auxDef_2944 k M n (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)) := by
  simp [auxDef_2944]

private theorem eq_of_scheme_lem_103 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (t : Γ(Z, ⊤)) :
    (f ≫ g).appTop t = f.appTop (g.appTop t) := rfl

private theorem eq_of_scheme_lem_197 (X : Scheme.{u}) (t : Γ(X, ⊤)) :
    (𝟙 X : X ⟶ X).appTop t = t := by simp

theorem scheme_mvpoly_lem_5 (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (aux_sym_2443 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ schemeDef_223 k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ schemeDef_189 k (ULift.{u} (Fin M)) = aux_sym_2443)
    (p : MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤)) :
    (schemeDef_187 k A aux_sym_2443 M e σ n b).appTop (auxDef_2944 k M n p) =
      (Scheme.ΓSpecIso B').inv
        (MvPolynomial.eval₂ σ.hom b (MvPolynomial.map (e.appTop).hom p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      have h1 : (schemeDef_187 k A aux_sym_2443 M e σ n b).appTop ((schemeDef_57 k M n).appTop a)
          = (Scheme.ΓSpecIso B').inv (σ (e.appTop a)) := by
        rw [← eq_of_scheme_lem_103, eq_of_scheme_lem_505 k A aux_sym_2443 M e σ n b he,
          eq_of_scheme_lem_103, scheme_eq_lem_11]
      rw [mvpoly_eq_lem_194, h1]
      simp
  | add p q hp hq =>
      simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval₂_mul, scheme_mvpoly_lem_22, hp,
        scheme_lem_28, MvPolynomial.map_X, MvPolynomial.eval₂_X]

private theorem surjective_of_scheme_lem_4 {X Y : Scheme.{u}}
    (f : X ⟶ Y) [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsClosedImmersion f] :
    Function.Surjective ⇑((f.appTop).hom) :=
  (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine (f := f)).2

private theorem eq_of_scheme_lem_332 {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : ∀ t : Γ(Y, ⊤), f.appTop t = g.appTop t) : f.appTop = g.appTop := by
  ext t
  exact h t

private theorem scheme_eq_lem_66 {R S : CommRingCat.{u}} (f : R ⟶ S) (r : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (f r) := by
  have h := congrArg (fun m : R ⟶ Γ(Spec S, ⊤) => CommRingCat.Hom.hom m r)
    (Scheme.ΓSpecIso_inv_naturality f)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h.symm

private def mvpolyDef_155 (k : Type u) [Field k] (M n : ℕ) : CommRingCat.{u} :=
  CommRingCat.of (MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤))

private def mvpolyRingHomDef_16 (k : Type u) [Field k] (M n : ℕ) :
    Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤) ⟶ mvpolyDef_155 k M n :=
  CommRingCat.ofHom
    (MvPolynomial.C :
      Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤) →+*
        MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤))

private theorem mvpoly_eq_lem_196 (k : Type u) [Field k] (M n : ℕ)
    (t : Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤)) :
    mvpolyRingHomDef_16 k M n t = MvPolynomial.C t := rfl

private def mvpolyDef_172 (k : Type u) [Field k] (M n : ℕ) : Fin n → mvpolyDef_155 k M n :=
  fun i => MvPolynomial.X i

private def schemeDef_125 (k : Type u) [Field k] (M n : ℕ) :
    Spec (mvpolyDef_155 k M n) ⟶ schemeDef_223 k (ULift.{u} (Fin M ⊕ Fin n)) :=
  schemeDef_187 k (schemeDef_223 k (ULift.{u} (Fin M)))
    (schemeDef_189 k (ULift.{u} (Fin M))) M (𝟙 _) (mvpolyRingHomDef_16 k M n) n (mvpolyDef_172 k M n)

private def schemeDef_26 (k : Type u) [Field k] (M n : ℕ) :
    schemeDef_223 k (ULift.{u} (Fin M ⊕ Fin n)) ⟶ Spec (mvpolyDef_155 k M n) :=
  (schemeDef_223 k (ULift.{u} (Fin M ⊕ Fin n))).isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom (auxDef_2944 k M n))

private theorem aux_lem_6233 (k : Type u) [Field k] (M n : ℕ) :
    schemeDef_125 k M n ≫ schemeDef_189 k (ULift.{u} (Fin M ⊕ Fin n)) =
      schemeDef_192 (schemeDef_223 k (ULift.{u} (Fin M))) (mvpolyRingHomDef_16 k M n) ≫
        schemeDef_189 k (ULift.{u} (Fin M)) :=
  of_scheme_lem_376 k (schemeDef_223 k (ULift.{u} (Fin M)))
    (schemeDef_189 k (ULift.{u} (Fin M))) M (𝟙 _) (mvpolyRingHomDef_16 k M n) n (mvpolyDef_172 k M n)

private theorem scheme_mvpoly_lem_18 (k : Type u) [Field k] (M n : ℕ) (a : Fin M) :
    (schemeDef_125 k M n).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n))) =
      (Scheme.ΓSpecIso (mvpolyDef_155 k M n)).inv
        (MvPolynomial.C (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a))) := by
  have h := scheme_lem_72 k (schemeDef_223 k (ULift.{u} (Fin M)))
    (schemeDef_189 k (ULift.{u} (Fin M))) M (𝟙 _) (mvpolyRingHomDef_16 k M n) n (mvpolyDef_172 k M n) a
  rw [Category.comp_id, scheme_eq_lem_11] at h
  exact h

private theorem scheme_mvpoly_lem_27 (k : Type u) [Field k] (M n : ℕ) (j : Fin n) :
    (schemeDef_125 k M n).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n))) =
      (Scheme.ΓSpecIso (mvpolyDef_155 k M n)).inv (MvPolynomial.X j) :=
  scheme_lem_28 k (schemeDef_223 k (ULift.{u} (Fin M)))
    (schemeDef_189 k (ULift.{u} (Fin M))) M (𝟙 _) (mvpolyRingHomDef_16 k M n) n (mvpolyDef_172 k M n) j

private theorem scheme_of_mvpoly_lem (k : Type u) [Field k] (M n : ℕ)
    (r : MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤)) :
    (schemeDef_26 k M n).appTop ((Scheme.ΓSpecIso (mvpolyDef_155 k M n)).inv r) =
      auxDef_2944 k M n r := by
  have h1 : (Spec.map (CommRingCat.ofHom (auxDef_2944 k M n))).appTop
        ((Scheme.ΓSpecIso (mvpolyDef_155 k M n)).inv r) =
      (Scheme.ΓSpecIso Γ(schemeDef_223 k (ULift.{u} (Fin M ⊕ Fin n)), ⊤)).inv
        (auxDef_2944 k M n r) :=
    scheme_eq_lem_66 (CommRingCat.ofHom (auxDef_2944 k M n)) r
  have h2 : (schemeDef_26 k M n).appTop ((Scheme.ΓSpecIso (mvpolyDef_155 k M n)).inv r) =
      ((schemeDef_223 k (ULift.{u} (Fin M ⊕ Fin n))).isoSpec.hom).appTop
        ((Spec.map (CommRingCat.ofHom (auxDef_2944 k M n))).appTop
          ((Scheme.ΓSpecIso (mvpolyDef_155 k M n)).inv r)) := rfl
  rw [h2, h1]
  simp [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop]

private theorem aux_surjective_lem_67 (k : Type u) [Field k] (M n : ℕ) :
    Function.Surjective ⇑(auxDef_2944 k M n) := by
  have hcomp : schemeDef_26 k M n ≫ schemeDef_125 k M n =
      𝟙 (schemeDef_223 k (ULift.{u} (Fin M ⊕ Fin n))) := by
    refine AffineSpace.hom_ext ?_ ?_
    · apply AlgebraicGeometry.ext_of_isAffine
      apply eq_of_scheme_lem_332
      intro t
      rw [Category.assoc, Category.id_comp, aux_lem_6233, eq_of_scheme_lem_103,
        eq_of_scheme_lem_103, scheme_eq_lem_11, mvpoly_eq_lem_196, scheme_of_mvpoly_lem,
        mvpoly_eq_lem_194, ← eq_of_scheme_lem_103, aux_lem_33539]
    · rintro ⟨i⟩
      obtain a | j := i
      · rw [eq_of_scheme_lem_103, scheme_mvpoly_lem_18, scheme_of_mvpoly_lem, mvpoly_eq_lem_194,
          scheme_lem_64, eq_of_scheme_lem_197]
      · rw [eq_of_scheme_lem_103, scheme_mvpoly_lem_27, scheme_of_mvpoly_lem, scheme_mvpoly_lem_22,
          eq_of_scheme_lem_197]
  intro x
  refine ⟨(Scheme.ΓSpecIso (mvpolyDef_155 k M n)).hom ((schemeDef_125 k M n).appTop x), ?_⟩
  have hx : (schemeDef_26 k M n).appTop ((schemeDef_125 k M n).appTop x) = x := by
    rw [← eq_of_scheme_lem_103, hcomp, eq_of_scheme_lem_197]
  rw [← scheme_of_mvpoly_lem k M n
    ((Scheme.ΓSpecIso (mvpolyDef_155 k M n)).hom ((schemeDef_125 k M n).appTop x)),
    Iso.hom_inv_id_apply]
  exact hx

theorem mvpoly_eq_of_scheme_lem (k : Type u) [Field k] (A : Scheme.{u}) (M : ℕ)
    (e : A ⟶ schemeDef_223 k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] (n q : ℕ)
    (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤)) (j : Fin q) :
    ∃ P : MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤),
      MvPolynomial.map (e.appTop).hom P = rel j := by
  obtain ⟨P, hP⟩ := MvPolynomial.map_surjective ((e.appTop).hom)
    (surjective_of_scheme_lem_4 e) (rel j)
  exact ⟨P, hP⟩

theorem ideal_ring_hom_of_scheme_lem (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (aux_sym_2443 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ schemeDef_223 k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ schemeDef_189 k (ULift.{u} (Fin M)) = aux_sym_2443)
    (q : ℕ) (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤))
    (hrel : RingHom.ker (MvPolynomial.eval₂Hom σ.hom b) = Ideal.span (Set.range rel))
    (lift : Fin q → MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤))
    (hlift : ∀ j, MvPolynomial.map (e.appTop).hom (lift j) = rel j) :
    RingHom.ker ((schemeDef_187 k A aux_sym_2443 M e σ n b).appTop).hom =
      Ideal.map ((schemeDef_57 k M n).appTop).hom (RingHom.ker (e.appTop).hom)
        ⊔ Ideal.span (Set.range fun j : Fin q => auxDef_2944 k M n (lift j)) := by
  have h_step_3970 : Function.Surjective ⇑((e.appTop).hom) :=
    surjective_of_scheme_lem_4 e
  have aux_sym_5060 : Function.Surjective ⇑(MvPolynomial.map ((e.appTop).hom) :
      MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤) →+*
        MvPolynomial (Fin n) Γ(A, ⊤)) :=
    MvPolynomial.map_surjective _ h_step_3970
  have h_step_41046 : Function.Surjective ⇑(auxDef_2944 k M n) := aux_surjective_lem_67 k M n
  have hι : Function.Injective ⇑((Scheme.ΓSpecIso B').inv) := by
    intro x y hxy
    have h := congrArg (fun z => (Scheme.ΓSpecIso B').hom z) hxy
    simpa using h
  have key : ∀ p : MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤),
      ((schemeDef_187 k A aux_sym_2443 M e σ n b).appTop).hom (auxDef_2944 k M n p) =
        (Scheme.ΓSpecIso B').inv
          (MvPolynomial.eval₂ σ.hom b (MvPolynomial.map (e.appTop).hom p)) :=
    fun p => scheme_mvpoly_lem_5 k A aux_sym_2443 M e σ n b he p
  have aux_sym_6716 : RingHom.ker (((schemeDef_187 k A aux_sym_2443 M e σ n b).appTop).hom.comp
        (auxDef_2944 k M n)) =
      Ideal.comap (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range rel)) := by
    rw [← hrel]
    ext p
    simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.mem_comap]
    rw [key p]
    constructor
    · intro h
      have h0 : MvPolynomial.eval₂ σ.hom b (MvPolynomial.map ((e.appTop).hom) p) = 0 := by
        apply hι
        rw [h]
        simp
      simpa [RingHom.mem_ker] using h0
    · intro h
      have h0 : MvPolynomial.eval₂ σ.hom b (MvPolynomial.map ((e.appTop).hom) p) = 0 := by
        simpa [RingHom.mem_ker] using h
      rw [h0]
      simp
  have aux_sym_7381 : Ideal.span (Set.range rel) =
      Ideal.map (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range lift)) := by
    rw [Ideal.map_span]
    congr 1
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun j => (hlift j).symm)
  have step3 : Ideal.comap (MvPolynomial.map ((e.appTop).hom))
        (Ideal.map (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range lift))) =
      Ideal.span (Set.range lift) ⊔
        RingHom.ker (MvPolynomial.map ((e.appTop).hom) :
          MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤) →+*
            MvPolynomial (Fin n) Γ(A, ⊤)) :=
    Ideal.comap_map_of_surjective _ aux_sym_5060 _
  have step4 : RingHom.ker (MvPolynomial.map ((e.appTop).hom) :
        MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤) →+*
          MvPolynomial (Fin n) Γ(A, ⊤)) =
      Ideal.map
        (MvPolynomial.C :
          Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤) →+*
            MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤))
        (RingHom.ker ((e.appTop).hom)) :=
    MvPolynomial.ker_map _
  have h_step_54521 : Ideal.comap (auxDef_2944 k M n)
        (RingHom.ker ((schemeDef_187 k A aux_sym_2443 M e σ n b).appTop).hom) =
      RingHom.ker (((schemeDef_187 k A aux_sym_2443 M e σ n b).appTop).hom.comp (auxDef_2944 k M n)) := by
    ext p
    simp [RingHom.mem_ker, Ideal.mem_comap]
  have hSC : (auxDef_2944 k M n).comp
      (MvPolynomial.C :
        Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤) →+*
          MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤))
      = ((schemeDef_57 k M n).appTop).hom := by
    ext t
    exact mvpoly_eq_lem_194 k M n t
  have main := Ideal.map_comap_of_surjective (auxDef_2944 k M n) h_step_41046
    (RingHom.ker ((schemeDef_187 k A aux_sym_2443 M e σ n b).appTop).hom)
  rw [h_step_54521, aux_sym_6716, aux_sym_7381, step3, step4] at main
  rw [← main, Ideal.map_sup, Ideal.map_span, Ideal.map_map, hSC]
  have hrange : (⇑(auxDef_2944 k M n) '' Set.range lift)
      = Set.range (fun j : Fin q => auxDef_2944 k M n (lift j)) := by
    rw [← Set.range_comp]
    rfl
  rw [hrange, sup_comm]

theorem eq_of_scheme_lem_162 (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (aux_sym_2443 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ schemeDef_223 k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (f : Γ(schemeDef_223 k (ULift.{u} (Fin M ⊕ Fin n)), ⊤))
    (hf : IsUnit ((schemeDef_187 k A aux_sym_2443 M e σ n b).appTop f)) :
    (Opens.map (schemeDef_187 k A aux_sym_2443 M e σ n b).base).obj
        ((schemeDef_223 k (ULift.{u} (Fin M ⊕ Fin n))).basicOpen f) = ⊤ := by
  have h1 : (Opens.map (schemeDef_187 k A aux_sym_2443 M e σ n b).base).obj
        ((schemeDef_223 k (ULift.{u} (Fin M ⊕ Fin n))).basicOpen f) =
      (Spec B').basicOpen ((schemeDef_187 k A aux_sym_2443 M e σ n b).appTop f) :=
    Scheme.preimage_basicOpen ..
  have h2 : (Spec B').basicOpen ((schemeDef_187 k A aux_sym_2443 M e σ n b).appTop f) = ⊤ :=
    Scheme.basicOpen_of_isUnit (Spec B') hf
  rw [h1, h2]

end AuxNs6572

end
