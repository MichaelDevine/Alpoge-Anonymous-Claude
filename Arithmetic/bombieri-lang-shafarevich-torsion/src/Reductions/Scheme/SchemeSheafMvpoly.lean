import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeFinsetComap
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeMod7
import Reductions.Scheme.SchemeSheaf4
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafSubmoduleMem
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def schemeDef_71 (k : Type u) [Field k] (m : ℕ) :
    Spec (CommRingCat.of k) ⟶ schemeDef_223 k (ULift.{u, 0} (Fin m)) :=
  AffineSpace.homOfVector (𝟙 (Spec (CommRingCat.of k))) (fun _ => 0)

@[simp]
theorem scheme_lem_93 (k : Type u) [Field k] (m : ℕ) :
    schemeDef_71 k m ≫ schemeDef_189 k (ULift.{u, 0} (Fin m)) =
      𝟙 (Spec (CommRingCat.of k)) := by
  unfold schemeDef_71
  simp

@[simp]
theorem eq_of_scheme_lem_411 (k : Type u) [Field k] (m : ℕ) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    schemeDef_71 k m ≫ schemeDef_189 k (ULift.{u, 0} (Fin m)) ≫ g = g := by
  rw [← Category.assoc, scheme_lem_93, Category.id_comp]

theorem aux_eq_zero_lem_586 (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    schemeDef_93 (schemeDef_71 k m) i = 0 := by
  simp [scheme_eq_lem_77, schemeDef_71]

@[simp]
theorem scheme_eq_zero_lem_3 (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (schemeDef_71 k m)))
        (AffineSpace.coord (Spec (CommRingCat.of k)) i) = 0 := by
  simp [schemeDef_71]

theorem eq_of_scheme_lem_51 (k : Type u) [Field k] (m : ℕ)
    (f : Spec (CommRingCat.of k) ⟶ schemeDef_223 k (ULift.{u, 0} (Fin m)))
    (hf : f ≫ schemeDef_189 k (ULift.{u, 0} (Fin m)) = 𝟙 (Spec (CommRingCat.of k)))
    (h_step_40667 : ∀ i : ULift.{u, 0} (Fin m), schemeDef_93 f i = 0) :
    f = schemeDef_71 k m := by
  refine AffineSpace.hom_ext ?_ ?_
  · simpa only [schemeDef_71, AffineSpace.homOfVector_over] using hf
  · intro i
    simpa only [schemeDef_71, AffineSpace.homOfVector_appTop_coord, scheme_eq_lem_77]
      using h_step_40667 i

theorem aux_lem_5484 (k : Type u) [Field k] (m : ℕ) :
    IsClosedImmersion (schemeDef_71 k m) := by
  have hsurj : Function.Surjective
      (ConcreteCategory.hom (Scheme.Hom.appTop (schemeDef_71 k m))) := by
    intro x
    refine ⟨(ConcreteCategory.hom
        (Scheme.Hom.appTop (schemeDef_189 k (ULift.{u, 0} (Fin m))))) x, ?_⟩
    have h1 : Scheme.Hom.appTop (schemeDef_189 k (ULift.{u, 0} (Fin m))) ≫
        Scheme.Hom.appTop (schemeDef_71 k m) =
        Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of k))) := by
      rw [← Scheme.Hom.comp_appTop, scheme_lem_93]
    have h2 : (ConcreteCategory.hom (Scheme.Hom.appTop (schemeDef_71 k m)))
        ((ConcreteCategory.hom
          (Scheme.Hom.appTop (schemeDef_189 k (ULift.{u, 0} (Fin m))))) x) =
        (ConcreteCategory.hom
          (Scheme.Hom.appTop (schemeDef_189 k (ULift.{u, 0} (Fin m))) ≫
            Scheme.Hom.appTop (schemeDef_71 k m))) x := by
      simp
    rw [h2, h1]
    simp
  apply IsClosedImmersion.of_surjective_of_isAffine
  exact hsurj

instance h_step_16819 (k : Type u) [Field k] (m : ℕ) :
    IsClosedImmersion (schemeDef_71 k m) :=
  aux_lem_5484 k m

private theorem scheme_eq_lem_34 (X : Scheme.{u}) :
    Scheme.Hom.appTop (𝟙 X) = 𝟙 (X.presheaf.obj (Opposite.op ⊤)) := by
  simp [Scheme.Hom.appTop]

private theorem scheme_eq_lem_96 {X Y : Scheme.{u}} (e : X ≅ Y)
    (x : ↑(X.presheaf.obj (Opposite.op ⊤))) :
    CommRingCat.Hom.hom (Scheme.Hom.appTop e.hom)
        (CommRingCat.Hom.hom (Scheme.Hom.appTop e.inv) x) = x := by
  have h : Scheme.Hom.appTop e.inv ≫ Scheme.Hom.appTop e.hom =
      𝟙 (X.presheaf.obj (Opposite.op ⊤)) := by
    rw [← Scheme.Hom.comp_appTop, e.hom_inv_id, scheme_eq_lem_34]
  have h2 := congrArg (fun φ => CommRingCat.Hom.hom φ x) h
  simpa using h2

private theorem scheme_lem_86 (k : Type u) [Field k] :
    Nontrivial ↑((Spec (CommRingCat.of k)).presheaf.obj (Opposite.op ⊤)) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h3 := congrArg (fun z => CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of k)).hom z) h
  simp only [map_one, map_zero] at h3
  have h4 : (1 : k) = 0 := h3
  exact one_ne_zero h4

private def schemeMvpolyRingHomDef_3 (k : Type u) [Field k] (m : ℕ) :
    MvPolynomial (ULift.{u, 0} (Fin m)) k →+*
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin m))).presheaf.obj (Opposite.op ⊤)) :=
  RingHom.comp
    (CommRingCat.Hom.hom (Scheme.Hom.appTop
      (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).hom))
    (CommRingCat.Hom.hom (Scheme.ΓSpecIso
      (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv)

private theorem scheme_mvpoly_lem_3 (k : Type u) [Field k] (m : ℕ)
    (x : MvPolynomial (ULift.{u, 0} (Fin m)) k) :
    schemeMvpolyRingHomDef_3 k m x =
      CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).hom)
        (CommRingCat.Hom.hom (Scheme.ΓSpecIso
          (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv x) := rfl

private theorem scheme_mvpoly_lem (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    schemeMvpolyRingHomDef_3 k m (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  have hX : CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv)
        (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv (MvPolynomial.X i) := by
    exact AffineSpace.SpecIso_inv_appTop_coord ..
  rw [scheme_mvpoly_lem_3, ← hX]
  exact scheme_eq_lem_96 _ _

private theorem aux_surjective_lem_51 (k : Type u) [Field k] (m : ℕ) :
    Function.Surjective (schemeMvpolyRingHomDef_3 k m) := by
  intro x
  refine ⟨CommRingCat.Hom.hom (Scheme.ΓSpecIso
      (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).hom
      (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x), ?_⟩
  have hinv : CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv
      (CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).hom
        (CommRingCat.Hom.hom (Scheme.Hom.appTop
          (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x)) =
      CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x := by
    exact CommRingCat.inv_hom_apply ..
  rw [scheme_mvpoly_lem_3, hinv, scheme_eq_lem_96]

private theorem mvpoly_ideal_mem_lem_16 {σ : Type u} {A : Type u} [CommRing A]
    (p : MvPolynomial σ A) :
    p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈
      Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)) := by
  induction p using MvPolynomial.induction_on
  · rename_i a
    simp only [MvPolynomial.constantCoeff_C, sub_self]
    exact Ideal.zero_mem _
  · rename_i q r hq hr
    have aux_sym_1264 : q + r - MvPolynomial.C (MvPolynomial.constantCoeff (q + r)) =
        (q - MvPolynomial.C (MvPolynomial.constantCoeff q)) +
          (r - MvPolynomial.C (MvPolynomial.constantCoeff r)) := by
      simp only [map_add]
      ring
    rw [aux_sym_1264]
    exact Ideal.add_mem _ hq hr
  · rename_i q i hq
    have hmul : q * MvPolynomial.X i -
        MvPolynomial.C (MvPolynomial.constantCoeff (q * MvPolynomial.X i)) =
        q * MvPolynomial.X i := by
      simp
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

private theorem mvpoly_ideal_eq_lem_5 {σ : Type u} {K : Type u} [Field K] {T : Type u}
    [CommRing T] [Nontrivial T] (g : MvPolynomial σ K →+* T)
    (hg : ∀ i, g (MvPolynomial.X i) = 0) :
    RingHom.ker g = Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ K)) := by
  have h_step_26873 : Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ K)) ≤ RingHom.ker g := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simpa [RingHom.mem_ker] using hg i
  refine le_antisymm ?_ h_step_26873
  intro p hp
  have hsub := mvpoly_ideal_mem_lem_16 (σ := σ) (A := K) p
  have h1 : g (p - MvPolynomial.C (MvPolynomial.constantCoeff p)) = 0 :=
    RingHom.mem_ker.mp (h_step_26873 hsub)
  have hp0 : g p = 0 := RingHom.mem_ker.mp hp
  have h0 : g (MvPolynomial.C (MvPolynomial.constantCoeff p)) = 0 := by
    rw [map_sub, hp0, zero_sub, neg_eq_zero] at h1
    exact h1
  have hc : MvPolynomial.constantCoeff p = 0 := by
    have hinj : Function.Injective (g.comp (MvPolynomial.C : K →+* MvPolynomial σ K)) :=
      RingHom.injective _
    apply hinj
    simpa using h0
  have hpe : p = p - MvPolynomial.C (MvPolynomial.constantCoeff p) := by
    rw [hc, map_zero, sub_zero]
  rw [hpe]
  exact hsub

private theorem ideal_ring_hom_eq_lem {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] (ψ : A →+* B) (hsurj : Function.Surjective ψ) (g : B →+* C) (s : Set A)
    (h : RingHom.ker (g.comp ψ) = Ideal.span s) :
    RingHom.ker g = Ideal.span (ψ '' s) := by
  have h1 : Ideal.comap ψ (RingHom.ker g) = Ideal.span s := by
    rw [← h]
    ext x
    simp [RingHom.mem_ker, Ideal.mem_comap]
  have h2 : Ideal.map ψ (Ideal.comap ψ (RingHom.ker g)) = RingHom.ker g :=
    Ideal.map_comap_of_surjective ψ hsurj _
  rw [← h2, h1, Ideal.map_span]

private theorem scheme_ideal_lem (k : Type u) [Field k] (m : ℕ) :
    RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop (schemeDef_71 k m))) =
      Ideal.span (Set.range fun i : Fin m =>
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)) := by
  have := scheme_lem_86 k
  have hcomp : RingHom.ker
      ((CommRingCat.Hom.hom (Scheme.Hom.appTop (schemeDef_71 k m))).comp
        (schemeMvpolyRingHomDef_3 k m)) =
      Ideal.span (Set.range
        (MvPolynomial.X : ULift.{u, 0} (Fin m) → MvPolynomial (ULift.{u, 0} (Fin m)) k)) := by
    refine mvpoly_ideal_eq_lem_5 _ ?_
    intro i
    rw [RingHom.comp_apply, scheme_mvpoly_lem k m i]
    exact scheme_eq_zero_lem_3 k m i
  have main := ideal_ring_hom_eq_lem (schemeMvpolyRingHomDef_3 k m)
    (aux_surjective_lem_51 k m)
    (CommRingCat.Hom.hom (Scheme.Hom.appTop (schemeDef_71 k m))) _ hcomp
  rw [main]
  congr 1
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, rfl⟩ := hp
    exact ⟨j.down, (scheme_mvpoly_lem k m j).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨MvPolynomial.X (ULift.up.{u, 0} i), Set.mem_range_self _,
      scheme_mvpoly_lem k m (ULift.up.{u, 0} i)⟩

theorem scheme_finset_eq_lem_2 (k : Type u) [Field k] (m : ℕ) :
    Scheme.Hom.ker (schemeDef_71 k m) = schemeSheafIdealDef k m Finset.univ := by
  have : QuasiCompact (schemeDef_71 k m) := inferInstance
  have aux_sym_5181 : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app (schemeDef_71 k m) ⊤)) =
      Ideal.span (Set.range fun i : Fin m =>
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)) :=
    scheme_ideal_lem k m
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  rw [scheme_sheaf_of_finset_lem]
  simpa using aux_sym_5181

private theorem scheme_lem_6 {k : Type u} [Field k]
    {Y Z : Scheme.{u}} {n : Type u} (f : Y ⟶ Z) (g : Z ⟶ schemeDef_223 k n) (i : n) :
    schemeDef_93 (f ≫ g) i =
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) (schemeDef_93 g i) := by
  rw [scheme_eq_lem_77, scheme_eq_lem_77, Scheme.Hom.comp_appTop]
  rfl

@[simp]
theorem aux_eq_lem_10806 (k : Type u) [Field k] (n m : ℕ) :
    auxDef_13159 k n m ≫ schemeDef_57 k n m = 𝟙 (schemeDef_223 k (ULift.{u, 0} (Fin n))) := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, aux_lem_33539, aux_lem_6014, Category.id_comp]
  · rintro ⟨a⟩
    have h : schemeDef_93 (auxDef_13159 k n m ≫ schemeDef_57 k n m) (ULift.up.{u, 0} a) =
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) := by
      rw [scheme_lem_6, scheme_eq_lem_77 (schemeDef_57 k n m),
        scheme_lem_64, ← scheme_eq_lem_77, scheme_lem_91]
    rw [← scheme_eq_lem_77, h]
    simp

@[simp]
theorem eq_of_scheme_lem_355 (k : Type u) [Field k] (n m : ℕ) {Z : Scheme.{u}}
    (g : schemeDef_223 k (ULift.{u, 0} (Fin n)) ⟶ Z) :
    auxDef_13159 k n m ≫ schemeDef_57 k n m ≫ g = g := by
  rw [← Category.assoc, aux_eq_lem_10806, Category.id_comp]

@[simp]
theorem aux_eq_lem_3689 (k : Type u) [Field k] (n m : ℕ) :
    auxDef_4390 k n m ≫ schemeDef_135 k n m = 𝟙 (schemeDef_223 k (ULift.{u, 0} (Fin m))) := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, aux_lem_10547, aux_lem_19340, Category.id_comp]
  · rintro ⟨b⟩
    have h : schemeDef_93 (auxDef_4390 k n m ≫ schemeDef_135 k n m) (ULift.up.{u, 0} b) =
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b) := by
      rw [scheme_lem_6, scheme_eq_lem_77 (schemeDef_135 k n m),
        scheme_lem_99, ← scheme_eq_lem_77, scheme_lem_106]
    rw [← scheme_eq_lem_77, h]
    simp

@[simp]
theorem eq_of_scheme_lem_440 (k : Type u) [Field k] (n m : ℕ) {Z : Scheme.{u}}
    (g : schemeDef_223 k (ULift.{u, 0} (Fin m)) ⟶ Z) :
    auxDef_4390 k n m ≫ schemeDef_135 k n m ≫ g = g := by
  rw [← Category.assoc, aux_eq_lem_3689, Category.id_comp]

theorem aux_lem_21179 (k : Type u) [Field k] (n m : ℕ) :
    auxDef_13159 k n m ≫ schemeDef_135 k n m =
      schemeDef_189 k (ULift.{u, 0} (Fin n)) ≫ schemeDef_71 k m := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, aux_lem_10547, aux_lem_6014, Category.assoc,
      scheme_lem_93, Category.comp_id]
  · rintro ⟨b⟩
    have h : schemeDef_93 (auxDef_13159 k n m ≫ schemeDef_135 k n m) (ULift.up.{u, 0} b) = 0 := by
      rw [scheme_lem_6, scheme_eq_lem_77 (schemeDef_135 k n m),
        scheme_lem_99, ← scheme_eq_lem_77, aux_eq_zero_lem_2026]
    have h2 : schemeDef_93
        (schemeDef_189 k (ULift.{u, 0} (Fin n)) ≫ schemeDef_71 k m)
        (ULift.up.{u, 0} b) = 0 := by
      rw [scheme_lem_6, aux_eq_zero_lem_586, map_zero]
    rw [← scheme_eq_lem_77, ← scheme_eq_lem_77, h, h2]

theorem aux_lem_17375 (k : Type u) [Field k] (n m : ℕ) :
    auxDef_4390 k n m ≫ schemeDef_57 k n m =
      schemeDef_189 k (ULift.{u, 0} (Fin m)) ≫ schemeDef_71 k n := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, aux_lem_33539, aux_lem_19340, Category.assoc,
      scheme_lem_93, Category.comp_id]
  · rintro ⟨a⟩
    have h : schemeDef_93 (auxDef_4390 k n m ≫ schemeDef_57 k n m) (ULift.up.{u, 0} a) = 0 := by
      rw [scheme_lem_6, scheme_eq_lem_77 (schemeDef_57 k n m),
        scheme_lem_64, ← scheme_eq_lem_77, aux_eq_zero_lem_754]
    have h2 : schemeDef_93 (schemeDef_189 k (ULift.{u, 0} (Fin m)) ≫
        schemeDef_71 k n) (ULift.up.{u, 0} a) = 0 := by
      rw [scheme_lem_6, aux_eq_zero_lem_586]
      simp
    rw [← scheme_eq_lem_77, ← scheme_eq_lem_77, h, h2]

theorem scheme_comap_lem_3 (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k] (n m : ℕ) :
    Scheme.Hom.ker (auxDef_13159 k n m) =
      (Scheme.Hom.ker (schemeDef_71 k m)).comap (schemeDef_135 k n m) := by
  have hsmooth : AlgebraicGeometry.Smooth (schemeDef_135 k n m) := aux_lem_15921 aux_sym_4595 k n m
  have aux_sym_10493 : AlgebraicGeometry.Flat (schemeDef_135 k n m) := inferInstance
  have h_step_34892 : IsPullback (schemeDef_189 k (ULift.{u, 0} (Fin n)))
      (auxDef_13159 k n m ≫ schemeDef_57 k n m)
      (schemeDef_71 k m ≫ schemeDef_189 k (ULift.{u, 0} (Fin m)))
      (schemeDef_189 k (ULift.{u, 0} (Fin n))) := by
    rw [aux_eq_lem_10806, scheme_lem_93]
    exact IsPullback.id_vert _
  have hsq : IsPullback (schemeDef_189 k (ULift.{u, 0} (Fin n))) (auxDef_13159 k n m)
      (schemeDef_71 k m) (schemeDef_135 k n m) :=
    IsPullback.of_bot h_step_34892 (aux_lem_21179 k n m).symm
      (aux_lem_17983 k n m).flip
  have : QuasiCompact (schemeDef_71 k m) := inferInstance
  have : QuasiCompact (auxDef_13159 k n m) := of_scheme_lem_446 hsq
  exact comap_eq_of_scheme_lem_39 hsq

private theorem aux_lem_26042 (k : Type u) [Field k] (n m : ℕ) :
    IsPullback (schemeDef_189 k (ULift.{u, 0} (Fin m))) (auxDef_4390 k n m)
      (schemeDef_71 k n) (schemeDef_57 k n m) := by
  have h0 : IsPullback (𝟙 (schemeDef_223 k (ULift.{u, 0} (Fin m))))
      (schemeDef_189 k (ULift.{u, 0} (Fin m)))
      (schemeDef_189 k (ULift.{u, 0} (Fin m)))
      (𝟙 (Spec (CommRingCat.of k))) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have s : IsPullback (schemeDef_189 k (ULift.{u, 0} (Fin m)))
      (auxDef_4390 k n m ≫ schemeDef_135 k n m)
      (schemeDef_71 k n ≫ schemeDef_189 k (ULift.{u, 0} (Fin n)))
      (schemeDef_189 k (ULift.{u, 0} (Fin m))) := by
    rw [aux_eq_lem_3689, scheme_lem_93]
    exact h0.flip
  exact IsPullback.of_bot s (aux_lem_17375 k n m).symm
    (aux_lem_17983 k n m)

theorem scheme_comap_lem_10 (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k] (n m : ℕ) :
    Scheme.Hom.ker (auxDef_4390 k n m) =
      (Scheme.Hom.ker (schemeDef_71 k n)).comap (schemeDef_57 k n m) := by
  have hsmooth : AlgebraicGeometry.Smooth (schemeDef_57 k n m) := aux_lem_30778 aux_sym_4595 k n m
  have aux_sym_10493 : AlgebraicGeometry.Flat (schemeDef_57 k n m) := inferInstance
  have aux_sym_1386 : AlgebraicGeometry.QuasiCompact (schemeDef_71 k n) := inferInstance
  have aux_sym_5010 : AlgebraicGeometry.QuasiCompact (auxDef_4390 k n m) := inferInstance
  exact comap_eq_of_scheme_lem_39 (aux_lem_26042 k n m)

theorem aux_lem_11645 (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin n ⊕ Fin m)))
      (auxDef_13159 k n m) m := by
  have aux_sym_2720 : AlgebraicGeometry.Smooth (schemeDef_135 k n m) := aux_lem_15921 aux_sym_4595 k n m
  intro x
  refine ⟨⊤, ?_, (⊤ : (schemeDef_223 k (ULift.{u, 0} (Fin n ⊕ Fin m))).Opens).ι ≫
      schemeDef_135 k n m, ?_, ?_, ?_⟩
  · trivial
  · infer_instance
  · rw [Category.assoc, aux_lem_10547]
  · rw [comap_eq_of_scheme_sheaf_lem_196, scheme_comap_lem_3 aux_sym_4595, scheme_finset_eq_lem_2,
      Scheme.IdealSheafData.comap_comp]

theorem aux_lem_25223 (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin n ⊕ Fin m)))
      (auxDef_4390 k n m) n := by
  have hsmooth : AlgebraicGeometry.Smooth (schemeDef_57 k n m) := aux_lem_30778 aux_sym_4595 k n m
  intro x
  refine ⟨⊤, by simp, (⊤ : (schemeDef_223 k (ULift.{u, 0} (Fin n ⊕ Fin m))).Opens).ι ≫
      schemeDef_57 k n m, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, aux_lem_33539]
  · rw [comap_eq_of_scheme_sheaf_lem_196, scheme_comap_lem_10 aux_sym_4595 k n m, scheme_finset_eq_lem_2 k n]
    simp [Scheme.IdealSheafData.comap_comp]

end AuxNs6572

end
