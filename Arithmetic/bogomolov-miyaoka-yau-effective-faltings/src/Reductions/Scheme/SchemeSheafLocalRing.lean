import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeFinsetComap
import Reductions.Scheme.SchemeSheafFinset4
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafMvpoly
import Reductions.Scheme.SchemeSheafFinsetEq3
import Reductions.Scheme.SchemeMod7
import Reductions.Scheme.SchemeMod11
import Reductions.Scheme.SchemeSheaf4
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

abbrev schemeDef_255 (k : Type u) [Field k] (M : ℕ) : Scheme.{u} :=
  schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin 1))

def schemeDef_233 (k : Type u) [Field k] (M : ℕ) :
    ↑((schemeDef_255 k M).presheaf.obj (Opposite.op ⊤)) :=
  AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))

@[simp]
theorem scheme_lem_107 (k : Type u) [Field k] (M : ℕ) :
    schemeDef_233 k M =
      AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  rfl

theorem scheme_lem_18 (k : Type u) [Field k] (M : ℕ) (j : Fin 1) :
    schemeDef_233 k M =
      AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
  rw [Subsingleton.elim j (0 : Fin 1)]
  rfl

theorem scheme_eq_zero_lem_2 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (f : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (f ≫ auxDef_13159 k M 1))) (schemeDef_233 k M) = 0 := by
  have h1 := aux_eq_zero_lem_2026 k M 1 (0 : Fin 1)
  rw [scheme_eq_lem_77] at h1
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, scheme_lem_107, h1, map_zero]

def schemeDef_119 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    ↑((schemeDef_255 k M).presheaf.obj (Opposite.op ⊤)) :=
  (ConcreteCategory.hom (Scheme.Hom.appTop (schemeDef_57 k M 1))) G

def auxDef_5285 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (schemeDef_255 k M).Opens :=
  (schemeDef_255 k M).basicOpen (schemeDef_119 k M G)

private theorem scheme_lem_27 {X : Scheme.{u}}
    (f : ↑(X.presheaf.obj (Opposite.op ⊤))) :
    IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) := by
  have h1 : (↑(X.basicOpen f) : Scheme.{u}).basicOpen
        ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) =
      (X.basicOpen f).ι ⁻¹ᵁ X.basicOpen f := (Scheme.preimage_basicOpen ..).symm
  have h2 : (X.basicOpen f).ι ⁻¹ᵁ X.basicOpen f = ⊤ :=
    Opens.ext (Set.eq_univ_of_forall fun x => x.2)
  have hbo := h1.trans h2
  refine RingedSpace.isUnit_of_isUnit_germ
    ((↑(X.basicOpen f) : Scheme.{u}).toLocallyRingedSpace.toRingedSpace) ⊤ _ ?_
  intro x hx
  refine ((↑(X.basicOpen f) : Scheme.{u}).mem_basicOpen
    ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) x hx).mp ?_
  rw [hbo]
  exact Opens.mem_top _

theorem scheme_lem_20 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_5285 k M G).ι)) (schemeDef_119 k M G)) :=
  scheme_lem_27 (schemeDef_119 k M G)

def schemeDef_114 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (↑((↑(auxDef_5285 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)))ˣ :=
  (scheme_lem_20 k M G).unit

@[simp]
theorem scheme_lem_25 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (schemeDef_114 k M G).val =
      (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_5285 k M G).ι)) (schemeDef_119 k M G) :=
  IsUnit.unit_spec _

private theorem scheme_lem_35 (k : Type u) [Field k] (M : ℕ) {T : Scheme.{u}}
    (t : T ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (j : Fin M) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (t ≫ schemeDef_57 k M 1)))
        (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨j⟩ : ULift.{u, 0} (Fin M))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop t))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, scheme_lem_64]

private theorem scheme_eq_lem_37 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(auxDef_5285 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    ∃ f : (↑(auxDef_5285 k M G) : Scheme.{u}) ⟶ schemeDef_255 k M,
      f ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          (auxDef_5285 k M G).ι ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
      (∀ a : Fin M,
          schemeDef_93 f ⟨Sum.inl a⟩ = schemeDef_93 (auxDef_5285 k M G).ι ⟨Sum.inl a⟩) ∧
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) (schemeDef_233 k M) = s ∧
      f ≫ schemeDef_57 k M 1 = (auxDef_5285 k M G).ι ≫ schemeDef_57 k M 1 := by
  obtain ⟨f, aux_sym_3171, h_step_40667⟩ :
      ∃ f : (↑(auxDef_5285 k M G) : Scheme.{u}) ⟶ schemeDef_255 k M,
        f ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
            (auxDef_5285 k M G).ι ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
          ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
            (ConcreteCategory.hom (Scheme.Hom.appTop f))
                (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
              Sum.elim
                (fun a : Fin M =>
                  schemeDef_93 (auxDef_5285 k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
                (fun _ : Fin 1 => s) i.down := by
    refine ⟨AffineSpace.homOfVector
        ((auxDef_5285 k M G).ι ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
        (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
          Sum.elim
            (fun a : Fin M =>
              schemeDef_93 (auxDef_5285 k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
            (fun _ : Fin 1 => s) i.down), ?_, ?_⟩
    · apply AffineSpace.homOfVector_over
    · intro i
      rw [AffineSpace.homOfVector_appTop_coord]
  refine ⟨f, aux_sym_3171, ?_, ?_, ?_⟩
  · intro a
    exact (scheme_eq_lem_77 f (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
      (h_step_40667 (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
  · exact h_step_40667 (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))
  · refine AffineSpace.hom_ext ?_ ?_
    · have h1 : (f ≫ schemeDef_57 k M 1) ≫ schemeDef_189 k (ULift.{u, 0} (Fin M)) =
          ((auxDef_5285 k M G).ι ≫ schemeDef_57 k M 1) ≫
            schemeDef_189 k (ULift.{u, 0} (Fin M)) := by
        rw [Category.assoc, Category.assoc, aux_lem_33539, aux_sym_3171]
      exact h1
    · intro i
      obtain ⟨j⟩ := i
      exact (scheme_lem_35 k M f j).trans
        ((h_step_40667 (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
          ((scheme_eq_lem_77 (auxDef_5285 k M G).ι
              (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
            (scheme_lem_35 k M (auxDef_5285 k M G).ι j).symm))

def schemeDef_257 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(auxDef_5285 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (↑(auxDef_5285 k M G) : Scheme.{u}) ⟶ schemeDef_255 k M :=
  (scheme_eq_lem_37 k M G s).choose

theorem of_scheme_lem_142 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(auxDef_5285 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    schemeDef_257 k M G s ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      (auxDef_5285 k M G).ι ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (scheme_eq_lem_37 k M G s).choose_spec.1

theorem of_scheme_lem_256 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(auxDef_5285 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) (a : Fin M) :
    schemeDef_93 (schemeDef_257 k M G s) ⟨Sum.inl a⟩ =
      schemeDef_93 (auxDef_5285 k M G).ι ⟨Sum.inl a⟩ :=
  (scheme_eq_lem_37 k M G s).choose_spec.2.1 a

theorem scheme_eq_lem_70 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(auxDef_5285 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (schemeDef_257 k M G s))) (schemeDef_233 k M) = s :=
  (scheme_eq_lem_37 k M G s).choose_spec.2.2.1

@[simp]
theorem eq_of_scheme_lem_352 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(auxDef_5285 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    schemeDef_257 k M G s ≫ schemeDef_57 k M 1 = (auxDef_5285 k M G).ι ≫ schemeDef_57 k M 1 :=
  (scheme_eq_lem_37 k M G s).choose_spec.2.2.2

@[simp]
theorem eq_of_scheme_lem_323 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(auxDef_5285 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) {Z : Scheme.{u}}
    (g : schemeDef_223 k (ULift.{u, 0} (Fin M)) ⟶ Z) :
    schemeDef_257 k M G s ≫ schemeDef_57 k M 1 ≫ g = (auxDef_5285 k M G).ι ≫ schemeDef_57 k M 1 ≫ g := by
  rw [← Category.assoc, eq_of_scheme_lem_352, Category.assoc]

private theorem aux_iff_lem_711 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (y : ↥(schemeDef_255 k M)) :
    y ∈ auxDef_5285 k M G ↔
      (schemeDef_57 k M 1).base y ∈ (schemeDef_223 k (ULift.{u, 0} (Fin M))).basicOpen G :=
  Iff.symm (iff_of_eq (congrArg (fun U : (schemeDef_255 k M).Opens => y ∈ U)
    (Scheme.preimage_basicOpen (schemeDef_57 k M 1) G)))

private theorem scheme_eq_lem_86 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(auxDef_5285 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    ∃ g : (↑(auxDef_5285 k M G) : Scheme.{u}) ⟶ (↑(auxDef_5285 k M G) : Scheme.{u}),
      g ≫ (auxDef_5285 k M G).ι = schemeDef_257 k M G s := by
  have hrange : Set.range (schemeDef_257 k M G s).base ⊆
      Set.range (auxDef_5285 k M G).ι.base := by
    rintro _ ⟨x, rfl⟩
    have h1 : (schemeDef_57 k M 1).base ((schemeDef_257 k M G s).base x) =
        (schemeDef_57 k M 1).base ((auxDef_5285 k M G).ι.base x) :=
      congrArg (fun f : (↑(auxDef_5285 k M G) : Scheme.{u}) ⟶
          schemeDef_223 k (ULift.{u, 0} (Fin M)) => f.base x)
        (eq_of_scheme_lem_352 k M G s)
    have hx : (auxDef_5285 k M G).ι.base x ∈ auxDef_5285 k M G := by
      have h0 : (auxDef_5285 k M G).ι.base x ∈ Set.range (auxDef_5285 k M G).ι.base :=
        Set.mem_range_self x
      rw [Scheme.Opens.range_ι] at h0
      exact h0
    have h2 := (aux_iff_lem_711 k M G ((auxDef_5285 k M G).ι.base x)).1 hx
    rw [Scheme.Opens.range_ι]
    refine (aux_iff_lem_711 k M G ((schemeDef_257 k M G s).base x)).2 ?_
    rw [h1]
    exact h2
  exact ⟨IsOpenImmersion.lift (auxDef_5285 k M G).ι (schemeDef_257 k M G s) hrange,
    IsOpenImmersion.lift_fac (auxDef_5285 k M G).ι (schemeDef_257 k M G s) hrange⟩

def auxDef_5804 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(auxDef_5285 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (↑(auxDef_5285 k M G) : Scheme.{u}) ⟶ (↑(auxDef_5285 k M G) : Scheme.{u}) :=
  (scheme_eq_lem_86 k M G s).choose

@[simp]
theorem eq_of_scheme_lem_369 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(auxDef_5285 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    auxDef_5804 k M G s ≫ (auxDef_5285 k M G).ι = schemeDef_257 k M G s :=
  (scheme_eq_lem_86 k M G s).choose_spec

@[simp]
theorem eq_of_scheme_lem_445 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(auxDef_5285 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) {Z : Scheme.{u}}
    (g : schemeDef_255 k M ⟶ Z) :
    auxDef_5804 k M G s ≫ (auxDef_5285 k M G).ι ≫ g = schemeDef_257 k M G s ≫ g := by
  rw [← Category.assoc, eq_of_scheme_lem_369]

private theorem scheme_surjective_lem {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffine Y] [IsClosedImmersion f] :
    Function.Surjective (ConcreteCategory.hom (Scheme.Hom.appTop f)) :=
  (IsClosedImmersion.isAffine_surjective_of_isAffine ..).2

private theorem scheme_eq_lem_54 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ∃ G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)),
      (ConcreteCategory.hom (Scheme.Hom.appTop ρ)) G = F :=
  scheme_surjective_lem ρ F

def schemeDef_238 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)) :=
  (scheme_eq_lem_54 k M ρ F).choose

@[simp]
theorem scheme_eq_lem_44 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop ρ)) (schemeDef_238 k M ρ F) = F :=
  (scheme_eq_lem_54 k M ρ F).choose_spec

abbrev schemeDef_21 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] :
    A ⟶ schemeDef_255 k M :=
  ρ ≫ auxDef_13159 k M 1

private theorem scheme_eq_lem_58 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    schemeDef_119 k M G = (ConcreteCategory.hom (Scheme.Hom.appTop (schemeDef_57 k M 1))) G :=
  rfl

private theorem scheme_lem_90 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(auxDef_5285 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (schemeDef_257 k M G s))) (schemeDef_119 k M G) =
      (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_5285 k M G).ι)) (schemeDef_119 k M G) := by
  rw [scheme_eq_lem_58, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, eq_of_scheme_lem_352]

private theorem scheme_lem_75 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(auxDef_5285 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_5804 k M G s))) ((schemeDef_114 k M G).val) =
      (schemeDef_114 k M G).val := by
  rw [scheme_lem_25, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, eq_of_scheme_lem_369,
    scheme_lem_90]

private theorem scheme_lem_22 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(auxDef_5285 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_5804 k M G s))) (((schemeDef_114 k M G)⁻¹).val) =
      ((schemeDef_114 k M G)⁻¹).val := by
  have h1 : (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_5804 k M G s)))
      (((schemeDef_114 k M G)⁻¹).val) * (schemeDef_114 k M G).val = 1 := by
    rw [← scheme_lem_75 k M G s, ← map_mul, Units.inv_mul, map_one]
  exact (Units.inv_eq_of_mul_eq_one_left h1).symm

private theorem eq_of_scheme_lem_294 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s t : ↑((↑(auxDef_5285 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)))
    (ht : (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_5804 k M G s))) t =
      (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_5285 k M G).ι)) (schemeDef_233 k M)) :
    auxDef_5804 k M G s ≫ auxDef_5804 k M G t = 𝟙 _ := by
  rw [← cancel_mono (auxDef_5285 k M G).ι, Category.assoc, eq_of_scheme_lem_369, Category.id_comp]
  refine AffineSpace.hom_ext ?_ ?_
  · have h1 : (auxDef_5804 k M G s ≫ schemeDef_257 k M G t) ≫
        schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        (auxDef_5285 k M G).ι ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
      rw [Category.assoc, of_scheme_lem_142, ← Category.assoc, eq_of_scheme_lem_369,
        of_scheme_lem_142]
    exact h1
  · intro i
    obtain ⟨j⟩ := i
    cases j with
    | inl a =>
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        ← scheme_eq_lem_77 (schemeDef_257 k M G t)
          (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        of_scheme_lem_256,
        scheme_eq_lem_77 (auxDef_5285 k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, eq_of_scheme_lem_369,
        ← scheme_eq_lem_77 (schemeDef_257 k M G s)
          (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        of_scheme_lem_256,
        scheme_eq_lem_77 (auxDef_5285 k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))]
    | inr b =>
      rw [← scheme_lem_18 k M b, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        scheme_eq_lem_70, ht]

private theorem scheme_lem_47 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsIso (auxDef_5804 k M G
      ((ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_5285 k M G).ι)) (schemeDef_233 k M) +
        ((schemeDef_114 k M G)⁻¹).val)) := by
  refine ⟨⟨auxDef_5804 k M G
      ((ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_5285 k M G).ι)) (schemeDef_233 k M) -
        ((schemeDef_114 k M G)⁻¹).val), ?_, ?_⟩⟩
  · apply eq_of_scheme_lem_294
    rw [map_sub, scheme_lem_22, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, eq_of_scheme_lem_369, scheme_eq_lem_70]
    ring
  · apply eq_of_scheme_lem_294
    rw [map_add, scheme_lem_22, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, eq_of_scheme_lem_369, scheme_eq_lem_70]
    ring

private theorem scheme_eq_lem_47 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (V : A.Opens)
    (hV : V = (Opens.map (ρ ≫ auxDef_13159 k M 1).base).obj (auxDef_5285 k M G)) :
    ∃ e : (↑V : Scheme.{u}) ⟶ (↑(auxDef_5285 k M G) : Scheme.{u}),
      IsClosedImmersion e ∧
      e ≫ (auxDef_5285 k M G).ι ≫ schemeDef_57 k M 1 = V.ι ≫ ρ ∧
      (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (auxDef_5285 k M G).ι)))
          (schemeDef_233 k M * schemeDef_119 k M G) = 1 := by
  subst hV
  have hci : IsClosedImmersion ((ρ ≫ auxDef_13159 k M 1) ∣_ auxDef_5285 k M G) := by
    have aux_sym_8282 : IsClosedImmersion (ρ ≫ auxDef_13159 k M 1) := inferInstance
    infer_instance
  have hiso := scheme_lem_47 k M G
  refine ⟨((ρ ≫ auxDef_13159 k M 1) ∣_ auxDef_5285 k M G) ≫
      auxDef_5804 k M G ((ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_5285 k M G).ι))
        (schemeDef_233 k M) + ((schemeDef_114 k M G)⁻¹).val), ?_, ?_, ?_⟩
  · exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ _).mpr hci
  · rw [Category.assoc, eq_of_scheme_lem_445, eq_of_scheme_lem_352, ← Category.assoc,
      morphismRestrict_ι, Category.assoc, Category.assoc, aux_eq_lem_10806,
      Category.comp_id]
  · have h0 : (ConcreteCategory.hom (Scheme.Hom.appTop
        ((ρ ≫ auxDef_13159 k M 1) ∣_ auxDef_5285 k M G)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_5285 k M G).ι)) (schemeDef_233 k M)) = 0 := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, morphismRestrict_ι,
        ← Category.assoc]
      exact scheme_eq_zero_lem_2 k M _
    rw [Category.assoc, eq_of_scheme_lem_369, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_mul,
      scheme_eq_lem_70, scheme_lem_90, ← scheme_lem_25, map_mul,
      map_add, h0, zero_add, ← map_mul, Units.inv_mul, map_one]

private theorem scheme_eq_lem_20 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ∃ e : (↑(A.basicOpen F) : Scheme.{u}) ⟶
        (↑(auxDef_5285 k M (schemeDef_238 k M ρ F)) : Scheme.{u}),
      IsClosedImmersion e ∧
      e ≫ (auxDef_5285 k M (schemeDef_238 k M ρ F)).ι ≫ schemeDef_57 k M 1 = (A.basicOpen F).ι ≫ ρ ∧
      (ConcreteCategory.hom
          (Scheme.Hom.appTop (e ≫ (auxDef_5285 k M (schemeDef_238 k M ρ F)).ι)))
          (schemeDef_233 k M * schemeDef_119 k M (schemeDef_238 k M ρ F)) = 1 := by
  refine scheme_eq_lem_47 k M ρ (schemeDef_238 k M ρ F) (A.basicOpen F) ?_
  have hF : (ConcreteCategory.hom (Scheme.Hom.appTop (ρ ≫ auxDef_13159 k M 1)))
      (schemeDef_119 k M (schemeDef_238 k M ρ F)) = F := by
    rw [scheme_eq_lem_58, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      aux_eq_lem_10806, Category.comp_id, scheme_eq_lem_44]
  exact (congrArg (fun r : ↑(A.presheaf.obj (Opposite.op ⊤)) => A.basicOpen r) hF).symm.trans
    (Scheme.preimage_basicOpen (ρ ≫ auxDef_13159 k M 1)
      (schemeDef_119 k M (schemeDef_238 k M ρ F))).symm

def schemeDef_200 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (↑(A.basicOpen F) : Scheme.{u}) ⟶ (↑(auxDef_5285 k M (schemeDef_238 k M ρ F)) : Scheme.{u}) :=
  (scheme_eq_lem_20 k M ρ F).choose

theorem of_scheme_lem_195 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (schemeDef_200 k M ρ F) :=
  (scheme_eq_lem_20 k M ρ F).choose_spec.1

instance h_step_7216 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (schemeDef_200 k M ρ F) :=
  of_scheme_lem_195 k M ρ F

theorem of_scheme_lem_105 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    schemeDef_200 k M ρ F ≫ (auxDef_5285 k M (schemeDef_238 k M ρ F)).ι ≫ schemeDef_57 k M 1 =
      (A.basicOpen F).ι ≫ ρ :=
  (scheme_eq_lem_20 k M ρ F).choose_spec.2.1

def schemeDef_240 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (↑(A.basicOpen F) : Scheme.{u}) ⟶ schemeDef_255 k M :=
  schemeDef_200 k M ρ F ≫ (auxDef_5285 k M (schemeDef_238 k M ρ F)).ι

theorem scheme_eq_lem_50 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (schemeDef_240 k M ρ F)))
        (schemeDef_233 k M * schemeDef_119 k M (schemeDef_238 k M ρ F)) = 1 :=
  (scheme_eq_lem_20 k M ρ F).choose_spec.2.2

private theorem of_local_ring_ring_hom_lem_2 {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing S] (φ : R →+* S) (a b : R) (h : ¬ IsUnit (φ (a * b - 1))) : IsUnit (φ b) := by
  rw [map_sub, map_mul, map_one] at h
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (φ a * φ b) with h1 | h1
  · exact isUnit_of_mul_isUnit_right h1
  · refine absurd ?_ h
    have h2 := h1.neg
    rwa [neg_sub] at h2

private theorem of_ring_hom_lem_56 {R S : Type u} [CommRing R] [CommRing S]
    [Nontrivial S] (φ : R →+* S) (h : IsUnit (φ (0 : R))) : False := by
  rw [map_zero] at h
  exact not_isUnit_zero h

private theorem aux_lem_16718 {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (g : Y → X) (hg : Topology.IsInducing g) (S : Set X) (C : Set Y)
    (hSC : S = g '' C) (hC : IsClosed C) (W : Set X) (hW : IsClosed W) (h1 : S ⊆ W)
    (h2 : W ⊆ Set.range g) :
    IsClosed S := by
  obtain ⟨D, hD, h_step_7549⟩ := hg.isClosed_iff.1 hC
  have h_step_5657 : g '' C = D ∩ Set.range g := by
    rw [← h_step_7549, Set.image_preimage_eq_inter_range]
  have h_step_12015 : S = D ∩ W := by
    refine Set.Subset.antisymm (Set.subset_inter ?_ h1) ?_
    · rw [hSC, h_step_5657]
      exact fun x hx => hx.1
    · intro x hx
      rw [hSC, h_step_5657]
      exact ⟨hx.1, h2 hx.2⟩
  rw [h_step_12015]
  exact hD.inter hW

theorem of_scheme_lem_59 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (schemeDef_240 k M ρ F) := by
  have hpre : IsPreimmersion (schemeDef_240 k M ρ F) := by
    show IsPreimmersion (schemeDef_200 k M ρ F ≫ (auxDef_5285 k M (schemeDef_238 k M ρ F)).ι)
    infer_instance
  have h0 : (ConcreteCategory.hom (Scheme.Hom.appTop (schemeDef_240 k M ρ F)))
      (schemeDef_233 k M * schemeDef_119 k M (schemeDef_238 k M ρ F) - 1) = 0 := by
    rw [map_sub, map_one, scheme_eq_lem_50, sub_self]
  have hind : Topology.IsInducing (auxDef_5285 k M (schemeDef_238 k M ρ F)).ι.base :=
    (auxDef_5285 k M (schemeDef_238 k M ρ F)).ι.isOpenEmbedding.toIsEmbedding.toIsInducing
  have hC : IsClosed (Set.range (schemeDef_200 k M ρ F).base) :=
    (Scheme.Hom.isClosedEmbedding (schemeDef_200 k M ρ F)).isClosed_range
  have heq : Set.range (schemeDef_240 k M ρ F).base =
      (auxDef_5285 k M (schemeDef_238 k M ρ F)).ι.base '' Set.range (schemeDef_200 k M ρ F).base := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(schemeDef_200 k M ρ F).base y, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, rfl⟩
  have hW : IsClosed ((((schemeDef_255 k M).basicOpen
      (schemeDef_233 k M * schemeDef_119 k M (schemeDef_238 k M ρ F) - 1) : (schemeDef_255 k M).Opens) :
        Set ↥(schemeDef_255 k M))ᶜ) :=
    ((schemeDef_255 k M).basicOpen
      (schemeDef_233 k M * schemeDef_119 k M (schemeDef_238 k M ρ F) - 1)).isOpen.isClosed_compl
  have h1 : Set.range (schemeDef_240 k M ρ F).base ⊆
      ((((schemeDef_255 k M).basicOpen
        (schemeDef_233 k M * schemeDef_119 k M (schemeDef_238 k M ρ F) - 1) : (schemeDef_255 k M).Opens) :
          Set ↥(schemeDef_255 k M))ᶜ) := by
    rintro z ⟨y, rfl⟩
    intro hz
    have hz' : y ∈ (schemeDef_240 k M ρ F) ⁻¹ᵁ ((schemeDef_255 k M).basicOpen
        (schemeDef_233 k M * schemeDef_119 k M (schemeDef_238 k M ρ F) - 1)) := hz
    rw [Scheme.preimage_basicOpen] at hz'
    have hy : y ∈ (↑(A.basicOpen F) : Scheme.{u}).basicOpen
        ((ConcreteCategory.hom (Scheme.Hom.appTop (schemeDef_240 k M ρ F)))
          (schemeDef_233 k M * schemeDef_119 k M (schemeDef_238 k M ρ F) - 1)) := hz'
    rw [h0] at hy
    exact of_ring_hom_lem_56 _
      (((↑(A.basicOpen F) : Scheme.{u}).mem_basicOpen _ y (Opens.mem_top y)).mp hy)
  have h2 : ((((schemeDef_255 k M).basicOpen
      (schemeDef_233 k M * schemeDef_119 k M (schemeDef_238 k M ρ F) - 1) : (schemeDef_255 k M).Opens) :
        Set ↥(schemeDef_255 k M))ᶜ) ⊆ Set.range (auxDef_5285 k M (schemeDef_238 k M ρ F)).ι.base := by
    intro x hx
    have hx' : x ∉ (schemeDef_255 k M).basicOpen
        (schemeDef_233 k M * schemeDef_119 k M (schemeDef_238 k M ρ F) - 1) := hx
    rw [(schemeDef_255 k M).mem_basicOpen _ x (Opens.mem_top x)] at hx'
    have hmem : x ∈ (schemeDef_255 k M).basicOpen (schemeDef_119 k M (schemeDef_238 k M ρ F)) := by
      rw [(schemeDef_255 k M).mem_basicOpen _ x (Opens.mem_top x)]
      exact of_local_ring_ring_hom_lem_2 _ (schemeDef_233 k M)
        (schemeDef_119 k M (schemeDef_238 k M ρ F)) hx'
    rw [Scheme.Opens.range_ι]
    exact hmem
  apply IsClosedImmersion.of_isPreimmersion
  exact aux_lem_16718 _ hind _ _ heq hC _ hW h1 h2

instance h_step_46793 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (schemeDef_240 k M ρ F) :=
  of_scheme_lem_59 k M ρ F

theorem of_scheme_lem_197 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) (p : A ⟶ Spec (CommRingCat.of k))
    (hp : ρ ≫ schemeDef_189 k (ULift.{u, 0} (Fin M)) = p) :
    schemeDef_240 k M ρ F ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      (A.basicOpen F).ι ≫ p := by
  have h1 := of_scheme_lem_105 k M ρ F
  have h2 : schemeDef_200 k M ρ F ≫ (auxDef_5285 k M (schemeDef_238 k M ρ F)).ι ≫ schemeDef_57 k M 1 ≫
        schemeDef_189 k (ULift.{u, 0} (Fin M)) =
      (A.basicOpen F).ι ≫ ρ ≫ schemeDef_189 k (ULift.{u, 0} (Fin M)) := by
    rw [← Category.assoc ((auxDef_5285 k M (schemeDef_238 k M ρ F)).ι) (schemeDef_57 k M 1),
      ← Category.assoc (schemeDef_200 k M ρ F), h1, Category.assoc]
  show (schemeDef_200 k M ρ F ≫ (auxDef_5285 k M (schemeDef_238 k M ρ F)).ι) ≫
      schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) = (A.basicOpen F).ι ≫ p
  rw [Category.assoc, ← aux_lem_33539 k M 1, h2, hp]

private theorem of_scheme_lem_95 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (s : Y ⟶ Spec (CommRingCat.of k)) (O : Y.Opens) (g : X ⟶ (↑O : Scheme.{u})) {c : ℕ}
    (hcg : IsClosedImmersion g) (h_step_17133 : IsClosedImmersion (g ≫ O.ι))
    (h : AuxNs2902 (O.ι ≫ s) g c) :
    AuxNs2902 s (g ≫ O.ι) c := by
  have := hcg
  have := h_step_17133
  rw [finset_comap_iff_of_scheme_lem]
  intro x
  obtain ⟨U, hxU, q, hq, hqs, h_step_30888⟩ := (finset_comap_iff_of_scheme_lem (O.ι ≫ s) g c).1 h x
  obtain ⟨W, ψ, h_step_55818, hψ, hmem⟩ :
      ∃ (W : Y.Opens) (ψ : (↑W : Scheme.{u}) ⟶ (↑U : Scheme.{u})),
        IsIso ψ ∧ ψ ≫ (U.ι ≫ O.ι) = W.ι ∧ (g ≫ O.ι).base x ∈ W := by
    have hrange : Set.range (U.ι ≫ O.ι).base =
        Set.range (Scheme.Hom.opensRange (U.ι ≫ O.ι)).ι.base := by
      rw [Scheme.Opens.range_ι]
      rfl
    refine ⟨Scheme.Hom.opensRange (U.ι ≫ O.ι),
      (IsOpenImmersion.isoOfRangeEq (U.ι ≫ O.ι)
        (Scheme.Hom.opensRange (U.ι ≫ O.ι)).ι hrange).inv, inferInstance,
      IsOpenImmersion.isoOfRangeEq_inv_fac _ _ hrange, ?_⟩
    have hxr : g.base x ∈ Set.range U.ι.base := by
      rw [Scheme.Opens.range_ι]
      exact hxU
    obtain ⟨y, hy⟩ := hxr
    exact ⟨y, congrArg (⇑O.ι) hy⟩
  have := h_step_55818
  refine ⟨W, hmem, ψ ≫ q, ?_, ?_, ?_⟩
  · have : Smooth q := hq
    infer_instance
  · rw [Category.assoc, hqs, ← hψ]
    simp only [Category.assoc]
  · rw [comap_eq_of_scheme_sheaf_lem_196] at h_step_30888
    rw [comap_eq_of_scheme_sheaf_lem_196, ← hψ, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp, comap_eq_of_scheme_lem_22 g O.ι, h_step_30888,
      Scheme.IdealSheafData.comap_comp]

private noncomputable def schemeDef_232 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    ↑((↑(auxDef_5285 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)) :=
  (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_5285 k M G).ι)) (schemeDef_233 k M) +
    ((schemeDef_114 k M G)⁻¹).val

private theorem scheme_lem_19 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    schemeDef_232 k M G =
      (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_5285 k M G).ι)) (schemeDef_233 k M) +
        ((schemeDef_114 k M G)⁻¹).val :=
  rfl

private theorem aux_lem_28260 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsIso (auxDef_5804 k M G (schemeDef_232 k M G)) :=
  scheme_lem_47 k M G

private theorem of_scheme_lem_101 (aux_sym_4595 : auxDef_9415.{u}) (k : Type u)
    [Field k] (M c : ℕ) {A : Scheme.{u}} (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M)))
    [IsClosedImmersion ρ]
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (V : A.Opens)
    (hV : V = (Opens.map (ρ ≫ auxDef_13159 k M 1).base).obj (auxDef_5285 k M G))
    (e : (↑V : Scheme.{u}) ⟶ (↑(auxDef_5285 k M G) : Scheme.{u}))
    (hce : IsClosedImmersion e)
    (h_step_16152 : IsClosedImmersion (e ≫ (auxDef_5285 k M G).ι))
    (h_step_23906 : e ≫ (auxDef_5285 k M G).ι ≫ schemeDef_57 k M 1 = V.ι ≫ ρ)
    (hrel : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (auxDef_5285 k M G).ι)))
      (schemeDef_233 k M * schemeDef_119 k M G) = 1)
    (h : AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin M))) ρ c) :
    AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (e ≫ (auxDef_5285 k M G).ι) (c + 1) := by
  subst hV
  have := hce
  have : IsIso (auxDef_5804 k M G (schemeDef_232 k M G)) := aux_lem_28260 k M G
  have hE : ((ρ ≫ auxDef_13159 k M 1) ∣_ auxDef_5285 k M G) ≫
      (asIso (auxDef_5804 k M G (schemeDef_232 k M G))).hom = e := by
    show ((ρ ≫ auxDef_13159 k M 1) ∣_ auxDef_5285 k M G) ≫ auxDef_5804 k M G (schemeDef_232 k M G) = e
    rw [← cancel_mono (auxDef_5285 k M G).ι, Category.assoc, eq_of_scheme_lem_369]
    have h_step_33749 : (e ≫ (auxDef_5285 k M G).ι) ≫
          schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        (((ρ ≫ auxDef_13159 k M 1) ∣_ auxDef_5285 k M G) ≫
            schemeDef_257 k M G (schemeDef_232 k M G)) ≫
          schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
      rw [Category.assoc, Category.assoc, of_scheme_lem_142,
        ← Category.assoc ((ρ ≫ auxDef_13159 k M 1) ∣_ auxDef_5285 k M G), morphismRestrict_ι,
        ← aux_lem_33539 k M 1, ← Category.assoc (auxDef_5285 k M G).ι, ← Category.assoc e, h_step_23906]
      simp only [Category.assoc]
      rw [eq_of_scheme_lem_355]
    refine AffineSpace.hom_ext ?_ ?_
    · exact h_step_33749.symm
    · intro i
      obtain ⟨j⟩ := i
      cases j with
      | inl a =>
        have hl : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (auxDef_5285 k M G).ι)))
              (AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              (e ≫ (auxDef_5285 k M G).ι ≫ schemeDef_57 k M 1)))
              (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨a⟩ : ULift.{u, 0} (Fin M))) := by
          rw [← scheme_lem_64 k M 1 a, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, Category.assoc]
        have hr : (ConcreteCategory.hom (Scheme.Hom.appTop
              (((ρ ≫ auxDef_13159 k M 1) ∣_ auxDef_5285 k M G) ≫
                schemeDef_257 k M G (schemeDef_232 k M G))))
              (AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              (e ≫ (auxDef_5285 k M G).ι ≫ schemeDef_57 k M 1)))
              (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨a⟩ : ULift.{u, 0} (Fin M))) := by
          rw [h_step_23906, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            ← scheme_eq_lem_77 (schemeDef_257 k M G (schemeDef_232 k M G))
              (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
            of_scheme_lem_256, scheme_eq_lem_77, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, morphismRestrict_ι, ← Category.assoc,
            Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            ← scheme_eq_lem_77 (auxDef_13159 k M 1)
              (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
            scheme_lem_91]
        exact hr.trans hl.symm
      | inr b =>
        have hu : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (auxDef_5285 k M G).ι)))
              (schemeDef_233 k M) *
            (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (auxDef_5285 k M G).ι)))
              (schemeDef_119 k M G) = 1 := by
          rw [← map_mul]
          exact hrel
        have hX : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (auxDef_5285 k M G).ι)))
              (schemeDef_119 k M G) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ auxDef_13159 k M 1) ∣_ auxDef_5285 k M G))) ((schemeDef_114 k M G).val) := by
          rw [scheme_lem_25, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            morphismRestrict_ι, scheme_eq_lem_58, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            Category.assoc, Category.assoc, Category.assoc, aux_eq_lem_10806,
            Category.comp_id, h_step_23906]
        have hw : (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ auxDef_13159 k M 1) ∣_ auxDef_5285 k M G))) (((schemeDef_114 k M G)⁻¹).val) *
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ auxDef_13159 k M 1) ∣_ auxDef_5285 k M G))) ((schemeDef_114 k M G).val) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        have h_step_33053 : (ConcreteCategory.hom (Scheme.Hom.appTop
              (((ρ ≫ auxDef_13159 k M 1) ∣_ auxDef_5285 k M G) ≫
                schemeDef_257 k M G (schemeDef_232 k M G)))) (schemeDef_233 k M) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ auxDef_13159 k M 1) ∣_ auxDef_5285 k M G))) (((schemeDef_114 k M G)⁻¹).val) := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, scheme_eq_lem_70,
            scheme_lem_19, map_add, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            morphismRestrict_ι, ← Category.assoc, scheme_eq_zero_lem_2, zero_add]
        rw [hX] at hu
        rw [← scheme_lem_18 k M b, h_step_33053]
        exact (inv_unique ((mul_comm _ _).trans hu) ((mul_comm _ _).trans hw)).symm
  have H1 : AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (ρ ≫ auxDef_13159 k M 1) (c + 1) := AuxNs2902.of_scheme_lem_33 aux_sym_4595 k ρ 1 h
  have H2 := H1.of_scheme_lem_265 (auxDef_5285 k M G)
  have hres : Scheme.Hom.resLE (ρ ≫ auxDef_13159 k M 1) (auxDef_5285 k M G)
      ((Opens.map (ρ ≫ auxDef_13159 k M 1).base).obj (auxDef_5285 k M G)) le_rfl =
      ((ρ ≫ auxDef_13159 k M 1) ∣_ auxDef_5285 k M G) := by
    rw [← cancel_mono (auxDef_5285 k M G).ι, Scheme.Hom.resLE_comp_ι, morphismRestrict_ι]
  rw [hres] at H2
  have hφ : (asIso (auxDef_5804 k M G (schemeDef_232 k M G))).hom ≫
        ((auxDef_5285 k M G).ι ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) =
      (auxDef_5285 k M G).ι ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    show auxDef_5804 k M G (schemeDef_232 k M G) ≫
        ((auxDef_5285 k M G).ι ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) = _
    rw [eq_of_scheme_lem_445, of_scheme_lem_142]
  have aux_sym_5587 := H2.of_scheme_lem_368 (asIso (auxDef_5804 k M G (schemeDef_232 k M G)))
    ((auxDef_5285 k M G).ι ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) hφ
  rw [hE] at aux_sym_5587
  exact of_scheme_lem_95 (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
    (auxDef_5285 k M G) e hce h_step_16152 aux_sym_5587

theorem scheme_lem_55 (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k]
    (M c : ℕ) {A : Scheme.{u}} (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M)))
    [IsClosedImmersion ρ] (F : ↑(A.presheaf.obj (Opposite.op ⊤)))
    (h : AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin M))) ρ c) :
    AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin (M + 1))))
      (schemeDef_240 k M ρ F ≫
        (schemeDef_40 (auxDef_5605.{u} M 1) (Spec (CommRingCat.of k))).hom) (c + 1) := by
  have hF : (ConcreteCategory.hom (Scheme.Hom.appTop (ρ ≫ auxDef_13159 k M 1)))
      (schemeDef_119 k M (schemeDef_238 k M ρ F)) = F := by
    rw [scheme_eq_lem_58, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      aux_eq_lem_10806, Category.comp_id, scheme_eq_lem_44]
  have hV : A.basicOpen F =
      (Opens.map (ρ ≫ auxDef_13159 k M 1).base).obj (auxDef_5285 k M (schemeDef_238 k M ρ F)) :=
    (congrArg (fun r : ↑(A.presheaf.obj (Opposite.op ⊤)) => A.basicOpen r) hF).symm.trans
      (Scheme.preimage_basicOpen (ρ ≫ auxDef_13159 k M 1)
        (schemeDef_119 k M (schemeDef_238 k M ρ F))).symm
  have key : AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (schemeDef_240 k M ρ F) (c + 1) :=
    of_scheme_lem_101 aux_sym_4595 k M c ρ (schemeDef_238 k M ρ F) (A.basicOpen F) hV
      (schemeDef_200 k M ρ F)
      (of_scheme_lem_195 k M ρ F) (of_scheme_lem_59 k M ρ F)
      (of_scheme_lem_105 k M ρ F) (scheme_eq_lem_50 k M ρ F) h
  exact key.of_scheme_lem_368 (schemeDef_40 (auxDef_5605.{u} M 1) (Spec (CommRingCat.of k)))
    (schemeDef_189 k (ULift.{u, 0} (Fin (M + 1))))
    (scheme_lem_88 k (auxDef_5605.{u} M 1))

end AuxNs6572

end
