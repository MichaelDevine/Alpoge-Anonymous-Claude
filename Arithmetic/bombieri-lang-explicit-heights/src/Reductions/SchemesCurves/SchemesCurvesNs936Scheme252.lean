import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs408
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves240
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart26
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme284
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart45
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart2
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

abbrev schemeDef_252 (k : Type u) [Field k] (M : ℕ) : Scheme.{u} :=
  schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin 1))

def schemesCurvesDef_736 (k : Type u) [Field k] (M : ℕ) :
    ↑((schemeDef_252 k M).presheaf.obj (Opposite.op ⊤)) :=
  AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))

@[simp]
theorem schemes_curves_eq_lem_3940 (k : Type u) [Field k] (M : ℕ) :
    schemesCurvesDef_736 k M =
      AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  rfl

theorem schemes_curves_eq_lem_444 (k : Type u) [Field k] (M : ℕ) (j : Fin 1) :
    schemesCurvesDef_736 k M =
      AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
  rw [Subsingleton.elim j (0 : Fin 1)]
  rfl

theorem scheme_eq_zero_lem_4 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (f : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (f ≫ schemesCurvesDef_814 k M 1))) (schemesCurvesDef_736 k M) = 0 := by
  have h1 := schemes_curves_eq_zero_lem_172 k M 1 (0 : Fin 1)
  rw [schemes_curves_eq_of_scheme_lem_966] at h1
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, schemes_curves_eq_lem_3940, h1, map_zero]

def schemesCurvesDef_402 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    ↑((schemeDef_252 k M).presheaf.obj (Opposite.op ⊤)) :=
  (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_216 k M 1))) G

def schemesCurvesDef_336 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (schemeDef_252 k M).Opens :=
  (schemeDef_252 k M).basicOpen (schemesCurvesDef_402 k M G)

private theorem scheme_prop_lem_8 {X : Scheme.{u}}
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

theorem scheme_prop_lem_6 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_336 k M G).ι)) (schemesCurvesDef_402 k M G)) :=
  scheme_prop_lem_8 (schemesCurvesDef_402 k M G)

def schemeDef_106 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (↑((↑(schemesCurvesDef_336 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)))ˣ :=
  (scheme_prop_lem_6 k M G).unit

@[simp]
theorem scheme_eq_lem_58 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (schemeDef_106 k M G).val =
      (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_336 k M G).ι)) (schemesCurvesDef_402 k M G) :=
  IsUnit.unit_spec _

private theorem scheme_eq_lem_92 (k : Type u) [Field k] (M : ℕ) {T : Scheme.{u}}
    (t : T ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (j : Fin M) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (t ≫ schemesCurvesDef_216 k M 1)))
        (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨j⟩ : ULift.{u, 0} (Fin M))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop t))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, schemes_curves_eq_lem_2366]

private theorem scheme_eq_lem_152 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(schemesCurvesDef_336 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    ∃ f : (↑(schemesCurvesDef_336 k M G) : Scheme.{u}) ⟶ schemeDef_252 k M,
      f ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          (schemesCurvesDef_336 k M G).ι ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
      (∀ a : Fin M,
          schemeDef_82 f ⟨Sum.inl a⟩ = schemeDef_82 (schemesCurvesDef_336 k M G).ι ⟨Sum.inl a⟩) ∧
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) (schemesCurvesDef_736 k M) = s ∧
      f ≫ schemesCurvesDef_216 k M 1 = (schemesCurvesDef_336 k M G).ι ≫ schemesCurvesDef_216 k M 1 := by
  obtain ⟨f, val_fld_1804, h_step_hyp_46074⟩ :
      ∃ f : (↑(schemesCurvesDef_336 k M G) : Scheme.{u}) ⟶ schemeDef_252 k M,
        f ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
            (schemesCurvesDef_336 k M G).ι ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
          ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
            (ConcreteCategory.hom (Scheme.Hom.appTop f))
                (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
              Sum.elim
                (fun a : Fin M =>
                  schemeDef_82 (schemesCurvesDef_336 k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
                (fun _ : Fin 1 => s) i.down := by
    refine ⟨AffineSpace.homOfVector
        ((schemesCurvesDef_336 k M G).ι ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
        (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
          Sum.elim
            (fun a : Fin M =>
              schemeDef_82 (schemesCurvesDef_336 k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
            (fun _ : Fin 1 => s) i.down), ?_, ?_⟩
    · apply AffineSpace.homOfVector_over
    · intro i
      rw [AffineSpace.homOfVector_appTop_coord]
  refine ⟨f, val_fld_1804, ?_, ?_, ?_⟩
  · intro a
    exact (schemes_curves_eq_of_scheme_lem_966 f (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
      (h_step_hyp_46074 (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
  · exact h_step_hyp_46074 (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))
  · refine AffineSpace.hom_ext ?_ ?_
    · have h1 : (f ≫ schemesCurvesDef_216 k M 1) ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M)) =
          ((schemesCurvesDef_336 k M G).ι ≫ schemesCurvesDef_216 k M 1) ≫
            schemesCurvesDef_584 k (ULift.{u, 0} (Fin M)) := by
        rw [Category.assoc, Category.assoc, schemes_curves_eq_lem_4108, val_fld_1804]
      exact h1
    · intro i
      obtain ⟨j⟩ := i
      exact (scheme_eq_lem_92 k M f j).trans
        ((h_step_hyp_46074 (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
          ((schemes_curves_eq_of_scheme_lem_966 (schemesCurvesDef_336 k M G).ι
              (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
            (scheme_eq_lem_92 k M (schemesCurvesDef_336 k M G).ι j).symm))

def schemeSchemeDef_54 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(schemesCurvesDef_336 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (↑(schemesCurvesDef_336 k M G) : Scheme.{u}) ⟶ schemeDef_252 k M :=
  (scheme_eq_lem_152 k M G s).choose

theorem schemes_curves_eq_of_scheme_lem_322 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(schemesCurvesDef_336 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    schemeSchemeDef_54 k M G s ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      (schemesCurvesDef_336 k M G).ι ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (scheme_eq_lem_152 k M G s).choose_spec.1

theorem schemes_curves_eq_of_scheme_lem_588 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(schemesCurvesDef_336 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) (a : Fin M) :
    schemeDef_82 (schemeSchemeDef_54 k M G s) ⟨Sum.inl a⟩ =
      schemeDef_82 (schemesCurvesDef_336 k M G).ι ⟨Sum.inl a⟩ :=
  (scheme_eq_lem_152 k M G s).choose_spec.2.1 a

theorem scheme_eq_lem_266 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(schemesCurvesDef_336 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (schemeSchemeDef_54 k M G s))) (schemesCurvesDef_736 k M) = s :=
  (scheme_eq_lem_152 k M G s).choose_spec.2.2.1

@[simp]
theorem schemes_curves_eq_of_scheme_lem_778 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(schemesCurvesDef_336 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    schemeSchemeDef_54 k M G s ≫ schemesCurvesDef_216 k M 1 = (schemesCurvesDef_336 k M G).ι ≫ schemesCurvesDef_216 k M 1 :=
  (scheme_eq_lem_152 k M G s).choose_spec.2.2.2

@[simp]
theorem schemes_curves_eq_of_scheme_lem_702 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(schemesCurvesDef_336 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) {Z : Scheme.{u}}
    (g : schemeDef_222 k (ULift.{u, 0} (Fin M)) ⟶ Z) :
    schemeSchemeDef_54 k M G s ≫ schemesCurvesDef_216 k M 1 ≫ g = (schemesCurvesDef_336 k M G).ι ≫ schemesCurvesDef_216 k M 1 ≫ g := by
  rw [← Category.assoc, schemes_curves_eq_of_scheme_lem_778, Category.assoc]

private theorem schemes_curves_iff_lem_88 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (y : ↥(schemeDef_252 k M)) :
    y ∈ schemesCurvesDef_336 k M G ↔
      (schemesCurvesDef_216 k M 1).base y ∈ (schemeDef_222 k (ULift.{u, 0} (Fin M))).basicOpen G :=
  Iff.symm (iff_of_eq (congrArg (fun U : (schemeDef_252 k M).Opens => y ∈ U)
    (Scheme.preimage_basicOpen (schemesCurvesDef_216 k M 1) G)))

private theorem scheme_eq_lem_324 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(schemesCurvesDef_336 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    ∃ g : (↑(schemesCurvesDef_336 k M G) : Scheme.{u}) ⟶ (↑(schemesCurvesDef_336 k M G) : Scheme.{u}),
      g ≫ (schemesCurvesDef_336 k M G).ι = schemeSchemeDef_54 k M G s := by
  have hrange : Set.range (schemeSchemeDef_54 k M G s).base ⊆
      Set.range (schemesCurvesDef_336 k M G).ι.base := by
    rintro _ ⟨x, rfl⟩
    have h1 : (schemesCurvesDef_216 k M 1).base ((schemeSchemeDef_54 k M G s).base x) =
        (schemesCurvesDef_216 k M 1).base ((schemesCurvesDef_336 k M G).ι.base x) :=
      congrArg (fun f : (↑(schemesCurvesDef_336 k M G) : Scheme.{u}) ⟶
          schemeDef_222 k (ULift.{u, 0} (Fin M)) => f.base x)
        (schemes_curves_eq_of_scheme_lem_778 k M G s)
    have hx : (schemesCurvesDef_336 k M G).ι.base x ∈ schemesCurvesDef_336 k M G := by
      have h0 : (schemesCurvesDef_336 k M G).ι.base x ∈ Set.range (schemesCurvesDef_336 k M G).ι.base :=
        Set.mem_range_self x
      rw [Scheme.Opens.range_ι] at h0
      exact h0
    have h2 := (schemes_curves_iff_lem_88 k M G ((schemesCurvesDef_336 k M G).ι.base x)).1 hx
    rw [Scheme.Opens.range_ι]
    refine (schemes_curves_iff_lem_88 k M G ((schemeSchemeDef_54 k M G s).base x)).2 ?_
    rw [h1]
    exact h2
  exact ⟨IsOpenImmersion.lift (schemesCurvesDef_336 k M G).ι (schemeSchemeDef_54 k M G s) hrange,
    IsOpenImmersion.lift_fac (schemesCurvesDef_336 k M G).ι (schemeSchemeDef_54 k M G s) hrange⟩

def schemeSchemeDef_22 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(schemesCurvesDef_336 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (↑(schemesCurvesDef_336 k M G) : Scheme.{u}) ⟶ (↑(schemesCurvesDef_336 k M G) : Scheme.{u}) :=
  (scheme_eq_lem_324 k M G s).choose

@[simp]
theorem schemes_curves_eq_of_scheme_lem_812 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(schemesCurvesDef_336 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    schemeSchemeDef_22 k M G s ≫ (schemesCurvesDef_336 k M G).ι = schemeSchemeDef_54 k M G s :=
  (scheme_eq_lem_324 k M G s).choose_spec

@[simp]
theorem schemes_curves_eq_of_scheme_lem_988 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(schemesCurvesDef_336 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) {Z : Scheme.{u}}
    (g : schemeDef_252 k M ⟶ Z) :
    schemeSchemeDef_22 k M G s ≫ (schemesCurvesDef_336 k M G).ι ≫ g = schemeSchemeDef_54 k M G s ≫ g := by
  rw [← Category.assoc, schemes_curves_eq_of_scheme_lem_812]

private theorem surj_scheme_prop_of_closed_lem {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffine Y] [IsClosedImmersion f] :
    Function.Surjective (ConcreteCategory.hom (Scheme.Hom.appTop f)) :=
  (IsClosedImmersion.isAffine_surjective_of_isAffine ..).2

private theorem scheme_eq_of_closed_lem_18 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ∃ G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)),
      (ConcreteCategory.hom (Scheme.Hom.appTop ρ)) G = F :=
  surj_scheme_prop_of_closed_lem ρ F

def closedSchemeDef_8 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)) :=
  (scheme_eq_of_closed_lem_18 k M ρ F).choose

@[simp]
theorem scheme_eq_of_closed_lem_8 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop ρ)) (closedSchemeDef_8 k M ρ F) = F :=
  (scheme_eq_of_closed_lem_18 k M ρ F).choose_spec

abbrev closedSchemeDef (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] :
    A ⟶ schemeDef_252 k M :=
  ρ ≫ schemesCurvesDef_814 k M 1

private theorem scheme_eq_lem_228 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    schemesCurvesDef_402 k M G = (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_216 k M 1))) G :=
  rfl

private theorem scheme_eq_lem_294 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(schemesCurvesDef_336 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (schemeSchemeDef_54 k M G s))) (schemesCurvesDef_402 k M G) =
      (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_336 k M G).ι)) (schemesCurvesDef_402 k M G) := by
  rw [scheme_eq_lem_228, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, schemes_curves_eq_of_scheme_lem_778]

private theorem scheme_eq_lem_242 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(schemesCurvesDef_336 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (schemeSchemeDef_22 k M G s))) ((schemeDef_106 k M G).val) =
      (schemeDef_106 k M G).val := by
  rw [scheme_eq_lem_58, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, schemes_curves_eq_of_scheme_lem_812,
    scheme_eq_lem_294]

private theorem scheme_eq_lem_50 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(schemesCurvesDef_336 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (schemeSchemeDef_22 k M G s))) (((schemeDef_106 k M G)⁻¹).val) =
      ((schemeDef_106 k M G)⁻¹).val := by
  have h1 : (ConcreteCategory.hom (Scheme.Hom.appTop (schemeSchemeDef_22 k M G s)))
      (((schemeDef_106 k M G)⁻¹).val) * (schemeDef_106 k M G).val = 1 := by
    rw [← scheme_eq_lem_242 k M G s, ← map_mul, Units.inv_mul, map_one]
  exact (Units.inv_eq_of_mul_eq_one_left h1).symm

private theorem schemes_curves_eq_of_scheme_lem_634 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s t : ↑((↑(schemesCurvesDef_336 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)))
    (ht : (ConcreteCategory.hom (Scheme.Hom.appTop (schemeSchemeDef_22 k M G s))) t =
      (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_336 k M G).ι)) (schemesCurvesDef_736 k M)) :
    schemeSchemeDef_22 k M G s ≫ schemeSchemeDef_22 k M G t = 𝟙 _ := by
  rw [← cancel_mono (schemesCurvesDef_336 k M G).ι, Category.assoc, schemes_curves_eq_of_scheme_lem_812, Category.id_comp]
  refine AffineSpace.hom_ext ?_ ?_
  · have h1 : (schemeSchemeDef_22 k M G s ≫ schemeSchemeDef_54 k M G t) ≫
        schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        (schemesCurvesDef_336 k M G).ι ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
      rw [Category.assoc, schemes_curves_eq_of_scheme_lem_322, ← Category.assoc, schemes_curves_eq_of_scheme_lem_812,
        schemes_curves_eq_of_scheme_lem_322]
    exact h1
  · intro i
    obtain ⟨j⟩ := i
    cases j with
    | inl a =>
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        ← schemes_curves_eq_of_scheme_lem_966 (schemeSchemeDef_54 k M G t)
          (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        schemes_curves_eq_of_scheme_lem_588,
        schemes_curves_eq_of_scheme_lem_966 (schemesCurvesDef_336 k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, schemes_curves_eq_of_scheme_lem_812,
        ← schemes_curves_eq_of_scheme_lem_966 (schemeSchemeDef_54 k M G s)
          (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        schemes_curves_eq_of_scheme_lem_588,
        schemes_curves_eq_of_scheme_lem_966 (schemesCurvesDef_336 k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))]
    | inr b =>
      rw [← schemes_curves_eq_lem_444 k M b, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        scheme_eq_lem_266, ht]

private theorem scheme_prop_lem_14 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsIso (schemeSchemeDef_22 k M G
      ((ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_336 k M G).ι)) (schemesCurvesDef_736 k M) +
        ((schemeDef_106 k M G)⁻¹).val)) := by
  refine ⟨⟨schemeSchemeDef_22 k M G
      ((ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_336 k M G).ι)) (schemesCurvesDef_736 k M) -
        ((schemeDef_106 k M G)⁻¹).val), ?_, ?_⟩⟩
  · apply schemes_curves_eq_of_scheme_lem_634
    rw [map_sub, scheme_eq_lem_50, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, schemes_curves_eq_of_scheme_lem_812, scheme_eq_lem_266]
    ring
  · apply schemes_curves_eq_of_scheme_lem_634
    rw [map_add, scheme_eq_lem_50, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, schemes_curves_eq_of_scheme_lem_812, scheme_eq_lem_266]
    ring

private theorem closed_scheme_eq_lem_6 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (V : A.Opens)
    (hV : V = (Opens.map (ρ ≫ schemesCurvesDef_814 k M 1).base).obj (schemesCurvesDef_336 k M G)) :
    ∃ e : (↑V : Scheme.{u}) ⟶ (↑(schemesCurvesDef_336 k M G) : Scheme.{u}),
      IsClosedImmersion e ∧
      e ≫ (schemesCurvesDef_336 k M G).ι ≫ schemesCurvesDef_216 k M 1 = V.ι ≫ ρ ∧
      (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (schemesCurvesDef_336 k M G).ι)))
          (schemesCurvesDef_736 k M * schemesCurvesDef_402 k M G) = 1 := by
  subst hV
  have hci : IsClosedImmersion ((ρ ≫ schemesCurvesDef_814 k M 1) ∣_ schemesCurvesDef_336 k M G) := by
    have matrix_linear_eq_lem_10524 : IsClosedImmersion (ρ ≫ schemesCurvesDef_814 k M 1) := inferInstance
    infer_instance
  have hiso := scheme_prop_lem_14 k M G
  refine ⟨((ρ ≫ schemesCurvesDef_814 k M 1) ∣_ schemesCurvesDef_336 k M G) ≫
      schemeSchemeDef_22 k M G ((ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_336 k M G).ι))
        (schemesCurvesDef_736 k M) + ((schemeDef_106 k M G)⁻¹).val), ?_, ?_, ?_⟩
  · exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ _).mpr hci
  · rw [Category.assoc, schemes_curves_eq_of_scheme_lem_988, schemes_curves_eq_of_scheme_lem_778, ← Category.assoc,
      morphismRestrict_ι, Category.assoc, Category.assoc, schemes_curves_eq_lem_2646,
      Category.comp_id]
  · have h0 : (ConcreteCategory.hom (Scheme.Hom.appTop
        ((ρ ≫ schemesCurvesDef_814 k M 1) ∣_ schemesCurvesDef_336 k M G)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_336 k M G).ι)) (schemesCurvesDef_736 k M)) = 0 := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, morphismRestrict_ι,
        ← Category.assoc]
      exact scheme_eq_zero_lem_4 k M _
    rw [Category.assoc, schemes_curves_eq_of_scheme_lem_812, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_mul,
      scheme_eq_lem_266, scheme_eq_lem_294, ← scheme_eq_lem_58, map_mul,
      map_add, h0, zero_add, ← map_mul, Units.inv_mul, map_one]

private theorem closed_scheme_eq_lem_4 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ∃ e : (↑(A.basicOpen F) : Scheme.{u}) ⟶
        (↑(schemesCurvesDef_336 k M (closedSchemeDef_8 k M ρ F)) : Scheme.{u}),
      IsClosedImmersion e ∧
      e ≫ (schemesCurvesDef_336 k M (closedSchemeDef_8 k M ρ F)).ι ≫ schemesCurvesDef_216 k M 1 = (A.basicOpen F).ι ≫ ρ ∧
      (ConcreteCategory.hom
          (Scheme.Hom.appTop (e ≫ (schemesCurvesDef_336 k M (closedSchemeDef_8 k M ρ F)).ι)))
          (schemesCurvesDef_736 k M * schemesCurvesDef_402 k M (closedSchemeDef_8 k M ρ F)) = 1 := by
  refine closed_scheme_eq_lem_6 k M ρ (closedSchemeDef_8 k M ρ F) (A.basicOpen F) ?_
  have hF : (ConcreteCategory.hom (Scheme.Hom.appTop (ρ ≫ schemesCurvesDef_814 k M 1)))
      (schemesCurvesDef_402 k M (closedSchemeDef_8 k M ρ F)) = F := by
    rw [scheme_eq_lem_228, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      schemes_curves_eq_lem_2646, Category.comp_id, scheme_eq_of_closed_lem_8]
  exact (congrArg (fun r : ↑(A.presheaf.obj (Opposite.op ⊤)) => A.basicOpen r) hF).symm.trans
    (Scheme.preimage_basicOpen (ρ ≫ schemesCurvesDef_814 k M 1)
      (schemesCurvesDef_402 k M (closedSchemeDef_8 k M ρ F))).symm

def schemeClosedSchemeDef_2 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (↑(A.basicOpen F) : Scheme.{u}) ⟶ (↑(schemesCurvesDef_336 k M (closedSchemeDef_8 k M ρ F)) : Scheme.{u}) :=
  (closed_scheme_eq_lem_4 k M ρ F).choose

theorem closed_prop_of_scheme_lem_16 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (schemeClosedSchemeDef_2 k M ρ F) :=
  (closed_scheme_eq_lem_4 k M ρ F).choose_spec.1

instance h_step_hyp_8218 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (schemeClosedSchemeDef_2 k M ρ F) :=
  closed_prop_of_scheme_lem_16 k M ρ F

theorem schemes_curves_eq_of_closed_scheme_lem_4 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    schemeClosedSchemeDef_2 k M ρ F ≫ (schemesCurvesDef_336 k M (closedSchemeDef_8 k M ρ F)).ι ≫ schemesCurvesDef_216 k M 1 =
      (A.basicOpen F).ι ≫ ρ :=
  (closed_scheme_eq_lem_4 k M ρ F).choose_spec.2.1

def schemeClosedSchemeDef_4 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (↑(A.basicOpen F) : Scheme.{u}) ⟶ schemeDef_252 k M :=
  schemeClosedSchemeDef_2 k M ρ F ≫ (schemesCurvesDef_336 k M (closedSchemeDef_8 k M ρ F)).ι

theorem scheme_eq_of_closed_lem_10 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (schemeClosedSchemeDef_4 k M ρ F)))
        (schemesCurvesDef_736 k M * schemesCurvesDef_402 k M (closedSchemeDef_8 k M ρ F)) = 1 :=
  (closed_scheme_eq_lem_4 k M ρ F).choose_spec.2.2

private theorem schemes_curves_prop_lem_436 {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing S] (φ : R →+* S) (a b : R) (h : ¬ IsUnit (φ (a * b - 1))) : IsUnit (φ b) := by
  rw [map_sub, map_mul, map_one] at h
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (φ a * φ b) with h1 | h1
  · exact isUnit_of_mul_isUnit_right h1
  · refine absurd ?_ h
    have h2 := h1.neg
    rwa [neg_sub] at h2

private theorem schemes_curves_not_lem_2 {R S : Type u} [CommRing R] [CommRing S]
    [Nontrivial S] (φ : R →+* S) (h : IsUnit (φ (0 : R))) : False := by
  rw [map_zero] at h
  exact not_isUnit_zero h

private theorem closed_prop_lem_22 {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (g : Y → X) (hg : Topology.IsInducing g) (S : Set X) (C : Set Y)
    (hSC : S = g '' C) (hC : IsClosed C) (W : Set X) (hW : IsClosed W) (h1 : S ⊆ W)
    (h2 : W ⊆ Set.range g) :
    IsClosed S := by
  obtain ⟨D, hD, h_step_hyp_8570⟩ := hg.isClosed_iff.1 hC
  have h_step_hyp_6472 : g '' C = D ∩ Set.range g := by
    rw [← h_step_hyp_8570, Set.image_preimage_eq_inter_range]
  have h_zmod_eq_hyp_14 : S = D ∩ W := by
    refine Set.Subset.antisymm (Set.subset_inter ?_ h1) ?_
    · rw [hSC, h_step_hyp_6472]
      exact fun x hx => hx.1
    · intro x hx
      rw [hSC, h_step_hyp_6472]
      exact ⟨hx.1, h2 hx.2⟩
  rw [h_zmod_eq_hyp_14]
  exact hD.inter hW

theorem closed_prop_of_scheme_lem_2 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (schemeClosedSchemeDef_4 k M ρ F) := by
  have hpre : IsPreimmersion (schemeClosedSchemeDef_4 k M ρ F) := by
    show IsPreimmersion (schemeClosedSchemeDef_2 k M ρ F ≫ (schemesCurvesDef_336 k M (closedSchemeDef_8 k M ρ F)).ι)
    infer_instance
  have h0 : (ConcreteCategory.hom (Scheme.Hom.appTop (schemeClosedSchemeDef_4 k M ρ F)))
      (schemesCurvesDef_736 k M * schemesCurvesDef_402 k M (closedSchemeDef_8 k M ρ F) - 1) = 0 := by
    rw [map_sub, map_one, scheme_eq_of_closed_lem_10, sub_self]
  have hind : Topology.IsInducing (schemesCurvesDef_336 k M (closedSchemeDef_8 k M ρ F)).ι.base :=
    (schemesCurvesDef_336 k M (closedSchemeDef_8 k M ρ F)).ι.isOpenEmbedding.toIsEmbedding.toIsInducing
  have hC : IsClosed (Set.range (schemeClosedSchemeDef_2 k M ρ F).base) :=
    (Scheme.Hom.isClosedEmbedding (schemeClosedSchemeDef_2 k M ρ F)).isClosed_range
  have heq : Set.range (schemeClosedSchemeDef_4 k M ρ F).base =
      (schemesCurvesDef_336 k M (closedSchemeDef_8 k M ρ F)).ι.base '' Set.range (schemeClosedSchemeDef_2 k M ρ F).base := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(schemeClosedSchemeDef_2 k M ρ F).base y, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, rfl⟩
  have hW : IsClosed ((((schemeDef_252 k M).basicOpen
      (schemesCurvesDef_736 k M * schemesCurvesDef_402 k M (closedSchemeDef_8 k M ρ F) - 1) : (schemeDef_252 k M).Opens) :
        Set ↥(schemeDef_252 k M))ᶜ) :=
    ((schemeDef_252 k M).basicOpen
      (schemesCurvesDef_736 k M * schemesCurvesDef_402 k M (closedSchemeDef_8 k M ρ F) - 1)).isOpen.isClosed_compl
  have h1 : Set.range (schemeClosedSchemeDef_4 k M ρ F).base ⊆
      ((((schemeDef_252 k M).basicOpen
        (schemesCurvesDef_736 k M * schemesCurvesDef_402 k M (closedSchemeDef_8 k M ρ F) - 1) : (schemeDef_252 k M).Opens) :
          Set ↥(schemeDef_252 k M))ᶜ) := by
    rintro z ⟨y, rfl⟩
    intro hz
    have hz' : y ∈ (schemeClosedSchemeDef_4 k M ρ F) ⁻¹ᵁ ((schemeDef_252 k M).basicOpen
        (schemesCurvesDef_736 k M * schemesCurvesDef_402 k M (closedSchemeDef_8 k M ρ F) - 1)) := hz
    rw [Scheme.preimage_basicOpen] at hz'
    have hy : y ∈ (↑(A.basicOpen F) : Scheme.{u}).basicOpen
        ((ConcreteCategory.hom (Scheme.Hom.appTop (schemeClosedSchemeDef_4 k M ρ F)))
          (schemesCurvesDef_736 k M * schemesCurvesDef_402 k M (closedSchemeDef_8 k M ρ F) - 1)) := hz'
    rw [h0] at hy
    exact schemes_curves_not_lem_2 _
      (((↑(A.basicOpen F) : Scheme.{u}).mem_basicOpen _ y (Opens.mem_top y)).mp hy)
  have h2 : ((((schemeDef_252 k M).basicOpen
      (schemesCurvesDef_736 k M * schemesCurvesDef_402 k M (closedSchemeDef_8 k M ρ F) - 1) : (schemeDef_252 k M).Opens) :
        Set ↥(schemeDef_252 k M))ᶜ) ⊆ Set.range (schemesCurvesDef_336 k M (closedSchemeDef_8 k M ρ F)).ι.base := by
    intro x hx
    have hx' : x ∉ (schemeDef_252 k M).basicOpen
        (schemesCurvesDef_736 k M * schemesCurvesDef_402 k M (closedSchemeDef_8 k M ρ F) - 1) := hx
    rw [(schemeDef_252 k M).mem_basicOpen _ x (Opens.mem_top x)] at hx'
    have hmem : x ∈ (schemeDef_252 k M).basicOpen (schemesCurvesDef_402 k M (closedSchemeDef_8 k M ρ F)) := by
      rw [(schemeDef_252 k M).mem_basicOpen _ x (Opens.mem_top x)]
      exact schemes_curves_prop_lem_436 _ (schemesCurvesDef_736 k M)
        (schemesCurvesDef_402 k M (closedSchemeDef_8 k M ρ F)) hx'
    rw [Scheme.Opens.range_ι]
    exact hmem
  apply IsClosedImmersion.of_isPreimmersion
  exact closed_prop_lem_22 _ hind _ _ heq hC _ hW h1 h2

instance h_step_hyp_52860 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (schemeClosedSchemeDef_4 k M ρ F) :=
  closed_prop_of_scheme_lem_2 k M ρ F

theorem schemes_curves_eq_of_closed_scheme_lem_10 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) (p : A ⟶ Spec (CommRingCat.of k))
    (hp : ρ ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M)) = p) :
    schemeClosedSchemeDef_4 k M ρ F ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      (A.basicOpen F).ι ≫ p := by
  have h1 := schemes_curves_eq_of_closed_scheme_lem_4 k M ρ F
  have h2 : schemeClosedSchemeDef_2 k M ρ F ≫ (schemesCurvesDef_336 k M (closedSchemeDef_8 k M ρ F)).ι ≫ schemesCurvesDef_216 k M 1 ≫
        schemesCurvesDef_584 k (ULift.{u, 0} (Fin M)) =
      (A.basicOpen F).ι ≫ ρ ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M)) := by
    rw [← Category.assoc ((schemesCurvesDef_336 k M (closedSchemeDef_8 k M ρ F)).ι) (schemesCurvesDef_216 k M 1),
      ← Category.assoc (schemeClosedSchemeDef_2 k M ρ F), h1, Category.assoc]
  show (schemeClosedSchemeDef_2 k M ρ F ≫ (schemesCurvesDef_336 k M (closedSchemeDef_8 k M ρ F)).ι) ≫
      schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) = (A.basicOpen F).ι ≫ p
  rw [Category.assoc, ← schemes_curves_eq_lem_4108 k M 1, h2, hp]

private theorem schemes_curves_prop_of_closed_scheme_lem_12 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (s : Y ⟶ Spec (CommRingCat.of k)) (O : Y.Opens) (g : X ⟶ (↑O : Scheme.{u})) {c : ℕ}
    (hcg : IsClosedImmersion g) (h_closed_hyp_50 : IsClosedImmersion (g ≫ O.ι))
    (h : SchemesCurvesNs408 (O.ι ≫ s) g c) :
    SchemesCurvesNs408 s (g ≫ O.ι) c := by
  have := hcg
  have := h_closed_hyp_50
  rw [scheme_exists_lem_12]
  intro x
  obtain ⟨U, hxU, q, hq, hqs, h_ideal_norm_ideal_le_hyp_10⟩ := (scheme_exists_lem_12 (O.ι ≫ s) g c).1 h x
  obtain ⟨W, ψ, h_step_hyp_63046, hψ, hmem⟩ :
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
  have := h_step_hyp_63046
  refine ⟨W, hmem, ψ ≫ q, ?_, ?_, ?_⟩
  · have : Smooth q := hq
    infer_instance
  · rw [Category.assoc, hqs, ← hψ]
    simp only [Category.assoc]
  · rw [schemes_curves_eq_of_ideal_scheme_lem_962] at h_ideal_norm_ideal_le_hyp_10
    rw [schemes_curves_eq_of_ideal_scheme_lem_962, ← hψ, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp, schemes_curves_eq_of_scheme_lem_478 g O.ι, h_ideal_norm_ideal_le_hyp_10,
      Scheme.IdealSheafData.comap_comp]

private noncomputable def schemeDef_238 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    ↑((↑(schemesCurvesDef_336 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)) :=
  (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_336 k M G).ι)) (schemesCurvesDef_736 k M) +
    ((schemeDef_106 k M G)⁻¹).val

private theorem scheme_eq_lem_46 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    schemeDef_238 k M G =
      (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_336 k M G).ι)) (schemesCurvesDef_736 k M) +
        ((schemeDef_106 k M G)⁻¹).val :=
  rfl

private theorem schemes_curves_prop_lem_1420 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsIso (schemeSchemeDef_22 k M G (schemeDef_238 k M G)) :=
  scheme_prop_lem_14 k M G

private theorem schemes_curves_prop_of_closed_scheme_lem_14 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u)
    [Field k] (M c : ℕ) {A : Scheme.{u}} (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M)))
    [IsClosedImmersion ρ]
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (V : A.Opens)
    (hV : V = (Opens.map (ρ ≫ schemesCurvesDef_814 k M 1).base).obj (schemesCurvesDef_336 k M G))
    (e : (↑V : Scheme.{u}) ⟶ (↑(schemesCurvesDef_336 k M G) : Scheme.{u}))
    (hce : IsClosedImmersion e)
    (h_closed_hyp_46 : IsClosedImmersion (e ≫ (schemesCurvesDef_336 k M G).ι))
    (h_step_hyp_27034 : e ≫ (schemesCurvesDef_336 k M G).ι ≫ schemesCurvesDef_216 k M 1 = V.ι ≫ ρ)
    (hrel : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (schemesCurvesDef_336 k M G).ι)))
      (schemesCurvesDef_736 k M * schemesCurvesDef_402 k M G) = 1)
    (h : SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) ρ c) :
    SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (e ≫ (schemesCurvesDef_336 k M G).ι) (c + 1) := by
  subst hV
  have := hce
  have : IsIso (schemeSchemeDef_22 k M G (schemeDef_238 k M G)) := schemes_curves_prop_lem_1420 k M G
  have hE : ((ρ ≫ schemesCurvesDef_814 k M 1) ∣_ schemesCurvesDef_336 k M G) ≫
      (asIso (schemeSchemeDef_22 k M G (schemeDef_238 k M G))).hom = e := by
    show ((ρ ≫ schemesCurvesDef_814 k M 1) ∣_ schemesCurvesDef_336 k M G) ≫ schemeSchemeDef_22 k M G (schemeDef_238 k M G) = e
    rw [← cancel_mono (schemesCurvesDef_336 k M G).ι, Category.assoc, schemes_curves_eq_of_scheme_lem_812]
    have h_eq_hyp_5870 : (e ≫ (schemesCurvesDef_336 k M G).ι) ≫
          schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        (((ρ ≫ schemesCurvesDef_814 k M 1) ∣_ schemesCurvesDef_336 k M G) ≫
            schemeSchemeDef_54 k M G (schemeDef_238 k M G)) ≫
          schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
      rw [Category.assoc, Category.assoc, schemes_curves_eq_of_scheme_lem_322,
        ← Category.assoc ((ρ ≫ schemesCurvesDef_814 k M 1) ∣_ schemesCurvesDef_336 k M G), morphismRestrict_ι,
        ← schemes_curves_eq_lem_4108 k M 1, ← Category.assoc (schemesCurvesDef_336 k M G).ι, ← Category.assoc e, h_step_hyp_27034]
      simp only [Category.assoc]
      rw [schemes_curves_eq_of_scheme_lem_784]
    refine AffineSpace.hom_ext ?_ ?_
    · exact h_eq_hyp_5870.symm
    · intro i
      obtain ⟨j⟩ := i
      cases j with
      | inl a =>
        have hl : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (schemesCurvesDef_336 k M G).ι)))
              (AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              (e ≫ (schemesCurvesDef_336 k M G).ι ≫ schemesCurvesDef_216 k M 1)))
              (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨a⟩ : ULift.{u, 0} (Fin M))) := by
          rw [← schemes_curves_eq_lem_2366 k M 1 a, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, Category.assoc]
        have hr : (ConcreteCategory.hom (Scheme.Hom.appTop
              (((ρ ≫ schemesCurvesDef_814 k M 1) ∣_ schemesCurvesDef_336 k M G) ≫
                schemeSchemeDef_54 k M G (schemeDef_238 k M G))))
              (AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              (e ≫ (schemesCurvesDef_336 k M G).ι ≫ schemesCurvesDef_216 k M 1)))
              (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨a⟩ : ULift.{u, 0} (Fin M))) := by
          rw [h_step_hyp_27034, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            ← schemes_curves_eq_of_scheme_lem_966 (schemeSchemeDef_54 k M G (schemeDef_238 k M G))
              (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
            schemes_curves_eq_of_scheme_lem_588, schemes_curves_eq_of_scheme_lem_966, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, morphismRestrict_ι, ← Category.assoc,
            Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            ← schemes_curves_eq_of_scheme_lem_966 (schemesCurvesDef_814 k M 1)
              (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
            schemes_curves_eq_lem_3332]
        exact hr.trans hl.symm
      | inr b =>
        have hu : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (schemesCurvesDef_336 k M G).ι)))
              (schemesCurvesDef_736 k M) *
            (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (schemesCurvesDef_336 k M G).ι)))
              (schemesCurvesDef_402 k M G) = 1 := by
          rw [← map_mul]
          exact hrel
        have hX : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (schemesCurvesDef_336 k M G).ι)))
              (schemesCurvesDef_402 k M G) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ schemesCurvesDef_814 k M 1) ∣_ schemesCurvesDef_336 k M G))) ((schemeDef_106 k M G).val) := by
          rw [scheme_eq_lem_58, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            morphismRestrict_ι, scheme_eq_lem_228, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            Category.assoc, Category.assoc, Category.assoc, schemes_curves_eq_lem_2646,
            Category.comp_id, h_step_hyp_27034]
        have hw : (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ schemesCurvesDef_814 k M 1) ∣_ schemesCurvesDef_336 k M G))) (((schemeDef_106 k M G)⁻¹).val) *
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ schemesCurvesDef_814 k M 1) ∣_ schemesCurvesDef_336 k M G))) ((schemeDef_106 k M G).val) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        have h_step_hyp_37434 : (ConcreteCategory.hom (Scheme.Hom.appTop
              (((ρ ≫ schemesCurvesDef_814 k M 1) ∣_ schemesCurvesDef_336 k M G) ≫
                schemeSchemeDef_54 k M G (schemeDef_238 k M G)))) (schemesCurvesDef_736 k M) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ schemesCurvesDef_814 k M 1) ∣_ schemesCurvesDef_336 k M G))) (((schemeDef_106 k M G)⁻¹).val) := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, scheme_eq_lem_266,
            scheme_eq_lem_46, map_add, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            morphismRestrict_ι, ← Category.assoc, scheme_eq_zero_lem_4, zero_add]
        rw [hX] at hu
        rw [← schemes_curves_eq_lem_444 k M b, h_step_hyp_37434]
        exact (inv_unique ((mul_comm _ _).trans hu) ((mul_comm _ _).trans hw)).symm
  have H1 : SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (ρ ≫ schemesCurvesDef_814 k M 1) (c + 1) := SchemesCurvesNs408.schemes_curves_prop_of_closed_scheme_lem_4 polynomial_rings_eq_of_mvpoly_poly_lem_560 k ρ 1 h
  have H2 := H1.schemes_curves_prop_of_closed_scheme_lem_52 (schemesCurvesDef_336 k M G)
  have hres : Scheme.Hom.resLE (ρ ≫ schemesCurvesDef_814 k M 1) (schemesCurvesDef_336 k M G)
      ((Opens.map (ρ ≫ schemesCurvesDef_814 k M 1).base).obj (schemesCurvesDef_336 k M G)) le_rfl =
      ((ρ ≫ schemesCurvesDef_814 k M 1) ∣_ schemesCurvesDef_336 k M G) := by
    rw [← cancel_mono (schemesCurvesDef_336 k M G).ι, Scheme.Hom.resLE_comp_ι, morphismRestrict_ι]
  rw [hres] at H2
  have hφ : (asIso (schemeSchemeDef_22 k M G (schemeDef_238 k M G))).hom ≫
        ((schemesCurvesDef_336 k M G).ι ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) =
      (schemesCurvesDef_336 k M G).ι ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    show schemeSchemeDef_22 k M G (schemeDef_238 k M G) ≫
        ((schemesCurvesDef_336 k M G).ι ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) = _
    rw [schemes_curves_eq_of_scheme_lem_988, schemes_curves_eq_of_scheme_lem_322]
  have MatrixLinearNs1458 := H2.schemes_curves_prop_of_closed_scheme_lem_64 (asIso (schemeSchemeDef_22 k M G (schemeDef_238 k M G)))
    ((schemesCurvesDef_336 k M G).ι ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) hφ
  rw [hE] at MatrixLinearNs1458
  exact schemes_curves_prop_of_closed_scheme_lem_12 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
    (schemesCurvesDef_336 k M G) e hce h_closed_hyp_46 MatrixLinearNs1458

theorem schemes_curves_prop_of_closed_scheme_lem_46 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k]
    (M c : ℕ) {A : Scheme.{u}} (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M)))
    [IsClosedImmersion ρ] (F : ↑(A.presheaf.obj (Opposite.op ⊤)))
    (h : SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) ρ c) :
    SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin (M + 1))))
      (schemeClosedSchemeDef_4 k M ρ F ≫
        (schemesCurvesDef_128 (schemesCurvesDef_370.{u} M 1) (Spec (CommRingCat.of k))).hom) (c + 1) := by
  have hF : (ConcreteCategory.hom (Scheme.Hom.appTop (ρ ≫ schemesCurvesDef_814 k M 1)))
      (schemesCurvesDef_402 k M (closedSchemeDef_8 k M ρ F)) = F := by
    rw [scheme_eq_lem_228, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      schemes_curves_eq_lem_2646, Category.comp_id, scheme_eq_of_closed_lem_8]
  have hV : A.basicOpen F =
      (Opens.map (ρ ≫ schemesCurvesDef_814 k M 1).base).obj (schemesCurvesDef_336 k M (closedSchemeDef_8 k M ρ F)) :=
    (congrArg (fun r : ↑(A.presheaf.obj (Opposite.op ⊤)) => A.basicOpen r) hF).symm.trans
      (Scheme.preimage_basicOpen (ρ ≫ schemesCurvesDef_814 k M 1)
        (schemesCurvesDef_402 k M (closedSchemeDef_8 k M ρ F))).symm
  have key : SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (schemeClosedSchemeDef_4 k M ρ F) (c + 1) :=
    schemes_curves_prop_of_closed_scheme_lem_14 polynomial_rings_eq_of_mvpoly_poly_lem_560 k M c ρ (closedSchemeDef_8 k M ρ F) (A.basicOpen F) hV
      (schemeClosedSchemeDef_2 k M ρ F)
      (closed_prop_of_scheme_lem_16 k M ρ F) (closed_prop_of_scheme_lem_2 k M ρ F)
      (schemes_curves_eq_of_closed_scheme_lem_4 k M ρ F) (scheme_eq_of_closed_lem_10 k M ρ F) h
  exact key.schemes_curves_prop_of_closed_scheme_lem_64 (schemesCurvesDef_128 (schemesCurvesDef_370.{u} M 1) (Spec (CommRingCat.of k)))
    (schemesCurvesDef_584 k (ULift.{u, 0} (Fin (M + 1))))
    (schemes_curves_eq_lem_3318 k (schemesCurvesDef_370.{u} M 1))

end SchemesCurvesNs936

end
