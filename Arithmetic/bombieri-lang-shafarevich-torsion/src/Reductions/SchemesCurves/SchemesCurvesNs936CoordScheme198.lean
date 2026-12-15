import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

abbrev schemeDef_198 (k : Type u) [Field k] (m : ℕ) (j : Fin m) :=
  AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))

section Coord

variable {X : Scheme.{u}} {k : Type u} [Field k] {q : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

@[reducible] def SchemesCurvesNs632.schemeDef_210 (c : SchemesCurvesNs632 q U m) (j : Fin m) :
    U.toScheme.presheaf.obj (op ⊤) :=
  c.map.appTop.hom (schemeDef_198 k m j)

end Coord

def schemeSchemeDef_52 {P : Scheme.{u}} (V : P.Opens) (p : ↥P) (hp : p ∈ V) : ↥(V.toScheme) :=
  ⟨p, hp⟩

def idealPrimeSchemeDef {X : Scheme.{u}} (x : ↥X) : ↥(Spec (X.residueField x)) :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (X.residueField x))

section Pair

variable {P : Scheme.{u}} {k : Type u} [Field k] {q : P ⟶ Spec (CommRingCat.of k)}
  {V : P.Opens} {n : ℕ}

abbrev schemeDef_146 (c₁ c₂ : SchemesCurvesNs632 q V n) : Scheme.{u} := pullback c₁.map c₂.map

abbrev schemesCurvesDef_350 (c₁ c₂ : SchemesCurvesNs632 q V n) : schemeDef_146 c₁ c₂ ⟶ P :=
  pullback.fst c₁.map c₂.map ≫ V.ι

abbrev schemesCurvesDef_190 (c₁ c₂ : SchemesCurvesNs632 q V n) : schemeDef_146 c₁ c₂ ⟶ P :=
  pullback.snd c₁.map c₂.map ≫ V.ι

theorem schemes_curves_prop_lem_334 (c₁ c₂ : SchemesCurvesNs632 q V n) :
    AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) := by
  have : AlgebraicGeometry.Etale c₂.map := c₂.val_fld_5402
  infer_instance

instance h_step_hyp_10290 (c₁ c₂ : SchemesCurvesNs632 q V n) :
    AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) :=
  schemes_curves_prop_lem_334 c₁ c₂

theorem schemes_curves_prop_lem_390 (c₁ c₂ : SchemesCurvesNs632 q V n) :
    AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) := by
  have h1 : AlgebraicGeometry.Etale c₁.map := c₁.val_fld_5402
  have h2 : AlgebraicGeometry.Etale c₂.map := c₂.val_fld_5402
  exact inferInstance

instance h_step_hyp_32388 (c₁ c₂ : SchemesCurvesNs632 q V n) :
    AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) :=
  schemes_curves_prop_lem_390 c₁ c₂

private theorem schemes_curves_prop_of_scheme_lem_12 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : AlgebraicGeometry.Etale f) (hg : AlgebraicGeometry.Etale g) :
    AlgebraicGeometry.Etale (f ≫ g) := by
  have := hf
  have := hg
  infer_instance

theorem schemes_curves_prop_lem_158 (c₁ c₂ : SchemesCurvesNs632 q V n) :
    AlgebraicGeometry.Etale (schemesCurvesDef_350 c₁ c₂) := by
  have h₁ : AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) :=
    schemes_curves_prop_lem_334 c₁ c₂
  have h₂ : AlgebraicGeometry.Etale V.ι := inferInstance
  show AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map ≫ V.ι)
  exact schemes_curves_prop_of_scheme_lem_12 _ _ h₁ h₂

instance h_step_hyp_55814 (c₁ c₂ : SchemesCurvesNs632 q V n) :
    AlgebraicGeometry.Etale (schemesCurvesDef_350 c₁ c₂) :=
  schemes_curves_prop_lem_158 c₁ c₂

theorem schemes_curves_prop_lem_1480 (c₁ c₂ : SchemesCurvesNs632 q V n) :
    AlgebraicGeometry.Etale (schemesCurvesDef_190 c₁ c₂) := by
  have h₁ : AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) :=
    schemes_curves_prop_lem_390 c₁ c₂
  have h₂ : AlgebraicGeometry.Etale V.ι := inferInstance
  show AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map ≫ V.ι)
  exact schemes_curves_prop_of_scheme_lem_12 _ _ h₁ h₂

instance h_step_hyp_53896 (c₁ c₂ : SchemesCurvesNs632 q V n) :
    AlgebraicGeometry.Etale (schemesCurvesDef_190 c₁ c₂) :=
  schemes_curves_prop_lem_1480 c₁ c₂

theorem schemes_curves_eq_lem_1292 (c₁ c₂ : SchemesCurvesNs632 q V n) :
    pullback.fst c₁.map c₂.map ≫ c₁.map = pullback.snd c₁.map c₂.map ≫ c₂.map :=
  pullback.condition

private theorem schemes_curves_eq_of_scheme_lem_858 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : C.presheaf.obj (op ⊤)) :
    (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := rfl

theorem schemes_curves_eq_lem_2830 (c₁ c₂ : SchemesCurvesNs632 q V n) (j : Fin n) :
    (pullback.fst c₁.map c₂.map).appTop.hom (c₁.schemeDef_210 j) =
      (pullback.snd c₁.map c₂.map).appTop.hom (c₂.schemeDef_210 j) := by
  have h : (pullback.fst c₁.map c₂.map ≫ c₁.map).appTop.hom (schemeDef_198 k n j)
      = (pullback.snd c₁.map c₂.map ≫ c₂.map).appTop.hom (schemeDef_198 k n j) := by
    rw [pullback.condition]
  rw [schemes_curves_eq_of_scheme_lem_858, schemes_curves_eq_of_scheme_lem_858] at h
  exact h

theorem schemes_curves_eq_lem_3414 (c₁ c₂ : SchemesCurvesNs632 q V n) :
    schemesCurvesDef_350 c₁ c₂ ≫ q = schemesCurvesDef_190 c₁ c₂ ≫ q := by
  have h : (pullback.fst c₁.map c₂.map ≫ c₁.map) ≫ schemesCurvesDef_378 k n
      = (pullback.snd c₁.map c₂.map ≫ c₂.map) ≫ schemesCurvesDef_378 k n := by
    rw [pullback.condition]
  rw [Category.assoc, Category.assoc] at h
  rw [c₁.val_fld_5964, c₂.val_fld_5964] at h
  simpa only [Category.assoc] using h

theorem schemes_curves_eq_lem_2858 (c₁ c₂ : SchemesCurvesNs632 q V n) (S : Finset (Fin n)) :
    (c₁.mvpolyPolyIdealDef_54 S).comap (pullback.fst c₁.map c₂.map) =
      (c₂.mvpolyPolyIdealDef_54 S).comap (pullback.snd c₁.map c₂.map) := by
  rw [c₁.schemes_curves_eq_of_scheme_lem_210 S, c₂.schemes_curves_eq_of_scheme_lem_210 S, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, pullback.condition]

abbrev IsSchemeMemPred (c₁ c₂ : SchemesCurvesNs632 q V n) (p : ↥P) (hp : p ∈ V) : Prop :=
  V.toScheme.fromSpecResidueField (schemeSchemeDef_52 V p hp) ≫ c₁.map =
    V.toScheme.fromSpecResidueField (schemeSchemeDef_52 V p hp) ≫ c₂.map

def schemeDef_76 (c₁ c₂ : SchemesCurvesNs632 q V n) (p : ↥P) (hp : p ∈ V)
    (h : IsSchemeMemPred c₁ c₂ p hp) :
    Spec (V.toScheme.residueField (schemeSchemeDef_52 V p hp)) ⟶ schemeDef_146 c₁ c₂ :=
  pullback.lift (V.toScheme.fromSpecResidueField (schemeSchemeDef_52 V p hp))
    (V.toScheme.fromSpecResidueField (schemeSchemeDef_52 V p hp)) h

@[simp] theorem scheme_eq_lem_72 (c₁ c₂ : SchemesCurvesNs632 q V n) (p : ↥P) (hp : p ∈ V)
    (h : IsSchemeMemPred c₁ c₂ p hp) :
    schemeDef_76 c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map =
      V.toScheme.fromSpecResidueField (schemeSchemeDef_52 V p hp) :=
  pullback.lift_fst _ _ _

@[simp] theorem scheme_eq_lem_272 (c₁ c₂ : SchemesCurvesNs632 q V n) (p : ↥P) (hp : p ∈ V)
    (h : IsSchemeMemPred c₁ c₂ p hp) :
    schemeDef_76 c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map =
      V.toScheme.fromSpecResidueField (schemeSchemeDef_52 V p hp) :=
  pullback.lift_snd _ _ _

@[simp] theorem scheme_eq_lem_262 {W : Scheme.{u}} (c₁ c₂ : SchemesCurvesNs632 q V n) (p : ↥P)
    (hp : p ∈ V) (h : IsSchemeMemPred c₁ c₂ p hp) (g : V.toScheme ⟶ W) :
    schemeDef_76 c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map ≫ g =
      V.toScheme.fromSpecResidueField (schemeSchemeDef_52 V p hp) ≫ g := by
  rw [← Category.assoc, scheme_eq_lem_72]

@[simp] theorem scheme_eq_lem_118 {W : Scheme.{u}} (c₁ c₂ : SchemesCurvesNs632 q V n) (p : ↥P)
    (hp : p ∈ V) (h : IsSchemeMemPred c₁ c₂ p hp) (g : V.toScheme ⟶ W) :
    schemeDef_76 c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map ≫ g =
      V.toScheme.fromSpecResidueField (schemeSchemeDef_52 V p hp) ≫ g := by
  rw [← Category.assoc, scheme_eq_lem_272]

def schemesCurvesDef_252 (c₁ c₂ : SchemesCurvesNs632 q V n) (p : ↥P) (hp : p ∈ V)
    (h : IsSchemeMemPred c₁ c₂ p hp) : ↥(schemeDef_146 c₁ c₂) :=
  (schemeDef_76 c₁ c₂ p hp h).base (idealPrimeSchemeDef (schemeSchemeDef_52 V p hp))

theorem schemes_curves_eq_lem_1240 (c₁ c₂ : SchemesCurvesNs632 q V n) (p : ↥P) (hp : p ∈ V)
    (h : IsSchemeMemPred c₁ c₂ p hp) :
    (schemesCurvesDef_350 c₁ c₂).base (schemesCurvesDef_252 c₁ c₂ p hp h) = p := by
  have matrix_eq_lem_1888 : (V.toScheme.fromSpecResidueField (schemeSchemeDef_52 V p hp)).base
      (idealPrimeSchemeDef (schemeSchemeDef_52 V p hp)) = schemeSchemeDef_52 V p hp := by
    simp
  have e : (schemeDef_76 c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map).base
      (idealPrimeSchemeDef (schemeSchemeDef_52 V p hp)) = schemeSchemeDef_52 V p hp := by
    rw [scheme_eq_lem_72]
    exact matrix_eq_lem_1888
  have key : (pullback.fst c₁.map c₂.map).base (schemesCurvesDef_252 c₁ c₂ p hp h)
      = schemeSchemeDef_52 V p hp := e
  have core_arithmetic_eq_of_matrix_lem_356 : V.ι.base ((pullback.fst c₁.map c₂.map).base (schemesCurvesDef_252 c₁ c₂ p hp h))
      = V.ι.base (schemeSchemeDef_52 V p hp) := by rw [key]
  exact core_arithmetic_eq_of_matrix_lem_356

private theorem schemes_curves_eq_of_scheme_lem_304 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : ↥A) : (f ≫ g).base x = g.base (f.base x) := rfl

theorem schemes_curves_eq_lem_4038 (c₁ c₂ : SchemesCurvesNs632 q V n) (p : ↥P) (hp : p ∈ V)
    (h : IsSchemeMemPred c₁ c₂ p hp) :
    (schemesCurvesDef_190 c₁ c₂).base (schemesCurvesDef_252 c₁ c₂ p hp h) = p := by
  have key := scheme_eq_lem_118 c₁ c₂ p hp h V.ι
  have e1 : (V.toScheme.fromSpecResidueField (schemeSchemeDef_52 V p hp)).base
      (idealPrimeSchemeDef (schemeSchemeDef_52 V p hp)) = schemeSchemeDef_52 V p hp := by
    simp
  have e2 : V.ι.base (schemeSchemeDef_52 V p hp) = p := rfl
  have hA := schemes_curves_eq_of_scheme_lem_304 (schemeDef_76 c₁ c₂ p hp h)
      (pullback.snd c₁.map c₂.map ≫ V.ι) (idealPrimeSchemeDef (schemeSchemeDef_52 V p hp))
  have hB := schemes_curves_eq_of_scheme_lem_304
      (V.toScheme.fromSpecResidueField (schemeSchemeDef_52 V p hp)) V.ι
      (idealPrimeSchemeDef (schemeSchemeDef_52 V p hp))
  have h3 : (schemeDef_76 c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map ≫ V.ι).base
        (idealPrimeSchemeDef (schemeSchemeDef_52 V p hp))
      = (V.toScheme.fromSpecResidueField (schemeSchemeDef_52 V p hp) ≫ V.ι).base
        (idealPrimeSchemeDef (schemeSchemeDef_52 V p hp)) := by
    rw [key]
  exact hA.symm.trans (h3.trans (hB.trans ((congrArg (fun z => V.ι.base z) e1).trans e2)))

theorem schemes_curves_exists_lem_70 (c₁ c₂ : SchemesCurvesNs632 q V n) (p : ↥P) (hp : p ∈ V)
    (h : IsSchemeMemPred c₁ c₂ p hp) :
    ∃ (K : CommRingCat.{u}), IsField K ∧
      ∃ (f : Spec K ⟶ schemeDef_146 c₁ c₂) (y : ↥(Spec K)),
        f.base y = schemesCurvesDef_252 c₁ c₂ p hp h ∧
          f ≫ schemesCurvesDef_350 c₁ c₂ = f ≫ schemesCurvesDef_190 c₁ c₂ := by
  refine ⟨V.toScheme.residueField (schemeSchemeDef_52 V p hp), Field.toIsField _,
    schemeDef_76 c₁ c₂ p hp h, idealPrimeSchemeDef (schemeSchemeDef_52 V p hp), rfl, ?_⟩
  show schemeDef_76 c₁ c₂ p hp h ≫ (pullback.fst c₁.map c₂.map ≫ V.ι) =
      schemeDef_76 c₁ c₂ p hp h ≫ (pullback.snd c₁.map c₂.map ≫ V.ι)
  rw [scheme_eq_lem_262, scheme_eq_lem_118]

private theorem schemes_curves_eq_of_scheme_lem_618 {K : Type u} [Field K] {m : ℕ} {Z : Scheme.{u}}
    (f g : Z ⟶ schemeDef_144 K m)
    (h₁ : f ≫ schemesCurvesDef_378 K m = g ≫ schemesCurvesDef_378 K m)
    (h₂ : ∀ i : ULift.{u} (Fin m),
      f.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of K)) i) =
        g.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of K)) i)) :
    f = g := by
  apply AffineSpace.hom_ext
  · exact h₁
  · exact h₂

private theorem schemes_curves_not_of_ideal_lem {R : Type u} [CommRing R] [IsLocalRing R] {a : R}
    (ha : a ∈ IsLocalRing.maximalIdeal R) : ¬ IsUnit a :=
  (IsLocalRing.mem_maximalIdeal a).mp ha

private theorem schemes_curves_eq_zero_of_scheme_lem_8 {X : Scheme.{u}} (x : ↥X)
    (t : Γ(Spec (X.residueField x), ⊤)) (ht : ¬ IsUnit t) : t = 0 := by
  have h2 : (Scheme.ΓSpecIso (X.residueField x)).inv.hom
      ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t) = t := by
    have e1 := congrArg CommRingCat.Hom.hom
      (Iso.hom_inv_id (Scheme.ΓSpecIso (X.residueField x)))
    rw [CommRingCat.hom_comp, CommRingCat.hom_id] at e1
    exact DFunLike.congr_fun e1 t
  by_contra coeff_ne_zero_of_val_lem
  have h_step_hyp_11710 : (Scheme.ΓSpecIso (X.residueField x)).hom.hom t ≠ 0 := by
    intro h0
    apply coeff_ne_zero_of_val_lem
    rw [← h2, h0]
    exact map_zero _
  have hu : IsUnit ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t) :=
    isUnit_iff_ne_zero.mpr h_step_hyp_11710
  have hu2 : IsUnit ((Scheme.ΓSpecIso (X.residueField x)).inv.hom
      ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t)) :=
    hu.map (Scheme.ΓSpecIso (X.residueField x)).inv.hom
  rw [h2] at hu2
  exact ht hu2

private theorem schemes_curves_eq_zero_of_ideal_scheme_lem_12 {X : Scheme.{u}} (x : ↥X)
    (hx : x ∈ (⊤ : X.Opens)) (s : Γ(X, ⊤))
    (hs : (X.presheaf.germ ⊤ x hx).hom s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    (X.fromSpecResidueField x).appTop.hom s = 0 := by
  have hxb : x ∉ X.basicOpen s := fun hmem =>
    schemes_curves_not_of_ideal_lem hs ((X.mem_basicOpen_top s x).1 hmem)
  have hy : (X.fromSpecResidueField x).base (idealPrimeSchemeDef x) = x := by simp
  have h_step_hyp_162 : idealPrimeSchemeDef x ∉ (Spec (X.residueField x)).basicOpen
      ((X.fromSpecResidueField x).appTop.hom s) := by
    intro hmem
    have h1 : idealPrimeSchemeDef x ∈ (X.fromSpecResidueField x) ⁻¹ᵁ (X.basicOpen s) := by
      rw [Scheme.preimage_basicOpen]
      exact hmem
    have h2 : (X.fromSpecResidueField x).base (idealPrimeSchemeDef x) ∈ X.basicOpen s := h1
    rw [hy] at h2
    exact hxb h2
  have h_eq_hyp_2426 : ¬ IsUnit ((X.fromSpecResidueField x).appTop.hom s) := by
    intro hu
    apply h_step_hyp_162
    rw [Scheme.mem_basicOpen_top]
    exact hu.map
      ((Spec (X.residueField x)).presheaf.germ ⊤ (idealPrimeSchemeDef x) (by trivial)).hom
  exact schemes_curves_eq_zero_of_scheme_lem_8 x _ h_eq_hyp_2426

theorem schemes_curves_prop_of_ideal_scheme_lem_506 (c₁ c₂ : SchemesCurvesNs632 q V n) (p : ↥P)
    (hp : p ∈ V)
    (h : ∀ j : Fin n,
      (V.toScheme.presheaf.germ ⊤ (schemeSchemeDef_52 V p hp) (by trivial)).hom
          (c₁.schemeDef_210 j - c₂.schemeDef_210 j) ∈
        IsLocalRing.maximalIdeal (V.toScheme.presheaf.stalk (schemeSchemeDef_52 V p hp))) :
    IsSchemeMemPred c₁ c₂ p hp := by
  have val_fld_1804 : (V.toScheme.fromSpecResidueField (schemeSchemeDef_52 V p hp) ≫ c₁.map) ≫
        schemesCurvesDef_378 k n =
      (V.toScheme.fromSpecResidueField (schemeSchemeDef_52 V p hp) ≫ c₂.map) ≫
        schemesCurvesDef_378 k n := by
    rw [Category.assoc, Category.assoc, c₁.val_fld_5964, c₂.val_fld_5964]
  refine schemes_curves_eq_of_scheme_lem_618 _ _ val_fld_1804 ?_
  rintro ⟨j⟩
  have h0 := schemes_curves_eq_zero_of_ideal_scheme_lem_12 (schemeSchemeDef_52 V p hp) (by trivial)
    (c₁.schemeDef_210 j - c₂.schemeDef_210 j) (h j)
  rw [map_sub, sub_eq_zero] at h0
  rw [schemes_curves_eq_of_scheme_lem_858, schemes_curves_eq_of_scheme_lem_858]
  exact h0

end Pair

theorem ideal_le_lem_72 {R S : Type*} [CommRing R] [CommRing S]
    (φ ψ : R →+* S) (J : Ideal R)
    (hsub : ∀ a ∈ J, φ a - ψ a ∈ Ideal.map ψ J) :
    Ideal.map φ J ≤ Ideal.map ψ J := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap]
  have h1 : φ a - ψ a ∈ Ideal.map ψ J := hsub a ha
  have h2 : ψ a ∈ Ideal.map ψ J := Ideal.mem_map_of_mem ψ ha
  have h3 : (φ a - ψ a) + ψ a ∈ Ideal.map ψ J := Ideal.add_mem _ h1 h2
  simpa using h3

theorem ideal_eq_lem_40 {R S : Type*} [CommRing R] [CommRing S]
    (φ ψ : R →+* S) (J : Ideal R)
    (h₁ : ∀ a ∈ J, φ a - ψ a ∈ Ideal.map ψ J)
    (h₂ : ∀ a ∈ J, ψ a - φ a ∈ Ideal.map φ J) :
    Ideal.map φ J = Ideal.map ψ J :=
  le_antisymm (ideal_le_lem_72 φ ψ J h₁) (ideal_le_lem_72 ψ φ J h₂)

section h_step_hyp_49422

variable {P : Scheme.{u}} {k : Type u} [Field k] {q : P ⟶ Spec (CommRingCat.of k)}
  {V : P.Opens} {n : ℕ}

def schemesCurvesDef_456 (c₁ c₂ : SchemesCurvesNs632 q V n) (p : ↥P) (hp : p ∈ V)
    (h : IsSchemeMemPred c₁ c₂ p hp) :
    P.presheaf.stalk p ⟶ (schemeDef_146 c₁ c₂).presheaf.stalk (schemesCurvesDef_252 c₁ c₂ p hp h) :=
  eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
      (schemes_curves_eq_lem_1240 c₁ c₂ p hp h).symm) ≫
    (schemesCurvesDef_350 c₁ c₂).stalkMap (schemesCurvesDef_252 c₁ c₂ p hp h)

def schemesCurvesDef_574 (c₁ c₂ : SchemesCurvesNs632 q V n) (p : ↥P) (hp : p ∈ V)
    (h : IsSchemeMemPred c₁ c₂ p hp) :
    P.presheaf.stalk p ⟶ (schemeDef_146 c₁ c₂).presheaf.stalk (schemesCurvesDef_252 c₁ c₂ p hp h) :=
  eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
      (schemes_curves_eq_lem_4038 c₁ c₂ p hp h).symm) ≫
    (schemesCurvesDef_190 c₁ c₂).stalkMap (schemesCurvesDef_252 c₁ c₂ p hp h)

theorem schemes_curves_eq_lem_1620 (c₁ c₂ : SchemesCurvesNs632 q V n) (p : ↥P) (hp : p ∈ V)
    (h : IsSchemeMemPred c₁ c₂ p hp) :
    schemesCurvesDef_456 c₁ c₂ p hp h =
      eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
          (schemes_curves_eq_lem_1240 c₁ c₂ p hp h).symm) ≫
        (schemesCurvesDef_350 c₁ c₂).stalkMap (schemesCurvesDef_252 c₁ c₂ p hp h) := rfl

theorem schemes_curves_eq_lem_1874 (c₁ c₂ : SchemesCurvesNs632 q V n) (p : ↥P) (hp : p ∈ V)
    (h : IsSchemeMemPred c₁ c₂ p hp) :
    schemesCurvesDef_574 c₁ c₂ p hp h =
      eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
          (schemes_curves_eq_lem_4038 c₁ c₂ p hp h).symm) ≫
        (schemesCurvesDef_190 c₁ c₂).stalkMap (schemesCurvesDef_252 c₁ c₂ p hp h) := rfl

theorem ideal_eq_lem_474 (c₁ c₂ : SchemesCurvesNs632 q V n) (p : ↥P) (hp : p ∈ V)
    (h : IsSchemeMemPred c₁ c₂ p hp) (J : Ideal ↥(P.presheaf.stalk p))
    (h₁ : ∀ a ∈ J, (schemesCurvesDef_456 c₁ c₂ p hp h).hom a
        - (schemesCurvesDef_574 c₁ c₂ p hp h).hom a
        ∈ Ideal.map (schemesCurvesDef_574 c₁ c₂ p hp h).hom J)
    (h₂ : ∀ a ∈ J, (schemesCurvesDef_574 c₁ c₂ p hp h).hom a
        - (schemesCurvesDef_456 c₁ c₂ p hp h).hom a
        ∈ Ideal.map (schemesCurvesDef_456 c₁ c₂ p hp h).hom J) :
    Ideal.map (schemesCurvesDef_456 c₁ c₂ p hp h).hom J
      = Ideal.map (schemesCurvesDef_574 c₁ c₂ p hp h).hom J :=
  ideal_eq_lem_40 _ _ J h₁ h₂

theorem ideal_prop_lem_36 (c₁ c₂ : SchemesCurvesNs632 q V n) (p : ↥P)
    (hp : p ∈ V) (h : IsSchemeMemPred c₁ c₂ p hp) (J : Ideal ↥(P.presheaf.stalk p))
    (M : Ideal ↥((schemeDef_146 c₁ c₂).presheaf.stalk (schemesCurvesDef_252 c₁ c₂ p hp h)))
    (hM : ∀ a : ↥(P.presheaf.stalk p), (schemesCurvesDef_456 c₁ c₂ p hp h).hom a
        - (schemesCurvesDef_574 c₁ c₂ p hp h).hom a ∈ M)
    (hM₁ : M ≤ Ideal.map (schemesCurvesDef_574 c₁ c₂ p hp h).hom J)
    (hM₂ : M ≤ Ideal.map (schemesCurvesDef_456 c₁ c₂ p hp h).hom J) :
    Ideal.map (schemesCurvesDef_456 c₁ c₂ p hp h).hom J
      = Ideal.map (schemesCurvesDef_574 c₁ c₂ p hp h).hom J := by
  refine ideal_eq_lem_474 c₁ c₂ p hp h J (fun a _ => hM₁ (hM a))
    (fun a _ => ?_)
  have hneg : -((schemesCurvesDef_456 c₁ c₂ p hp h).hom a
      - (schemesCurvesDef_574 c₁ c₂ p hp h).hom a) ∈ M := Submodule.neg_mem M (hM a)
  rw [neg_sub] at hneg
  exact hM₂ hneg

end h_step_hyp_49422

end SchemesCurvesNs936
