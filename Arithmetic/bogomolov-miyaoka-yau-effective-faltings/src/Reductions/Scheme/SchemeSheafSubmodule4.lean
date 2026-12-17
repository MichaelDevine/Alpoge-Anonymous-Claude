import Mathlib
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

abbrev auxDef_10458 (k : Type u) [Field k] (m : ℕ) (j : Fin m) :=
  AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))

section Coord

variable {X : Scheme.{u}} {k : Type u} [Field k] {q : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

@[reducible] def AuxNs4495.auxDef_10867 (c : AuxNs4495 q U m) (j : Fin m) :
    U.toScheme.presheaf.obj (op ⊤) :=
  c.map.appTop.hom (auxDef_10458 k m j)

end Coord

def schemeDef_256 {P : Scheme.{u}} (V : P.Opens) (p : ↥P) (hp : p ∈ V) : ↥(V.toScheme) :=
  ⟨p, hp⟩

def schemeIdealDef_4 {X : Scheme.{u}} (x : ↥X) : ↥(Spec (X.residueField x)) :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (X.residueField x))

section Pair

variable {P : Scheme.{u}} {k : Type u} [Field k] {q : P ⟶ Spec (CommRingCat.of k)}
  {V : P.Opens} {n : ℕ}

abbrev schemeDef_159 (c₁ c₂ : AuxNs4495 q V n) : Scheme.{u} := pullback c₁.map c₂.map

abbrev auxDef_5355 (c₁ c₂ : AuxNs4495 q V n) : schemeDef_159 c₁ c₂ ⟶ P :=
  pullback.fst c₁.map c₂.map ≫ V.ι

abbrev auxDef_2791 (c₁ c₂ : AuxNs4495 q V n) : schemeDef_159 c₁ c₂ ⟶ P :=
  pullback.snd c₁.map c₂.map ≫ V.ι

theorem aux_lem_7127 (c₁ c₂ : AuxNs4495 q V n) :
    AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) := by
  have : AlgebraicGeometry.Etale c₂.map := c₂.fld_2378
  infer_instance

instance h_step_9054 (c₁ c₂ : AuxNs4495 q V n) :
    AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) :=
  aux_lem_7127 c₁ c₂

theorem aux_lem_8298 (c₁ c₂ : AuxNs4495 q V n) :
    AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) := by
  have h1 : AlgebraicGeometry.Etale c₁.map := c₁.fld_2378
  have h2 : AlgebraicGeometry.Etale c₂.map := c₂.fld_2378
  exact inferInstance

instance h_step_28552 (c₁ c₂ : AuxNs4495 q V n) :
    AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) :=
  aux_lem_8298 c₁ c₂

private theorem of_scheme_lem_7 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : AlgebraicGeometry.Etale f) (hg : AlgebraicGeometry.Etale g) :
    AlgebraicGeometry.Etale (f ≫ g) := by
  have := hf
  have := hg
  infer_instance

theorem aux_lem_3128 (c₁ c₂ : AuxNs4495 q V n) :
    AlgebraicGeometry.Etale (auxDef_5355 c₁ c₂) := by
  have h₁ : AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) :=
    aux_lem_7127 c₁ c₂
  have h₂ : AlgebraicGeometry.Etale V.ι := inferInstance
  show AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map ≫ V.ι)
  exact of_scheme_lem_7 _ _ h₁ h₂

instance h_step_49440 (c₁ c₂ : AuxNs4495 q V n) :
    AlgebraicGeometry.Etale (auxDef_5355 c₁ c₂) :=
  aux_lem_3128 c₁ c₂

theorem aux_lem_29617 (c₁ c₂ : AuxNs4495 q V n) :
    AlgebraicGeometry.Etale (auxDef_2791 c₁ c₂) := by
  have h₁ : AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) :=
    aux_lem_8298 c₁ c₂
  have h₂ : AlgebraicGeometry.Etale V.ι := inferInstance
  show AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map ≫ V.ι)
  exact of_scheme_lem_7 _ _ h₁ h₂

instance h_step_47707 (c₁ c₂ : AuxNs4495 q V n) :
    AlgebraicGeometry.Etale (auxDef_2791 c₁ c₂) :=
  aux_lem_29617 c₁ c₂

theorem aux_eq_lem_5249 (c₁ c₂ : AuxNs4495 q V n) :
    pullback.fst c₁.map c₂.map ≫ c₁.map = pullback.snd c₁.map c₂.map ≫ c₂.map :=
  pullback.condition

private theorem eq_of_scheme_lem_387 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : C.presheaf.obj (op ⊤)) :
    (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := rfl

theorem aux_lem_23305 (c₁ c₂ : AuxNs4495 q V n) (j : Fin n) :
    (pullback.fst c₁.map c₂.map).appTop.hom (c₁.auxDef_10867 j) =
      (pullback.snd c₁.map c₂.map).appTop.hom (c₂.auxDef_10867 j) := by
  have h : (pullback.fst c₁.map c₂.map ≫ c₁.map).appTop.hom (auxDef_10458 k n j)
      = (pullback.snd c₁.map c₂.map ≫ c₂.map).appTop.hom (auxDef_10458 k n j) := by
    rw [pullback.condition]
  rw [eq_of_scheme_lem_387, eq_of_scheme_lem_387] at h
  exact h

theorem aux_eq_lem_14078 (c₁ c₂ : AuxNs4495 q V n) :
    auxDef_5355 c₁ c₂ ≫ q = auxDef_2791 c₁ c₂ ≫ q := by
  have h : (pullback.fst c₁.map c₂.map ≫ c₁.map) ≫ schemeDef_107 k n
      = (pullback.snd c₁.map c₂.map ≫ c₂.map) ≫ schemeDef_107 k n := by
    rw [pullback.condition]
  rw [Category.assoc, Category.assoc] at h
  rw [c₁.fld_2632, c₂.fld_2632] at h
  simpa only [Category.assoc] using h

theorem comap_of_finset_lem_2 (c₁ c₂ : AuxNs4495 q V n) (S : Finset (Fin n)) :
    (c₁.finsetDef_119 S).comap (pullback.fst c₁.map c₂.map) =
      (c₂.finsetDef_119 S).comap (pullback.snd c₁.map c₂.map) := by
  rw [c₁.comap_eq_of_scheme_finset_lem_2 S, c₂.comap_eq_of_scheme_finset_lem_2 S, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, pullback.condition]

abbrev auxDef_828 (c₁ c₂ : AuxNs4495 q V n) (p : ↥P) (hp : p ∈ V) : Prop :=
  V.toScheme.fromSpecResidueField (schemeDef_256 V p hp) ≫ c₁.map =
    V.toScheme.fromSpecResidueField (schemeDef_256 V p hp) ≫ c₂.map

def schemeDef_85 (c₁ c₂ : AuxNs4495 q V n) (p : ↥P) (hp : p ∈ V)
    (h : auxDef_828 c₁ c₂ p hp) :
    Spec (V.toScheme.residueField (schemeDef_256 V p hp)) ⟶ schemeDef_159 c₁ c₂ :=
  pullback.lift (V.toScheme.fromSpecResidueField (schemeDef_256 V p hp))
    (V.toScheme.fromSpecResidueField (schemeDef_256 V p hp)) h

@[simp] theorem aux_lem_5939 (c₁ c₂ : AuxNs4495 q V n) (p : ↥P) (hp : p ∈ V)
    (h : auxDef_828 c₁ c₂ p hp) :
    schemeDef_85 c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map =
      V.toScheme.fromSpecResidueField (schemeDef_256 V p hp) :=
  pullback.lift_fst _ _ _

@[simp] theorem aux_lem_24906 (c₁ c₂ : AuxNs4495 q V n) (p : ↥P) (hp : p ∈ V)
    (h : auxDef_828 c₁ c₂ p hp) :
    schemeDef_85 c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map =
      V.toScheme.fromSpecResidueField (schemeDef_256 V p hp) :=
  pullback.lift_snd _ _ _

@[simp] theorem of_scheme_lem_371 {W : Scheme.{u}} (c₁ c₂ : AuxNs4495 q V n) (p : ↥P)
    (hp : p ∈ V) (h : auxDef_828 c₁ c₂ p hp) (g : V.toScheme ⟶ W) :
    schemeDef_85 c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map ≫ g =
      V.toScheme.fromSpecResidueField (schemeDef_256 V p hp) ≫ g := by
  rw [← Category.assoc, aux_lem_5939]

@[simp] theorem of_scheme_lem_170 {W : Scheme.{u}} (c₁ c₂ : AuxNs4495 q V n) (p : ↥P)
    (hp : p ∈ V) (h : auxDef_828 c₁ c₂ p hp) (g : V.toScheme ⟶ W) :
    schemeDef_85 c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map ≫ g =
      V.toScheme.fromSpecResidueField (schemeDef_256 V p hp) ≫ g := by
  rw [← Category.assoc, aux_lem_24906]

def auxDef_4019 (c₁ c₂ : AuxNs4495 q V n) (p : ↥P) (hp : p ∈ V)
    (h : auxDef_828 c₁ c₂ p hp) : ↥(schemeDef_159 c₁ c₂) :=
  (schemeDef_85 c₁ c₂ p hp h).base (schemeIdealDef_4 (schemeDef_256 V p hp))

theorem aux_eq_lem_5088 (c₁ c₂ : AuxNs4495 q V n) (p : ↥P) (hp : p ∈ V)
    (h : auxDef_828 c₁ c₂ p hp) :
    (auxDef_5355 c₁ c₂).base (auxDef_4019 c₁ c₂ p hp h) = p := by
  have aux_sym_6822 : (V.toScheme.fromSpecResidueField (schemeDef_256 V p hp)).base
      (schemeIdealDef_4 (schemeDef_256 V p hp)) = schemeDef_256 V p hp := by
    simp
  have e : (schemeDef_85 c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map).base
      (schemeIdealDef_4 (schemeDef_256 V p hp)) = schemeDef_256 V p hp := by
    rw [aux_lem_5939]
    exact aux_sym_6822
  have key : (pullback.fst c₁.map c₂.map).base (auxDef_4019 c₁ c₂ p hp h)
      = schemeDef_256 V p hp := e
  have aux_sym_4295 : V.ι.base ((pullback.fst c₁.map c₂.map).base (auxDef_4019 c₁ c₂ p hp h))
      = V.ι.base (schemeDef_256 V p hp) := by rw [key]
  exact aux_sym_4295

private theorem eq_of_scheme_lem_143 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : ↥A) : (f ≫ g).base x = g.base (f.base x) := rfl

theorem aux_eq_lem_16353 (c₁ c₂ : AuxNs4495 q V n) (p : ↥P) (hp : p ∈ V)
    (h : auxDef_828 c₁ c₂ p hp) :
    (auxDef_2791 c₁ c₂).base (auxDef_4019 c₁ c₂ p hp h) = p := by
  have key := of_scheme_lem_170 c₁ c₂ p hp h V.ι
  have e1 : (V.toScheme.fromSpecResidueField (schemeDef_256 V p hp)).base
      (schemeIdealDef_4 (schemeDef_256 V p hp)) = schemeDef_256 V p hp := by
    simp
  have e2 : V.ι.base (schemeDef_256 V p hp) = p := rfl
  have hA := eq_of_scheme_lem_143 (schemeDef_85 c₁ c₂ p hp h)
      (pullback.snd c₁.map c₂.map ≫ V.ι) (schemeIdealDef_4 (schemeDef_256 V p hp))
  have hB := eq_of_scheme_lem_143
      (V.toScheme.fromSpecResidueField (schemeDef_256 V p hp)) V.ι
      (schemeIdealDef_4 (schemeDef_256 V p hp))
  have h3 : (schemeDef_85 c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map ≫ V.ι).base
        (schemeIdealDef_4 (schemeDef_256 V p hp))
      = (V.toScheme.fromSpecResidueField (schemeDef_256 V p hp) ≫ V.ι).base
        (schemeIdealDef_4 (schemeDef_256 V p hp)) := by
    rw [key]
  exact hA.symm.trans (h3.trans (hB.trans ((congrArg (fun z => V.ι.base z) e1).trans e2)))

theorem scheme_eq_lem_17 (c₁ c₂ : AuxNs4495 q V n) (p : ↥P) (hp : p ∈ V)
    (h : auxDef_828 c₁ c₂ p hp) :
    ∃ (K : CommRingCat.{u}), IsField K ∧
      ∃ (f : Spec K ⟶ schemeDef_159 c₁ c₂) (y : ↥(Spec K)),
        f.base y = auxDef_4019 c₁ c₂ p hp h ∧
          f ≫ auxDef_5355 c₁ c₂ = f ≫ auxDef_2791 c₁ c₂ := by
  refine ⟨V.toScheme.residueField (schemeDef_256 V p hp), Field.toIsField _,
    schemeDef_85 c₁ c₂ p hp h, schemeIdealDef_4 (schemeDef_256 V p hp), rfl, ?_⟩
  show schemeDef_85 c₁ c₂ p hp h ≫ (pullback.fst c₁.map c₂.map ≫ V.ι) =
      schemeDef_85 c₁ c₂ p hp h ≫ (pullback.snd c₁.map c₂.map ≫ V.ι)
  rw [of_scheme_lem_371, of_scheme_lem_170]

private theorem eq_of_scheme_lem_289 {K : Type u} [Field K] {m : ℕ} {Z : Scheme.{u}}
    (f g : Z ⟶ schemeDef_157 K m)
    (h₁ : f ≫ schemeDef_107 K m = g ≫ schemeDef_107 K m)
    (h₂ : ∀ i : ULift.{u} (Fin m),
      f.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of K)) i) =
        g.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of K)) i)) :
    f = g := by
  apply AffineSpace.hom_ext
  · exact h₁
  · exact h₂

private theorem of_local_ring_lem_9 {R : Type u} [CommRing R] [IsLocalRing R] {a : R}
    (ha : a ∈ IsLocalRing.maximalIdeal R) : ¬ IsUnit a :=
  (IsLocalRing.mem_maximalIdeal a).mp ha

private theorem eq_zero_of_scheme_lem_11 {X : Scheme.{u}} (x : ↥X)
    (t : Γ(Spec (X.residueField x), ⊤)) (ht : ¬ IsUnit t) : t = 0 := by
  have h2 : (Scheme.ΓSpecIso (X.residueField x)).inv.hom
      ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t) = t := by
    have e1 := congrArg CommRingCat.Hom.hom
      (Iso.hom_inv_id (Scheme.ΓSpecIso (X.residueField x)))
    rw [CommRingCat.hom_comp, CommRingCat.hom_id] at e1
    exact DFunLike.congr_fun e1 t
  by_contra aux_sym_8036
  have h_step_10306 : (Scheme.ΓSpecIso (X.residueField x)).hom.hom t ≠ 0 := by
    intro h0
    apply aux_sym_8036
    rw [← h2, h0]
    exact map_zero _
  have hu : IsUnit ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t) :=
    isUnit_iff_ne_zero.mpr h_step_10306
  have hu2 : IsUnit ((Scheme.ΓSpecIso (X.residueField x)).inv.hom
      ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t)) :=
    hu.map (Scheme.ΓSpecIso (X.residueField x)).inv.hom
  rw [h2] at hu2
  exact ht hu2

private theorem eq_zero_of_scheme_local_ring_lem {X : Scheme.{u}} (x : ↥X)
    (hx : x ∈ (⊤ : X.Opens)) (s : Γ(X, ⊤))
    (hs : (X.presheaf.germ ⊤ x hx).hom s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    (X.fromSpecResidueField x).appTop.hom s = 0 := by
  have hxb : x ∉ X.basicOpen s := fun hmem =>
    of_local_ring_lem_9 hs ((X.mem_basicOpen_top s x).1 hmem)
  have hy : (X.fromSpecResidueField x).base (schemeIdealDef_4 x) = x := by simp
  have h_step_121 : schemeIdealDef_4 x ∉ (Spec (X.residueField x)).basicOpen
      ((X.fromSpecResidueField x).appTop.hom s) := by
    intro hmem
    have h1 : schemeIdealDef_4 x ∈ (X.fromSpecResidueField x) ⁻¹ᵁ (X.basicOpen s) := by
      rw [Scheme.preimage_basicOpen]
      exact hmem
    have h2 : (X.fromSpecResidueField x).base (schemeIdealDef_4 x) ∈ X.basicOpen s := h1
    rw [hy] at h2
    exact hxb h2
  have h_step_13830 : ¬ IsUnit ((X.fromSpecResidueField x).appTop.hom s) := by
    intro hu
    apply h_step_121
    rw [Scheme.mem_basicOpen_top]
    exact hu.map
      ((Spec (X.residueField x)).presheaf.germ ⊤ (schemeIdealDef_4 x) (by trivial)).hom
  exact eq_zero_of_scheme_lem_11 x _ h_step_13830

theorem of_local_ring_lem_12 (c₁ c₂ : AuxNs4495 q V n) (p : ↥P)
    (hp : p ∈ V)
    (h : ∀ j : Fin n,
      (V.toScheme.presheaf.germ ⊤ (schemeDef_256 V p hp) (by trivial)).hom
          (c₁.auxDef_10867 j - c₂.auxDef_10867 j) ∈
        IsLocalRing.maximalIdeal (V.toScheme.presheaf.stalk (schemeDef_256 V p hp))) :
    auxDef_828 c₁ c₂ p hp := by
  have aux_sym_3171 : (V.toScheme.fromSpecResidueField (schemeDef_256 V p hp) ≫ c₁.map) ≫
        schemeDef_107 k n =
      (V.toScheme.fromSpecResidueField (schemeDef_256 V p hp) ≫ c₂.map) ≫
        schemeDef_107 k n := by
    rw [Category.assoc, Category.assoc, c₁.fld_2632, c₂.fld_2632]
  refine eq_of_scheme_lem_289 _ _ aux_sym_3171 ?_
  rintro ⟨j⟩
  have h0 := eq_zero_of_scheme_local_ring_lem (schemeDef_256 V p hp) (by trivial)
    (c₁.auxDef_10867 j - c₂.auxDef_10867 j) (h j)
  rw [map_sub, sub_eq_zero] at h0
  rw [eq_of_scheme_lem_387, eq_of_scheme_lem_387]
  exact h0

end Pair

theorem ideal_le_of_ring_hom_lem {R S : Type*} [CommRing R] [CommRing S]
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

theorem ideal_eq_of_ring_hom_lem_2 {R S : Type*} [CommRing R] [CommRing S]
    (φ ψ : R →+* S) (J : Ideal R)
    (h₁ : ∀ a ∈ J, φ a - ψ a ∈ Ideal.map ψ J)
    (h₂ : ∀ a ∈ J, ψ a - φ a ∈ Ideal.map φ J) :
    Ideal.map φ J = Ideal.map ψ J :=
  le_antisymm (ideal_le_of_ring_hom_lem φ ψ J h₁) (ideal_le_of_ring_hom_lem ψ φ J h₂)

section h_step_43754

variable {P : Scheme.{u}} {k : Type u} [Field k] {q : P ⟶ Spec (CommRingCat.of k)}
  {V : P.Opens} {n : ℕ}

def auxDef_6919 (c₁ c₂ : AuxNs4495 q V n) (p : ↥P) (hp : p ∈ V)
    (h : auxDef_828 c₁ c₂ p hp) :
    P.presheaf.stalk p ⟶ (schemeDef_159 c₁ c₂).presheaf.stalk (auxDef_4019 c₁ c₂ p hp h) :=
  eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
      (aux_eq_lem_5088 c₁ c₂ p hp h).symm) ≫
    (auxDef_5355 c₁ c₂).stalkMap (auxDef_4019 c₁ c₂ p hp h)

def auxDef_9179 (c₁ c₂ : AuxNs4495 q V n) (p : ↥P) (hp : p ∈ V)
    (h : auxDef_828 c₁ c₂ p hp) :
    P.presheaf.stalk p ⟶ (schemeDef_159 c₁ c₂).presheaf.stalk (auxDef_4019 c₁ c₂ p hp h) :=
  eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
      (aux_eq_lem_16353 c₁ c₂ p hp h).symm) ≫
    (auxDef_2791 c₁ c₂).stalkMap (auxDef_4019 c₁ c₂ p hp h)

theorem aux_lem_13158 (c₁ c₂ : AuxNs4495 q V n) (p : ↥P) (hp : p ∈ V)
    (h : auxDef_828 c₁ c₂ p hp) :
    auxDef_6919 c₁ c₂ p hp h =
      eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
          (aux_eq_lem_5088 c₁ c₂ p hp h).symm) ≫
        (auxDef_5355 c₁ c₂).stalkMap (auxDef_4019 c₁ c₂ p hp h) := rfl

theorem aux_lem_15222 (c₁ c₂ : AuxNs4495 q V n) (p : ↥P) (hp : p ∈ V)
    (h : auxDef_828 c₁ c₂ p hp) :
    auxDef_9179 c₁ c₂ p hp h =
      eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
          (aux_eq_lem_16353 c₁ c₂ p hp h).symm) ≫
        (auxDef_2791 c₁ c₂).stalkMap (auxDef_4019 c₁ c₂ p hp h) := rfl

theorem ideal_eq_lem_71 (c₁ c₂ : AuxNs4495 q V n) (p : ↥P) (hp : p ∈ V)
    (h : auxDef_828 c₁ c₂ p hp) (J : Ideal ↥(P.presheaf.stalk p))
    (h₁ : ∀ a ∈ J, (auxDef_6919 c₁ c₂ p hp h).hom a
        - (auxDef_9179 c₁ c₂ p hp h).hom a
        ∈ Ideal.map (auxDef_9179 c₁ c₂ p hp h).hom J)
    (h₂ : ∀ a ∈ J, (auxDef_9179 c₁ c₂ p hp h).hom a
        - (auxDef_6919 c₁ c₂ p hp h).hom a
        ∈ Ideal.map (auxDef_6919 c₁ c₂ p hp h).hom J) :
    Ideal.map (auxDef_6919 c₁ c₂ p hp h).hom J
      = Ideal.map (auxDef_9179 c₁ c₂ p hp h).hom J :=
  ideal_eq_of_ring_hom_lem_2 _ _ J h₁ h₂

theorem ideal_eq_lem_24 (c₁ c₂ : AuxNs4495 q V n) (p : ↥P)
    (hp : p ∈ V) (h : auxDef_828 c₁ c₂ p hp) (J : Ideal ↥(P.presheaf.stalk p))
    (M : Ideal ↥((schemeDef_159 c₁ c₂).presheaf.stalk (auxDef_4019 c₁ c₂ p hp h)))
    (hM : ∀ a : ↥(P.presheaf.stalk p), (auxDef_6919 c₁ c₂ p hp h).hom a
        - (auxDef_9179 c₁ c₂ p hp h).hom a ∈ M)
    (hM₁ : M ≤ Ideal.map (auxDef_9179 c₁ c₂ p hp h).hom J)
    (hM₂ : M ≤ Ideal.map (auxDef_6919 c₁ c₂ p hp h).hom J) :
    Ideal.map (auxDef_6919 c₁ c₂ p hp h).hom J
      = Ideal.map (auxDef_9179 c₁ c₂ p hp h).hom J := by
  refine ideal_eq_lem_71 c₁ c₂ p hp h J (fun a _ => hM₁ (hM a))
    (fun a _ => ?_)
  have hneg : -((auxDef_6919 c₁ c₂ p hp h).hom a
      - (auxDef_9179 c₁ c₂ p hp h).hom a) ∈ M := Submodule.neg_mem M (hM a)
  rw [neg_sub] at hneg
  exact hM₂ hneg

end h_step_43754

end AuxNs6572
