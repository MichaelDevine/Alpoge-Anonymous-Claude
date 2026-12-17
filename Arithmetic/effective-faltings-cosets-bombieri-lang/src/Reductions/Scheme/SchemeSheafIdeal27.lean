import Mathlib
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

abbrev schemeSheafComapDef_13 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens) :
    U.toScheme.IdealSheafData :=
  I.comap U.ι

theorem comap_eq_of_scheme_sheaf_lem_196 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens) :
    schemeSheafComapDef_13 I U = I.comap U.ι := rfl

theorem iff_of_scheme_sheaf_lem_37 {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.Opens) :
    schemeSheafComapDef_13 I U = ⊤ ↔ ∀ x : X, x ∈ U → x ∉ I.support := by
  have hbot : ((⊥ : TopologicalSpace.Closeds U.toScheme) : Set U.toScheme) = ∅ := rfl
  have h_step_12719 : ∀ A : TopologicalSpace.Closeds U.toScheme,
      (A = ⊥ ↔ ∀ y : U.toScheme, y ∉ A) := by
    intro A
    constructor
    · rintro rfl y hy
      have hy' : y ∈ ((⊥ : TopologicalSpace.Closeds U.toScheme) : Set U.toScheme) := hy
      rw [hbot] at hy'
      exact hy'
    · intro aux_sym_3246
      have hA : (A : Set U.toScheme) = ∅ :=
        Set.Subset.antisymm (fun y hy => absurd hy (aux_sym_3246 y)) (Set.empty_subset _)
      exact SetLike.coe_injective (hA.trans hbot.symm)
  have key : ∀ (x : X) (hx : x ∈ U),
      ((⟨x, hx⟩ : U.toScheme) ∈ (I.comap U.ι).support ↔ x ∈ I.support) := by
    intro x hx
    simp only [Scheme.IdealSheafData.support_comap]
    rfl
  rw [comap_eq_of_scheme_sheaf_lem_196]
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, h_step_12719]
  constructor
  · intro h x hx hmem
    exact h ⟨x, hx⟩ ((key x hx).mpr hmem)
  · rintro h ⟨x, hx⟩ hy
    exact h x hx ((key x hx).mp hy)

theorem comap_eq_of_scheme_sheaf_lem_30 {X : Scheme.{u}} (I : X.IdealSheafData)
    {U V : X.Opens} (h : V ≤ U) :
    schemeSheafComapDef_13 I V = (schemeSheafComapDef_13 I U).comap (X.homOfLE h) := by
  have hcomp : X.homOfLE h ≫ U.ι = V.ι := by simp
  show I.comap V.ι = (I.comap U.ι).comap (X.homOfLE h)
  rw [← Scheme.IdealSheafData.comap_comp, hcomp]

theorem eq_of_scheme_sheaf_lem_325 {X : Scheme.{u}} {I J : X.IdealSheafData} {U V : X.Opens}
    (h : V ≤ U) (hU : schemeSheafComapDef_13 I U = schemeSheafComapDef_13 J U) :
    schemeSheafComapDef_13 I V = schemeSheafComapDef_13 J V := by
  rw [comap_eq_of_scheme_sheaf_lem_30 I h,
    comap_eq_of_scheme_sheaf_lem_30 J h, hU]

theorem comap_eq_of_scheme_sheaf_lem_215 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    schemeSheafComapDef_13 (I.comap f) V = (schemeSheafComapDef_13 I U).comap (f.resLE U V h) := by
  have hcomp : f.resLE U V h ≫ U.ι = V.ι ≫ f := by simp
  show (I.comap f).comap V.ι = (I.comap U.ι).comap (f.resLE U V h)
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcomp]

abbrev schemeSheafDef_67 {X : Scheme.{u}} (I : X.IdealSheafData) : TopologicalSpace.Closeds X :=
  I.support

theorem eq_of_scheme_sheaf_lem_294 {X : Scheme.{u}} (I : X.IdealSheafData) :
    schemeSheafDef_67 I = I.support := rfl

def schemeSheafDef_19 {X : Scheme.{u}} (I J : X.IdealSheafData) : Prop := I ≤ J

theorem iff_of_scheme_sheaf_lem_14 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    schemeSheafDef_19 I J ↔ I ≤ J := Iff.rfl

theorem of_scheme_sheaf_lem_127 {X : Scheme.{u}} (I : X.IdealSheafData) : schemeSheafDef_19 I I :=
  le_refl I

theorem of_scheme_sheaf_lem_305 {X : Scheme.{u}} (I : X.IdealSheafData) : schemeSheafDef_19 I ⊤ :=
  le_top

def AuxNs2963 {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ T ∈ irreducibleComponents (↥X), ¬ T ⊆ (I.support : Set ↥X)

theorem iff_of_scheme_sheaf_lem {X : Scheme.{u}} (I : X.IdealSheafData) :
    AuxNs2963 I ↔ ∀ T ∈ irreducibleComponents (↥X), ¬ T ⊆ (I.support : Set ↥X) :=
  Iff.rfl

def schemeSheafDef_14 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) : Prop :=
  AuxNs5008 D ∧ AlgebraicGeometry.Smooth (D.subschemeι ≫ p)

theorem iff_of_scheme_sheaf_lem_36 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) :
    schemeSheafDef_14 p D ↔
      AuxNs5008 D ∧ AlgebraicGeometry.Smooth (D.subschemeι ≫ p) :=
  Iff.rfl

abbrev schemeDef_157 (k : Type u) [Field k] (m : ℕ) : Scheme.{u} :=
  AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k))

abbrev schemeDef_107 (k : Type u) [Field k] (m : ℕ) :
    schemeDef_157 k m ⟶ Spec (CommRingCat.of k) :=
  (schemeDef_157 k m ↘ Spec (CommRingCat.of k))

structure AuxNs4495 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (m : ℕ) : Type u where
  map : U.toScheme ⟶ schemeDef_157 k m
  fld_2632 : map ≫ schemeDef_107 k m = U.ι ≫ p
  fld_2378 : AlgebraicGeometry.Etale map

def schemeSheafIdealDef (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (schemeDef_157 k m).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.span
      ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
        (S : Set (Fin m))))

theorem scheme_sheaf_of_finset_lem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    schemeSheafIdealDef k m S =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span
          ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
            (S : Set (Fin m)))) := rfl

def AuxNs4495.finsetDef_119 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : AuxNs4495 p U m) (S : Finset (Fin m)) : U.toScheme.IdealSheafData :=
  (schemeSheafIdealDef k m S).comap c.map

theorem AuxNs4495.comap_eq_of_scheme_finset_lem_2 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : AuxNs4495 p U m) (S : Finset (Fin m)) :
    c.finsetDef_119 S = (schemeSheafIdealDef k m S).comap c.map := rfl

def AuxNs6368 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (x : X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : AuxNs4495 p U m) (a : ℕ → Option (Fin m)),
    (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
    (∀ i, ∀ h : i < E.length, a i = none → schemeSheafComapDef_13 (E[i]'h) U = ⊤) ∧
    (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
      schemeSheafComapDef_13 (E[i]'h) U = c.finsetDef_119 {t})

def AuxNs918 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) : Prop :=
  (∀ D ∈ E, schemeSheafDef_14 p D) ∧ ∀ x : X, AuxNs6368 p E x

theorem iff_of_scheme_sheaf_lem_39 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) :
    AuxNs918 p E ↔
      (∀ D ∈ E, schemeSheafDef_14 p D) ∧ ∀ x : X, AuxNs6368 p E x :=
  Iff.rfl

def AuxNs3933 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) : Prop :=
  ∀ x ∈ Z.support,
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : AuxNs4495 p U m) (a : ℕ → Option (Fin m))
      (S : Finset (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → schemeSheafComapDef_13 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        schemeSheafComapDef_13 (E[i]'h) U = c.finsetDef_119 {t}) ∧
      schemeSheafComapDef_13 Z U = c.finsetDef_119 S

theorem finset_option_iff_of_scheme_lem_2 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    AuxNs3933 p Z E ↔
      ∀ x ∈ Z.support,
        ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : AuxNs4495 p U m) (a : ℕ → Option (Fin m))
          (S : Finset (Fin m)),
          (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
          (∀ i, ∀ h : i < E.length, a i = none → schemeSheafComapDef_13 (E[i]'h) U = ⊤) ∧
          (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
            schemeSheafComapDef_13 (E[i]'h) U = c.finsetDef_119 {t}) ∧
          schemeSheafComapDef_13 Z U = c.finsetDef_119 S :=
  Iff.rfl

theorem AuxNs3933.aux_lem_7012 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {E : List X.IdealSheafData} (h : AuxNs3933 p Z E) {x : X} (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : AuxNs4495 p U m) (a : ℕ → Option (Fin m))
      (S : Finset (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → schemeSheafComapDef_13 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        schemeSheafComapDef_13 (E[i]'h) U = c.finsetDef_119 {t}) ∧
      schemeSheafComapDef_13 Z U = c.finsetDef_119 S :=
  h x hx

theorem finset_option_iff_of_scheme_lem {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    AuxNs3933 p Z E ↔
      ∀ x ∈ Z.support,
        ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : AuxNs4495 p U m) (S : Finset (Fin m)),
          schemeSheafComapDef_13 Z U = c.finsetDef_119 S ∧
          ∃ a : ℕ → Option (Fin m),
            (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
            (∀ i, ∀ h : i < E.length, a i = none → schemeSheafComapDef_13 (E[i]'h) U = ⊤) ∧
            (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
              schemeSheafComapDef_13 (E[i]'h) U = c.finsetDef_119 {t}) := by
  constructor
  · intro h x hx
    obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := h x hx
    exact ⟨U, hU, m, c, S, h4, a, h1, h2, h3⟩
  · intro h x hx
    obtain ⟨U, hU, m, c, S, h4, a, h1, h2, h3⟩ := h x hx
    exact ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩

theorem of_scheme_sheaf_lem_299 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {E : List X.IdealSheafData}
    (h : ∀ x ∈ Z.support,
      ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : AuxNs4495 p U m) (a : ℕ → Option (Fin m))
        (S : Finset (Fin m)),
        (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
        (∀ i, ∀ h : i < E.length, a i = none → schemeSheafComapDef_13 (E[i]'h) U = ⊤) ∧
        (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
          schemeSheafComapDef_13 (E[i]'h) U = c.finsetDef_119 {t}) ∧
        schemeSheafComapDef_13 Z U = c.finsetDef_119 S) :
    AuxNs3933 p Z E :=
  h

theorem of_scheme_sheaf_lem_128 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {E : List X.IdealSheafData} {x : X}
    (h : ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : AuxNs4495 p U m) (a : ℕ → Option (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → schemeSheafComapDef_13 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        schemeSheafComapDef_13 (E[i]'h) U = c.finsetDef_119 {t})) :
    AuxNs6368 p E x :=
  h

theorem AuxNs6368.aux_lem_7012 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {E : List X.IdealSheafData} {x : X}
    (h : AuxNs6368 p E x) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : AuxNs4495 p U m) (a : ℕ → Option (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → schemeSheafComapDef_13 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        schemeSheafComapDef_13 (E[i]'h) U = c.finsetDef_119 {t}) :=
  h

theorem AuxNs3933.finset_option_lt_of_scheme_lem_2 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {H : X.IdealSheafData} {E : List X.IdealSheafData}
    (h : AuxNs3933 p Z (H :: E)) {x : X} (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : AuxNs4495 p U m) (S : Finset (Fin m))
      (aH : Option (Fin m)) (a : ℕ → Option (Fin m)),
      schemeSheafComapDef_13 Z U = c.finsetDef_119 S ∧
      (aH = none → schemeSheafComapDef_13 H U = ⊤) ∧
      (∀ t : Fin m, aH = some t → schemeSheafComapDef_13 H U = c.finsetDef_119 {t}) ∧
      (∀ i, ∀ h : i < E.length, a i = none → schemeSheafComapDef_13 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        schemeSheafComapDef_13 (E[i]'h) U = c.finsetDef_119 {t}) ∧
      (∀ i < E.length, ∀ t : Fin m, a i = some t → aH ≠ some t) ∧
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) := by
  obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := h x hx
  have aux_sym_6647 : 0 < (H :: E).length := by simp
  refine ⟨U, hU, m, c, S, a 0, fun i => a (i + 1), h4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hres := h2 0 aux_sym_6647 h0
    simpa using hres
  · intro t ht
    have hres := h3 0 aux_sym_6647 t ht
    simpa using hres
  · intro i hi hni
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hres := h2 (i + 1) hi' hni
    simpa using hres
  · intro i hi t ht
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hres := h3 (i + 1) hi' t ht
    simpa using hres
  · intro i hi t ht hc
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have := h1 (i + 1) hi' 0 aux_sym_6647 t ht hc
    omega
  · intro i hi j hj t hti aux_sym_3332
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hj' : j + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have := h1 (i + 1) hi' (j + 1) hj' t hti aux_sym_3332
    omega

theorem AuxNs6368.aux_decl_56 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : X.IdealSheafData} {L : List X.IdealSheafData}
    {x : X} (h : AuxNs6368 p (D :: L) x) : AuxNs6368 p [D] x := by
  obtain ⟨U, hU, m, c, a, h1, h2, h3⟩ := h
  have aux_sym_6647 : 0 < (D :: L).length := by simp
  refine ⟨U, hU, m, c, a, ?_, ?_, ?_⟩
  · intro i hi j hj t hti aux_sym_3332
    simp only [List.length_singleton] at hi hj
    omega
  · intro i hi hni
    simp only [List.length_singleton] at hi
    have aux_sym_8999 : i = 0 := by omega
    subst aux_sym_8999
    have := h2 0 aux_sym_6647 hni
    simpa using this
  · intro i hi t ht
    simp only [List.length_singleton] at hi
    have aux_sym_8999 : i = 0 := by omega
    subst aux_sym_8999
    have := h3 0 aux_sym_6647 t ht
    simpa using this

theorem AuxNs918.aux_decl_56 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : X.IdealSheafData} {L : List X.IdealSheafData}
    (h : AuxNs918 p (D :: L)) : AuxNs918 p [D] := by
  refine ⟨?_, fun x => (h.2 x).aux_decl_56⟩
  intro D' hD'
  simp only [List.mem_singleton] at hD'
  subst hD'
  exact h.1 D' (by simp)

end AuxNs6572
