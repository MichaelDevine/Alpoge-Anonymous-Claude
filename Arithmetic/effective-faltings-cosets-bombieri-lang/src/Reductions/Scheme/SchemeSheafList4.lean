import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem AuxNs5124.aux_lem_439 {A A' B B' : Scheme.{u}} {π : A ⟶ B} {J : B.IdealSheafData}
    (h : AuxNs5124 π J) (hA : A = A') (hB : B = B') :
    AuxNs5124 (eqToHom hA.symm ≫ π ≫ eqToHom hB) (J.comap (eqToHom hB.symm)) := by
  subst hA
  subst hB
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using h

namespace AuxStruct155

variable {X : Scheme.{u}}

theorem aux_eq_lem_6754 (d : AuxStruct155 X) {n n' : ℕ} (h : n = n') :
    proj d n = eqToHom (congrArg d.obj h) ≫ proj d n' := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

variable (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))

def schemeDef_277 (i : ℕ) : Scheme.{u} :=
  if i ≤ s.length then s.obj i else t.obj (i - s.length)

theorem aux_eq_lem_15223 {i : ℕ} (h : i ≤ s.length) : schemeDef_277 s t i = s.obj i := if_pos h

theorem aux_eq_lem_2605 {i : ℕ} (h : s.length < i) :
    schemeDef_277 s t i = t.obj (i - s.length) := if_neg (not_le.2 h)

theorem aux_eq_lem_8438 : schemeDef_277 s t 0 = s.obj 0 := aux_eq_lem_15223 s t (Nat.zero_le _)

theorem aux_eq_lem_7450 {i : ℕ} (h : i < s.length) :
    schemeDef_277 s t (i + 1) = s.obj (i + 1) :=
  aux_eq_lem_15223 s t (by omega)

theorem aux_eq_lem_2653 {i : ℕ} (h : i = s.length) : schemeDef_277 s t i = s.obj s.length := by
  subst h
  exact aux_eq_lem_15223 s t le_rfl

theorem aux_eq_lem_11962 {i : ℕ} (h : i = s.length) :
    schemeDef_277 s t (i + 1) = t.obj 1 := by
  subst h
  have h2 : s.length + 1 - s.length = 1 := by omega
  rw [aux_eq_lem_2605 s t (by omega), h2]

theorem aux_eq_lem_5375 {i : ℕ} (h : s.length < i) :
    schemeDef_277 s t (i + 1) = t.obj (i - s.length + 1) := by
  have h2 : i + 1 - s.length = i - s.length + 1 := by omega
  rw [aux_eq_lem_2605 s t (by omega), h2]

def auxDef_8734 (i : ℕ) : schemeDef_277 s t (i + 1) ⟶ schemeDef_277 s t i :=
  if h : i < s.length then
    eqToHom (aux_eq_lem_7450 s t h) ≫ s.map i ≫ eqToHom (aux_eq_lem_15223 s t (le_of_lt h)).symm
  else if h2 : s.length < i then
    eqToHom (aux_eq_lem_5375 s t h2) ≫ t.map (i - s.length) ≫
      eqToHom (aux_eq_lem_2605 s t h2).symm
  else
    eqToHom (aux_eq_lem_11962 s t (by omega)) ≫ t.map 0 ≫ t.isoZero.hom ≫
      eqToHom (aux_eq_lem_2653 s t (by omega)).symm

def sheafComapDef_3 (i : ℕ) : (schemeDef_277 s t i).IdealSheafData :=
  if h : i < s.length then (s.center i).comap (eqToHom (aux_eq_lem_15223 s t (le_of_lt h)))
  else if h2 : s.length < i then (t.center (i - s.length)).comap (eqToHom (aux_eq_lem_2605 s t h2))
  else ((t.center 0).comap t.isoZero.inv).comap (eqToHom (aux_eq_lem_2653 s t (by omega)))

theorem aux_lem_16453 (i : ℕ) (hi : i < s.length + t.length) :
    AuxNs5124 (auxDef_8734 s t i) (sheafComapDef_3 s t i) := by
  rcases lt_trichotomy i s.length with h | h | h
  · have aux_sym_5060 : auxDef_8734 s t i =
        eqToHom (aux_eq_lem_7450 s t h) ≫ s.map i ≫
          eqToHom (aux_eq_lem_15223 s t (le_of_lt h)).symm := dif_pos h
    have aux_sym_4296 : sheafComapDef_3 s t i =
        (s.center i).comap (eqToHom (aux_eq_lem_15223 s t (le_of_lt h))) := dif_pos h
    rw [aux_sym_5060, aux_sym_4296]
    exact AuxNs5124.aux_lem_439 (s.fld_1324 i h) (aux_eq_lem_7450 s t h).symm
      (aux_eq_lem_15223 s t (le_of_lt h)).symm
  · subst h
    have ht : 0 < t.length := by omega
    have aux_sym_5060 : auxDef_8734 s t s.length =
        eqToHom (aux_eq_lem_11962 s t (rfl : s.length = s.length)) ≫ t.map 0 ≫
          t.isoZero.hom ≫
            eqToHom (aux_eq_lem_2653 s t (rfl : s.length = s.length)).symm :=
      (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
    have aux_sym_4296 : sheafComapDef_3 s t s.length =
        ((t.center 0).comap t.isoZero.inv).comap
          (eqToHom (aux_eq_lem_2653 s t (rfl : s.length = s.length))) :=
      (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
    rw [aux_sym_5060, aux_sym_4296, ← Category.assoc (t.map 0) t.isoZero.hom]
    exact AuxNs5124.aux_lem_439 (AuxNs5124.comap_of_scheme_sheaf_lem_47 (t.fld_1324 0 ht) t.isoZero)
      (aux_eq_lem_11962 s t (rfl : s.length = s.length)).symm
      (aux_eq_lem_2653 s t (rfl : s.length = s.length)).symm
  · have hlt : i - s.length < t.length := by omega
    have aux_sym_5060 : auxDef_8734 s t i =
        eqToHom (aux_eq_lem_5375 s t h) ≫             t.map (i - s.length) ≫
          eqToHom (aux_eq_lem_2605 s t h).symm :=
      (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
    have aux_sym_4296 : sheafComapDef_3 s t i =
        (t.center (i - s.length)).comap (eqToHom (aux_eq_lem_2605 s t h)) :=
      (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
    rw [aux_sym_5060, aux_sym_4296]
    exact AuxNs5124.aux_lem_439 (t.fld_1324 (i - s.length) hlt)
      (aux_eq_lem_5375 s t h).symm (aux_eq_lem_2605           s t h).symm

def auxDef_279 : AuxStruct155 X where
  length := s.length + t.length
  obj := schemeDef_277 s t
  map := auxDef_8734 s t
  isoZero := eqToIso (aux_eq_lem_8438 s t) ≪≫ s.isoZero
  center := sheafComapDef_3 s t
  fld_1324 := fun i hi => aux_lem_16453 s t i hi

@[simp]
theorem aux_lem_27339 : (s.auxDef_279 t).length = s.length + t.length := rfl

theorem aux_eq_lem_461 {i : ℕ} (h : i ≤ s.length) : (s.auxDef_279 t).obj i = s.obj i :=
  aux_eq_lem_15223 s t h

theorem aux_lem_5087 {i : ℕ} (h : s.length < i) :
    (s.auxDef_279 t).obj i = t.obj (i - s.length) :=
  aux_eq_lem_2605 s t h

theorem aux_eq_lem_13217 : (s.auxDef_279 t).obj 0 = s.obj 0 := aux_eq_lem_8438 s t

theorem aux_eq_lem_9351 {i : ℕ} (h : i < s.length) :
    (s.auxDef_279 t).obj (i + 1) = s.obj (i + 1) :=
  aux_eq_lem_7450 s t h

theorem aux_eq_lem_13144 {i : ℕ} (h : s.length < i) :
    (s.auxDef_279 t).obj (i + 1) = t.obj (i - s.length + 1) :=
  aux_eq_lem_5375 s t h

theorem aux_eq_lem_14243 : (s.auxDef_279 t).obj (s.length + 1) = t.obj 1 :=
  aux_eq_lem_11962 s t rfl

theorem aux_lem_22233 (h : 0 < t.length) :
    (s.auxDef_279 t).obj (s.length + t.length) = t.obj t.length := by
  have h2 : s.length + t.length - s.length = t.length := by omega
  show schemeDef_277 s t (s.length + t.length) = t.obj t.length
  rw [aux_eq_lem_2605 s t (by omega), h2]

theorem aux_eq_lem_4964 :
    (s.auxDef_279 t).isoZero.hom = eqToHom (aux_eq_lem_13217 s t) ≫ s.isoZero.hom := rfl

theorem aux_lem_2166 {i : ℕ} (h : i < s.length) :
    (s.auxDef_279 t).map i =
      eqToHom (aux_eq_lem_9351 s t h) ≫ s.map i ≫
        eqToHom (aux_eq_lem_461 s t (le_of_lt h)).symm := by
  exact dif_pos h

theorem aux_lem_32554 {i : ℕ} (h : s.length < i) :
    (s.auxDef_279 t).map i =
      eqToHom (aux_eq_lem_13144 s t h) ≫ t.map (i - s.length) ≫
        eqToHom (aux_lem_5087 s t h).symm := by
  exact (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)

theorem aux_lem_3199 :
    (s.auxDef_279 t).map s.length =
      eqToHom (aux_eq_lem_14243 s t) ≫ t.map 0 ≫ t.isoZero.hom ≫
        eqToHom (aux_eq_lem_461 s t (le_refl s.length)).symm := by
  exact (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))

theorem comap_eq_lem_34 {i : ℕ} (h : i < s.length) :
    (s.auxDef_279 t).center i = (s.center i).comap (eqToHom (aux_eq_lem_461 s t (le_of_lt h))) := by
  exact dif_pos h

theorem comap_lem_29 {i : ℕ} (h : s.length < i) :
    (s.auxDef_279 t).center i =
      (t.center (i - s.length)).comap (eqToHom (aux_lem_5087 s t h)) := by
  exact (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)

theorem comap_lem_33 :
    (s.auxDef_279 t).center s.length =
      ((t.center 0).comap t.isoZero.inv).comap
        (eqToHom (aux_eq_lem_461 s t (le_refl s.length))) := by
  exact (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))

theorem aux_eq_lem_1094 {i : ℕ} (h : i ≤ s.length) :
    proj (s.auxDef_279 t) i = eqToHom (aux_eq_lem_461 s t h) ≫ proj s i := by
  revert h
  induction i with
  | zero =>
    intro _
    rfl
  | succ n ih =>
    intro h
    have hn : n < s.length := h
    rw [aux_sym_4439, ih (le_of_lt hn), aux_lem_2166 s t hn, aux_sym_4439]
    simp

private theorem eq_of_scheme_lem_481 {Y : Scheme.{u}} (d : AuxStruct155 Y) {n n' : ℕ} (h : n = n')
    (e1 : d.obj (n + 1) = d.obj (n' + 1)) (e2 : d.obj n' = d.obj n) :
    d.map n = eqToHom e1 ≫ d.map n' ≫ eqToHom e2 := by
  subst h
  simp

private theorem eq_of_scheme_lem_288 {Y : Scheme.{u}} (a : AuxStruct155 Y)
    (b : AuxStruct155 (a.obj a.length)) (i j : ℕ) (h : i = a.length + j + 1) :
    (a.auxDef_279 b).obj i = b.obj (j + 1) := by
  subst h
  have hgt : a.length < a.length + j + 1 := by omega
  have hsub : a.length + j + 1 - a.length = j + 1 := by omega
  rw [aux_lem_5087 a b hgt, hsub]

private theorem eq_of_scheme_lem_375 {Y : Scheme.{u}} (a : AuxStruct155 Y)
    (b : AuxStruct155 (a.obj a.length)) (i j : ℕ) (h : i = a.length + j + 1)
    (e1 : (a.auxDef_279 b).obj (i + 1) = b.obj (j + 1 + 1))
    (e2 : b.obj (j + 1) = (a.auxDef_279 b).obj i) :
    (a.auxDef_279 b).map i = eqToHom e1 ≫ b.map (j + 1) ≫ eqToHom e2 := by
  subst h
  have hgt : a.length < a.length + j + 1 := by omega
  have hsub : a.length + j + 1 - a.length = j + 1 := by omega
  rw [aux_lem_32554 a b hgt, eq_of_scheme_lem_481 b hsub (by rw [hsub]) (by rw [hsub])]
  simp

private theorem of_scheme_lem_394 {Y : Scheme.{u}} (a : AuxStruct155 Y)
    (b : AuxStruct155 (a.obj a.length)) :
    ∀ (j i : ℕ), i = a.length + j + 1 → ∀ (e : (a.auxDef_279 b).obj i = b.obj (j + 1)),
      proj (a.auxDef_279 b) i = eqToHom e ≫ proj b (j + 1) ≫ proj a a.length := by
  intro j
  induction j with
  | zero =>
      intro i hi e
      have hi' : i = a.length + 1 := by omega
      subst hi'
      rw [aux_sym_4439 (a.auxDef_279 b) a.length, aux_lem_3199 a b,
        aux_eq_lem_1094 a b le_rfl, aux_sym_4439 b 0, aux_eq_lem_45 b]
      simp
  | succ n ih =>
      intro i hi e
      have hi' : i = a.length + n + 1 + 1 := by omega
      subst hi'
      rw [aux_sym_4439 (a.auxDef_279 b) (a.length + n + 1),
        eq_of_scheme_lem_375 a b (a.length + n + 1) n rfl
          (eq_of_scheme_lem_288 a b (a.length + n + 1 + 1) (n + 1) (by omega))
          (eq_of_scheme_lem_288 a b (a.length + n + 1) n rfl).symm,
        ih (a.length + n + 1) rfl (eq_of_scheme_lem_288 a b (a.length + n + 1) n rfl),
        aux_sym_4439 b (n + 1)]
      simp

theorem aux_lem_6845 {i : ℕ} (h : s.length < i) :
    proj (s.auxDef_279 t) i =
      eqToHom (aux_lem_5087 s t h) ≫ proj t (i - s.length) ≫ proj s s.length := by
  obtain ⟨j, rfl⟩ : ∃ j, i = s.length + j + 1 := ⟨i - s.length - 1, by omega⟩
  have hsub : s.length + j + 1 - s.length = j + 1 := by omega
  rw [aux_eq_lem_6754 t hsub,
    of_scheme_lem_394 s t j (s.length + j + 1) rfl
      (eq_of_scheme_lem_288 s t (s.length + j + 1) j rfl)]
  simp

end AuxStruct155

structure SchemeSheafListStruct6 : Prop where
  aux_sym_2465 : ∀ {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ),
    aux_sym_2398 (J.comap e.hom) n = ⇑e.hom.base ⁻¹' aux_sym_2398 J n
  aux_sym_5408 : ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData)
    (F : List Y.IdealSheafData), AuxNs3933 q Z F →
      AuxNs3933 (e.hom ≫ q) (Z.comap e.hom) (F.map (fun D => D.comap e.hom))
  scheme_fld_2 : ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData),
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ q) →
      AlgebraicGeometry.Smooth ((Z.comap e.hom).subschemeι ≫ e.hom ≫ q)
  scheme_fld_10 : ∀ {X X₁ Y : Scheme.{u}} (π : X₁ ⟶ X) (e : X ≅ Y)
    (Z D : Y.IdealSheafData),
    schemeSheafDef_9 (π ≫ e.hom) Z D = schemeSheafDef_9 π (Z.comap e.hom) (D.comap e.hom)

namespace AuxNs3839

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

variable (s : AuxNs3839 p I m E)
  (t : AuxNs3839 (s.proj s.toAuxStruct155.length ≫ p) (s.ideal s.toAuxStruct155.length) m
    (s.boundary s.toAuxStruct155.length))

def auxDef_13977 : AuxStruct155 X := s.toAuxStruct155.auxDef_279 t.toAuxStruct155

@[simp]
theorem aux_eq_lem_5285 :
    (s.auxDef_13977 t).length = s.toAuxStruct155.length + t.toAuxStruct155.length := rfl

theorem aux_eq_lem_9702 {i : ℕ} (h : i ≤ s.toAuxStruct155.length) :
    (s.auxDef_13977 t).obj i = s.toAuxStruct155.obj i :=
  AuxStruct155.aux_eq_lem_461 s.toAuxStruct155 t.toAuxStruct155 h

theorem aux_eq_lem_9295 {i : ℕ} (h : s.toAuxStruct155.length < i) :
    (s.auxDef_13977 t).obj i = t.toAuxStruct155.obj (i - s.toAuxStruct155.length) :=
  AuxStruct155.aux_lem_5087 s.toAuxStruct155 t.toAuxStruct155 h

theorem aux_eq_lem_3226 : (s.auxDef_13977 t).obj 0 = s.toAuxStruct155.obj 0 :=
  AuxStruct155.aux_eq_lem_13217 s.toAuxStruct155 t.toAuxStruct155

theorem aux_eq_lem_5802 {i : ℕ} (h : i < s.toAuxStruct155.length) :
    (s.auxDef_13977 t).obj (i + 1) = s.toAuxStruct155.obj (i + 1) :=
  AuxStruct155.aux_eq_lem_9351 s.toAuxStruct155 t.toAuxStruct155 h

theorem aux_lem_26188 {i : ℕ} (h : s.toAuxStruct155.length < i) :
    (s.auxDef_13977 t).obj (i + 1) =
      t.toAuxStruct155.obj (i - s.toAuxStruct155.length + 1) :=
  AuxStruct155.aux_eq_lem_13144 s.toAuxStruct155 t.toAuxStruct155 h

theorem aux_eq_lem_11412 :
    (s.auxDef_13977 t).obj (s.toAuxStruct155.length + 1) = t.toAuxStruct155.obj 1 :=
  AuxStruct155.aux_eq_lem_14243 s.toAuxStruct155 t.toAuxStruct155

theorem aux_lem_12441 (h : 0 < t.toAuxStruct155.length) :
    (s.auxDef_13977 t).obj (s.toAuxStruct155.length + t.toAuxStruct155.length) =
      t.toAuxStruct155.obj t.toAuxStruct155.length :=
  AuxStruct155.aux_lem_22233 s.toAuxStruct155 t.toAuxStruct155 h

theorem aux_lem_16769 :
    (s.auxDef_13977 t).isoZero.hom =
      eqToHom (aux_eq_lem_3226 s t) ≫ s.toAuxStruct155.isoZero.hom := rfl

theorem aux_lem_948 {i : ℕ} (h : i < s.toAuxStruct155.length) :
    (s.auxDef_13977 t).map i =
      eqToHom (aux_eq_lem_5802 s t h) ≫ s.toAuxStruct155.map i ≫
        eqToHom (aux_eq_lem_9702 s t (le_of_lt h)).symm :=
  AuxStruct155.aux_lem_2166 s.toAuxStruct155 t.toAuxStruct155 h

theorem aux_lem_1265 {i : ℕ} (h : s.toAuxStruct155.length < i) :
    (s.auxDef_13977 t).map i =
      eqToHom (aux_lem_26188 s t h) ≫
        t.toAuxStruct155.map (i - s.toAuxStruct155.length) ≫
        eqToHom (aux_eq_lem_9295 s t h).symm :=
  AuxStruct155.aux_lem_32554 s.toAuxStruct155 t.toAuxStruct155 h

theorem aux_lem_7368 :
    (s.auxDef_13977 t).map s.toAuxStruct155.length =
      eqToHom (aux_eq_lem_11412 s t) ≫ t.toAuxStruct155.map 0 ≫
        t.toAuxStruct155.isoZero.hom ≫
        eqToHom (aux_eq_lem_9702 s t (le_refl s.toAuxStruct155.length)).symm :=
  AuxStruct155.aux_lem_3199 s.toAuxStruct155 t.toAuxStruct155

theorem comap_lem_16 {i : ℕ} (h : i < s.toAuxStruct155.length) :
    (s.auxDef_13977 t).center i =
      (s.toAuxStruct155.center i).comap (eqToHom (aux_eq_lem_9702 s t (le_of_lt h))) :=
  AuxStruct155.comap_eq_lem_34 s.toAuxStruct155 t.toAuxStruct155 h

theorem comap_lem_20 {i : ℕ} (h : s.toAuxStruct155.length < i) :
    (s.auxDef_13977 t).center i =
      (t.toAuxStruct155.center (i - s.toAuxStruct155.length)).comap
        (eqToHom (aux_eq_lem_9295 s t h)) :=
  AuxStruct155.comap_lem_29 s.toAuxStruct155 t.toAuxStruct155 h

theorem comap_lem_48 :
    (s.auxDef_13977 t).center s.toAuxStruct155.length =
      ((t.toAuxStruct155.center 0).comap t.toAuxStruct155.isoZero.inv).comap
        (eqToHom (aux_eq_lem_9702 s t (le_refl s.toAuxStruct155.length))) :=
  AuxStruct155.comap_lem_33 s.toAuxStruct155 t.toAuxStruct155

def auxDef_10696 (i : ℕ) : (s.auxDef_13977 t).obj i ⟶ X :=
  if h : i ≤ s.toAuxStruct155.length then
    eqToHom (aux_eq_lem_9702 s t h) ≫ s.proj i
  else
    eqToHom (aux_eq_lem_9295 s t (not_le.1 h)) ≫ t.proj (i - s.toAuxStruct155.length) ≫
      s.proj s.toAuxStruct155.length

theorem aux_eq_lem_1296 {i : ℕ} (h : i ≤ s.toAuxStruct155.length) :
    s.auxDef_10696 t i = eqToHom (aux_eq_lem_9702 s t h) ≫ s.proj i :=
  dif_pos h

theorem aux_lem_3197 {i : ℕ} (h : s.toAuxStruct155.length < i) :
    s.auxDef_10696 t i =
      eqToHom (aux_eq_lem_9295 s t h) ≫ t.proj (i - s.toAuxStruct155.length) ≫
        s.proj s.toAuxStruct155.length :=
  dif_neg (not_le.2 h)

def sheafComapDef_12 (i : ℕ) : ((s.auxDef_13977 t).obj i).IdealSheafData :=
  if h : i ≤ s.toAuxStruct155.length then
    (s.ideal i).comap (eqToHom (aux_eq_lem_9702 s t h))
  else
    (t.ideal (i - s.toAuxStruct155.length)).comap (eqToHom (aux_eq_lem_9295 s t (not_le.1 h)))

theorem comap_eq_lem_27 {i : ℕ} (h : i ≤ s.toAuxStruct155.length) :
    s.sheafComapDef_12 t i = (s.ideal i).comap (eqToHom (aux_eq_lem_9702 s t h)) :=
  dif_pos h

theorem comap_lem_44 {i : ℕ} (h : s.toAuxStruct155.length < i) :
    s.sheafComapDef_12 t i =
      (t.ideal (i - s.toAuxStruct155.length)).comap (eqToHom (aux_eq_lem_9295 s t h)) :=
  dif_neg (not_le.2 h)

private theorem comap_eq_of_scheme_sheaf_lem_201 {A : Scheme.{u}} (F : ℕ → Scheme.{u})
    (G : ∀ n : ℕ, (F n).IdealSheafData) {i j : ℕ} (hij : i = j)
    (hi : A = F i) (hj : A = F j) :
    (G i).comap (eqToHom hi) = (G j).comap (eqToHom hj) := by
  subst hij
  rfl

theorem comap_lem_32 :
    s.sheafComapDef_12 t (s.toAuxStruct155.length + 1) =
      (t.ideal 1).comap (eqToHom (aux_eq_lem_11412 s t)) := by
  have hlt : s.toAuxStruct155.length < s.toAuxStruct155.length + 1 := Nat.lt_succ_self _
  refine (comap_lem_44 s t hlt).trans ?_
  exact comap_eq_of_scheme_sheaf_lem_201 (fun n => t.toAuxStruct155.obj n)
    (fun n => t.ideal n) (by omega) (aux_eq_lem_9295 s t hlt)
    (aux_eq_lem_11412 s t)

def sheafListComapDef_3 (i : ℕ) : List ((s.auxDef_13977 t).obj i).IdealSheafData :=
  if h : i ≤ s.toAuxStruct155.length then
    (s.boundary i).map (fun D => D.comap (eqToHom (aux_eq_lem_9702 s t h)))
  else
    (t.boundary (i - s.toAuxStruct155.length)).map
      (fun D => D.comap (eqToHom (aux_eq_lem_9295 s t (not_le.1 h))))

theorem comap_lem_21 {i : ℕ} (h : i ≤ s.toAuxStruct155.length) :
    s.sheafListComapDef_3 t i =
      (s.boundary i).map (fun D => D.comap (eqToHom (aux_eq_lem_9702 s t h))) :=
  dif_pos h

theorem comap_lem_13 {i : ℕ} (h : s.toAuxStruct155.length < i) :
    s.sheafListComapDef_3 t i =
      (t.boundary (i - s.toAuxStruct155.length)).map
        (fun D => D.comap (eqToHom (aux_eq_lem_9295 s t h))) :=
  dif_neg (not_le.2 h)

private theorem comap_eq_of_scheme_sheaf_lem_51 {A : Scheme.{u}}
    {F : ℕ → Scheme.{u}} (B : ∀ n : ℕ, List (F n).IdealSheafData) (i j : ℕ) (hij : i = j)
    (e : A = F i) (e' : A = F j) :
    (B i).map (fun D => D.comap (eqToHom e)) = (B j).map (fun D => D.comap (eqToHom e')) := by
  subst hij
  rfl

theorem comap_lem_11 :
    s.sheafListComapDef_3 t (s.toAuxStruct155.length + 1) =
      (t.boundary 1).map (fun D => D.comap (eqToHom (aux_eq_lem_11412 s t))) := by
  have hlt : s.toAuxStruct155.length < s.toAuxStruct155.length + 1 := Nat.lt_succ_self _
  refine (comap_lem_13 s t hlt).trans ?_
  exact comap_eq_of_scheme_sheaf_lem_51
    (A := (s.auxDef_13977 t).obj (s.toAuxStruct155.length + 1))
    (F := fun n => t.toAuxStruct155.obj n) (fun n => t.boundary n)
    (s.toAuxStruct155.length + 1 - s.toAuxStruct155.length) 1 (by omega)
    (aux_eq_lem_9295 s t hlt) (aux_eq_lem_11412 s t)

theorem aux_eq_lem_9394 : s.auxDef_10696 t 0 = (s.auxDef_13977 t).isoZero.hom := by
  rw [aux_eq_lem_1296 s t (Nat.zero_le _), aux_lem_16769, s.proj_zero]

private theorem aux_eq_lem_2078 (d : AuxNs3839 p I m E) {i j : ℕ} (h : i = j) :
    d.proj i = eqToHom (congrArg d.toAuxStruct155.obj h) ≫ d.proj j := by
  subst h
  simp

theorem aux_eq_lem_449 (i : ℕ) :
    s.auxDef_10696 t (i + 1) = (s.auxDef_13977 t).map i ≫ s.auxDef_10696 t i := by
  rcases lt_trichotomy i s.toAuxStruct155.length with h | h | h
  · have h1 : i + 1 ≤ s.toAuxStruct155.length := by omega
    rw [aux_eq_lem_1296 s t h1, aux_lem_948 s t             h, aux_eq_lem_1296 s t (le_of_lt h),
      s.aux_sym_4439 i]
    simp
  · subst h
    have hlt : s.toAuxStruct155.length < s.toAuxStruct155.length + 1 := by omega
    have hsub : s.toAuxStruct155.length + 1 - s.toAuxStruct155.length = 1 := by omega
    have hp1 : t.proj 1 = t.toAuxStruct155.map 0 ≫ t.proj 0 := t.aux_sym_4439 0
    rw [aux_lem_3197 s t hlt, aux_lem_7368 s t,
      aux_eq_lem_1296 s t (le_refl s.toAuxStruct155.length),
      aux_eq_lem_2078 t hsub, hp1, t.proj_zero]
    simp
  · have h1 : s.toAuxStruct155.length < i + 1 := by omega
    have hsub : i + 1 - s.toAuxStruct155.length = (i - s.toAuxStruct155.length) + 1 := by omega
    have hp1 : t.proj (i - s.toAuxStruct155.length + 1) =
        t.toAuxStruct155.map (i - s.toAuxStruct155.length) ≫ t.proj (i - s.toAuxStruct155.length) :=
      t.aux_sym_4439 _
    rw [aux_lem_3197 s t h1, aux_lem_1265 s t             h, aux_lem_3197 s t h,
      aux_eq_lem_2078 t hsub, hp1]
    simp

theorem comap_eq_lem_12 : s.sheafComapDef_12 t 0 = I.comap (s.auxDef_13977 t).isoZero.hom := by
  rw [comap_eq_lem_27 s t (Nat.zero_le _), s.aux_sym_3230, aux_lem_16769]
  exact (AlgebraicGeometry.Scheme.IdealSheafData.comap_comp ..).symm

private theorem comap_of_scheme_sheaf_lem_91 {A B C : Scheme.{u}} (h : A = B) (g : B ⟶ C)
    (L : List C.IdealSheafData) :
    (L.map (fun D => D.comap g)).map (fun D => D.comap (eqToHom h)) =
      L.map (fun D => D.comap (eqToHom h ≫ g)) := by
  subst h
  simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem comap_eq_lem_2 :
    s.sheafListComapDef_3 t 0 = E.map (fun D => D.comap (s.auxDef_13977 t).isoZero.hom) := by
  rw [comap_lem_21 s t (Nat.zero_le _), aux_lem_16769, s.boundary_zero]
  exact comap_of_scheme_sheaf_lem_91 (aux_eq_lem_9702 s t (Nat.zero_le _))
    s.toAuxStruct155.isoZero.hom E

theorem aux_subset_lem_63 (hinv : SchemeSheafListStruct6.{u}) (i : ℕ)
    (hi : i < (s.auxDef_13977 t).length) :
    (((s.auxDef_13977 t).center i).support : Set ↥((s.auxDef_13977 t).obj i)) ⊆
      aux_sym_2398 (s.sheafComapDef_12 t i) m := by
  have hi' : i < s.toAuxStruct155.length + t.toAuxStruct155.length := hi
  have hcomp : ∀ (V W T : Scheme.{u}) (f : V ⟶ W) (g : W ⟶ T) (J : T.IdealSheafData),
      J.comap (f ≫ g) = (J.comap g).comap f := by
    intro V W T f g J
    simp only [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  have key : ∀ (A B : Scheme.{u}) (hAB : A = B) (C K : B.IdealSheafData),
      ((C.support : Set ↥B) ⊆ aux_sym_2398 K m) →
      (((C.comap (eqToHom hAB)).support : Set ↥A) ⊆ aux_sym_2398 (K.comap (eqToHom hAB)) m) := by
    intro A B hAB C K h
    subst hAB
    simpa only [eqToHom_refl, AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using h
  have h_step_18619 : ∀ (A B : Scheme.{u}) (e : A ≅ B) (C : A.IdealSheafData) (K : B.IdealSheafData),
      ((C.support : Set ↥A) ⊆ aux_sym_2398 (K.comap e.hom) m) →
      (((C.comap e.inv).support : Set ↥B) ⊆ aux_sym_2398 K m) := by
    intro A B e C K h
    have hK : (K.comap e.hom).comap e.inv = K := by
      rw [← hcomp, e.inv_hom_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
    have h2 : aux_sym_2398 ((K.comap e.hom).comap e.inv) m
        = ⇑e.inv.base ⁻¹' aux_sym_2398 (K.comap e.hom) m :=
      hinv.aux_sym_2465 e.symm (K.comap e.hom) m
    rw [hK] at h2
    have hsupp : ((C.comap e.inv).support : Set ↥B) = ⇑e.inv.base ⁻¹' (C.support : Set ↥A) := by
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    rw [hsupp, h2]
    exact Set.preimage_mono h
  rcases lt_trichotomy i s.toAuxStruct155.length with h | h | h
  · rw [comap_lem_16 s t h, comap_eq_lem_27 s t (le_of_lt h)]
    exact key _ _ (aux_eq_lem_9702 s t (le_of_lt h)) (s.toAuxStruct155.center i) (s.ideal i)
      (s.fld_1330 i h)
  · subst h
    have aux_sym_9449 : 0 < t.toAuxStruct155.length := by omega
    have hb := t.fld_1330 0 aux_sym_9449
    rw [t.aux_sym_3230] at hb
    have hbase := h_step_18619 _ _ t.toAuxStruct155.isoZero (t.toAuxStruct155.center 0)
      (s.ideal s.toAuxStruct155.length) hb
    rw [comap_lem_48 s t,
      comap_eq_lem_27 s t (le_refl s.toAuxStruct155.length)]
    exact key _ _ (aux_eq_lem_9702 s t (le_refl s.toAuxStruct155.length))
      ((t.toAuxStruct155.center 0).comap t.toAuxStruct155.isoZero.inv)
      (s.ideal s.toAuxStruct155.length) hbase
  · have hsub : i - s.toAuxStruct155.length < t.toAuxStruct155.length := by omega
    rw [comap_lem_20 s t h, comap_lem_44 s t h]
    exact key _ _ (aux_eq_lem_9295 s t h)
      (t.toAuxStruct155.center (i - s.toAuxStruct155.length))
      (t.ideal (i - s.toAuxStruct155.length))
      (t.fld_1330 (i - s.toAuxStruct155.length) hsub)

private theorem aux_lem_32105 (hinv : SchemeSheafListStruct6.{u}) (i : ℕ)
    (hi : i < (s.auxDef_13977 t).length) :
    AlgebraicGeometry.Smooth
      (((s.auxDef_13977 t).center i).subschemeι ≫ s.auxDef_10696 t i ≫ p) := by
  have hi' : i < s.toAuxStruct155.length + t.toAuxStruct155.length := hi
  rcases lt_trichotomy i s.toAuxStruct155.length with h | h | h
  · rw [aux_eq_lem_1296 s t (le_of_lt h), comap_lem_16 s t h]
    have hA := hinv.scheme_fld_2 (s.proj i ≫ p)
      (eqToIso (aux_eq_lem_9702 s t (le_of_lt h))) (s.toAuxStruct155.center i)
      (s.aux_sym_4760 i h)
    simpa only [eqToIso.hom, Category.assoc] using hA
  · subst h
    have aux_sym_9449 : 0 < t.toAuxStruct155.length := by omega
    have aux_sym_4595 := t.aux_sym_4760 0 aux_sym_9449
    rw [t.proj_zero] at aux_sym_4595
    have hT := hinv.scheme_fld_2
      (t.toAuxStruct155.isoZero.hom ≫ s.proj s.toAuxStruct155.length ≫ p)
      t.toAuxStruct155.isoZero.symm (t.toAuxStruct155.center 0) aux_sym_4595
    simp only [Iso.symm_hom, Iso.inv_hom_id_assoc] at hT
    rw [aux_eq_lem_1296 s t (le_refl s.toAuxStruct155.length), comap_lem_48 s t]
    have hB := hinv.scheme_fld_2 (s.proj s.toAuxStruct155.length ≫ p)
      (eqToIso (aux_eq_lem_9702 s t (le_refl s.toAuxStruct155.length)))
      ((t.toAuxStruct155.center 0).comap t.toAuxStruct155.isoZero.inv) hT
    simpa only [eqToIso.hom, Category.assoc] using hB
  · rw [aux_lem_3197 s t h, comap_lem_20 s t h]
    have hC := hinv.scheme_fld_2
      (t.proj (i - s.toAuxStruct155.length) ≫ s.proj s.toAuxStruct155.length ≫ p)
      (eqToIso (aux_eq_lem_9295 s t h))
      (t.toAuxStruct155.center (i - s.toAuxStruct155.length))
      (t.aux_sym_4760 (i - s.toAuxStruct155.length) (by omega))
    simpa only [eqToIso.hom, Category.assoc] using hC

private theorem comap_eq_of_scheme_sheaf_lem_203 {A B : Scheme.{u}} (e : A ≅ B)
    (D : B.IdealSheafData) : (D.comap e.hom).comap e.inv = D := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem comap_eq_of_scheme_sheaf_lem_95 {A B : Scheme.{u}} (e : A ≅ B)
    (F : List B.IdealSheafData) :
    ((F.map fun D => D.comap e.hom).map fun D => D.comap e.inv) = F := by
  induction F with
  | nil => rfl
  | cons D L ih => simp only [List.map_cons, ih, comap_eq_of_scheme_sheaf_lem_203]

private theorem comap_of_scheme_sheaf_lem_115 {K : Type u} [Field K] {A B : Scheme.{u}}
    (h : A = B) (q : B ⟶ Spec (CommRingCat.of K)) (Z : B.IdealSheafData)
    (F : List B.IdealSheafData) (aux_sym_5944 : AuxNs3933 q Z F) :
    AuxNs3933 (eqToHom h ≫ q) (Z.comap (eqToHom h))
      (F.map fun D => D.comap (eqToHom h)) := by
  subst h
  simpa [AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using aux_sym_5944

private theorem comap_of_scheme_sheaf_lem_56 {K : Type u} [Field K] {A B : Scheme.{u}}
    (hinv : SchemeSheafListStruct6.{u}) (e : A ≅ B) (q : B ⟶ Spec (CommRingCat.of K))
    (Z : A.IdealSheafData) (F : List B.IdealSheafData)
    (aux_sym_5944 : AuxNs3933 (e.hom ≫ q) Z (F.map fun D => D.comap e.hom)) :
    AuxNs3933 q (Z.comap e.inv) F := by
  have h2 := hinv.aux_sym_5408 (e.hom ≫ q) e.symm Z (F.map fun D => D.comap e.hom) aux_sym_5944
  rw [Iso.symm_hom, Iso.inv_hom_id_assoc, comap_eq_of_scheme_sheaf_lem_95 e F] at h2
  exact h2

private theorem aux_lem_7956 (hinv : SchemeSheafListStruct6.{u}) (i : ℕ)
    (hi : i < (s.auxDef_13977 t).length) :
    AuxNs3933 (s.auxDef_10696 t i ≫ p) ((s.auxDef_13977 t).center i)
      (s.sheafListComapDef_3 t i) := by
  have hlen : i < s.toAuxStruct155.length + t.toAuxStruct155.length := hi
  rcases lt_trichotomy i s.toAuxStruct155.length with h | h | h
  · rw [aux_eq_lem_1296 s t (le_of_lt h), comap_lem_16 s t h,
      comap_lem_21 s t (le_of_lt h)]
    simp only [Category.assoc]
    exact comap_of_scheme_sheaf_lem_115 (aux_eq_lem_9702 s t (le_of_lt h)) (s.proj i ≫ p)
      (s.toAuxStruct155.center i) (s.boundary i) (s.aux_sym_2162 i h)
  · subst h
    have ht : 0 < t.toAuxStruct155.length := by omega
    have H0 := t.aux_sym_2162 0 ht
    rw [t.proj_zero, t.boundary_zero] at H0
    have H1 := comap_of_scheme_sheaf_lem_56 hinv t.toAuxStruct155.isoZero
      (s.proj s.toAuxStruct155.length ≫ p) (t.toAuxStruct155.center 0)
      (s.boundary s.toAuxStruct155.length) H0
    rw [aux_eq_lem_1296 s t (le_refl s.toAuxStruct155.length), comap_lem_48 s t,
      comap_lem_21 s t (le_refl s.toAuxStruct155.length)]
    simp only [Category.assoc]
    exact comap_of_scheme_sheaf_lem_115
      (aux_eq_lem_9702 s t (le_refl s.toAuxStruct155.length))
      (s.proj s.toAuxStruct155.length ≫ p)
      ((t.toAuxStruct155.center 0).comap t.toAuxStruct155.isoZero.inv)
      (s.boundary s.toAuxStruct155.length) H1
  · have hsub : i - s.toAuxStruct155.length < t.toAuxStruct155.length := by omega
    rw [aux_lem_3197 s t h, comap_lem_20 s t h, comap_lem_13                      s t h]
    simp only [Category.assoc]
    exact comap_of_scheme_sheaf_lem_115 (aux_eq_lem_9295 s t h)
      (t.proj (i - s.toAuxStruct155.length) ≫ s.proj s.toAuxStruct155.length ≫ p)
      (t.toAuxStruct155.center (i - s.toAuxStruct155.length))
      (t.boundary (i - s.toAuxStruct155.length))
      (t.aux_sym_2162 (i - s.toAuxStruct155.length) hsub)

private theorem comap_eq_of_scheme_sheaf_lem_134 {A B : Scheme.{u}} (e : A ≅ B) (D : A.IdealSheafData) :
    (D.comap e.inv).comap e.hom = D := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem comap_of_scheme_sheaf_lem_80 {A A' B B' : Scheme.{u}} (eA : A = A')
    (eB : B = B') (g : A' ⟶ B') (Z J : B'.IdealSheafData) (J' : A'.IdealSheafData) (n : ℕ)
    (h : schemeSheafComapDef_21 g Z ^ n * J' = J.comap g) :
    schemeSheafComapDef_21 (eqToHom eA ≫ g ≫ eqToHom eB.symm) (Z.comap (eqToHom eB)) ^ n *
        J'.comap (eqToHom eA) =
      (J.comap (eqToHom eB)).comap (eqToHom eA ≫ g ≫ eqToHom eB.symm) := by
  subst eA
  subst eB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  exact h

theorem comap_lem_43 (h_step_25207 : SchemeSheafListStruct6.{u}) (i : ℕ)
    (hi : i < (s.auxDef_13977 t).length) :
    schemeSheafComapDef_21 ((s.auxDef_13977 t).map i) ((s.auxDef_13977 t).center i) ^ m *
        s.sheafComapDef_12 t (i + 1) =
      (s.sheafComapDef_12 t i).comap ((s.auxDef_13977 t).map i) := by
  have hi' : i < s.toAuxStruct155.length + t.toAuxStruct155.length := hi
  rcases lt_trichotomy i s.toAuxStruct155.length with h | h | h
  · have h1 : i + 1 ≤ s.toAuxStruct155.length := h
    rw [aux_lem_948 s t h, comap_lem_16 s t h, comap_eq_lem_27 s t h1,
      comap_eq_lem_27 s t (le_of_lt h)]
    exact comap_of_scheme_sheaf_lem_80 (aux_eq_lem_5802 s t h)
      (aux_eq_lem_9702 s t (le_of_lt h)) (s.toAuxStruct155.map i) (s.toAuxStruct155.center i)
      (s.ideal i) (s.ideal (i + 1)) m (s.fld_2193 i h)
  · subst h
    have aux_sym_9449 : 0 < t.toAuxStruct155.length := by omega
    have h_step_20283 : schemeSheafComapDef_21 (t.toAuxStruct155.map 0 ≫ t.toAuxStruct155.isoZero.hom)
        ((t.toAuxStruct155.center 0).comap t.toAuxStruct155.isoZero.inv) ^ m * t.ideal 1 =
        (s.ideal s.toAuxStruct155.length).comap
          (t.toAuxStruct155.map 0 ≫ t.toAuxStruct155.isoZero.hom) := by
      rw [comap_eq_of_scheme_sheaf_lem_77,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
        comap_eq_of_scheme_sheaf_lem_134 t.toAuxStruct155.isoZero (t.toAuxStruct155.center 0),
        ← t.aux_sym_3230]
      simpa only [comap_eq_of_scheme_sheaf_lem_77, zero_add] using t.fld_2193 0 aux_sym_9449
    rw [aux_lem_7368 s t, comap_lem_48 s t,
      comap_lem_32 s t, comap_eq_lem_27 s t (le_refl s.toAuxStruct155.length),
      ← Category.assoc (t.toAuxStruct155.map 0) t.toAuxStruct155.isoZero.hom]
    exact comap_of_scheme_sheaf_lem_80 (aux_eq_lem_11412 s t)
      (aux_eq_lem_9702 s t (le_refl s.toAuxStruct155.length))
      (t.toAuxStruct155.map 0 ≫ t.toAuxStruct155.isoZero.hom)
      ((t.toAuxStruct155.center 0).comap t.toAuxStruct155.isoZero.inv)
      (s.ideal s.toAuxStruct155.length) (t.ideal 1) m h_step_20283
  · have h1 : s.toAuxStruct155.length < i + 1 := by omega
    have hsub : i - s.toAuxStruct155.length < t.toAuxStruct155.length := by omega
    have hidx : s.sheafComapDef_12 t (i + 1) =
        (t.ideal (i - s.toAuxStruct155.length + 1)).comap
          (eqToHom (aux_lem_26188 s t h))             := by
      rw [comap_lem_44 s t h1]
      exact comap_eq_of_scheme_sheaf_lem_201 (fun n => t.toAuxStruct155.obj   n)
        (fun n => t.ideal n) (by omega) (aux_eq_lem_9295 s t h1)
        (aux_lem_26188 s t h)
    rw [aux_lem_1265 s t h, comap_lem_20                  s t h, hidx, comap_lem_44 s t h]
    exact comap_of_scheme_sheaf_lem_80 (aux_lem_26188                      s t h)
      (aux_eq_lem_9295 s t h)
      (t.toAuxStruct155.map (i - s.toAuxStruct155.length))
      (t.toAuxStruct155.center (i - s.toAuxStruct155.length))
      (t.ideal (i - s.toAuxStruct155.length))
      (t.ideal (i - s.toAuxStruct155.length + 1)) m
      (t.fld_2193 (i - s.toAuxStruct155.length) hsub)

private theorem comap_of_scheme_sheaf_lem_49 {A A' B B' : Scheme.{u}}
    (hA : A = A') (hB : B = B') (f : A' ⟶ B') (Z : B'.IdealSheafData)
    (aux_sym_567 : List B'.IdealSheafData) (h_step_37479 : List A'.IdealSheafData)
    (hL : h_step_37479 = aux_sym_567.map (schemeSheafDef_9 f Z) ++ [schemeSheafComapDef_21 f Z]) :
    h_step_37479.map (fun D => D.comap (eqToHom hA)) =
      (aux_sym_567.map (fun D => D.comap (eqToHom hB))).map
          (schemeSheafDef_9 (eqToHom hA ≫ f ≫ eqToHom hB.symm) (Z.comap (eqToHom hB))) ++
        [schemeSheafComapDef_21 (eqToHom hA ≫ f ≫ eqToHom hB.symm) (Z.comap (eqToHom hB))] := by
  subst hA
  subst hB
  subst hL
  simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem comap_eq_of_scheme_sheaf_lem_26 (hinv : SchemeSheafListStruct6.{u}) {A B C : Scheme.{u}}
    (f : A ⟶ B) (e : B ≅ C) (Z : B.IdealSheafData) (aux_sym_567 : List C.IdealSheafData)
    (h_step_37479 : List A.IdealSheafData)
    (aux_sym_9303 : h_step_37479 = (aux_sym_567.map (fun D => D.comap e.hom)).map (schemeSheafDef_9 f Z) ++
      [schemeSheafComapDef_21 f Z]) :
    h_step_37479 = aux_sym_567.map (schemeSheafDef_9 (f ≫ e.hom) (Z.comap e.inv)) ++
      [schemeSheafComapDef_21 (f ≫ e.hom) (Z.comap e.inv)] := by
  have aux_sym_5944 : (Z.comap e.inv).comap e.hom = Z := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  have h_step_55675 : (schemeSheafDef_9 f Z) ∘ (fun D : C.IdealSheafData => D.comap e.hom) =
      schemeSheafDef_9 (f ≫ e.hom) (Z.comap e.inv) := by
    funext D
    show schemeSheafDef_9 f Z (D.comap e.hom) =
      schemeSheafDef_9 (f ≫ e.hom) (Z.comap e.inv) D
    rw [hinv.scheme_fld_10 f e (Z.comap e.inv) D, aux_sym_5944]
  have h_step_36500 : schemeSheafComapDef_21 (f ≫ e.hom) (Z.comap e.inv) = schemeSheafComapDef_21 f Z := by
    rw [comap_eq_of_scheme_sheaf_lem_77, comap_eq_of_scheme_sheaf_lem_77,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, aux_sym_5944]
  rw [aux_sym_9303, List.map_map, h_step_55675, h_step_36500]

private theorem aux_lem_25541 (hinv : SchemeSheafListStruct6.{u}) (i : ℕ)
    (hi : i < (s.auxDef_13977 t).length) :
    s.sheafListComapDef_3 t (i + 1) =
      (s.sheafListComapDef_3 t i).map
          (schemeSheafDef_9 ((s.auxDef_13977 t).map i) ((s.auxDef_13977 t).center i)) ++
        [schemeSheafComapDef_21 ((s.auxDef_13977 t).map i) ((s.auxDef_13977 t).center i)] := by
  have hi' : i < s.toAuxStruct155.length + t.toAuxStruct155.length := hi
  rcases lt_trichotomy i s.toAuxStruct155.length with h | h | h
  · have h1 : i + 1 ≤ s.toAuxStruct155.length := by omega
    rw [comap_lem_21 s t h1, comap_lem_21                 s t (le_of_lt h),
      aux_lem_948 s t h, comap_lem_16                    s t h]
    exact comap_of_scheme_sheaf_lem_49 (aux_eq_lem_5802                      s t h)
      (aux_eq_lem_9702 s t (le_of_lt h)) (s.toAuxStruct155.map i) (s.toAuxStruct155.center i)
      (s.boundary i) (s.boundary (i + 1)) (s.fld_44 i h)
  · subst h
    have aux_sym_9449 : 0 < t.toAuxStruct155.length := by omega
    have hbs : t.boundary 1 =
        (t.boundary 0).map
            (schemeSheafDef_9 (t.toAuxStruct155.map 0) (t.toAuxStruct155.center 0)) ++
          [schemeSheafComapDef_21 (t.toAuxStruct155.map 0) (t.toAuxStruct155.center 0)] :=
      t.fld_44 0 aux_sym_9449
    have aux_sym_9303 : t.boundary 1 =
        ((s.boundary s.toAuxStruct155.length).map
            (fun D => D.comap t.toAuxStruct155.isoZero.hom)).map
            (schemeSheafDef_9 (t.toAuxStruct155.map 0) (t.toAuxStruct155.center 0)) ++
          [schemeSheafComapDef_21 (t.toAuxStruct155.map 0) (t.toAuxStruct155.center 0)] := by
      rw [hbs, t.boundary_zero]
    have hb1 := comap_eq_of_scheme_sheaf_lem_26 hinv (t.toAuxStruct155.map 0) t.toAuxStruct155.isoZero
      (t.toAuxStruct155.center 0) (s.boundary s.toAuxStruct155.length) (t.boundary 1) aux_sym_9303
    rw [comap_lem_11 s t,
      comap_lem_21 s t (le_refl s.toAuxStruct155.length),
      aux_lem_7368 s t, comap_lem_48 s t,
      ← Category.assoc (t.toAuxStruct155.map 0) t.toAuxStruct155.isoZero.hom]
    exact comap_of_scheme_sheaf_lem_49 (aux_eq_lem_11412 s t)
      (aux_eq_lem_9702 s t (le_refl s.toAuxStruct155.length))
      (t.toAuxStruct155.map 0 ≫ t.toAuxStruct155.isoZero.hom)
      ((t.toAuxStruct155.center 0).comap t.toAuxStruct155.isoZero.inv)
      (s.boundary s.toAuxStruct155.length) (t.boundary 1) hb1
  · have hlt : i - s.toAuxStruct155.length < t.toAuxStruct155.length := by omega
    have hsucc : s.toAuxStruct155.length < i + 1 := by omega
    have hidx : i + 1 - s.toAuxStruct155.length = i - s.toAuxStruct155.length + 1 := by omega
    rw [comap_lem_13 s t hsucc, comap_lem_13 s t h,
      aux_lem_1265 s t h, comap_lem_20 s t h,
      comap_eq_of_scheme_sheaf_lem_51 (A := (s.auxDef_13977 t).obj (i + 1))
        (F := t.toAuxStruct155.obj) t.boundary
        (i + 1 - s.toAuxStruct155.length) (i - s.toAuxStruct155.length + 1) hidx
        (aux_eq_lem_9295 s t hsucc) (aux_lem_26188 s t h)]
    exact comap_of_scheme_sheaf_lem_49 (aux_lem_26188 s                                      t h)
      (aux_eq_lem_9295 s t h) (t.toAuxStruct155.map (i - s.toAuxStruct155.length))
      (t.toAuxStruct155.center (i - s.toAuxStruct155.length))
      (t.boundary (i - s.toAuxStruct155.length))
      (t.boundary (i - s.toAuxStruct155.length + 1))
      (t.fld_44 (i - s.toAuxStruct155.length) hlt)

def auxDef_279 (hinv : SchemeSheafListStruct6.{u}) : AuxNs3839 p I m E where
  toAuxStruct155 := s.auxDef_13977 t
  proj := s.auxDef_10696 t
  proj_zero := aux_eq_lem_9394 s t
  aux_sym_4439 := aux_eq_lem_449 s t
  ideal := s.sheafComapDef_12 t
  boundary := s.sheafListComapDef_3 t
  aux_sym_3230 := comap_eq_lem_12 s t
  boundary_zero := comap_eq_lem_2 s t
  fld_1330 := fun i hi => aux_subset_lem_63 s t hinv i hi
  aux_sym_4760 := fun i hi => aux_lem_32105 s t hinv i hi
  aux_sym_2162 := fun i hi => aux_lem_7956 s t hinv i hi
  fld_2193 := fun i hi => comap_lem_43 s t hinv i hi
  fld_44 := fun i hi => aux_lem_25541 s t hinv i hi

@[simp]
theorem aux_eq_lem_3438 (hinv : SchemeSheafListStruct6.{u}) :
    (s.auxDef_279 t hinv).toAuxStruct155 = s.auxDef_13977 t := rfl

@[simp]
theorem aux_lem_27339 (hinv : SchemeSheafListStruct6.{u}) :
    (s.auxDef_279 t hinv).toAuxStruct155.length =
      s.toAuxStruct155.length + t.toAuxStruct155.length := rfl

@[simp]
theorem aux_lem_32472 (hinv : SchemeSheafListStruct6.{u}) :
    (s.auxDef_279 t hinv).auxDef_2183.toAuxStruct71.length =
      s.toAuxStruct155.length + t.toAuxStruct155.length := rfl

theorem aux_eq_lem_6233 (hinv : SchemeSheafListStruct6.{u}) (i : ℕ) :
    (s.auxDef_279 t hinv).proj i = s.auxDef_10696 t i := rfl

theorem aux_eq_lem_15965 (hinv : SchemeSheafListStruct6.{u}) (i : ℕ) :
    (s.auxDef_279 t hinv).ideal i = s.sheafComapDef_12 t i := rfl

theorem aux_eq_lem_501 (hinv : SchemeSheafListStruct6.{u}) (i : ℕ) :
    (s.auxDef_279 t hinv).boundary i = s.sheafListComapDef_3 t i := rfl

theorem aux_eq_lem_461 (hinv : SchemeSheafListStruct6.{u}) {i : ℕ} (h : i ≤ s.toAuxStruct155.length) :
    (s.auxDef_279 t hinv).toAuxStruct155.obj i = s.toAuxStruct155.obj i :=
  aux_eq_lem_9702 s t h

theorem aux_lem_5087 (hinv : SchemeSheafListStruct6.{u}) {i : ℕ} (h : s.toAuxStruct155.length < i) :
    (s.auxDef_279 t hinv).toAuxStruct155.obj i =
      t.toAuxStruct155.obj (i - s.toAuxStruct155.length) :=
  aux_eq_lem_9295 s t h

theorem aux_lem_22233 (hinv : SchemeSheafListStruct6.{u}) (h : 0 < t.toAuxStruct155.length) :
    (s.auxDef_279 t hinv).toAuxStruct155.obj
        (s.toAuxStruct155.length + t.toAuxStruct155.length) =
      t.toAuxStruct155.obj t.toAuxStruct155.length :=
  aux_lem_12441 s t h

theorem comap_lem_55 (hinv : SchemeSheafListStruct6.{u}) (h : 0 < t.toAuxStruct155.length) :
    (s.auxDef_279 t hinv).ideal (s.toAuxStruct155.length + t.toAuxStruct155.length) =
      (t.ideal t.toAuxStruct155.length).comap (eqToHom (aux_lem_12441 s t h)) := by
  have hgt : s.toAuxStruct155.length < s.toAuxStruct155.length + t.toAuxStruct155.length := by omega
  have key : s.sheafComapDef_12 t (s.toAuxStruct155.length + t.toAuxStruct155.length) =
      (t.ideal t.toAuxStruct155.length).comap (eqToHom (aux_lem_12441 s t h)) := by
    rw [comap_lem_44 s t hgt]
    exact comap_eq_of_scheme_sheaf_lem_201 (fun n => t.toAuxStruct155.obj n)
      (fun n => t.ideal n) (by omega) (aux_eq_lem_9295 s t hgt)
      (aux_lem_12441 s t h)
  exact key

theorem comap_lem_12 (hinv : SchemeSheafListStruct6.{u}) (h : 0 < t.toAuxStruct155.length) :
    (s.auxDef_279 t hinv).boundary (s.toAuxStruct155.length + t.toAuxStruct155.length) =
      (t.boundary t.toAuxStruct155.length).map
        (fun D => D.comap (eqToHom (aux_lem_12441 s t h))) := by
  have hgt : s.toAuxStruct155.length < s.toAuxStruct155.length + t.toAuxStruct155.length := by omega
  show s.sheafListComapDef_3 t (s.toAuxStruct155.length + t.toAuxStruct155.length) =
      (t.boundary t.toAuxStruct155.length).map
        (fun D => D.comap (eqToHom (aux_lem_12441 s t h)))
  refine (comap_lem_13 s t hgt).trans ?_
  exact comap_eq_of_scheme_sheaf_lem_51
    (A := (s.auxDef_13977 t).obj (s.toAuxStruct155.length + t.toAuxStruct155.length))
    (F := fun n => t.toAuxStruct155.obj n) (fun n => t.boundary n)
    (s.toAuxStruct155.length + t.toAuxStruct155.length - s.toAuxStruct155.length)
    t.toAuxStruct155.length (by omega)
    (aux_eq_lem_9295 s t hgt) (aux_lem_12441 s t h)

end AuxNs3839

end AuxNs6572

end
