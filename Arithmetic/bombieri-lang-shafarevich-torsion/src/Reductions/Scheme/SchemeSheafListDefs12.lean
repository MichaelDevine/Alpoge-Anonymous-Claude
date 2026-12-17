import Mathlib
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace AuxNs6572

structure AuxStruct155 (X : Scheme.{u}) : Type (u + 1) where
  length : ℕ
  obj : ℕ → Scheme.{u}
  map : ∀ i : ℕ, obj (i + 1) ⟶ obj i
  isoZero : obj 0 ≅ X
  center : ∀ i : ℕ, (obj i).IdealSheafData
  fld_1324 : ∀ i, i < length → AuxNs5124 (map i) (center i)

namespace AuxStruct155

variable {X : Scheme.{u}}

def proj (d : AuxStruct155 X) : ∀ i : ℕ, d.obj i ⟶ X
  | 0 => d.isoZero.hom
  | (i + 1) => d.map i ≫ proj d i

@[simp]
theorem aux_eq_lem_45 (d : AuxStruct155 X) : proj d 0 = d.isoZero.hom := rfl

@[simp]
theorem aux_sym_4439 (d : AuxStruct155 X) (i : ℕ) :
    proj d (i + 1) = d.map i ≫ proj d i := rfl

private def aux_sym_3996 (d : AuxStruct155 X) (i : ℕ) : ∀ k : ℕ, d.obj (i + k) ⟶ d.obj i
  | 0 => 𝟙 (d.obj i)
  | (k + 1) => d.map (i + k) ≫ aux_sym_3996 d i k

private def auxDef_10546 (d : AuxStruct155 X) {i j : ℕ} (h : i ≤ j) : d.obj j ⟶ d.obj i :=
  eqToHom (congrArg d.obj (Nat.add_sub_cancel' h).symm) ≫ aux_sym_3996 d i (j - i)

private theorem aux_eq_lem_4760 (d : AuxStruct155 X) (i k : ℕ)
    (h : d.obj i = d.obj (i + k)) (hk : k = 0) :
    eqToHom h ≫ aux_sym_3996 d i k = 𝟙 (d.obj i) := by
  subst hk
  have h1 : aux_sym_3996 d i 0 = 𝟙 (d.obj i) := rfl
  have h2 : eqToHom h = 𝟙 (d.obj i) := rfl
  rw [h1, h2]
  exact Category.id_comp (𝟙 (d.obj i))

private theorem aux_eq_lem_13003 (d : AuxStruct155 X) (i : ℕ) :
    auxDef_10546 d (le_refl i) = 𝟙 (d.obj i) :=
  aux_eq_lem_4760 d i (i - i)
    (congrArg d.obj (Nat.add_sub_cancel' (le_refl i)).symm) (Nat.sub_self i)

private theorem aux_eq_lem_15600 (d : AuxStruct155 X) (i : ℕ) :
    aux_sym_3996 d i 0 = 𝟙 (d.obj i) := rfl

private theorem aux_eq_lem_15135 (d : AuxStruct155 X) (i k : ℕ) :
    aux_sym_3996 d i (k + 1) = d.map (i + k) ≫ aux_sym_3996 d i k := rfl

private theorem aux_eq_lem_12725 (d : AuxStruct155 X) {n m : ℕ} (h : n = m) :
    d.map n ≫ eqToHom (congrArg d.obj h) =
      eqToHom (show d.obj (n + 1) = d.obj (m + 1) by rw [h]) ≫ d.map m := by
  subst h
  simp

private theorem aux_eq_lem_9931 (d : AuxStruct155 X) (i : ℕ) {k k' : ℕ} (h : k = k') :
    aux_sym_3996 d i k =
      eqToHom (show d.obj (i + k) = d.obj (i + k') by rw [h]) ≫ aux_sym_3996 d i k' := by
  subst h
  simp

private theorem aux_eq_lem_5704 (d : AuxStruct155 X) {i i' : ℕ} (h : i = i') (k : ℕ) :
    aux_sym_3996 d i k =
      eqToHom (show d.obj (i + k) = d.obj (i' + k) by rw [h]) ≫ aux_sym_3996 d i' k ≫
        eqToHom (show d.obj i' = d.obj i by rw [h]) := by
  subst h
  simp

private theorem aux_lem_8744 (d : AuxStruct155 X) (i a b : ℕ) :
    aux_sym_3996 d (i + a) b ≫ aux_sym_3996 d i a =
      eqToHom (congrArg d.obj (Nat.add_assoc i a b)) ≫ aux_sym_3996 d i (a + b) := by
  induction b with
  | zero =>
      show aux_sym_3996 d (i + a) 0 ≫ aux_sym_3996 d i a
          = eqToHom (rfl : d.obj (i + a) = d.obj (i + a)) ≫ aux_sym_3996 d i a
      rw [aux_eq_lem_15600, eqToHom_refl, Category.id_comp]
      exact Category.id_comp _
  | succ b ih =>
      rw [aux_eq_lem_15135, Category.assoc, ih, ← Category.assoc,
        aux_eq_lem_12725 d (Nat.add_assoc i a b), Category.assoc]
      rfl

private theorem aux_eq_lem_16333 (d : AuxStruct155 X) {i j : ℕ} (h : i ≤ j) (k : ℕ)
    (hk : j = i + k) :
    auxDef_10546 d h = eqToHom (congrArg d.obj hk) ≫ aux_sym_3996 d i k := by
  subst hk
  unfold auxDef_10546
  rw [aux_eq_lem_9931 d i (show i + k - i = k by omega)]
  simp

private theorem aux_eq_lem_10446 (d : AuxStruct155 X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    auxDef_10546 d hjl ≫ auxDef_10546 d hij = auxDef_10546 d (hij.trans hjl) := by
  rw [aux_eq_lem_16333 d hjl (l - j) (by omega), aux_eq_lem_16333 d hij (j - i) (by omega),
    aux_eq_lem_16333 d (hij.trans hjl) ((j - i) + (l - j)) (by omega),
    aux_eq_lem_5704 d (show j = i + (j - i) by omega) (l - j)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [aux_lem_8744 d i (j - i) (l - j)]
  simp

def aux_sym_8097 (d : AuxStruct155 X) : ℕᵒᵖ ⥤ Scheme.{u} where
  obj n := d.obj n.unop
  map f := auxDef_10546 d (leOfHom f.unop)
  map_id n := aux_eq_lem_13003 d n.unop
  map_comp f g := (aux_eq_lem_10446 d (leOfHom g.unop) (leOfHom f.unop)).symm

@[simp]
theorem aux_eq_lem_4498 (d : AuxStruct155 X) (i : ℕ) : d.aux_sym_8097.obj (op i) = d.obj i := rfl

private theorem aux_eq_lem_11201 (d : AuxStruct155 X) (i : ℕ) :
    aux_sym_3996 d i 1 = d.map i := by
  show d.map (i + 0) ≫ aux_sym_3996 d i 0 = d.map i
  exact Category.comp_id _

private theorem aux_eq_lem_11582 (d : AuxStruct155 X) (i : ℕ) {k k' : ℕ} (h : k = k')
    (hobj : d.obj (i + k) = d.obj (i + k')) :
    eqToHom hobj ≫ aux_sym_3996 d i k' = aux_sym_3996 d i k := by
  subst h
  simp

private theorem aux_eq_lem_5482 (d : AuxStruct155 X) (i : ℕ) (h : i ≤ i + 1) :
    auxDef_10546 d h = d.map i := by
  have h1 : i + 1 - i = 1 := by omega
  have h2 := aux_eq_lem_11582 d i h1
    (show d.obj (i + (i + 1 - i)) = d.obj (i + 1) by rw [h1])
  unfold auxDef_10546
  rw [← h2, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact aux_eq_lem_11201 d i

@[simp]
theorem aux_eq_lem_5928 (d : AuxStruct155 X) (i : ℕ) :
    d.aux_sym_8097.map (homOfLE (Nat.le_succ i)).op = d.map i :=
  aux_eq_lem_5482 d i (Nat.le_succ i)

theorem aux_lem_17648 (d : AuxStruct155 X) (i : ℕ) (hi : i < d.length) :
    AuxNs5124 (d.aux_sym_8097.map (homOfLE (Nat.le_succ i)).op) (d.center i) := by
  have h := d.fld_1324 i hi
  rw [aux_eq_lem_5928]
  exact h

def auxDef_203 (d : AuxStruct155 X) : AuxStruct71 X where
  length := d.length
  aux_sym_8097 := d.aux_sym_8097
  isoZero := d.isoZero
  center := d.center
  fld_1324 := fun i hi => aux_lem_17648 d i hi

@[simp]
theorem aux_eq_lem_6695 (d : AuxStruct155 X) : d.auxDef_203.length = d.length := rfl

@[simp]
theorem aux_eq_lem_6770 (d : AuxStruct155 X) : d.auxDef_203.aux_sym_8097 = d.aux_sym_8097 := rfl

theorem aux_eq_lem_8245 (d : AuxStruct155 X) (i : ℕ) : d.auxDef_203.auxDef_136 i = d.obj i := rfl

@[simp]
theorem aux_eq_lem_7835 (d : AuxStruct155 X) (i : ℕ) : d.auxDef_203.center i = d.center i := rfl

@[simp]
theorem aux_eq_lem_10791 (d : AuxStruct155 X) : d.auxDef_203.isoZero = d.isoZero := rfl

@[simp]
theorem aux_eq_lem_15066 (d : AuxStruct155 X) (i : ℕ) : d.auxDef_203.aux_sym_1013 i = d.map i :=
  aux_eq_lem_5928 d i

@[simp]
theorem aux_eq_lem_9420 (d : AuxStruct155 X) (i : ℕ) : d.auxDef_203.aux_sym_535 i = proj d i := by
  induction i with
  | zero =>
      have h0 : d.auxDef_203.aux_decl_44 (Nat.zero_le 0) = 𝟙 (d.auxDef_203.auxDef_136 0) :=
        d.auxDef_203.aux_sym_8097.map_id (op 0)
      have h1 : d.auxDef_203.aux_sym_535 0 = d.auxDef_203.aux_decl_44 (Nat.zero_le 0) ≫ d.auxDef_203.isoZero.hom :=
        AuxStruct71.aux_eq_lem_8889 d.auxDef_203 0
      have h2 : d.auxDef_203.aux_sym_535 0 = d.auxDef_203.isoZero.hom := by
        rw [h1, h0, Category.id_comp]
      exact h2
  | succ j ih =>
      have h2 : d.auxDef_203.aux_decl_44 (Nat.le_succ j) = d.map j :=
        (AuxStruct71.aux_eq_lem_11837 d.auxDef_203 (Nat.le_succ j)).trans (aux_eq_lem_5928 d j)
      have h3 : d.auxDef_203.aux_decl_44 (Nat.le_succ j) ≫ d.auxDef_203.aux_sym_535 j
          = d.auxDef_203.aux_sym_535 (j + 1) :=
        AuxStruct71.aux_eq_lem_4611 d.auxDef_203 (Nat.le_succ j)
      have h5 : d.auxDef_203.aux_decl_44 (Nat.le_succ j) ≫ d.auxDef_203.aux_sym_535 j
          = d.map j ≫ proj d j := by
        rw [h2, ih]
        exact rfl
      exact h3.symm.trans h5

def auxDef_8343 (s : AuxStruct71 X) : AuxStruct155 X where
  length := s.length
  obj := s.auxDef_136
  map := s.aux_sym_1013
  isoZero := s.isoZero
  center := s.center
  fld_1324 := fun i hi => s.aux_lem_28122 i hi

@[simp]
theorem aux_eq_lem_3588 (s : AuxStruct71 X) : (auxDef_8343 s).length = s.length := rfl

@[simp]
theorem aux_eq_lem_5429 (s : AuxStruct71 X) (i : ℕ) : (auxDef_8343 s).obj i = s.auxDef_136 i := rfl

@[simp]
theorem aux_eq_lem_8336 (s : AuxStruct71 X) (i : ℕ) : (auxDef_8343 s).map i = s.aux_sym_1013 i := rfl

@[simp]
theorem aux_eq_lem_15711 (s : AuxStruct71 X) (i : ℕ) : (auxDef_8343 s).center i = s.center i := rfl

@[simp]
theorem aux_eq_lem_14280 (s : AuxStruct71 X) : (auxDef_8343 s).isoZero = s.isoZero := rfl

theorem aux_eq_lem_5169 (s : AuxStruct71 X) (i : ℕ) : proj (auxDef_8343 s) i = s.aux_sym_535 i := by
  induction i with
  | zero =>
    have h1 : s.aux_sym_8097.map (homOfLE (le_refl (0 : ℕ))).op = 𝟙 (s.aux_sym_8097.obj (Opposite.op 0)) :=
      s.aux_sym_8097.map_id (Opposite.op 0)
    have h2 : s.aux_sym_535 0 = s.isoZero.hom := by
      rw [AuxStruct71.aux_eq_lem_8889, AuxStruct71.aux_eq_lem_11837, h1, Category.id_comp]
    exact h2.symm
  | succ i ih =>
    show (auxDef_8343 s).map i ≫ proj (auxDef_8343 s) i = s.aux_sym_535 (i + 1)
    rw [ih]
    show s.aux_sym_1013 i ≫ s.aux_sym_535 i = s.aux_sym_535 (i + 1)
    rw [AuxStruct71.aux_eq_lem_9810, AuxStruct71.aux_eq_lem_4611]

end AuxStruct155

def schemeDef_34 (X : Scheme.{u}) : AuxStruct155 X where
  length := 0
  obj := fun _ => X
  map := fun _ => 𝟙 X
  isoZero := Iso.refl X
  center := fun _ => ⊤
  fld_1324 := fun i hi => absurd hi (Nat.not_lt_zero i)

@[simp]
theorem eq_zero_of_scheme_lem_7 (X : Scheme.{u}) : (schemeDef_34 X).length = 0 := rfl

@[simp]
theorem eq_of_scheme_lem_337 (X : Scheme.{u}) (i : ℕ) : (schemeDef_34 X).obj i = X := rfl

@[simp]
theorem eq_of_scheme_lem_299 (X : Scheme.{u}) (i : ℕ) : (schemeDef_34 X).map i = 𝟙 X := rfl

@[simp]
theorem eq_of_scheme_lem_21 (X : Scheme.{u}) (i : ℕ) : (schemeDef_34 X).center i = ⊤ := rfl

@[simp]
theorem eq_of_scheme_lem_84 (X : Scheme.{u}) :
    (schemeDef_34 X).isoZero = Iso.refl X := rfl

structure AuxNs3839 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) extends AuxStruct155 X where
  proj : ∀ i : ℕ, toAuxStruct155.obj i ⟶ X
  proj_zero : proj 0 = toAuxStruct155.isoZero.hom
  aux_sym_4439 : ∀ i : ℕ, proj (i + 1) = toAuxStruct155.map i ≫ proj i
  ideal : ∀ i : ℕ, (toAuxStruct155.obj i).IdealSheafData
  boundary : ∀ i : ℕ, List (toAuxStruct155.obj i).IdealSheafData
  aux_sym_3230 : ideal 0 = I.comap toAuxStruct155.isoZero.hom
  boundary_zero : boundary 0 = E.map (fun D => D.comap toAuxStruct155.isoZero.hom)
  fld_1330 : ∀ i, i < toAuxStruct155.length →
    ((toAuxStruct155.center i).support : Set ↥(toAuxStruct155.obj i)) ⊆ aux_sym_2398 (ideal i) m
  aux_sym_4760 : ∀ i, i < toAuxStruct155.length →
    AlgebraicGeometry.Smooth ((toAuxStruct155.center i).subschemeι ≫ proj i ≫ p)
  aux_sym_2162 : ∀ i, i < toAuxStruct155.length →
    AuxNs3933 (proj i ≫ p) (toAuxStruct155.center i) (boundary i)
  fld_2193 : ∀ i, i < toAuxStruct155.length →
    schemeSheafComapDef_21 (toAuxStruct155.map i) (toAuxStruct155.center i) ^ m * ideal (i + 1) =
      (ideal i).comap (toAuxStruct155.map i)
  fld_44 : ∀ i, i < toAuxStruct155.length →
    boundary (i + 1) =
      (boundary i).map (schemeSheafDef_9 (toAuxStruct155.map i) (toAuxStruct155.center i)) ++
        [schemeSheafComapDef_21 (toAuxStruct155.map i) (toAuxStruct155.center i)]

namespace AuxNs3839

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem aux_eq_lem_51 (d : AuxNs3839 p I m E) (i : ℕ) :
    d.proj i = AuxStruct155.proj d.toAuxStruct155 i := by
  induction i with
  | zero =>
      rw [AuxStruct155.aux_eq_lem_45]
      exact d.proj_zero
  | succ i ih =>
      rw [d.aux_sym_4439 i, AuxStruct155.aux_sym_4439, ih]

theorem aux_eq_lem_14248 (d : AuxNs3839 p I m E) (i : ℕ) :
    d.proj i = d.toAuxStruct155.auxDef_203.aux_sym_535 i :=
  (d.aux_eq_lem_51 i).trans (AuxStruct155.aux_eq_lem_9420 d.toAuxStruct155 i).symm

private theorem aux_subset_lem_169 (d : AuxNs3839 p I m E) (i : ℕ)
    (hi : i < d.toAuxStruct155.length) :
    ((d.toAuxStruct155.center i).support : Set ↥(d.toAuxStruct155.obj i)) ⊆
      aux_sym_2398 (d.ideal i) m :=
  d.fld_1330 i hi

private theorem aux_lem_16366 (d : AuxNs3839 p I m E) (i : ℕ)
    (hi : i < d.toAuxStruct155.length) :
    AlgebraicGeometry.Smooth
      ((d.toAuxStruct155.center i).subschemeι ≫ d.toAuxStruct155.auxDef_203.aux_sym_535 i ≫ p) := by
  have h := d.aux_sym_4760 i hi
  rw [aux_eq_lem_14248 d i] at h
  exact h

private theorem aux_lem_19152 (d : AuxNs3839 p I m E) (i : ℕ)
    (hi : i < d.toAuxStruct155.length) :
    AuxNs3933 (d.toAuxStruct155.auxDef_203.aux_sym_535 i ≫ p) (d.toAuxStruct155.center i)
      (d.boundary i) := by
  have h := d.aux_sym_2162 i hi
  rw [d.aux_eq_lem_14248 i] at h
  exact h

private theorem sheaf_comap_lem (d : AuxNs3839 p I m E) (i : ℕ)
    (hi : i < d.toAuxStruct155.length) :
    schemeSheafComapDef_21 (d.toAuxStruct155.auxDef_203.aux_sym_1013 i)
          (show (d.toAuxStruct155.auxDef_203.auxDef_136 i).IdealSheafData from d.toAuxStruct155.center i) ^ m *
        (show (d.toAuxStruct155.auxDef_203.auxDef_136 (i + 1)).IdealSheafData from d.ideal (i + 1)) =
      (show (d.toAuxStruct155.auxDef_203.auxDef_136 i).IdealSheafData from d.ideal i).comap
        (d.toAuxStruct155.auxDef_203.aux_sym_1013 i) := by
  have key := d.fld_2193 i hi
  have h : d.toAuxStruct155.auxDef_203.aux_sym_1013 i = d.toAuxStruct155.map i :=
    AuxStruct155.aux_eq_lem_15066 d.toAuxStruct155 i
  rw [h]
  exact key

private theorem aux_lem_22352 (d : AuxNs3839 p I m E) (i : ℕ)
    (hi : i < d.toAuxStruct155.length) :
    d.boundary (i + 1) =
      (d.boundary i).map
          (schemeSheafDef_9 (d.toAuxStruct155.auxDef_203.aux_sym_1013 i) (d.toAuxStruct155.center i)) ++
        [schemeSheafComapDef_21 (d.toAuxStruct155.auxDef_203.aux_sym_1013 i) (d.toAuxStruct155.center i)] := by
  have key := d.fld_44 i hi
  have h : d.toAuxStruct155.auxDef_203.aux_sym_1013 i = d.toAuxStruct155.map i :=
    AuxStruct155.aux_eq_lem_15066 d.toAuxStruct155 i
  rw [h]
  exact key

def auxDef_2183 (d : AuxNs3839 p I m E) : AuxNs4161 p I m E where
  toAuxStruct71 := d.toAuxStruct155.auxDef_203
  ideal := d.ideal
  boundary := d.boundary
  aux_sym_3230 := d.aux_sym_3230
  boundary_zero := d.boundary_zero
  aux_sym_4760 := fun i hi => aux_lem_16366 d i hi
  aux_sym_2162 := fun i hi => aux_lem_19152 d i hi
  fld_1330 := fun i hi => aux_subset_lem_169 d i hi
  fld_2193 := fun i hi => sheaf_comap_lem d i hi
  fld_44 := fun i hi => aux_lem_22352 d i hi

@[simp]
theorem aux_eq_lem_1731 (d : AuxNs3839 p I m E) :
    d.auxDef_2183.toAuxStruct71 = d.toAuxStruct155.auxDef_203 := rfl

@[simp]
theorem aux_eq_lem_10399 (d : AuxNs3839 p I m E) :
    d.auxDef_2183.toAuxStruct71.length = d.toAuxStruct155.length := rfl

theorem aux_eq_lem_16142 (d : AuxNs3839 p I m E) (i : ℕ) :
    d.auxDef_2183.toAuxStruct71.auxDef_136 i = d.toAuxStruct155.obj i := rfl

@[simp]
theorem aux_eq_lem_8688 (d : AuxNs3839 p I m E) (i : ℕ) :
    d.auxDef_2183.ideal i = d.ideal i := rfl

@[simp]
theorem aux_eq_lem_1314 (d : AuxNs3839 p I m E) (i : ℕ) :
    d.auxDef_2183.boundary i = d.boundary i := rfl

@[simp]
theorem aux_eq_lem_8556 (d : AuxNs3839 p I m E) (i : ℕ) :
    d.auxDef_2183.toAuxStruct71.center i = d.toAuxStruct155.center i := rfl

theorem aux_eq_lem_12104 (d : AuxNs3839 p I m E) (i : ℕ) :
    d.auxDef_2183.toAuxStruct71.aux_sym_1013 i = d.toAuxStruct155.map i :=
  AuxStruct155.aux_eq_lem_15066 d.toAuxStruct155 i

theorem aux_eq_lem_9523 (d : AuxNs3839 p I m E) (i : ℕ) :
    d.auxDef_2183.toAuxStruct71.aux_sym_535 i = d.proj i :=
  (AuxStruct155.aux_eq_lem_9420 d.toAuxStruct155 i).trans (d.aux_eq_lem_51 i).symm

@[simp]
theorem aux_eq_lem_1919 (d : AuxNs3839 p I m E) (i : ℕ) :
    d.auxDef_2183.schemeDef_142 i = d.proj i ≫ p := by
  rw [AuxNs4161.aux_eq_lem_10800, aux_eq_lem_9523]
  rfl

@[simp]
theorem aux_eq_lem_11983 (d : AuxNs3839 p I m E) :
    d.auxDef_2183.sheafDef_6 = d.ideal d.toAuxStruct155.length := rfl

private theorem aux_eq_lem_7470 (s : AuxNs4161 p I m E) :
    s.toAuxStruct71.aux_sym_535 0 = (AuxStruct155.auxDef_8343 s.toAuxStruct71).isoZero.hom := by
  have h1 : s.toAuxStruct71.aux_sym_8097.map (homOfLE (le_refl (0 : ℕ))).op
      = 𝟙 (s.toAuxStruct71.aux_sym_8097.obj (Opposite.op 0)) :=
    s.toAuxStruct71.aux_sym_8097.map_id (Opposite.op 0)
  show s.toAuxStruct71.aux_sym_535 0 = s.toAuxStruct71.isoZero.hom
  rw [AuxStruct71.aux_eq_lem_8889, AuxStruct71.aux_eq_lem_11837, h1, Category.id_comp]

private theorem aux_lem_28647 (s : AuxNs4161 p I m E) (i : ℕ) :
    s.toAuxStruct71.aux_sym_535 (i + 1) =
      (AuxStruct155.auxDef_8343 s.toAuxStruct71).map i ≫ s.toAuxStruct71.aux_sym_535 i := by
  show s.toAuxStruct71.aux_sym_535 (i + 1)
      = s.toAuxStruct71.aux_sym_1013 i ≫ s.toAuxStruct71.aux_sym_535 i
  rw [AuxStruct71.aux_eq_lem_9810, AuxStruct71.aux_eq_lem_4611]

def aux_decl_829 (s : AuxNs4161 p I m E) : AuxNs3839 p I m E where
  toAuxStruct155 := AuxStruct155.auxDef_8343 s.toAuxStruct71
  proj := fun i => s.toAuxStruct71.aux_sym_535 i
  proj_zero := aux_eq_lem_7470 s
  aux_sym_4439 := fun i => aux_lem_28647 s i
  ideal := s.ideal
  boundary := s.boundary
  aux_sym_3230 := s.aux_sym_3230
  boundary_zero := s.boundary_zero
  fld_1330 := fun i hi => s.fld_1330 i hi
  aux_sym_4760 := fun i hi => s.aux_sym_4760 i hi
  aux_sym_2162 := fun i hi => s.aux_sym_2162 i hi
  fld_2193 := fun i hi => s.fld_2193 i hi
  fld_44 := fun i hi => s.fld_44 i hi

@[simp]
theorem aux_eq_lem_9281 (s : AuxNs4161 p I m E) :
    (aux_decl_829 s).toAuxStruct155 = AuxStruct155.auxDef_8343 s.toAuxStruct71 := rfl

@[simp]
theorem aux_eq_lem_11218 (s : AuxNs4161 p I m E) :
    (aux_decl_829 s).toAuxStruct155.length = s.toAuxStruct71.length := rfl

@[simp]
theorem aux_eq_lem_16395 (s : AuxNs4161 p I m E) (i : ℕ) :
    (aux_decl_829 s).proj i = s.toAuxStruct71.aux_sym_535 i := rfl

@[simp]
theorem aux_eq_lem_16424 (s : AuxNs4161 p I m E) (i : ℕ) :
    (aux_decl_829 s).toAuxStruct155.map i = s.toAuxStruct71.aux_sym_1013 i := rfl

@[simp]
theorem aux_eq_lem_15203 (s : AuxNs4161 p I m E) (i : ℕ) :
    (aux_decl_829 s).ideal i = s.ideal i := rfl

@[simp]
theorem aux_eq_lem_6208 (s : AuxNs4161 p I m E) (i : ℕ) :
    (aux_decl_829 s).boundary i = s.boundary i := rfl

@[simp]
theorem aux_eq_lem_11563 (s : AuxNs4161 p I m E) (i : ℕ) :
    (aux_decl_829 s).toAuxStruct155.center i = s.toAuxStruct71.center i := rfl

end AuxNs3839

def schemeSheafListDef_45 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : AuxNs3839 p I m E where
  toAuxStruct155 := schemeDef_34 X
  proj := fun _ => 𝟙 X
  proj_zero := rfl
  aux_sym_4439 := fun _ => (Category.id_comp _).symm
  ideal := fun _ => I
  boundary := fun _ => E
  aux_sym_3230 := (Scheme.IdealSheafData.comap_id I).symm
  boundary_zero := by simp [Scheme.IdealSheafData.comap_id]
  fld_1330 := fun i hi => absurd hi (Nat.not_lt_zero i)
  aux_sym_4760 := fun i hi => absurd hi (Nat.not_lt_zero i)
  aux_sym_2162 := fun i hi => absurd hi (Nat.not_lt_zero i)
  fld_2193 := fun i hi => absurd hi (Nat.not_lt_zero i)
  fld_44 := fun i hi => absurd hi (Nat.not_lt_zero i)

@[simp]
theorem eq_of_scheme_sheaf_lem_87 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (schemeSheafListDef_45 p I m E).toAuxStruct155 = schemeDef_34 X := rfl

@[simp]
theorem eq_zero_of_scheme_sheaf_lem_2 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (schemeSheafListDef_45 p I m E).toAuxStruct155.length = 0 := rfl

@[simp]
theorem eq_of_scheme_sheaf_lem_276 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (schemeSheafListDef_45 p I m E).toAuxStruct155.obj i = X := rfl

@[simp]
theorem eq_of_scheme_sheaf_lem_117 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (schemeSheafListDef_45 p I m E).toAuxStruct155.center i = ⊤ := rfl

@[simp]
theorem eq_of_scheme_sheaf_lem_134 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (schemeSheafListDef_45 p I m E).proj i = 𝟙 X := rfl

@[simp]
theorem eq_of_scheme_sheaf_lem_127 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (schemeSheafListDef_45 p I m E).ideal i = I := rfl

@[simp]
theorem eq_of_scheme_sheaf_lem_152 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (schemeSheafListDef_45 p I m E).boundary i = E := rfl

@[simp]
theorem eq_zero_of_scheme_sheaf_lem_6 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (schemeSheafListDef_45 p I m E).auxDef_2183.toAuxStruct71.length = 0 := rfl

end AuxNs6572
