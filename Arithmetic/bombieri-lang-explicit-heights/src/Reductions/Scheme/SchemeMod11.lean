import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeFinsetComap
import Reductions.Scheme.SchemeSheafFinset4
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafMvpoly
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeDefs3
import Reductions.Scheme.SchemeSheaf4
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdealIff4

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem of_scheme_lem_454 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace.reindex (e.symm : m → n) S ≫ AffineSpace.reindex (e : n → m) S =
      𝟙 (AffineSpace n S) := by
  ext1
  · simp
  · rename_i i
    simp
    show (ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e.symm : m → n) S)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e : n → m) S)))
          (AffineSpace.coord S i)) = AffineSpace.coord S i
    simp

private theorem of_scheme_lem_99 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace.reindex (e : n → m) S ≫ AffineSpace.reindex (e.symm : m → n) S =
      𝟙 (AffineSpace m S) := by
  ext1
  · simp
  · rename_i i
    simp
    show (ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e : n → m) S)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e.symm : m → n) S)))
          (AffineSpace.coord S i)) = AffineSpace.coord S i
    simp

def schemeDef_40 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace n S ≅ AffineSpace m S where
  hom := AffineSpace.reindex (e.symm : m → n) S
  inv := AffineSpace.reindex (e : n → m) S
  hom_inv_id := of_scheme_lem_454 e S
  inv_hom_id := of_scheme_lem_99 e S

@[simp]
theorem eq_of_scheme_lem_508 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (schemeDef_40 e S).hom = AffineSpace.reindex (e.symm : m → n) S := rfl

@[simp]
theorem eq_of_scheme_lem_284 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (schemeDef_40 e S).inv = AffineSpace.reindex (e : n → m) S := rfl

theorem eq_of_scheme_lem_523 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (schemeDef_40 e S).hom ≫ (AffineSpace m S ↘ S) = (AffineSpace n S ↘ S) := by
  simp [schemeDef_40, AffineSpace.reindex]

theorem eq_of_scheme_lem_341 {n m : Type u} (e : n ≃ m) (S : Scheme.{u})
    {Z : Scheme.{u}} (g : S ⟶ Z) :
    (schemeDef_40 e S).hom ≫ (AffineSpace m S ↘ S) ≫ g = (AffineSpace n S ↘ S) ≫ g := by
  rw [← Category.assoc, eq_of_scheme_lem_523]

theorem scheme_lem_88 (k : Type u) [Field k] {n m : Type u} (e : n ≃ m) :
    (schemeDef_40 e (Spec (CommRingCat.of k))).hom ≫ schemeDef_189 k m =
      schemeDef_189 k n := by
  exact eq_of_scheme_lem_523 e (Spec (CommRingCat.of k))

theorem scheme_lem_98 (k : Type u) [Field k] {n m : Type u}
    (e : n ≃ m) {Z : Scheme.{u}} (g : Spec (CommRingCat.of k) ⟶ Z) :
    (schemeDef_40 e (Spec (CommRingCat.of k))).hom ≫ schemeDef_189 k m ≫ g =
      schemeDef_189 k n ≫ g := by
  rw [← Category.assoc, scheme_lem_88]

def auxDef_10901 (n : ℕ) : ULift.{u, 0} (Fin n ⊕ Fin 1) ≃ ULift.{u, 0} (Fin (n + 1)) :=
  Equiv.ulift.trans (finSumFinEquiv.trans Equiv.ulift.symm)

def schemeDef_56 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : AuxNs5119 k Y p) (n : ℕ)
    (φ : G.aux_sym_2645 ≅ schemeDef_223 k (ULift.{u, 0} (Fin n))) :
    G.aux_sym_2645 ⟶ schemeDef_223 k (ULift.{u, 0} (Fin (n + 1))) :=
  φ.hom ≫ auxDef_13159 k n 1 ≫
    (schemeDef_40 (auxDef_10901.{u} n) (Spec (CommRingCat.of k))).hom

theorem of_scheme_lem_140 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : AuxNs5119 k Y p) (n : ℕ)
    (φ : G.aux_sym_2645 ≅ schemeDef_223 k (ULift.{u, 0} (Fin n))) :
    AlgebraicGeometry.IsClosedImmersion (schemeDef_56 G n φ) := by
  have h : AlgebraicGeometry.IsClosedImmersion
      (φ.hom ≫ auxDef_13159 k n 1 ≫
        (schemeDef_40 (auxDef_10901.{u} n) (Spec (CommRingCat.of k))).hom) :=
    inferInstance
  exact h

theorem of_scheme_lem_495 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : AuxNs5119 k Y p) (n : ℕ)
    (φ : G.aux_sym_2645 ≅ schemeDef_223 k (ULift.{u, 0} (Fin n)))
    (hφ : φ.hom ≫ schemeDef_189 k (ULift.{u, 0} (Fin n)) = G.aux_sym_4708) :
    schemeDef_56 G n φ ≫ schemeDef_189 k (ULift.{u, 0} (Fin (n + 1))) =
      G.aux_sym_4708 := by
  have h : schemeDef_56 G n φ =
      φ.hom ≫ auxDef_13159 k n 1 ≫
        (schemeDef_40 (auxDef_10901.{u} n) (Spec (CommRingCat.of k))).hom := rfl
  rw [h]
  simp only [Category.assoc]
  rw [scheme_lem_88, aux_lem_6014, hφ]

theorem of_scheme_lem_178 (aux_sym_4595 : auxDef_9415.{u}) {k : Type u}
    [Field k] [CharZero k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)}
    (G : AuxNs5119 k Y p) (n : ℕ)
    (φ : G.aux_sym_2645 ≅ schemeDef_223 k (ULift.{u, 0} (Fin n))) :
    AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin (n + 1))))
      (schemeDef_56 G n φ) 1 := by
  have h1 : AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin n ⊕ Fin 1)))
      (auxDef_13159 k n 1) 1 := aux_lem_11645 aux_sym_4595 k n 1
  have h2 : AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin (n + 1))))
      (auxDef_13159 k n 1 ≫
        (schemeDef_40 (auxDef_10901.{u} n) (Spec (CommRingCat.of k))).hom) 1 :=
    h1.of_scheme_lem_368 (schemeDef_40 (auxDef_10901.{u} n) (Spec (CommRingCat.of k)))
      (schemeDef_189 k (ULift.{u, 0} (Fin (n + 1))))
      (scheme_lem_88 k (auxDef_10901.{u} n))
  have h_step_45035 : schemeDef_56 G n φ =
      φ.hom ≫ auxDef_13159 k n 1 ≫
        (schemeDef_40 (auxDef_10901.{u} n) (Spec (CommRingCat.of k))).hom := rfl
  rw [h_step_45035]
  exact h2.of_scheme_lem_2 φ

def schemeDef_275 (aux_sym_4595 : auxDef_9415.{u}) {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (G : AuxNs5119 k Y p) (n : ℕ)
    (φ : G.aux_sym_2645 ≅ schemeDef_223 k (ULift.{u, 0} (Fin n)))
    (hφ : φ.hom ≫ schemeDef_189 k (ULift.{u, 0} (Fin n)) = G.aux_sym_4708) :
    AuxNs3935 G where
  fld_1943 := 1
  dim := n + 1
  toAffine := schemeDef_56 G n φ
  fld_950 := le_rfl
  aux_sym_10455 := Nat.succ_le_succ (Nat.zero_le n)
  fld_1458 := of_scheme_lem_140 G n φ
  fld_2025 := of_scheme_lem_495 G n φ hφ
  h_step_14464 := of_scheme_lem_178 aux_sym_4595 G n φ

def schemeDef_254 (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] :
    AuxNs3935 (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) :=
  schemeDef_275 aux_sym_4595 (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) ((h_step_13798 k Y aux_sym_9633).choose)
    (Iso.refl _) (by exact Category.id_comp _)

end AuxNs6572

end
