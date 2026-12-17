import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeComap2
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeMod8
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdeal26
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeIUnionEq
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeMod15
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace AuxNs6572

namespace AuxNs2614

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
  (S : AuxNs2614 k Y aux_sym_9633)

def schemeDef_20 (i : ℕ) : S.aux_sym_217 i ⟶ Spec (CommRingCat.of k) :=
  S.aux_sym_5623.aux_sym_535 i ≫ S.aux_sym_4708

@[simp] theorem aux_eq_lem_2948 (i : ℕ) :
    S.schemeDef_20 i = S.aux_sym_5623.aux_sym_535 i ≫ S.aux_sym_4708 := rfl

def auxDef_20 (i : ℕ) : List (S.aux_sym_217 i).IdealSheafData := S.schemeSheafListDef_5.boundary i

theorem aux_eq_lem_11821 (i : ℕ) : S.auxDef_20 i = S.schemeSheafListDef_5.boundary i := rfl

def auxDef_5199 (i : ℕ) : S.schemeDef_270 i ⟶ S.schemeDef_270 0 :=
  Nat.rec (motive := fun j => S.schemeDef_270 j ⟶ S.schemeDef_270 0) (𝟙 _)
    (fun j ih => S.auxDef_9120 j ≫ ih) i

@[simp] theorem aux_eq_lem_8982 : S.auxDef_5199 0 = 𝟙 (S.schemeDef_270 0) := rfl

@[simp] theorem aux_eq_lem_593 (i : ℕ) :
    S.auxDef_5199 (i + 1) = S.auxDef_9120 i ≫ S.auxDef_5199 i := rfl

def auxDef_5448 : S.schemeDef_270 0 ⟶ Y :=
  (coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0) ≫ S.auxDef_9786.hom

theorem aux_eq_lem_12772 :
    S.auxDef_5448 = (coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0) ≫ S.auxDef_9786.hom := rfl

theorem aux_eq_lem_2116 : S.auxDef_5448 ≫ aux_sym_9633 = S.auxDef_6486 0 ≫ S.schemeDef_20 0 := by
  have h_step_13798 : S.emb ≫ S.aux_sym_4708 = aux_sym_9633 := S.fld_301
  have hz : S.aux_sym_5623.aux_sym_535 0 = S.aux_sym_5623.isoZero.hom :=
    AuxStruct71.aux_eq_lem_621 S.aux_sym_5623
  have hspec := S.aux_eq_lem_14300
  calc S.auxDef_5448 ≫ aux_sym_9633
      = (coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0) ≫ S.auxDef_9786.hom ≫ aux_sym_9633 := by
        rw [aux_eq_lem_12772, Category.assoc]
    _ = ((coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0) ≫ S.auxDef_9786.hom ≫
          (S.emb ≫ S.aux_sym_5623.isoZero.inv)) ≫
          (S.aux_sym_5623.isoZero.hom ≫ S.aux_sym_4708) := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, h_step_13798]
    _ = S.auxDef_6486 0 ≫ S.schemeDef_20 0 := by
        rw [hspec, aux_eq_lem_2948, hz]

def auxDef_6826 (i : ℕ) : S.schemeDef_137 i ⟶ Y :=
  S.auxDef_10336 i ≫ S.auxDef_5199 i ≫ S.auxDef_5448

theorem aux_eq_lem_15996 (i : ℕ) :
    S.auxDef_6826 i = S.auxDef_10336 i ≫ S.auxDef_5199 i ≫ S.auxDef_5448 := rfl

def auxDef_2620 : Prop := S.schemeSheafDef_64 S.aux_sym_272 = ⊤

def auxDef_4441 : Prop :=
  ∀ i, i < S.aux_sym_272 →
    AlgebraicGeometry.Smooth (S.auxDef_10336 i ≫ S.auxDef_6486 i ≫ S.schemeDef_20 i)

def auxDef_4575 : Prop :=
  ∀ i, i < S.aux_sym_272 →
    Dense ((S.auxDef_6826 i).base ⁻¹' (aux_sym_9633.smoothLocus : Set ↥Y))

def auxDef_8375 (h : S.auxDef_5065) : Prop :=
  (S.auxDef_5174 h).auxDef_8758 ((aux_sym_6247 aux_sym_9633 : TopologicalSpace.Closeds ↥Y) : Set ↥Y)

def auxDef_11966 : Prop :=
  ∀ i, i < S.aux_sym_272 →
    ∃ (T : (S.sheafDef_18 i).subscheme.Opens),
      IsClosed ((T : Set ↥((S.sheafDef_18 i).subscheme))) ∧
      ∃ e : S.schemeDef_137 i ≅ T.toScheme,
        e.hom ≫ T.ι ≫ (S.sheafDef_18 i).subschemeι = S.auxDef_10336 i ≫ S.auxDef_6486 i

def auxDef_5525 : Prop :=
  ∀ i, i < S.aux_sym_272 → ∀ (j : ℕ) (hj : j < (S.auxDef_20 i).length),
    ∀ C ∈ irreducibleComponents ↥(S.schemeDef_137 i),
      ¬ ((S.auxDef_10336 i ≫ S.auxDef_6486 i).base '' C ⊆
        ((((S.auxDef_20 i).get ⟨j, hj⟩).support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i)) :
          Set ↥(S.aux_sym_217 i)))

def iUnionDef : Prop :=
  ∀ i, i < S.aux_sym_272 →
    (S.auxDef_6826 i).base ⁻¹' ((aux_sym_6247 aux_sym_9633 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) =
      (S.auxDef_10336 i ≫ S.auxDef_6486 i).base ⁻¹'
        (⋃ D ∈ S.auxDef_20 i,
          ((D.support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i)) : Set ↥(S.aux_sym_217 i)))

def auxDef_11013 : Prop :=
  ∀ i, i < S.aux_sym_272 → AuxNs3933 (S.schemeDef_20 i) (S.sheafDef_18 i) (S.auxDef_20 i)

def auxDef_3165 : Prop :=
  ∀ i, i ≤ S.aux_sym_272 → AlgebraicGeometry.Smooth (S.schemeDef_20 i)

def auxDef_14250 : Prop :=
  ∀ i, i ≤ S.aux_sym_272 → AuxNs918 (S.schemeDef_20 i) (S.auxDef_20 i)

theorem aux_lem_26251 (h : S.auxDef_5065) (j : ℕ) :
    (coprod.inl : S.schemeDef_270 j ⟶ S.schemeDef_216 j) ≫ (S.auxDef_5174 h).aux_sym_535 j =
      S.auxDef_5199 j ≫ S.auxDef_5448 := by
  induction j with
  | zero =>
    have h0 : (S.auxDef_5174 h).aux_sym_535 0 = S.auxDef_9786.hom :=
      AuxStruct71.aux_eq_lem_621 (S.auxDef_5174 h)
    rw [h0, S.aux_eq_lem_8982, Category.id_comp, S.aux_eq_lem_12772]
  | succ j ih =>
    have h_step_7145 : (S.auxDef_5174 h).aux_decl_44 (Nat.le_succ j) = S.aux_sym_275 j := by
      rw [AuxStruct71.aux_eq_lem_11837]
      exact S.aux_eq_lem_7515 j
    have hd := (S.auxDef_5174 h).aux_eq_lem_4611 (Nat.le_succ j)
    rw [h_step_7145] at hd
    have e1 : (coprod.inl : S.schemeDef_270 (j + 1) ⟶ S.schemeDef_216 (j + 1)) ≫
          (S.auxDef_5174 h).aux_sym_535 (j + 1)
        = ((coprod.inl : S.schemeDef_270 (j + 1) ⟶ S.schemeDef_216 (j + 1)) ≫ S.aux_sym_275 j)
            ≫ (S.auxDef_5174 h).aux_sym_535 j :=
      ((Category.assoc (coprod.inl : S.schemeDef_270 (j + 1) ⟶ S.schemeDef_216 (j + 1))
            (S.aux_sym_275 j) ((S.auxDef_5174 h).aux_sym_535 j)).trans
        (congrArg (fun f : S.schemeDef_216 (j + 1) ⟶ Y =>
          (coprod.inl : S.schemeDef_270 (j + 1) ⟶ S.schemeDef_216 (j + 1)) ≫ f) hd)).symm
    have e2 : ((coprod.inl : S.schemeDef_270 (j + 1) ⟶ S.schemeDef_216 (j + 1)) ≫ S.aux_sym_275 j)
            ≫ (S.auxDef_5174 h).aux_sym_535 j
        = (S.auxDef_9120 j ≫ (coprod.inl : S.schemeDef_270 j ⟶ S.schemeDef_216 j))
            ≫ (S.auxDef_5174 h).aux_sym_535 j :=
      congrArg (fun g : S.schemeDef_270 (j + 1) ⟶ S.schemeDef_216 j =>
        g ≫ (S.auxDef_5174 h).aux_sym_535 j) (S.aux_lem_14829 j)
    have aux_sym_7858 : (S.auxDef_9120 j ≫ (coprod.inl : S.schemeDef_270 j ⟶ S.schemeDef_216 j))
                 ≫ (S.auxDef_5174 h).aux_sym_535 j
        = S.auxDef_9120 j ≫ ((coprod.inl : S.schemeDef_270 j ⟶ S.schemeDef_216 j)
            ≫ (S.auxDef_5174 h).aux_sym_535 j) :=
      Category.assoc _ _ _
    have aux_sym_755 : S.auxDef_9120 j ≫ ((coprod.inl : S.schemeDef_270 j ⟶ S.schemeDef_216 j)
                 ≫ (S.auxDef_5174 h).aux_sym_535 j)
        = S.auxDef_9120 j ≫ (S.auxDef_5199 j ≫ S.auxDef_5448) :=
      congrArg (fun g : S.schemeDef_270 j ⟶ Y => S.auxDef_9120 j ≫ g) ih
    have aux_sym_6595 : S.auxDef_9120 j ≫ (S.auxDef_5199 j ≫ S.auxDef_5448)
        = S.auxDef_5199 (j + 1) ≫ S.auxDef_5448 := by
      rw [S.aux_eq_lem_593 j, Category.assoc]
    exact e1.trans (e2.trans (aux_sym_7858.trans (aux_sym_755.trans aux_sym_6595)))

end AuxNs2614

def schemeDef_158 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_2620

def schemeDef_141 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_4441

def schemeDef_188 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_4575

def schemeDef_39 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u})
    (h_step_37435 : schemeDef_191 A h_step_13798 h_step_52795 aux_sym_4595) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_8375 (h_step_37435 k Y aux_sym_9633)

def schemeDef_89 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_11966

def schemeDef_18 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_5525

def schemeDef_80 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).iUnionDef

def schemeDef_251 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_11013

def schemeDef_120 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_3165

def schemeDef_230 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_14250

private theorem of_scheme_lem_329 {Z : Scheme.{u}} (f : (⊥_ Scheme.{u}) ⟶ Z) :
    AlgebraicGeometry.Smooth f := by
  have hf : f = initial.to Z := initial.hom_ext _ _
  rw [hf]
  infer_instance

private theorem eq_of_scheme_lem_247 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (W : Set ↥C) :
    (f ≫ g).base ⁻¹' W = f.base ⁻¹' (g.base ⁻¹' W) := by
  ext x
  simp

private theorem aux_lem_7913 {α : Type u} [TopologicalSpace α] [IsEmpty α]
    (T : Set α) : Dense T := fun x => isEmptyElim x

private theorem of_scheme_sheaf_lem_171 {X : Scheme.{u}} (hX : IsEmpty ↥X)
    (D : X.IdealSheafData) : AuxNs4531 D := fun x => (hX.false x).elim

private theorem of_scheme_lem_369 {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth f := by
  rw [h]
  exact hg

private theorem of_scheme_lem_426 {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g) (W : Set ↥Z)
    (hg : Dense (g.base ⁻¹' W)) : Dense (f.base ⁻¹' W) := by
  rw [h]
  exact hg

private theorem of_scheme_lem_186 {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g)
    (W : TopologicalSpace.Closeds ↥Z) (hg : AuxNs4531 (schemeSheafDef_13 g W)) :
    AuxNs4531 (schemeSheafDef_13 f W) := by
  rw [h]
  exact hg

private theorem of_scheme_lem_312 {A B : Scheme.{u}} (T : Set ↥(A ⨿ B))
    (hA : Dense ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' T))
    (hB : Dense ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' T)) : Dense T := by
  rw [dense_iff_inter_open]
  intro U hU aux_sym_8036
  obtain ⟨z, hz⟩ := aux_sym_8036
  by_cases h_step_8231 : z ∈ Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base
  · obtain ⟨a, ha⟩ := h_step_8231
    have hopen : IsOpen ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' U) :=
      hU.preimage (Scheme.Hom.continuous _)
    have hne2 : ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' U).Nonempty := by
      refine ⟨a, ?_⟩
      rw [Set.mem_preimage, ha]
      exact hz
    obtain ⟨x, hxU, h_step_14262⟩ := (dense_iff_inter_open.mp hA) _ hopen hne2
    exact ⟨(coprod.inl : A ⟶ A ⨿ B).base x, hxU, h_step_14262⟩
  · have hzr : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [eq_of_scheme_lem_79]
      exact h_step_8231
    obtain ⟨b, hb⟩ := hzr
    have hopen : IsOpen ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' U) :=
      hU.preimage (Scheme.Hom.continuous _)
    have hne2 : ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' U).Nonempty := by
      refine ⟨b, ?_⟩
      rw [Set.mem_preimage, hb]
      exact hz
    obtain ⟨x, hxU, h_step_14262⟩ := (dense_iff_inter_open.mp hB) _ hopen hne2
    exact ⟨(coprod.inr : B ⟶ A ⨿ B).base x, hxU, h_step_14262⟩

private theorem of_scheme_lem_139 {A B Z : Scheme.{u}} (g : A ⨿ B ⟶ Z) (W : Set ↥Z)
    (hA : Dense (((coprod.inl : A ⟶ A ⨿ B) ≫ g).base ⁻¹' W))
    (hB : Dense (((coprod.inr : B ⟶ A ⨿ B) ≫ g).base ⁻¹' W)) :
    Dense (g.base ⁻¹' W) := by
  refine of_scheme_lem_312 _ ?_ ?_
  · rwa [eq_of_scheme_lem_247] at hA
  · rwa [eq_of_scheme_lem_247] at hB

private theorem of_scheme_lem_354 {P Q Z : Scheme.{u}} (a : P ⟶ Z) (b : Q ⟶ Z)
    (W : Set ↥Z) (ha : Dense (a.base ⁻¹' W)) (hb : Dense (b.base ⁻¹' W)) :
    Dense ((coprod.desc a b).base ⁻¹' W) := by
  refine of_scheme_lem_139 (coprod.desc a b) W ?_ ?_
  · rw [coprod.inl_desc]
    exact ha
  · rw [coprod.inr_desc]
    exact hb

private theorem of_scheme_lem_464 {P Q Z : Scheme.{u}} (a : P ⟶ Z) (b : Q ⟶ Z)
    (W : TopologicalSpace.Closeds ↥Z)
    (ha : AuxNs4531 (schemeSheafDef_13 a W)) (hb : AuxNs4531 (schemeSheafDef_13 b W)) :
    AuxNs4531 (schemeSheafDef_13 (coprod.desc a b) W) := by
  refine AuxNs4531.of_scheme_lem_253 (coprod.desc a b) W ?_ ?_
  · rw [coprod.inl_desc]
    exact ha
  · rw [coprod.inr_desc]
    exact hb

private theorem of_scheme_lem_41 {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z) (hA : IsEmpty ↥A)
    (hP : AlgebraicGeometry.Smooth ((coprod.inr : P ⟶ A ⨿ P) ≫ g)) :
    AlgebraicGeometry.Smooth g := by
  have hdesc : coprod.desc ((coprod.inl : A ⟶ A ⨿ P) ≫ g)
      ((coprod.inr : P ⟶ A ⨿ P) ≫ g) = g :=
    coprod.hom_ext (by rw [coprod.inl_desc]) (by rw [coprod.inr_desc])
  have hA' : AlgebraicGeometry.Smooth ((coprod.inl : A ⟶ A ⨿ P) ≫ g) := by
    have := hA
    exact of_scheme_lem_117 _
  exact of_scheme_lem_369 hdesc.symm (of_scheme_lem_164 _ _ hA' hP)

private theorem of_scheme_lem_62 {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z) (W : Set ↥Z)
    (hA : IsEmpty ↥A)
    (hP : Dense (((coprod.inr : P ⟶ A ⨿ P) ≫ g).base ⁻¹' W)) : Dense (g.base ⁻¹' W) := by
  have := hA
  exact of_scheme_lem_139 g W (aux_lem_7913 _) hP

private theorem of_scheme_lem_283 {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z)
    (W : TopologicalSpace.Closeds ↥Z) (hA : IsEmpty ↥A)
    (hP : AuxNs4531 (schemeSheafDef_13 ((coprod.inr : P ⟶ A ⨿ P) ≫ g) W)) :
    AuxNs4531 (schemeSheafDef_13 g W) :=
  AuxNs4531.of_scheme_lem_253 g W (of_scheme_sheaf_lem_171 hA _) hP

private theorem of_scheme_lem_163 {X₁ X₂ Z W : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (p : Z ⟶ W) (hg : AlgebraicGeometry.Smooth (g ≫ p)) :
    AlgebraicGeometry.Smooth ((eqToHom e ≫ g) ≫ p) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem of_scheme_lem_490 {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (hg : AlgebraicGeometry.IsProper g) : AlgebraicGeometry.IsProper (eqToHom e ≫ g) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem of_scheme_lem_355 {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (W : Set ↥Z) (hg : Dense (g.base ⁻¹' W)) : Dense ((eqToHom e ≫ g).base ⁻¹' W) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem of_scheme_lem_245 {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂)
    (g : X₂ ⟶ Z) (W : TopologicalSpace.Closeds ↥Z) (hg : AuxNs4531 (schemeSheafDef_13 g W)) :
    AuxNs4531 (schemeSheafDef_13 (eqToHom e ≫ g) W) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem mem_of_continuous_lem_6 {α β : Type u} [TopologicalSpace α]
    [TopologicalSpace β] (f : α → β) (g : β → α) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)
    {C : Set β} (hC : C ∈ irreducibleComponents β) :
    g '' C ∈ irreducibleComponents α := by
  obtain ⟨hirr, hmax⟩ := hC
  refine ⟨hirr.image g hg.continuousOn, ?_⟩
  intro b hb hsub
  have hb' : IsIrreducible (f '' b) := hb.image f hf.continuousOn
  have h_step_30178 : C ⊆ f '' b := by
    intro y hy
    exact ⟨g y, hsub ⟨y, hy, rfl⟩, hfg y⟩
  have h_step_5434 := hmax hb' h_step_30178
  intro x hx
  exact ⟨f x, h_step_5434 ⟨x, hx, rfl⟩, hgf x⟩

private theorem i_union_prod_eq_of_scheme_lem_2 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ((L.prod.support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ⋃ D ∈ L, ((D.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  induction L with
  | nil =>
      rw [sheaf_list_eq_of_scheme_lem_13]
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_top]
  | cons D E ih =>
      rw [prod_eq_of_scheme_sheaf_lem]
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_mul, ih]

private theorem comap_eq_of_scheme_sheaf_lem_149 {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData) :
    (((I.comap f).support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = f.base ⁻¹' ((I.support : TopologicalSpace.Closeds ↥Z) : Set ↥Z) := by
  simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]

private theorem le_of_scheme_lem_57 (h_step_13497 : schemeSheafDef_7.{u}) {X : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] (s : AuxStruct71 X) :
    ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsProper (s.aux_sym_535 i) := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [AuxStruct71.aux_eq_lem_621 s]
      infer_instance
  | succ n ih =>
      intro hn
      have hlt : n < s.length := hn
      have : AlgebraicGeometry.IsNoetherian (s.auxDef_136 n) :=
        of_scheme_lem_512 s n (le_of_lt hlt)
      have : AlgebraicGeometry.IsProper (s.aux_sym_535 n) := ih (le_of_lt hlt)
      have : AlgebraicGeometry.IsProper (s.aux_sym_1013 n) :=
        h_step_13497 _ _ _ _ (s.aux_lem_28122 n hlt)
      have h1 : s.aux_sym_1013 n ≫ s.aux_sym_535 n = s.aux_sym_535 (n + 1) := by
        rw [AuxStruct71.aux_eq_lem_9810]
        exact s.aux_eq_lem_4611 (Nat.le_succ n)
      rw [← h1]
      infer_instance

private theorem aux_eq_lem_14402 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs2614 k Y aux_sym_9633) :
    ∀ i : ℕ, S.auxDef_5199 i ≫ S.auxDef_6486 0 ≫ S.schemeDef_20 0 = S.auxDef_6486 i ≫ S.schemeDef_20 i := by
  intro i
  induction i with
  | zero => rw [S.aux_eq_lem_8982, Category.id_comp]
  | succ j ih =>
      have h2 : S.aux_sym_771 j ≫ S.aux_sym_5623.aux_sym_535 j = S.aux_sym_5623.aux_sym_535 (j + 1) := by
        rw [show S.aux_sym_771 j = S.aux_sym_5623.aux_sym_1013 j from rfl, AuxStruct71.aux_eq_lem_9810]
        exact S.aux_sym_5623.aux_eq_lem_4611 (Nat.le_succ j)
      have h1 : S.aux_sym_771 j ≫ S.schemeDef_20 j = S.schemeDef_20 (j + 1) := by
        rw [S.aux_eq_lem_2948 j, S.aux_eq_lem_2948 (j + 1), ← Category.assoc, h2]
      calc S.auxDef_5199 (j + 1) ≫ S.auxDef_6486 0 ≫ S.schemeDef_20 0
          = S.auxDef_9120 j ≫ (S.auxDef_5199 j ≫ S.auxDef_6486 0 ≫ S.schemeDef_20 0) := by
            rw [S.aux_eq_lem_593 j, Category.assoc]
        _ = S.auxDef_9120 j ≫ S.auxDef_6486 j ≫ S.schemeDef_20 j := by rw [ih]
        _ = (S.auxDef_9120 j ≫ S.auxDef_6486 j) ≫ S.schemeDef_20 j := by rw [Category.assoc]
        _ = (S.auxDef_6486 (j + 1) ≫ S.aux_sym_771 j) ≫ S.schemeDef_20 j := by rw [S.aux_eq_lem_12530]
        _ = S.auxDef_6486 (j + 1) ≫ (S.aux_sym_771 j ≫ S.schemeDef_20 j) := by rw [Category.assoc]
        _ = S.auxDef_6486 (j + 1) ≫ S.schemeDef_20 (j + 1) := by rw [h1]

private theorem eq_of_scheme_lem_305 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs2614 k Y aux_sym_9633) (i : ℕ) :
    S.auxDef_6826 i ≫ aux_sym_9633 = S.auxDef_10336 i ≫ S.auxDef_6486 i ≫ S.schemeDef_20 i := by
  rw [S.aux_eq_lem_15996 i, Category.assoc, Category.assoc, S.aux_eq_lem_2116,
    aux_eq_lem_14402 S i]

private theorem eq_of_scheme_lem_50 {A₁ A₀ P Q Z : Scheme.{u}} (φ : Q ⟶ A₀)
    (τ : (A₁ ⨿ (P ⨿ Q)) ⟶ (A₀ ⨿ P)) (u : (A₁ ⨿ (P ⨿ Q)) ⟶ Z) (v : (A₀ ⨿ P) ⟶ Z)
    (w : Q ⟶ Z)
    (hτ : (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) ≫ τ
        = coprod.desc (coprod.inr : P ⟶ (A₀ ⨿ P)) (φ ≫ (coprod.inl : A₀ ⟶ (A₀ ⨿ P))))
    (aux_sym_6589 : τ ≫ v = u)
    (hw : φ ≫ ((coprod.inl : A₀ ⟶ (A₀ ⨿ P)) ≫ v) = w) :
    (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) ≫ u
      = coprod.desc ((coprod.inr : P ⟶ (A₀ ⨿ P)) ≫ v) w := by
  rw [← hw, ← aux_sym_6589, ← Category.assoc (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) τ v, hτ]
  apply coprod.hom_ext <;> simp

private theorem of_scheme_lem_523 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.QuasiCompact aux_sym_9633]
    (S : AuxNs2614 k Y aux_sym_9633)
    (h_step_41036 : S.auxDef_11966) (h_step_38182 : S.auxDef_5525)
    (h_step_40855 : S.iUnionDef) (h_step_357 : S.auxDef_11013) (h_step_55176 : S.auxDef_14250)
    (h_step_34118 : S.auxDef_3165) (h_step_19758 : schemeSheafListDef_9.{u})
    (i : ℕ) (hi : i < S.aux_sym_272) :
    AuxNs4531 (schemeSheafDef_13 (S.auxDef_6826 i) (aux_sym_6247 aux_sym_9633)) := by
  obtain ⟨T, h_step_26687, e, he⟩ := h_step_41036 i hi
  have : AlgebraicGeometry.Smooth (S.schemeDef_20 i) := h_step_34118 i (le_of_lt hi)
  have h_step_36207 : AlgebraicGeometry.IsOpenImmersion e.inv := inferInstance
  have hgf : ∀ x : ↥(S.schemeDef_137 i), e.inv.base (e.hom.base x) = x := by
    intro x
    simp
  have hfg : ∀ x : ↥(T.toScheme), e.hom.base (e.inv.base x) = x := by
    intro x
    simp
  have h_step_30233 : e.inv ≫ (S.auxDef_10336 i ≫ S.auxDef_6486 i) = T.ι ≫ (S.sheafDef_18 i).subschemeι := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hbase : ∀ x : ↥(T.toScheme),
      (S.auxDef_10336 i ≫ S.auxDef_6486 i).base (e.inv.base x)
        = (T.ι ≫ (S.sheafDef_18 i).subschemeι).base x := by
    intro x
    have hh := congrArg (fun f : T.toScheme ⟶ S.aux_sym_217 i => f.base x) h_step_30233
    simpa using hh
  have h_step_28198 : ∀ D ∈ S.auxDef_20 i, ∀ C ∈ irreducibleComponents ↥(T.toScheme),
      ¬ ((T.ι ≫ (S.sheafDef_18 i).subschemeι).base '' C ⊆
        ((D.support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i)) : Set ↥(S.aux_sym_217 i))) := by
    intro D hD C hC hsub
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hD
    have hC' : e.inv.base '' C ∈ irreducibleComponents ↥(S.schemeDef_137 i) :=
      mem_of_continuous_lem_6 e.hom.base e.inv.base
        (Scheme.Hom.continuous _) (Scheme.Hom.continuous _) hgf hfg hC
    have h_step_5657 : (S.auxDef_10336 i ≫ S.auxDef_6486 i).base '' (e.inv.base '' C)
        = (T.ι ≫ (S.sheafDef_18 i).subschemeι).base '' C := by
      rw [Set.image_image]
      exact Set.image_congr (fun x _ => hbase x)
    have hoff := h_step_38182 i hi j hj (e.inv.base '' C) hC'
    rw [List.get_eq_getElem] at hoff
    exact hoff (by rw [h_step_5657]; exact hsub)
  have h_step_18532 := h_step_19758 k (S.aux_sym_217 i) (S.schemeDef_20 i) (S.auxDef_20 i) (S.sheafDef_18 i)
      (h_step_55176 i (le_of_lt hi)) (h_step_357 i hi) T h_step_26687 h_step_28198
  have hpre : ∀ W : Set ↥(S.aux_sym_217 i),
      (T.ι ≫ (S.sheafDef_18 i).subschemeι).base ⁻¹' W
        = e.inv.base ⁻¹' ((S.auxDef_10336 i ≫ S.auxDef_6486 i).base ⁻¹' W) := by
    intro W
    ext x
    simp only [Set.mem_preimage]
    rw [← hbase x]
  have h_step_16557 : (((((S.auxDef_20 i).prod.comap
        (T.ι ≫ (S.sheafDef_18 i).subschemeι)).support) :
          TopologicalSpace.Closeds ↥(T.toScheme)) : Set ↥(T.toScheme))
      = (T.ι ≫ (S.sheafDef_18 i).subschemeι).base ⁻¹'
        (⋃ D ∈ S.auxDef_20 i,
          ((D.support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i)) : Set ↥(S.aux_sym_217 i))) := by
    rw [comap_eq_of_scheme_sheaf_lem_149, i_union_prod_eq_of_scheme_lem_2]
  have hrp : schemeSheafDef_13 (e.inv ≫ S.auxDef_6826 i) (aux_sym_6247 aux_sym_9633)
      = ((S.auxDef_20 i).prod.comap (T.ι ≫ (S.sheafDef_18 i).subschemeι)).radical := by
    refine eq_of_scheme_sheaf_lem_342 _ _ _ ?_
    rw [h_step_16557, hpre, ← h_step_40855 i hi, eq_of_scheme_lem_247]
  refine AuxNs4531.of_scheme_sheaf_lem_36 (schemeSheafDef_13 (S.auxDef_6826 i) (aux_sym_6247 aux_sym_9633))
      (fun _ : Unit => T.toScheme) (fun _ => e.inv) (fun _ => h_step_36207) ?_ ?_
  · intro x
    exact ⟨(), e.hom.base x, hgf x⟩
  · intro _
    rw [comap_eq_of_scheme_lem_32 e.inv (S.auxDef_6826 i) (aux_sym_6247 aux_sym_9633), hrp]
    exact h_step_18532

private theorem le_of_scheme_lem_44 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs2614 k Y aux_sym_9633)
    (G : ∀ j, S.schemeDef_44 j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.auxDef_6826 j))
    (h_step_35302 : S.auxDef_4441) :
    ∀ j, j ≤ S.aux_sym_272 → AlgebraicGeometry.Smooth (G j ≫ aux_sym_9633) := by
  intro j
  induction j with
  | zero =>
      intro _
      exact of_scheme_lem_329 (G 0 ≫ aux_sym_9633)
  | succ j ih =>
      intro hj
      have hj' : j < S.aux_sym_272 := hj
      have e1 : G (j + 1) ≫ aux_sym_9633
          = coprod.desc (G j ≫ aux_sym_9633) (S.auxDef_6826 j ≫ aux_sym_9633) :=
        (congrArg (fun t : S.schemeDef_44 (j + 1) ⟶ Y => t ≫ aux_sym_9633) (hG j)).trans
          (coprod.desc_comp aux_sym_9633 (G j) (S.auxDef_6826 j))
      refine of_scheme_lem_369 e1 ?_
      refine of_scheme_lem_164 _ _ (ih (le_of_lt hj')) ?_
      exact of_scheme_lem_369 (eq_of_scheme_lem_305 S j) (h_step_35302 j hj')

private theorem le_of_scheme_lem_82 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs2614 k Y aux_sym_9633)
    (G : ∀ j, S.schemeDef_44 j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.auxDef_6826 j))
    (h_step_9363 : S.auxDef_4575) :
    ∀ j, j ≤ S.aux_sym_272 → Dense ((G j).base ⁻¹' (aux_sym_9633.smoothLocus : Set ↥Y)) := by
  intro j
  induction j with
  | zero =>
      intro _
      have : IsEmpty ↥(S.schemeDef_44 0) := (inferInstance : IsEmpty ↥(⊥_ Scheme.{u}))
      exact aux_lem_7913 _
  | succ j ih =>
      intro hj
      have hj' : j < S.aux_sym_272 := hj
      refine of_scheme_lem_426 (hG j) _ ?_
      exact of_scheme_lem_354 _ _ _ (ih (le_of_lt hj')) (h_step_9363 j hj')

private theorem le_of_scheme_lem_65 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.QuasiCompact aux_sym_9633]
    (S : AuxNs2614 k Y aux_sym_9633) (G : ∀ j, S.schemeDef_44 j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.auxDef_6826 j))
    (h_step_41036 : S.auxDef_11966) (h_step_38182 : S.auxDef_5525)
    (h_step_40855 : S.iUnionDef) (h_step_357 : S.auxDef_11013) (h_step_55176 : S.auxDef_14250)
    (h_step_34118 : S.auxDef_3165) (h_step_19758 : schemeSheafListDef_9.{u}) :
    ∀ j, j ≤ S.aux_sym_272 → AuxNs4531 (schemeSheafDef_13 (G j) (aux_sym_6247 aux_sym_9633)) := by
  intro j
  induction j with
  | zero =>
      intro _
      exact of_scheme_sheaf_lem_171 (inferInstance : IsEmpty ↥(⊥_ Scheme.{u}))
        (schemeSheafDef_13 (G 0) (aux_sym_6247 aux_sym_9633))
  | succ j ih =>
      intro hj
      have hj' : j < S.aux_sym_272 := hj
      refine of_scheme_lem_186 (hG j) _ ?_
      exact of_scheme_lem_464 _ _ _ (ih (le_of_lt hj'))
        (of_scheme_lem_523 S h_step_41036 h_step_38182 h_step_40855 h_step_357 h_step_55176 h_step_34118
          h_step_19758 j hj')

private theorem of_scheme_lem_238 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.QuasiCompact aux_sym_9633]
    (S : AuxNs2614 k Y aux_sym_9633) (h : S.auxDef_5065)
    (h_step_11401 : S.auxDef_2620) (h_step_35302 : S.auxDef_4441) (h_step_9363 : S.auxDef_4575)
    (h_step_5830 : S.auxDef_8375 h) (h_step_41036 : S.auxDef_11966)
    (h_step_38182 : S.auxDef_5525) (h_step_40855 : S.iUnionDef)
    (h_step_357 : S.auxDef_11013) (h_step_34118 : S.auxDef_3165) (h_step_55176 : S.auxDef_14250)
    (h_step_19758 : schemeSheafListDef_9.{u}) (h_step_13497 : schemeSheafDef_7.{u}) :
    AuxNs491 k Y aux_sym_9633 (S.auxDef_2053 h) := by
  have : IsNoetherianRing ↑(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian Y := of_scheme_lem_429 aux_sym_9633
  have h_step_47360 : ∀ j : ℕ, S.aux_sym_275 j ≫ (S.auxDef_5174 h).aux_sym_535 j
      = (S.auxDef_5174 h).aux_sym_535 (j + 1) := by
    intro j
    have h_step_7145 : (S.auxDef_5174 h).aux_decl_44 (Nat.le_succ j) = S.aux_sym_275 j := by
      rw [AuxStruct71.aux_eq_lem_11837]
      exact S.aux_eq_lem_7515 j
    have hd := (S.auxDef_5174 h).aux_eq_lem_4611 (Nat.le_succ j)
    rw [h_step_7145] at hd
    exact hd
  have h_step_34266 : ∀ j : ℕ, S.auxDef_10336 j ≫ ((coprod.inl : S.schemeDef_270 j ⟶ S.schemeDef_216 j) ≫
      (S.auxDef_5174 h).aux_sym_535 j) = S.auxDef_6826 j := by
    intro j
    rw [S.aux_lem_26251 h j]
    exact (S.aux_eq_lem_15996 j).symm
  have h_step_25590 : ∀ j : ℕ,
      ((coprod.inr : S.schemeDef_44 (j + 1) ⟶ S.schemeDef_216 (j + 1)) ≫
          (S.auxDef_5174 h).aux_sym_535 (j + 1))
        = coprod.desc ((coprod.inr : S.schemeDef_44 j ⟶ S.schemeDef_216 j) ≫
            (S.auxDef_5174 h).aux_sym_535 j) (S.auxDef_6826 j) := fun j =>
    eq_of_scheme_lem_50 (S.auxDef_10336 j) (S.aux_sym_275 j) ((S.auxDef_5174 h).aux_sym_535 (j + 1))
      ((S.auxDef_5174 h).aux_sym_535 j) (S.auxDef_6826 j) (coprod.inr_desc _ _) (h_step_47360 j) (h_step_34266 j)
  have h_step_26194 : IsEmpty ↥(S.schemeDef_270 S.aux_sym_272) := by
    have h2 : Set.range ⇑(S.auxDef_6486 S.aux_sym_272)
        = (((S.schemeSheafDef_64 S.aux_sym_272).support : TopologicalSpace.Closeds ↥(S.aux_sym_217 S.aux_sym_272)) :
          Set ↥(S.aux_sym_217 S.aux_sym_272)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι _
    have h3 : (((S.schemeSheafDef_64 S.aux_sym_272).support : TopologicalSpace.Closeds ↥(S.aux_sym_217 S.aux_sym_272)) :
        Set ↥(S.aux_sym_217 S.aux_sym_272)) = ∅ := by
      have h1 : S.schemeSheafDef_64 S.aux_sym_272 = ⊤ := h_step_11401
      simp [h1, AlgebraicGeometry.Scheme.IdealSheafData.support_top]
    rw [h3] at h2
    exact Set.range_eq_empty_iff.mp h2
  have htop : (S.auxDef_2053 h).auxDef_109
      = eqToHom (AuxStruct71.aux_eq_lem_10207 (S.auxDef_5174 h)) ≫ (S.auxDef_5174 h).auxDef_109 :=
    AuxStruct71.aux_eq_lem_5019 (S.auxDef_5174 h)
  have h_step_47489 : (S.auxDef_5174 h).auxDef_109 = (S.auxDef_5174 h).aux_sym_535 S.aux_sym_272 :=
    AuxStruct71.aux_eq_lem_7528 (S.auxDef_5174 h)
  have h_step_23047 : AlgebraicGeometry.Smooth
      (((coprod.inr : S.schemeDef_44 S.aux_sym_272 ⟶ S.schemeDef_216 S.aux_sym_272) ≫
        (S.auxDef_5174 h).aux_sym_535 S.aux_sym_272) ≫ aux_sym_9633) :=
    le_of_scheme_lem_44 S
      (fun j => (coprod.inr : S.schemeDef_44 j ⟶ S.schemeDef_216 j) ≫ (S.auxDef_5174 h).aux_sym_535 j)
      h_step_25590 h_step_35302 S.aux_sym_272 le_rfl
  have h_step_15119 : Dense ((((coprod.inr : S.schemeDef_44 S.aux_sym_272 ⟶ S.schemeDef_216 S.aux_sym_272) ≫
      (S.auxDef_5174 h).aux_sym_535 S.aux_sym_272)).base ⁻¹' (aux_sym_9633.smoothLocus : Set ↥Y)) :=
    le_of_scheme_lem_82 S
      (fun j => (coprod.inr : S.schemeDef_44 j ⟶ S.schemeDef_216 j) ≫ (S.auxDef_5174 h).aux_sym_535 j)
      h_step_25590 h_step_9363 S.aux_sym_272 le_rfl
  have h_step_30791 : AuxNs4531 (schemeSheafDef_13
      ((coprod.inr : S.schemeDef_44 S.aux_sym_272 ⟶ S.schemeDef_216 S.aux_sym_272) ≫
        (S.auxDef_5174 h).aux_sym_535 S.aux_sym_272) (aux_sym_6247 aux_sym_9633)) :=
    le_of_scheme_lem_65 S
      (fun j => (coprod.inr : S.schemeDef_44 j ⟶ S.schemeDef_216 j) ≫ (S.auxDef_5174 h).aux_sym_535 j)
      h_step_25590 h_step_41036 h_step_38182 h_step_40855 h_step_357 h_step_55176 h_step_34118 h_step_19758 S.aux_sym_272 le_rfl
  have h_step_9727 : AlgebraicGeometry.Smooth ((S.auxDef_5174 h).aux_sym_535 S.aux_sym_272 ≫ aux_sym_9633) := by
    refine of_scheme_lem_41 (A := S.schemeDef_270 S.aux_sym_272) (P := S.schemeDef_44 S.aux_sym_272)
      ((S.auxDef_5174 h).aux_sym_535 S.aux_sym_272 ≫ aux_sym_9633) h_step_26194 ?_
    exact of_scheme_lem_369 (Category.assoc _ _ _).symm h_step_23047
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htop, h_step_47489]
    refine of_scheme_lem_163 _ _ _ ?_
    exact h_step_9727
  · rw [htop, h_step_47489]
    exact of_scheme_lem_490 _ _
      (le_of_scheme_lem_57 h_step_13497 (S.auxDef_5174 h) S.aux_sym_272 le_rfl)
  · exact of_scheme_lem_336 aux_sym_9633 _ (AuxStruct71.aux_lem_31622 _ h_step_5830)
  · rw [htop, h_step_47489]
    refine of_scheme_lem_355 _ _ _ ?_
    exact of_scheme_lem_62 (A := S.schemeDef_270 S.aux_sym_272) (P := S.schemeDef_44 S.aux_sym_272)
      _ _ h_step_26194 h_step_15119
  · exact AuxStruct71.aux_lem_31622 _ h_step_5830
  · rw [htop, h_step_47489]
    refine of_scheme_lem_245 _ _ _ ?_
    exact of_scheme_lem_283 (A := S.schemeDef_270 S.aux_sym_272)
      (P := S.schemeDef_44 S.aux_sym_272) _ _ h_step_26194 h_step_30791

theorem scheme_lem_13 (A : schemeSheafListDef_50.{u})
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (h_step_37435 : schemeDef_191 A h_step_13798 h_step_52795 aux_sym_4595)
    (h_step_11401 : schemeDef_158 A h_step_13798 h_step_52795 aux_sym_4595)
    (h_step_35302 : schemeDef_141 A h_step_13798 h_step_52795 aux_sym_4595)
    (h_step_9363 : schemeDef_188 A h_step_13798 h_step_52795 aux_sym_4595)
    (h_step_5830 : schemeDef_39 A h_step_13798 h_step_52795 aux_sym_4595 h_step_37435)
    (h_step_41036 : schemeDef_89 A h_step_13798 h_step_52795 aux_sym_4595)
    (h_step_38182 : schemeDef_18 A h_step_13798 h_step_52795 aux_sym_4595)
    (h_step_40855 : schemeDef_80 A h_step_13798 h_step_52795 aux_sym_4595)
    (h_step_357 : schemeDef_251 A h_step_13798 h_step_52795 aux_sym_4595)
    (h_step_34118 : schemeDef_120 A h_step_13798 h_step_52795 aux_sym_4595)
    (h_step_55176 : schemeDef_230 A h_step_13798 h_step_52795 aux_sym_4595)
    (h_step_19758 : schemeSheafListDef_9.{u}) (h_step_13497 : schemeSheafDef_7.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
      [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y],
      AuxNs491 k Y aux_sym_9633
        ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_2053 (h_step_37435 k Y aux_sym_9633)) := by
  intro k _ _ Y aux_sym_9633 _ _ _ _
  exact of_scheme_lem_238 (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633)
    (h_step_37435 k Y aux_sym_9633) (h_step_11401 k Y aux_sym_9633) (h_step_35302 k Y aux_sym_9633) (h_step_9363 k Y aux_sym_9633) (h_step_5830 k Y aux_sym_9633)
    (h_step_41036 k Y aux_sym_9633) (h_step_38182 k Y aux_sym_9633) (h_step_40855 k Y aux_sym_9633) (h_step_357 k Y aux_sym_9633) (h_step_34118 k Y aux_sym_9633)
    (h_step_55176 k Y aux_sym_9633) h_step_19758 h_step_13497

end AuxNs6572

end
