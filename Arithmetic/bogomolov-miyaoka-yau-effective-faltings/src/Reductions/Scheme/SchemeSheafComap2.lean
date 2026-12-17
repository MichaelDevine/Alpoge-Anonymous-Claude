import Mathlib
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafContinuous2
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace AuxNs6572

namespace AuxNs2614

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
  (S : AuxNs2614 k Y aux_sym_9633)

def auxDef_3005 : Prop :=
  ∀ i, i < S.aux_sym_272 → ∀ p : ↥(S.schemeDef_270 i),
    p ∈ (((S.schemeSheafComapDef_16 i).support : TopologicalSpace.Closeds ↥(S.schemeDef_270 i)) :
        Set ↥(S.schemeDef_270 i)) →
      (S.auxDef_5199 i ≫ S.auxDef_5448).base p ∈
        ((aux_sym_6247 aux_sym_9633 : TopologicalSpace.Closeds ↥Y) : Set ↥Y)

def auxDef_4927 (j : ℕ) : S.schemeDef_216 j ⟶ Y :=
  Nat.rec (motive := fun j => S.schemeDef_216 j ⟶ Y) S.auxDef_9786.hom
    (fun j ih => S.aux_sym_275 j ≫ ih) j

@[simp] theorem aux_eq_lem_4072 : S.auxDef_4927 0 = S.auxDef_9786.hom := rfl

@[simp] theorem aux_eq_lem_1356 (j : ℕ) :
    S.auxDef_4927 (j + 1) = S.aux_sym_275 j ≫ S.auxDef_4927 j := rfl

theorem aux_eq_lem_14476 (h : S.auxDef_5065) (j : ℕ) :
    S.auxDef_4927 j = (S.auxDef_5174 h).aux_sym_535 j := by
  induction j with
  | zero =>
      show S.auxDef_9786.hom = (S.auxDef_5174 h).aux_sym_535 0
      rw [(S.auxDef_5174 h).aux_eq_lem_621]
      rfl
  | succ j ih =>
      have hb : (S.auxDef_5174 h).aux_sym_1013 j = S.aux_sym_275 j := S.aux_eq_lem_7515 j
      rw [aux_eq_lem_1356, ih, (S.auxDef_5174 h).aux_eq_lem_14680, hb]
      rfl

theorem aux_lem_31057 (j : ℕ) :
    (coprod.inl : S.schemeDef_270 j ⟶ S.schemeDef_216 j) ≫ S.auxDef_4927 j =
      S.auxDef_5199 j ≫ S.auxDef_5448 := by
  induction j with
  | zero =>
      show (coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0) ≫ S.auxDef_9786.hom
          = 𝟙 (S.schemeDef_270 0) ≫ S.auxDef_5448
      rw [Category.id_comp, aux_eq_lem_12772]
  | succ j ih =>
      rw [aux_eq_lem_1356, ← Category.assoc, S.aux_lem_14829 j, Category.assoc, ih,
        aux_eq_lem_593, Category.assoc]

theorem aux_lem_3580 (h : S.auxDef_5065)
    (hc : S.auxDef_8375 h) : S.auxDef_3005 := by
  intro i hi p hp
  have : AlgebraicGeometry.QuasiCompact (S.schemeSheafComapDef_16 i).subschemeι := inferInstance
  have : AlgebraicGeometry.QuasiCompact
      ((S.schemeSheafComapDef_16 i).subschemeι ≫ (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i)) :=
    inferInstance
  have hcomap : (S.aux_sym_4984 i).comap (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i)
      = S.schemeSheafComapDef_16 i := by
    have hk := comap_eq_of_scheme_lem_30 (Y := S.schemeDef_44 i) (S.schemeSheafComapDef_16 i).subschemeι
    rw [Scheme.IdealSheafData.ker_subschemeι] at hk
    exact hk
  have hp2 : p ∈ ((S.aux_sym_4984 i).comap
      (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i)).support := by
    rw [hcomap]
    exact hp
  have hp3 : (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i).base p
      ∈ (S.aux_sym_4984 i).support :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp hp2
  have hmem := hc i hi _ hp3
  have e : (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i) ≫ (S.auxDef_5174 h).aux_sym_535 i
      = S.auxDef_5199 i ≫ S.auxDef_5448 := by
    rw [← S.aux_eq_lem_14476 h i]
    exact S.aux_lem_31057 i
  have key : ((S.auxDef_5174 h).aux_sym_535 i).base
      ((coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i).base p)
      = (S.auxDef_5199 i ≫ S.auxDef_5448).base p :=
    congrArg (fun g : S.schemeDef_270 i ⟶ Y => g.base p) e
  rw [← key]
  exact hmem

end AuxNs2614

end AuxNs6572

end
