import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs982

def AuxNs3222 {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure AuxNs526 (T : AuxNs6492.{u}) : Prop where
  valid : T.AuxNs91
  fld_2710 : ∀ x ∈ aux_sym_2398 T.ideal T.mult, AuxNs3222 T.boundary T.ideal x

theorem AuxNs526.aux_lem_14566 {T : AuxNs6492.{u}}
    (h : AuxStruct283 T) : AuxNs526 T :=
  ⟨h.valid, fun x _ => h.monomial x⟩

structure SchemeSheafRingHomStruct (P : ℕ → Prop) (F : AuxNs588.{u}) : Prop where
  h_step_42459 :
    ∀ (T : AuxNs6492.{u}), AuxNs526 T → P T.dim →
      ∀ i < (F T).length,
        (↑((F T).center i).support : Set ↥((F T).auxDef_136 i)) ⊆
          AuxNs4161.iUnionDef_4 (F T) i
  cert :
    ∀ (T : AuxNs6492.{u}), AuxNs526 T → P T.dim →
      ∀ i < (F T).length,
        AuxNs3813 ((F T).auxDef_136 i) (AuxNs4161.schemeDef_142 (F T) i) ((F T).ideal i) T.mult
          (AuxNs4161.iUnionDef_4 (F T) i) ((F T).center i)
  base_change :
    ∀ (T : AuxNs6492.{u}), AuxNs526 T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.aux_sym_125 L f).scheme.IdealSheafData),
        AuxNs6492.AuxNs1775 (T.aux_sym_125 L f).boundary E' →
          AuxNs526 ((T.aux_sym_125 L f).aux_sym_5079 E') →
            P ((T.aux_sym_125 L f).aux_sym_5079 E').dim →
              AuxNs3978
                (Limits.pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
                (F ((T.aux_sym_125 L f).aux_sym_5079 E')).toAuxStruct71 (F T).toAuxStruct71
  fld_2766 :
    ∀ (T : AuxNs6492.{u}), AuxNs526 T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.aux_sym_125 L f).scheme.IdealSheafData),
        AuxNs6492.AuxNs1775 (T.aux_sym_125 L f).boundary E' →
          AuxNs526 ((T.aux_sym_125 L f).aux_sym_5079 E') →
            P ((T.aux_sym_125 L f).aux_sym_5079 E').dim →
              AuxNs1146
                (Limits.pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
                (F ((T.aux_sym_125 L f).aux_sym_5079 E')).toAuxStruct71 (F T).toAuxStruct71
  center_eq :
    ∀ (T : AuxNs6492.{u}), AuxNs526 T → P T.dim →
      ∀ i < (F T).length,
        (F T).center i = sheafListDef_13 ((F T).ideal i) T.mult ((F T).boundary i)
  h_step_19186 :
    ∀ (T : AuxNs6492.{u}), AuxNs526 T → P T.dim →
      ∀ i < (F T).length, sheafFinsetListDef_4 ((F T).ideal i) T.mult ((F T).boundary i) ≠ 0
  aux_le_lem_1333 :
    ∀ (T : AuxNs6492.{u}), AuxNs526 T → P T.dim →
      ∀ t, t + 1 < (F T).length →
        (aux_sym_110 ((F T).ideal t) T.mult ((F T).boundary t)).Le
          (aux_sym_110 ((F T).ideal (t + 1)) T.mult ((F T).boundary (t + 1)))
  h_step_48904 :
    ∀ (T : AuxNs6492.{u}), AuxNs526 T → P T.dim →
      ∀ i ≤ (F T).length, ∀ x ∈ aux_sym_2398 ((F T).ideal i) T.mult,
        AuxNs3222 ((F T).boundary i) ((F T).ideal i) x
  center_nonempty :
    ∀ (T : AuxNs6492.{u}), AuxNs526 T → P T.dim →
      ∀ i < (F T).length, (↑((F T).center i).support : Set ↥((F T).auxDef_136 i)).Nonempty
  aux_sym_1737 :
    ∀ (T : AuxNs6492.{u}), AuxNs526 T → P T.dim →
      AuxNs4161.auxDef_11702 (F T)
  fld_2714 :
    ∀ (T : AuxNs6492.{u}), AuxNs526 T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
        ∀ (E' : List Y.IdealSheafData),
          AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
            AuxNs526 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') →
              P ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim →
                AuxNs3978 h
                  (F ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).toAuxStruct71 (F T).toAuxStruct71
  fld_1639 :
    ∀ (T : AuxNs6492.{u}), AuxNs526 T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.aux_sym_535 = q →
        ∀ (E' : List Y.IdealSheafData),
          AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
            AuxNs526 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') →
              P ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim →
                AuxNs1146 h
                  (F ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).toAuxStruct71 (F T).toAuxStruct71
  fld_2097 :
    ∀ (T : AuxNs6492.{u}), AuxNs526 T → P T.dim →
      aux_sym_2398 T.ideal T.mult = ∅ → (F T).length = 0

def schemeComapDef_2 : Prop :=
  ∀ (T : AuxNs6492.{u}), AuxNs526 T →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
      AuxNs526 (T.aux_sym_1880 Y q h) →
      ((sheafFinsetListDef_4 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0 ∨
          (aux_sym_110 T.ideal T.mult T.boundary).Le
            (aux_sym_110 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h))) ∧
        (((aux_sym_110 T.ideal T.mult T.boundary).rank =
              (aux_sym_110 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).rank ∧
            (aux_sym_110 T.ideal T.mult T.boundary).value =
              (aux_sym_110 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).value ∧
            (aux_sym_110 T.ideal T.mult T.boundary).listDef_79 =
              (aux_sym_110 (T.ideal.comap h) T.mult
                (T.boundary.map fun D => D.comap h)).listDef_79) →
          sheafListDef_13 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) =
            (sheafListDef_13 T.ideal T.mult T.boundary).comap h) ∧
        ((sheafListDef_13 T.ideal T.mult T.boundary).comap h = ⊤ →
          (aux_sym_110 T.ideal T.mult T.boundary).AuxStruct24
              (aux_sym_110 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)) ∨
            sheafFinsetListDef_4 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0))

theorem aux_lem_7439 (H : schemeComapDef_2.{u}) : schemeComapDef_8.{u} := by
  intro T hT Y q h _ hq hT'
  exact H T (AuxNs526.aux_lem_14566 hT) Y q h hq
    (AuxNs526.aux_lem_14566 hT')

end AuxNs982

end AuxNs6572

end
