import Mathlib
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafComap17
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafListEq15
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

namespace AuxNs2242

theorem of_scheme_comap_lem_2
    (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop) (A : ℕ → AuxNs588.{u})
    (T : AuxNs6492.{u}) (h : AuxNs327 P T)
    (Y : Scheme.{u}) (φ : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth φ]
    (n : AuxStruct71 Y) (hn : n.length = 0)
    (hempty : aux_sym_2398 (T.ideal.comap φ) T.mult = (∅ : Set ↥Y)) :
    AuxNs3978 φ n (auxDef_12531 hinv A T).toAuxStruct71 := by
  have : CharZero T.base := h.valid.charZero
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := h.valid.smooth
  refine of_scheme_comap_lem_3 φ n
    (auxDef_12531 hinv A T).toAuxStruct71 hn ?_
  intro i hi ψ hψ
  refine comap_eq_of_scheme_sheaf_lem_177 ψ ((auxDef_12531 hinv A T).toAuxStruct71.center i) ?_
  intro y hy
  have hmem : ((auxDef_12531 hinv A T).toAuxStruct71.aux_sym_535 i).base (ψ.base y)
      ∈ aux_sym_2398 T.ideal T.mult :=
    SchemeSheafNs18.aux_sym_6798 T h.valid (auxDef_12531 hinv A T) i hi
      (ψ.base y) hy
  have hfy : φ.base y ∈ aux_sym_2398 T.ideal T.mult := by
    have h1 : φ.base y
        = ((auxDef_12531 hinv A T).toAuxStruct71.aux_sym_535 i).base (ψ.base y) := by
      rw [← hψ]
      rfl
    rw [h1]
    exact hmem
  have hcs := aux_sym_2465 T.base T.aux_sym_535 φ T.ideal T.mult
  rw [hempty] at hcs
  have hy2 : y ∈ (∅ : Set ↥Y) := by
    rw [hcs]
    exact hfy
  exact hy2.elim

theorem of_scheme_comap_lem_4
    (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop) (A : ℕ → AuxNs588.{u})
    (B : AuxNs588.{u})
    (h_step_20403 : AuxNs2545 hinv P A) (h_step_52435 : SchemeSheafRingHomStruct4 hinv P A B)
    (T : AuxNs6492.{u}) (h : AuxNs327 P T)
    (Y : Scheme.{u}) (φ : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth φ]
    (n : AuxStruct71 Y) (hn : n.length = 0)
    (hempty : aux_sym_2398 (T.ideal.comap φ) T.mult = (∅ : Set ↥Y)) :
    AuxNs3978 φ n (auxDef_12531 hinv A T).toAuxStruct71 :=
  of_scheme_comap_lem_2 hinv P A T h Y φ n hn hempty

end AuxNs2242

end AuxNs6572
