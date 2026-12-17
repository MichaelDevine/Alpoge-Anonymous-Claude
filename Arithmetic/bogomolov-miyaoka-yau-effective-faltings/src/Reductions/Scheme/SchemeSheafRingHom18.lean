import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheafRingHom10
import Reductions.Scheme.SchemeSheafRingHom14
import Reductions.Scheme.SchemeSheafIdeal24
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

theorem of_sheaf_list_lem_36
    (h_step_24221 : ∀ (S : AuxNs6492.{u}) (F : List S.scheme.IdealSheafData), S.AuxNs91 →
      AuxNs6492.AuxNs1775 S.boundary F → (S.aux_sym_5079 F).AuxNs91)
    (T : AuxNs6492.{u}) (E' : List T.scheme.IdealSheafData)
    (h_step_31046 : AuxNs6492.AuxNs1775 T.boundary E')
    (hV : (T.aux_sym_5079 E').AuxNs91) : T.AuxNs91 := by
  have h_step_44864 : AuxNs6492.AuxNs1775 (T.aux_sym_5079 E').boundary T.boundary := h_step_31046.symm
  have h := h_step_24221 (T.aux_sym_5079 E') T.boundary hV h_step_44864
  have he : (T.aux_sym_5079 E').aux_sym_5079 T.boundary = T := AuxNs6492.aux_eq_lem_16099 T
  rwa [he] at h

private theorem eq_of_sheaf_list_lem_4 (S : AuxNs6492.{u})
    (E' : List S.scheme.IdealSheafData) (j : ℕ) (h_step_34832 : j < E'.length)
    (hj : j < S.boundary.length)
    (h_step_29053 : E'.get ⟨j, h_step_34832⟩ = S.boundary.get ⟨j, hj⟩) :
    aux_sym_694.schemeSheafDef_33 (S.aux_sym_5079 E') j h_step_34832 = aux_sym_694.schemeSheafDef_33 S j hj := by
  rw [aux_sym_694.aux_eq_lem_14778 (S.aux_sym_5079 E') j h_step_34832,
    aux_sym_694.aux_eq_lem_14778 S j hj]
  exact congrArg (fun D => aux_sym_694.schemeSheafDef_81 S.ideal S.mult D) h_step_29053

private theorem aux_eq_lem_14398 (S : AuxNs6492.{u}) :
    aux_sym_694.sheafComapDef_5 S = S.ideal := by
  unfold aux_sym_694.sheafComapDef_5
  simp [Scheme.IdealSheafData.comap_id]

theorem sheaf_ring_hom_lt_lem
    {hres : AuxNs5746.{u}} {hno : schemeSheafDef_62.{u}}
    (h_step_46701 : SchemeSheafRingHomStruct2 hres hno)
    (h_step_24221 : ∀ (S : AuxNs6492.{u}) (F : List S.scheme.IdealSheafData), S.AuxNs91 →
      AuxNs6492.AuxNs1775 S.boundary F → (S.aux_sym_5079 F).AuxNs91) :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
        (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData),
        AuxNs6492.AuxNs1775 (T.aux_sym_125 K f).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (h_step_34832 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_125 K f).boundary →
          ((T.aux_sym_125 K f).aux_sym_5079 E').AuxNs91 →
            aux_sym_694.schemeSheafDef_33 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 =
              (aux_sym_694.schemeSheafDef_33 T j hj).comap (ringHomDef_27 T K f) := by
  intro T hV K iK h_step_37579 f E' h_step_31046 j hj h_step_34832 h_step_54454 hV'
  have h_step_13759 : (T.aux_sym_125 K f).AuxNs91 :=
    of_sheaf_list_lem_36 h_step_24221 (T.aux_sym_125 K f) E' h_step_31046 hV'
  have hj' : j < (T.aux_sym_125 K f).boundary.length := by
    have h := congrArg List.length h_step_54454
    rw [List.length_take, List.length_take] at h
    omega
  have h_step_29053 : E'.get ⟨j, h_step_34832⟩ = (T.aux_sym_125 K f).boundary.get ⟨j, hj'⟩ :=
    eq_of_list_lem_44 E' (T.aux_sym_125 K f).boundary j h_step_54454 h_step_34832 hj'
  rw [eq_of_sheaf_list_lem_4 (T.aux_sym_125 K f) E' j h_step_34832 hj' h_step_29053]
  exact h_step_46701.fld_2515 T hV K f h_step_13759 j hj hj'

theorem sheaf_ring_hom_lem :
    ∀ (T : AuxNs6492.{u}) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData),
      aux_sym_694.sheafComapDef_5 ((T.aux_sym_125 K f).aux_sym_5079 E') =
        (aux_sym_694.sheafComapDef_5 T).comap (ringHomDef_27 T K f) := by
  intro T K iK h_step_37579 f E'
  rw [aux_eq_lem_14398, aux_eq_lem_14398, AuxNs6492.eq_of_sheaf_list_lem_14]
  exact AuxNs6492.comap_of_ring_hom_lem T K f

end AuxNs6572
