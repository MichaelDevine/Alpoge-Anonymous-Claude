import Mathlib
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList38
import Reductions.Scheme.SchemeSheafListEq26
import Reductions.Scheme.SchemeSheafComapEq
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

namespace AuxNs2242

theorem aux_lem_23985
    (hinv : SchemeSheafListStruct6.{u}) (P Q : ℕ → Prop) (A : ℕ → AuxNs588.{u})
    (L L' : AuxNs588.{u})
    (h_step_36269 : ∀ a b : ℕ, a < b → P b → Q a)
    (aux_sym_8976 : AuxStruct255 Q L L')
    (aux_sym_2075 : ∀ j : ℕ, AuxNs6162 P j (A j) L)
    (h_step_14244 : AuxNs2545 hinv P A)
    (h_step_14705 : SchemeSheafRingHomStruct4 hinv P A L) :
    AuxNs3079 P (auxDef_12531 hinv A) L := by
  refine
    { cert := ?_, base_change := ?_, fld_2766 := ?_, pushforward := ?_,
      order_le := ?_, center_nonempty := ?_, aux_sym_1737 := ?_, fld_2714 := ?_,
      fld_1639 := ?_, fld_2097 := ?_ }
  · intro T aux_sym_6589 hdim hO i hi
    exact aux_lem_939 hinv P A L h_step_14244 h_step_14705 T aux_sym_6589 hdim
      ((AuxNs6492.aux_iff_lem_225 T).mp hO) i hi
  · intro T aux_sym_6589 hdim hO K _ _ f E' h_step_31046 hV' hP' h_step_27837
    have h_step_53778 : ∀ x : ↥((T.aux_sym_125 K f).aux_sym_5079 E').scheme,
        aux_sym_9990 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (AuxNs6492.aux_iff_lem_225 ((T.aux_sym_125 K f).aux_sym_5079 E')).mp h_step_27837 x
      rwa [AuxNs6492.eq_of_sheaf_list_lem_26, AuxNs6492.eq_of_ring_hom_lem_217] at h
    exact h_step_14705.base_change T aux_sym_6589 hdim ((AuxNs6492.aux_iff_lem_225 T).mp hO) K f E' h_step_31046 hV'
      hP' h_step_53778
  · intro T aux_sym_6589 hdim hO K _ _ f E' h_step_31046 hV' hP' h_step_27837
    have h_step_53778 : ∀ x : ↥((T.aux_sym_125 K f).aux_sym_5079 E').scheme,
        aux_sym_9990 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (AuxNs6492.aux_iff_lem_225 ((T.aux_sym_125 K f).aux_sym_5079 E')).mp h_step_27837 x
      rwa [AuxNs6492.eq_of_sheaf_list_lem_26, AuxNs6492.eq_of_ring_hom_lem_217] at h
    exact h_step_14705.fld_2766 T aux_sym_6589 hdim ((AuxNs6492.aux_iff_lem_225 T).mp hO) K f E' h_step_31046
      hV' hP' h_step_53778
  · intro T aux_sym_6589 hdim hO h_step_19076 h_step_5457 Y q e _ hq aux_sym_4595 J h_step_19878 h_step_27322 hJi
    exact of_scheme_sheaf_lem_94 hinv P Q A L L' h_step_14244 h_step_14705 aux_sym_2075 aux_sym_8976 h_step_36269 T aux_sym_6589 hdim hO
      h_step_19076 h_step_5457 Y q e hq aux_sym_4595 J h_step_19878 h_step_27322 hJi
  · intro T aux_sym_6589 hdim hO i hi x
    exact aux_le_lem_390 hinv P A L h_step_14705 T aux_sym_6589 hdim ((AuxNs6492.aux_iff_lem_225 T).mp hO) i hi x
  · intro T aux_sym_6589 hdim hO i hi
    exact aux_nonempty_lem_81 hinv P A L h_step_14244 h_step_14705 T aux_sym_6589 hdim
      ((AuxNs6492.aux_iff_lem_225 T).mp hO) i hi
  · intro T aux_sym_6589 hdim hO
    exact aux_lem_6632 hinv P A L h_step_14244 h_step_14705 T aux_sym_6589 hdim
      ((AuxNs6492.aux_iff_lem_225 T).mp hO)
  · intro T aux_sym_6589 hdim hO Y q g _ hq E' h_step_31046 hV' hP' h_step_27837
    have h_step_5457 : ((T.aux_sym_1880 Y q g).aux_sym_5079 E').mult = T.mult :=
      (AuxNs6492.eq_of_sheaf_list_lem_26 (T.aux_sym_1880 Y q g) E').trans
        (T.eq_of_scheme_lem_432 Y q g)
    have h_step_53778 : ∀ x : ↥((T.aux_sym_1880 Y q g).aux_sym_5079 E').scheme,
        aux_sym_9990 ((T.aux_sym_1880 Y q g).aux_sym_5079 E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (AuxNs6492.aux_iff_lem_225 ((T.aux_sym_1880 Y q g).aux_sym_5079 E')).mp h_step_27837 x
      rwa [h_step_5457] at h
    exact h_step_14705.fld_2714 T aux_sym_6589 hdim ((AuxNs6492.aux_iff_lem_225 T).mp hO) Y q g hq E' h_step_31046
      hV' hP' h_step_53778
  · intro T aux_sym_6589 hdim hO Y q g _ _ hq E' h_step_31046 hV' hP' h_step_27837
    have h_step_5457 : ((T.aux_sym_1880 Y q g).aux_sym_5079 E').mult = T.mult :=
      (AuxNs6492.eq_of_sheaf_list_lem_26 (T.aux_sym_1880 Y q g) E').trans
        (T.eq_of_scheme_lem_432 Y q g)
    have h_step_53778 : ∀ x : ↥((T.aux_sym_1880 Y q g).aux_sym_5079 E').scheme,
        aux_sym_9990 ((T.aux_sym_1880 Y q g).aux_sym_5079 E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (AuxNs6492.aux_iff_lem_225 ((T.aux_sym_1880 Y q g).aux_sym_5079 E')).mp h_step_27837 x
      rwa [h_step_5457] at h
    exact h_step_14705.fld_1639 T aux_sym_6589 hdim ((AuxNs6492.aux_iff_lem_225 T).mp hO) Y q g hq
      E' h_step_31046 hV' hP' h_step_53778
  · intro T aux_sym_6589 hdim hO hemp
    exact aux_eq_zero_lem_1807 hinv P A T aux_sym_6589 hdim
      ((AuxNs6492.aux_iff_lem_225 T).mp hO) hemp

theorem aux_le_lem_9027
    (hinv : SchemeSheafListStruct6.{u}) (n : ℕ) (A : ℕ → AuxNs588.{u})
    (L L' : AuxNs588.{u})
    (aux_sym_8976 : AuxStruct255 (fun d => d < n) L L')
    (aux_sym_2075 : ∀ j : ℕ, AuxNs6162 (fun d => d ≤ n) j (A j) L)
    (h_step_14244 : AuxNs2545 hinv (fun d => d ≤ n) A)
    (h_step_14705 : SchemeSheafRingHomStruct4 hinv (fun d => d ≤ n) A L) :
    AuxNs3079 (fun d => d ≤ n) (auxDef_12531 hinv A) L :=
  aux_lem_23985 hinv (fun d => d ≤ n) (fun d => d < n) A L L'
    (fun _ _ hab hb => lt_of_lt_of_le hab hb) aux_sym_8976 aux_sym_2075 h_step_14244 h_step_14705

end AuxNs2242

end AuxNs6572
