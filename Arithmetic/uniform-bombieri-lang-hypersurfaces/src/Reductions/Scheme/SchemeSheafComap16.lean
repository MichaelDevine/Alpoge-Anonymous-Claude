import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafComapLe2
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafRingHom11
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.Scheme.SchemeSheafListDefs11
import Reductions.Scheme.SchemeSheafList40
import Reductions.Scheme.SchemeSheafList37
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafListEq20
import Reductions.Scheme.SchemeSheafListEq2
import Reductions.Scheme.SchemeSheafList49
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafRingHom6
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafFinsetEq6
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace SchemeSheafNs7

private theorem aux_lem_8246 (hG : AuxNs4678.{u}) :
    schemeSheafRingHomDef_2.{u} := by
  intro T hT L _ _ f B b pB h_step_21788 aux_sym_4484 EB h_step_39657 Q a b' hpb A y
  subst h_step_21788
  have hQ : IsPullback
      (Limits.pullback.fst b (Limits.pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)))
      (Limits.pullback.snd b (Limits.pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))) b
      (Limits.pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) :=
    IsPullback.of_hasPullback _ _
  let E : Q ≅ Limits.pullback (b ≫ T.aux_sym_535) (schemeRingHomDef_25 T.base L f) :=
    hpb.isoIsPullback B (Limits.pullback T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) hQ ≪≫
      Limits.pullbackRightPullbackFstIso T.aux_sym_535 (schemeRingHomDef_25 T.base L f) b
  have he : E.hom ≫ Limits.pullback.fst (b ≫ T.aux_sym_535) (schemeRingHomDef_25 T.base L f) = a := by
    simp [E, Iso.trans_hom]
  have hcomp : A.comap a =
      (A.comap
        (Limits.pullback.fst (b ≫ T.aux_sym_535) (schemeRingHomDef_25 T.base L f))).comap E.hom := by
    rw [← he]
    simp [Scheme.IdealSheafData.comap_comp]
  have h1 : aux_sym_9990 (A.comap a) y
      = aux_sym_9990 (A.comap (Limits.pullback.fst (b ≫ T.aux_sym_535) (schemeRingHomDef_25 T.base L f)))
          (E.hom.base y) := by
    rw [hcomp]
    exact AuxNs6572.comap_eq_of_scheme_sheaf_lem_216 E.hom _ y
  have h2 := hG.fld_576
    (AuxNs6492.mk T.base B (b ≫ T.aux_sym_535) aux_sym_4484 T.mult EB) h_step_39657 L f A (E.hom.base y)
  have h3 : aux_sym_9990 A
      ((Limits.pullback.fst (b ≫ T.aux_sym_535) (schemeRingHomDef_25 T.base L f)).base (E.hom.base y))
      = aux_sym_9990 A (a y) := by
    rw [← he]
    simp
  exact h1.trans (h2.trans h3)

theorem aux_lem_16748 (hG : AuxNs4678.{u})
    (hinv : SchemeSheafListStruct6.{u}) : AuxStruct174 hinv := by
  have h := aux_lem_7564 hG.fld_1983 hinv
      (aux_lem_8246 hG) (fun _ => True)
  exact
    { cert := fun T hTm i hi => h.cert T hTm trivial i hi
      center_nonempty := fun T hTm i hi => h.center_nonempty T hTm trivial i hi
      aux_sym_1737 := fun T hTm => h.aux_sym_1737 T hTm trivial
      fld_2097 := fun T hTm hc => h.fld_2097 T hTm trivial hc }

theorem aux_le_lem_3411 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u}) (n : ℕ)
    (A B : AuxNs588.{u}) (hspec : AuxNs3079 (fun d => d ≤ n) A B) :
    AuxStruct255 (fun d => d ≤ n) (fun T => auxDef_7918 hinv T (aux_sym_8185 T A)) A := by
  have h_step_16576 : AuxStruct174 hinv := aux_lem_16748 hG hinv
  refine
    { cert := fun T hT hdim i hi => aux_lem_22382 hG hinv h_step_16576 hspec hT hdim i hi
      fld_40 := fun T hT hdim hE h_step_26621 =>
        aux_lem_14987 hG hinv h_step_16576 hspec hT hdim hE h_step_26621
      center_nonempty := fun T hT hdim i hi =>
        aux_nonempty_lem_22 hG hinv h_step_16576 hspec hT hdim i hi
      aux_sym_1737 := fun T hT hdim => aux_lem_10152 hG hinv h_step_16576 hspec hT hdim
      fld_2097 := fun T hT hdim hc =>
        aux_eq_zero_lem_383 hinv T A hc
      base_change := ?_
      fld_2766 := ?_
      fld_2714 := ?_
      fld_1639 := ?_ }
  · intro T hT hdim L _ _ f E' hE hT' h_step_302
    exact of_scheme_sheaf_lem_230 hG hinv n A B hspec T hT hdim L
      (schemeRingHomDef_3 T L f) (ringHomDef_122 T L f) E' hE.symm hT' h_step_302
      (of_ring_hom_lem_93 hG hinv n A B hspec T hT hdim L f)
  · intro T hT hdim L _ _ f E' hE hT' h_step_302
    have hp := of_scheme_sheaf_lem_230 hG hinv n A B hspec T hT hdim L
      (schemeRingHomDef_3 T L f) (ringHomDef_122 T L f) E' hE.symm hT' h_step_302
      (of_ring_hom_lem_93 hG hinv n A B hspec T hT hdim L f)
    have hsurj : AlgebraicGeometry.Surjective (ringHomDef_122 T L f) :=
      h_step_36050 T.base L f T.scheme T.aux_sym_535
    exact hp.of_scheme_lem_375 fun i hi =>
      (Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_31 _).mp
        (aux_nonempty_lem_22 hG hinv h_step_16576 hspec hT hdim i hi)
  · intro T hT hdim Y q h aux_sym_4595 hq E' hE hT' h_step_302
    have := aux_sym_4595
    exact of_scheme_sheaf_lem_230 hG hinv n A B hspec T hT hdim T.base q h E'
      hE.symm hT' h_step_302 (of_scheme_lem_460 hG hinv n A B hspec T hT hdim h q hq)
  · intro T hT hdim Y q h aux_sym_4595 hsurj hq E' hE hT' h_step_302
    have := aux_sym_4595
    have := hsurj
    have hp := of_scheme_sheaf_lem_230 hG hinv n A B hspec T hT hdim T.base q h E'
      hE.symm hT' h_step_302 (of_scheme_lem_460 hG hinv n A B hspec T hT hdim h q hq)
    exact hp.of_scheme_lem_375 fun i hi =>
      (Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_31 _).mp
        (aux_nonempty_lem_22 hG hinv h_step_16576 hspec hT hdim i hi)

theorem aux_le_lem_2713 (hG : AuxNs4678.{u})
    (hres : AuxNs5746.{u}) (n : ℕ) (A B : AuxNs588.{u})
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) :
    AuxStruct255 (fun d => d ≤ n) ((auxDef_8794 hres).auxDef_14051 A) A :=
  aux_le_lem_3411 hG aux_lem_5082 n A B hspec

end SchemeSheafNs7

end AuxNs6572

end
