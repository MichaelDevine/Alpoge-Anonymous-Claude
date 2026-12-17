import Mathlib
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListDefs2
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.Scheme.SchemeSheafIdealIff2
import Reductions.Scheme.SchemeSheafRingHom3
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafList51
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs3259

variable {T : AuxNs6492.{u}} {Y : Scheme.{u}} {g : Y ⟶ T.scheme}

theorem aux_lem_24088 (S : AuxNs3259 T g) [AlgebraicGeometry.Smooth g] :
    AlgebraicGeometry.Smooth S.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) S.isPullback.flip ‹AlgebraicGeometry.Smooth g›

theorem eq_of_scheme_lem_255 (S : AuxNs3259 T g) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (hq : g ≫ T.aux_sym_535 = q) :
    S.left ≫ S.aux_sym_535 = S.top ≫ q := by
  rw [← S.fld_2102, ← hq, ← Category.assoc, S.isPullback.w, Category.assoc]

theorem of_scheme_sheaf_lem_47 (h_step_702 : AuxNs4130.{u}) (S : AuxNs3259 T g)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (E : List S.scheme_fld_5.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 (List.map (fun D => D.comap S.left) S.boundary) E)
    (hV : (S.schemeSheafListDef_21 k' q E).AuxNs91) :
    (S.aux_decl_73.aux_sym_4451 S.scheme_fld_5 k' (S.top ≫ q) S.left).AuxNs91 :=
  h_step_702.fld_2172 (S.schemeSheafListDef_21 k' q E) hV
    ((S.aux_decl_73.aux_sym_4451 S.scheme_fld_5 k' (S.top ≫ q) S.left).boundary) hE.symm

theorem comap_le_lem_13 (S : AuxNs3259 T g) (hT : T.AuxNs91)
    (hg : schemeSheafListDef_19 T g)
    (h_step_26621 : ∀ x : ↥S.scheme_fld_23, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞)) (y : ↥S.scheme_fld_5) :
    aux_sym_9990 (S.ideal.comap S.left) y ≤ (S.mult : ℕ∞) :=
  S.comap_le_of_sheaf_lem_4 hT hg S.ideal _ h_step_26621 y

end AuxNs3259

theorem of_scheme_lem_460 (hG : AuxNs4678.{u}) (τ : SchemeSheafListStruct6.{u}) (n : ℕ)
    (F h_step_8890 : AuxNs588.{u}) (hF : AuxNs3079 (fun d => d ≤ n) F h_step_8890)
    (T : AuxNs6492.{u}) (hT : T.AuxNs91) (hdim : T.dim ≤ n) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g]
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (hq : g ≫ T.aux_sym_535 = q) :
    SchemeStruct10 τ F n T g T.base q := by
  have h_step_48630 : schemeSheafListDef_19 T g := of_scheme_lem_483 T hT g
  refine ⟨?_, ?_, ?_, ?_, h_step_48630⟩
  · intro S h_step_26621 E hE hV h_step_30676
    have : AlgebraicGeometry.Smooth S.left := AuxNs3259.aux_lem_24088 S
    exact hF.fld_2714 S.aux_decl_73 S.valid (le_trans S.dim_le hdim) h_step_26621 S.scheme_fld_5
      (S.top ≫ q) S.left (AuxNs3259.eq_of_scheme_lem_255 S q hq) E hE hV h_step_30676
      (fun y => AuxNs3259.comap_le_lem_13 S hT h_step_48630 h_step_26621 y)
  · exact inferInstance
  · intro S h_step_16576 E hE h_step_38947
    have : AlgebraicGeometry.Smooth S.left := AuxNs3259.aux_lem_24088 S
    exact of_scheme_sheaf_lem_46 hG.fld_1983 τ S.aux_decl_73 h_step_16576
      S.scheme_fld_5 (S.top ≫ q) S.left (AuxNs3259.eq_of_scheme_lem_255 S q hq) E hE h_step_38947
  · intro S E hE hV
    have : AlgebraicGeometry.Smooth S.left := AuxNs3259.aux_lem_24088 S
    exact hG.comap_eq_of_scheme_sheaf_lem_204 S.aux_decl_73 S.valid S.scheme_fld_5
      (S.top ≫ q) S.left (AuxNs3259.eq_of_scheme_lem_255 S q hq)
      (AuxNs3259.of_scheme_sheaf_lem_47 hG.fld_1983 S T.base q E hE hV)
      E hE hV

end AuxNs6572

end
