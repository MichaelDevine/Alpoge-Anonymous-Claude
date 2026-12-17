import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeFinsetCard
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheaf3
import Reductions.Scheme.SchemeSheafComapLe6
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdealIff4

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs5119

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

private theorem eq_of_scheme_lem_327 (G : AuxNs5119 k Y p) {A' : Scheme.{u}}
    (q : A' ⟶ Spec (CommRingCat.of k)) (τ : G.aux_sym_2645 ⟶ A')
    (hτ : τ ≫ q = G.aux_sym_4708) :
    (G.emb ≫ τ) ≫ q = p := by
  rw [Category.assoc, hτ, G.comp_eq]

def auxDef_178 (G : AuxNs5119 k Y p) (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.aux_sym_2645 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.aux_sym_4708)
    (aux_sym_5181 : AuxNs2963 (G.emb ≫ τ).ker)
    (h_step_52795 : AuxNs918 q ([] : List A'.IdealSheafData)) :
    AuxNs5119 k Y p :=
  schemeSheafListDef_25 A' q (G.emb ≫ τ) aux_sym_5181 (eq_of_scheme_lem_327 G q τ hτ) h_step_52795

@[simp]
theorem eq_of_scheme_sheaf_lem_98 (G : AuxNs5119 k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.aux_sym_2645 ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.aux_sym_4708)
    (aux_sym_5181 : AuxNs2963 (G.emb ≫ τ).ker)
    (h_step_52795 : AuxNs918 q ([] : List A'.IdealSheafData)) :
    (G.auxDef_178 A' q τ hτ aux_sym_5181 h_step_52795).aux_sym_2645 = A' := rfl

@[simp]
theorem eq_of_scheme_sheaf_lem_77 (G : AuxNs5119 k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.aux_sym_2645 ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.aux_sym_4708)
    (aux_sym_5181 : AuxNs2963 (G.emb ≫ τ).ker)
    (h_step_52795 : AuxNs918 q ([] : List A'.IdealSheafData)) :
    (G.auxDef_178 A' q τ hτ aux_sym_5181 h_step_52795).aux_sym_4708 = q := rfl

@[simp]
theorem eq_of_scheme_sheaf_lem_150 (G : AuxNs5119 k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.aux_sym_2645 ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.aux_sym_4708)
    (aux_sym_5181 : AuxNs2963 (G.emb ≫ τ).ker)
    (h_step_52795 : AuxNs918 q ([] : List A'.IdealSheafData)) :
    (G.auxDef_178 A' q τ hτ aux_sym_5181 h_step_52795).emb = G.emb ≫ τ := rfl

private theorem scheme_eq_lem_78 {aux_sym_5372 A A' : Scheme.{u}} (e : aux_sym_5372 ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion e] (σ : A ⟶ A') :
    schemeSheafDef_75 σ (Scheme.Hom.ker e) = Scheme.Hom.ker (e ≫ σ) :=
  (Scheme.Hom.ker_comp e σ).symm

theorem of_scheme_sheaf_lem_175 [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : AuxNs5119 k Y p) (aux_sym_9507 : schemeSheafListDef_50.{u}) (hAlg : AuxNs6718 aux_sym_9507)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.aux_sym_2645 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.aux_sym_4708)
    (aux_sym_5181 : AuxNs2963 (G.emb ≫ τ).ker)
    (h_step_52795 : AuxNs918 q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : schemeFinsetCardDef q τ c) :
    AuxNs6746 τ (G.auxDef_5775 aux_sym_9507).aux_sym_5623
      ((G.auxDef_178 A' q τ hτ aux_sym_5181 h_step_52795).auxDef_5775 aux_sym_9507).aux_sym_5623 := by
  have h_step_5657 : schemeSheafDef_75 τ (Scheme.Hom.ker G.emb) = Scheme.Hom.ker (G.emb ≫ τ) :=
    scheme_eq_lem_78 G.emb τ
  have aux_sym_5952 : AuxNs2963 (schemeSheafDef_75 τ (Scheme.Hom.ker G.emb)) := by
    rw [h_step_5657]; exact aux_sym_5181
  have key : ∀ (J : A'.IdealSheafData) (hJ' : AuxNs2963 J),
      J = Scheme.Hom.ker (G.emb ≫ τ) →
      AuxNs6746 τ (G.auxDef_5775 aux_sym_9507).aux_sym_5623
        (aux_sym_9507 k A' q J hJ' ([] : List A'.IdealSheafData) h_step_52795).toAuxStruct71 →
      AuxNs6746 τ (G.auxDef_5775 aux_sym_9507).aux_sym_5623
        ((G.auxDef_178 A' q τ hτ aux_sym_5181 h_step_52795).auxDef_5775 aux_sym_9507).aux_sym_5623 := by
    rintro J hJ' rfl h
    exact h
  exact key _ aux_sym_5952 h_step_5657
    (hAlg.pushforward k G.aux_sym_2645 A' G.aux_sym_4708 q τ hτ c hc hcodim
      (Scheme.Hom.ker G.emb) G.fld_1829 aux_sym_5952 G.sheaf_list_fld h_step_52795)

theorem of_scheme_sheaf_lem_298 [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (G : AuxNs5119 k Y p) (aux_sym_9507 : schemeSheafListDef_50.{u}) (hAlg : AuxNs6718 aux_sym_9507)
    (hw : schemeDef_197 aux_sym_9507)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.aux_sym_2645 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.aux_sym_4708)
    (aux_sym_5181 : AuxNs2963 (G.emb ≫ τ).ker)
    (h_step_52795 : AuxNs918 q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : schemeFinsetCardDef q τ c) :
    (auxDef_4747 aux_sym_9507 hw k Y p G).AuxNs202
      (auxDef_4747 aux_sym_9507 hw k Y p (G.auxDef_178 A' q τ hτ aux_sym_5181 h_step_52795)) := by
  have P : AuxNs3126 (G.auxDef_5775 aux_sym_9507)
      ((G.auxDef_178 A' q τ hτ aux_sym_5181 h_step_52795).auxDef_5775 aux_sym_9507) :=
    @AuxNs3126.auxDef_6658 k _ _ Y _ p _ (G.auxDef_5775 aux_sym_9507)
      ((G.auxDef_178 A' q τ hτ aux_sym_5181 h_step_52795).auxDef_5775 aux_sym_9507) τ
      (inferInstanceAs (AlgebraicGeometry.IsClosedImmersion τ)) rfl
      (of_scheme_sheaf_lem_175 G aux_sym_9507 hAlg A' q τ hτ aux_sym_5181 h_step_52795 c hc hcodim)
  exact P.aux_lem_7295 (hw k Y p G) (hw k Y p (G.auxDef_178 A' q τ hτ aux_sym_5181 h_step_52795))

private theorem of_scheme_sheaf_lem_154 [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : AuxNs5119 k Y p) (aux_sym_9507 : schemeSheafListDef_50.{u})
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.aux_sym_2645 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.aux_sym_4708)
    (aux_sym_5181 : AuxNs2963 (G.emb ≫ τ).ker)
    (h_step_52795 : AuxNs918 q ([] : List A'.IdealSheafData)) :
    (G.auxDef_5775 aux_sym_9507).emb ≫
        (show (G.auxDef_5775 aux_sym_9507).aux_sym_2645 ⟶
            ((G.auxDef_178 A' q τ hτ aux_sym_5181 h_step_52795).auxDef_5775 aux_sym_9507).aux_sym_2645 from τ) =
      ((G.auxDef_178 A' q τ hτ aux_sym_5181 h_step_52795).auxDef_5775 aux_sym_9507).emb := rfl

private theorem of_scheme_sheaf_lem_255 [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : AuxNs5119 k Y p) (aux_sym_9507 : schemeSheafListDef_50.{u})
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.aux_sym_2645 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.aux_sym_4708)
    (aux_sym_5181 : AuxNs2963 (G.emb ≫ τ).ker)
    (h_step_52795 : AuxNs918 q ([] : List A'.IdealSheafData)) :
    AlgebraicGeometry.IsClosedImmersion
      (show (G.auxDef_5775 aux_sym_9507).aux_sym_2645 ⟶
          ((G.auxDef_178 A' q τ hτ aux_sym_5181 h_step_52795).auxDef_5775 aux_sym_9507).aux_sym_2645 from τ) :=
  inferInstanceAs (AlgebraicGeometry.IsClosedImmersion τ)

def schemeSheafListDef_14 [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : AuxNs5119 k Y p) (aux_sym_9507 : schemeSheafListDef_50.{u}) (hAlg : AuxNs6718 aux_sym_9507)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.aux_sym_2645 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.aux_sym_4708)
    (aux_sym_5181 : AuxNs2963 (G.emb ≫ τ).ker)
    (h_step_52795 : AuxNs918 q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : schemeFinsetCardDef q τ c) :
    AuxNs3126 (G.auxDef_5775 aux_sym_9507)
      ((G.auxDef_178 A' q τ hτ aux_sym_5181 h_step_52795).auxDef_5775 aux_sym_9507) :=
  @AuxNs3126.auxDef_6658 k _ _ Y _ p _ (G.auxDef_5775 aux_sym_9507)
    ((G.auxDef_178 A' q τ hτ aux_sym_5181 h_step_52795).auxDef_5775 aux_sym_9507) τ
    (of_scheme_sheaf_lem_255 G aux_sym_9507 A' q τ hτ aux_sym_5181 h_step_52795)
    (of_scheme_sheaf_lem_154 G aux_sym_9507 A' q τ hτ aux_sym_5181 h_step_52795)
    (of_scheme_sheaf_lem_175 G aux_sym_9507 hAlg A' q τ hτ aux_sym_5181 h_step_52795 c hc hcodim)

theorem of_scheme_sheaf_lem_16 [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : AuxNs5119 k Y p) (aux_sym_9507 : schemeSheafListDef_50.{u}) (hAlg : AuxNs6718 aux_sym_9507)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.aux_sym_2645 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.aux_sym_4708)
    (aux_sym_5181 : AuxNs2963 (G.emb ≫ τ).ker)
    (h_step_52795 : AuxNs918 q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : schemeFinsetCardDef q τ c) :
    (G.schemeSheafListDef_14 aux_sym_9507 hAlg A' q τ hτ aux_sym_5181 h_step_52795 c hc hcodim).fld_2001 =
      (show (G.auxDef_5775 aux_sym_9507).aux_sym_2645 ⟶
          ((G.auxDef_178 A' q τ hτ aux_sym_5181 h_step_52795).auxDef_5775 aux_sym_9507).aux_sym_2645 from τ) :=
  @AuxNs3126.aux_eq_lem_9417 k _ _ Y _ p _ (G.auxDef_5775 aux_sym_9507)
    ((G.auxDef_178 A' q τ hτ aux_sym_5181 h_step_52795).auxDef_5775 aux_sym_9507) τ
    (of_scheme_sheaf_lem_255 G aux_sym_9507 A' q τ hτ aux_sym_5181 h_step_52795)
    (of_scheme_sheaf_lem_154 G aux_sym_9507 A' q τ hτ aux_sym_5181 h_step_52795)
    (of_scheme_sheaf_lem_175 G aux_sym_9507 hAlg A' q τ hτ aux_sym_5181 h_step_52795 c hc hcodim)

end AuxNs5119

end AuxNs6572

end
