import Mathlib
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOption
import Reductions.Scheme.SchemeSheafOption2
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.Scheme.SchemeSheafSubmodule6
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHomLe

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

variable {A B C : Scheme.{u}}

theorem comap_eq_of_scheme_sheaf_lem_36 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (J : B.IdealSheafData) :
    ((J.comap γ).comap W.ι).comap (schemeDef_278 γ W h).inv = J.comap (schemeDef_17 γ W h).ι := by
  simp [← eq_of_scheme_lem_528 γ W h]

theorem eq_of_scheme_lem_72 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (S : Set ↥B) :
    (schemeDef_278 γ W h).inv.base ⁻¹' (W.ι.base ⁻¹' (γ.base ⁻¹' S))
      = (schemeDef_17 γ W h).ι.base ⁻¹' S := by
  ext x
  simp [← eq_of_scheme_lem_528 γ W h]

theorem eq_of_scheme_lem_325 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (schemeDef_17 γ W h).ι ≫ f = (schemeDef_278 γ W h).inv ≫ W.ι ≫ γ ≫ f :=
  (eq_of_scheme_lem_163 γ W h f).symm

theorem comap_mem_of_scheme_sheaf_lem
    (hopen : ∀ (k : Type u) [Field k], SchemeSheafComapStruct4 k)
    {k : Type u} [Field k] {W W' : Scheme.{u}} (p : W ⟶ Spec (CommRingCat.of k))
    (g : W' ⟶ W) (hg : AuxNs2242.AuxNs6761 g)
    [AlgebraicGeometry.Surjective g]
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
    (h_step_35614 : AuxNs1066 W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g))
    (x : ↥W) :
    ∃ V : W.Opens, x ∈ V ∧
      AuxNs1066 V.toScheme (V.ι ≫ p) (N.comap V.ι) μ (V.ι.base ⁻¹' Mem) (Z.comap V.ι) := by
  obtain ⟨U, hU, hxU⟩ := scheme_mem_lem g hg x
  refine ⟨schemeDef_17 g U hU, hxU, ?_⟩
  have hres := h_step_35614.aux_decl_105 (hopen k) U
  have aux_sym_6778 := AuxNs1066.comap_of_scheme_sheaf_lem_39 (schemeDef_278 g U hU).symm
    (eq_of_scheme_lem_325 g U hU p) hres
  simp only [Iso.symm_hom, comap_eq_of_scheme_sheaf_lem_36, eq_of_scheme_lem_72] at aux_sym_6778
  exact aux_sym_6778

def schemeSheafComapDef_29 : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData),
    (∀ x : ↥W, ∃ V : W.Opens, x ∈ V ∧
      AuxNs1066 V.toScheme (V.ι ≫ p) (N.comap V.ι) μ (V.ι.base ⁻¹' Mem) (Z.comap V.ι)) →
    AuxNs1066 W p N μ Mem Z

theorem of_scheme_sheaf_lem_246
    (hopen : ∀ (k : Type u) [Field k], SchemeSheafComapStruct4 k)
    (h_step_3722 : schemeSheafComapDef_29.{u})
    (k : Type u) [Field k] (W W' : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (g : W' ⟶ W) (hg : AuxNs2242.AuxNs6761 g)
    [AlgebraicGeometry.Surjective g]
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
    (h_step_35614 : AuxNs1066 W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g)) :
    AuxNs1066 W p N μ Mem Z :=
  h_step_3722 k W p N μ Mem Z
    (fun x => comap_mem_of_scheme_sheaf_lem hopen p g hg N μ Mem Z h_step_35614 x)

end AuxNs6572
