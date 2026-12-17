import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq7
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafNhds
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

namespace AuxNs2584

private theorem scheme_comap_eq_of_sheaf_lem_3 {V W : Scheme.{u}} (f : V ⟶ W)
    [IsOpenImmersion f] (D : W.IdealSheafData) :
    ∃ g : (D.comap f).subscheme ⟶ D.subscheme,
      IsOpenImmersion g ∧ g ≫ D.subschemeι = (D.comap f).subschemeι ≫ f := by
  have h₁ : IsOpenImmersion (Limits.pullback.snd f D.subschemeι) := inferInstance
  have h₂ : IsOpenImmersion (D.comapIso f).hom := inferInstance
  refine ⟨(D.comapIso f).hom ≫ Limits.pullback.snd f D.subschemeι, inferInstance, ?_⟩
  rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
    Scheme.IdealSheafData.comapIso_hom_fst]

theorem scheme_of_sheaf_comap_lem {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f]
    (D : W.IdealSheafData) (g : (D.comap f).subscheme ⟶ D.subscheme)
    (hg : g ≫ D.subschemeι = (D.comap f).subschemeι ≫ f) :
    IsOpenImmersion g := by
  obtain ⟨g', hg', h_step_3161⟩ := scheme_comap_eq_of_sheaf_lem_3 f D
  have : Mono D.subschemeι := inferInstance
  have : g = g' := by
    refine (cancel_mono D.subschemeι).mp ?_
    rw [hg, h_step_3161]
  rw [this]
  exact hg'

theorem comap_of_scheme_sheaf_lem_37 {V W : Scheme.{u}} {k : Type u} [Field k]
    (f : V ⟶ W) [IsOpenImmersion f] (p : W ⟶ Spec (CommRingCat.of k))
    (D : W.IdealSheafData) (hD : schemeSheafDef_14 p D) :
    schemeSheafDef_14 (f ≫ p) (D.comap f) := by
  obtain ⟨g, hg, h_step_24208⟩ := scheme_comap_eq_of_sheaf_lem_3 f D
  refine ⟨hD.1.comap_of_scheme_sheaf_lem_82 f, ?_⟩
  have : IsOpenImmersion g := hg
  have : AlgebraicGeometry.Smooth g := inferInstance
  have aux_sym_4595 : AlgebraicGeometry.Smooth (D.subschemeι ≫ p) := hD.2
  have hcomp : (D.comap f).subschemeι ≫ f ≫ p = g ≫ D.subschemeι ≫ p := by
    rw [← Category.assoc, ← h_step_24208, Category.assoc]
  rw [hcomp]
  infer_instance

end AuxNs2584

end AuxNs6572
