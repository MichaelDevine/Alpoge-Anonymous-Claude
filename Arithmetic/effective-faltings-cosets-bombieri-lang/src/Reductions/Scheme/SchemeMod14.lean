import Mathlib
import Reductions.Scheme.SchemeComapEq3
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs3964

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : AuxStruct71 X}

def schemeDef_274 (d : AuxNs3964 k f s) (i : d.cover.I₀) :
    ((pullback s.auxDef_109 (d.cover.f i) : Scheme.{u}) ≅ (d.seq i).top) :=
  (pullbackSymmetry s.auxDef_109 (d.cover.f i)).trans (d.schemeDef_4 i).symm

theorem aux_eq_lem_4376 (d : AuxNs3964 k f s) (i : d.cover.I₀) :
    (d.schemeDef_274 i).hom ≫ (d.seq i).auxDef_109 = pullback.snd s.auxDef_109 (d.cover.f i) := by
  rw [schemeDef_274]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← d.aux_eq_lem_4189 i, Iso.inv_hom_id_assoc]
  exact pullbackSymmetry_hom_comp_fst _ _

theorem aux_lem_10265 (d : AuxNs3964 k f s) : IsProper s.auxDef_109 := by
  have key : ∀ i : d.cover.I₀, IsProper (d.seq i).auxDef_109 := by
    intro i
    obtain ⟨-, h, -⟩ := d.fld_765 i
    exact h
  obtain ⟨-, h2⟩ := (inferInstance :
    MorphismProperty.IsLocalAtTarget (@IsProper) Scheme.zariskiPrecoverage)
  refine h2 (R := d.cover.presieve₀) d.cover.mem₀ ?_
  intro U g _inst hg
  obtain ⟨i⟩ := hg
  rw [← d.aux_eq_lem_4376 i]
  have := key i
  infer_instance

end AuxNs3964

end AuxNs6572

end
