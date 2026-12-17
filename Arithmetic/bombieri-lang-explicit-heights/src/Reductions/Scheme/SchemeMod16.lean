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

theorem aux_lem_17444 (d : AuxNs3964 k f s) :
    Dense ((s.auxDef_109 ⁻¹ᵁ f.smoothLocus : TopologicalSpace.Opens ↥(s.top)) : Set ↥(s.top)) := by
  rw [dense_iff_inter_open]
  intro V hV h_step_30291
  obtain ⟨x, hxV⟩ := h_step_30291
  obtain ⟨i, y, hy⟩ := d.aux_eq_lem_6346 x
  have hres := (d.fld_765 i).2.2.2.1
  have hW : IsOpen (((d.auxDef_2766 i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top)) :
      TopologicalSpace.Opens ↥((d.seq i).top)) : Set ↥((d.seq i).top)) :=
    ((d.auxDef_2766 i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top))).2
  have h_step_4077 : y ∈ (((d.auxDef_2766 i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top)) :
      TopologicalSpace.Opens ↥((d.seq i).top)) : Set ↥((d.seq i).top)) := by
    show (d.auxDef_2766 i).base y ∈ V
    rw [hy]
    exact hxV
  obtain ⟨z, aux_sym_10234, hz2⟩ := dense_iff_inter_open.mp hres _ hW ⟨y, h_step_4077⟩
  refine ⟨(d.auxDef_2766 i).base z, aux_sym_10234, ?_⟩
  have hmem : ((d.seq i).auxDef_109).base z ∈ (d.cover.f i) ⁻¹ᵁ f.smoothLocus := by
    rw [d.aux_eq_lem_4834 i]
    exact hz2
  have hbase : (s.auxDef_109).base ((d.auxDef_2766 i).base z)
      = (d.cover.f i).base (((d.seq i).auxDef_109).base z) := by
    have h := congrArg (fun m : (d.seq i).top ⟶ X => m.base z) (d.aux_eq_lem_3019 i)
    simpa using h
  show (s.auxDef_109).base ((d.auxDef_2766 i).base z) ∈ f.smoothLocus
  rw [hbase]
  exact hmem

end AuxNs3964

end AuxNs6572

end
