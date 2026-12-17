import Mathlib
import Reductions.Scheme.SchemeComapEq3
import Reductions.Scheme.SchemeMod15
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AuxNs6572

namespace AuxNs3964

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : AuxStruct71 X}

private theorem eq_of_scheme_lem_143 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (z : ↥A) :
    (a ≫ b).base z = b.base (a.base z) := by
  simp

private theorem eq_of_scheme_lem_374 {A B : Scheme.{u}} (e : A ≅ B) (z : ↥B) :
    e.hom.base (e.inv.base z) = z := by
  rw [← eq_of_scheme_lem_143, e.inv_hom_id]
  simp

private theorem comap_of_sheaf_lem_21 {Z W : Scheme.{u}} (g : Z ⟶ W) (I : W.IdealSheafData)
    (z : ↥Z) (hz : g.base z ∈ I.support) : z ∈ (I.comap g).support := by
  rw [Scheme.IdealSheafData.support_comap]
  exact hz

theorem aux_lem_21134 (d : AuxNs3964 k f s) :
    s.auxDef_8758 ((aux_sym_6247 f : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  intro i hi x hx
  obtain ⟨i₀, u, hu⟩ : ∃ (i₀ : d.cover.I₀) (u : ↥(d.cover.X i₀)),
      (d.cover.f i₀).base u = (s.aux_sym_535 i).base x := by
    obtain ⟨u, hu⟩ := d.cover.covers ((s.aux_sym_535 i).base x)
    exact ⟨d.cover.idx ((s.aux_sym_535 i).base x), u, hu⟩
  obtain ⟨w, hw1, aux_sym_5848⟩ := Scheme.Pullback.exists_preimage_pullback u x hu
  have h_step_6783 : (pullback.fst (d.cover.f i₀) (s.aux_sym_535 i)).base w = u := hw1
  have h_step_13367 : (pullback.snd (d.cover.f i₀) (s.aux_sym_535 i)).base w = x := aux_sym_5848
  have hws : w ∈ ((s.center i).comap (pullback.snd (d.cover.f i₀) (s.aux_sym_535 i))).support := by
    refine comap_of_sheaf_lem_21 _ _ _ ?_
    rw [h_step_13367]
    exact hx
  obtain ⟨l, hl, hr⟩ := (d.comap_iff_lem_2 i₀ i hi).2 ⟨w, hws⟩
  subst hr
  have ht : ((d.schemeDef_151 i₀ l hl.le).inv.base w) ∈ ((d.seq i₀).center l).support := by
    rw [d.comap_lem_46 i₀ l hl]
    refine comap_of_sheaf_lem_21 _ _ _ ?_
    rw [eq_of_scheme_lem_143, eq_of_scheme_lem_374, h_step_13367]
    exact hx
  have key : ((d.seq i₀).aux_sym_535 l).base ((d.schemeDef_151 i₀ l hl.le).inv.base w)
      = (pullback.fst (d.cover.f i₀) (s.aux_sym_535 (d.aux_sym_89 i₀ l))).base w := by
    rw [← d.aux_eq_lem_8292 i₀ l hl.le, eq_of_scheme_lem_143, eq_of_scheme_lem_374]
  have hres := d.fld_765 i₀
  unfold AuxNs6572.AuxNs491 at hres
  obtain ⟨-, -, -, -, hC, -⟩ := hres
  have h_step_2179 : ((d.seq i₀).aux_sym_535 l).base ((d.schemeDef_151 i₀ l hl.le).inv.base w) ∈
      ((aux_sym_6247 (d.cover.f i₀ ≫ f) : TopologicalSpace.Closeds ↥(d.cover.X i₀)) :
        Set ↥(d.cover.X i₀)) := hC l hl _ ht
  rw [← d.aux_eq_lem_8919 i₀] at h_step_2179
  have hfin : (d.cover.f i₀).base
      (((d.seq i₀).aux_sym_535 l).base ((d.schemeDef_151 i₀ l hl.le).inv.base w)) ∈
      ((aux_sym_6247 f : TopologicalSpace.Closeds ↥X) : Set ↥X) := h_step_2179
  show (s.aux_sym_535 (d.aux_sym_89 i₀ l)).base x ∈
    ((aux_sym_6247 f : TopologicalSpace.Closeds ↥X) : Set ↥X)
  rw [← hu, ← h_step_6783, ← key]
  exact hfin

end AuxNs3964

end AuxNs6572
