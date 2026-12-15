import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart30
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs48
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemesCurvesNs936

namespace SchemesCurvesNs564

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : SchemesCurvesNs174 X}

private theorem schemes_curves_eq_of_scheme_lem_304 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (z : ↥A) :
    (a ≫ b).base z = b.base (a.base z) := by
  simp

private theorem schemes_curves_eq_of_scheme_lem_826 {A B : Scheme.{u}} (e : A ≅ B) (z : ↥B) :
    e.hom.base (e.inv.base z) = z := by
  rw [← schemes_curves_eq_of_scheme_lem_304, e.inv_hom_id]
  simp

private theorem supp_mem_of_ideal_lem_30 {Z W : Scheme.{u}} (g : Z ⟶ W) (I : W.IdealSheafData)
    (z : ↥Z) (hz : g.base z ∈ I.support) : z ∈ (I.comap g).support := by
  rw [Scheme.IdealSheafData.support_comap]
  exact hz

theorem schemes_curves_prop_lem_1028 (d : SchemesCurvesNs564 k f s) :
    s.IsSuppSchemeLtPred4 ((schemeDef_152 f : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  intro i hi x hx
  obtain ⟨i₀, u, hu⟩ : ∃ (i₀ : d.cover.I₀) (u : ↥(d.cover.X i₀)),
      (d.cover.f i₀).base u = (s.schemesCurvesDef_52 i).base x := by
    obtain ⟨u, hu⟩ := d.cover.covers ((s.schemesCurvesDef_52 i).base x)
    exact ⟨d.cover.idx ((s.schemesCurvesDef_52 i).base x), u, hu⟩
  obtain ⟨w, hw1, core_arithmetic_exists_lem_718⟩ := Scheme.Pullback.exists_preimage_pullback u x hu
  have h_step_hyp_7718 : (pullback.fst (d.cover.f i₀) (s.schemesCurvesDef_52 i)).base w = u := hw1
  have h_eq_hyp_2336 : (pullback.snd (d.cover.f i₀) (s.schemesCurvesDef_52 i)).base w = x := core_arithmetic_exists_lem_718
  have hws : w ∈ ((s.center i).comap (pullback.snd (d.cover.f i₀) (s.schemesCurvesDef_52 i))).support := by
    refine supp_mem_of_ideal_lem_30 _ _ _ ?_
    rw [h_eq_hyp_2336]
    exact hx
  obtain ⟨l, hl, hr⟩ := (d.supp_iff_lem_38 i₀ i hi).2 ⟨w, hws⟩
  subst hr
  have ht : ((d.schemeDef_134 i₀ l hl.le).inv.base w) ∈ ((d.seq i₀).center l).support := by
    rw [d.schemes_curves_eq_lem_3182 i₀ l hl]
    refine supp_mem_of_ideal_lem_30 _ _ _ ?_
    rw [schemes_curves_eq_of_scheme_lem_304, schemes_curves_eq_of_scheme_lem_826, h_eq_hyp_2336]
    exact hx
  have key : ((d.seq i₀).schemesCurvesDef_52 l).base ((d.schemeDef_134 i₀ l hl.le).inv.base w)
      = (pullback.fst (d.cover.f i₀) (s.schemesCurvesDef_52 (d.tensor_liouville_eq_of_matrix_lem i₀ l))).base w := by
    rw [← d.schemes_curves_eq_lem_2052 i₀ l hl.le, schemes_curves_eq_of_scheme_lem_304, schemes_curves_eq_of_scheme_lem_826]
  have hres := d.prop_fld_546 i₀
  unfold SchemesCurvesNs936.SchemesCurvesNs48 at hres
  obtain ⟨-, -, -, -, hC, -⟩ := hres
  have h_le_hyp_604 : ((d.seq i₀).schemesCurvesDef_52 l).base ((d.schemeDef_134 i₀ l hl.le).inv.base w) ∈
      ((schemeDef_152 (d.cover.f i₀ ≫ f) : TopologicalSpace.Closeds ↥(d.cover.X i₀)) :
        Set ↥(d.cover.X i₀)) := hC l hl _ ht
  rw [← d.schemes_curves_eq_lem_2230 i₀] at h_le_hyp_604
  have hfin : (d.cover.f i₀).base
      (((d.seq i₀).schemesCurvesDef_52 l).base ((d.schemeDef_134 i₀ l hl.le).inv.base w)) ∈
      ((schemeDef_152 f : TopologicalSpace.Closeds ↥X) : Set ↥X) := h_le_hyp_604
  show (s.schemesCurvesDef_52 (d.tensor_liouville_eq_of_matrix_lem i₀ l)).base x ∈
    ((schemeDef_152 f : TopologicalSpace.Closeds ↥X) : Set ↥X)
  rw [← hu, ← h_step_hyp_7718, ← key]
  exact hfin

end SchemesCurvesNs564

end SchemesCurvesNs936
