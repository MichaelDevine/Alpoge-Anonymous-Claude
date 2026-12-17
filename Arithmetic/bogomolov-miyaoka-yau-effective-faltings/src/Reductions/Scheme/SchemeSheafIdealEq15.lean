import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdealLe
import Reductions.Scheme.SchemeSheafMvpolyEq11
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u v

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace SchemeSheafNs8

theorem comap_i_sup_eq_of_scheme_lem_4 {X Y : Scheme.{u}} {ι : Type v} (f : X ⟶ Y)
    (I : ι → Y.IdealSheafData) (S : Finset ι) :
    (⨆ j ∈ S, I j).comap f = ⨆ j ∈ S, (I j).comap f := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.iSup_insert, Finset.iSup_insert, Scheme.IdealSheafData.comap_sup, ih]

theorem i_sup_eq_of_scheme_sheaf_lem {X : Scheme.{u}} {ι : Type v} (U : X.Opens)
    (I : ι → X.IdealSheafData) (S : Finset ι) :
    schemeSheafComapDef_13 (⨆ j ∈ S, I j) U = ⨆ j ∈ S, schemeSheafComapDef_13 (I j) U :=
  comap_i_sup_eq_of_scheme_lem_4 U.ι I S

private theorem scheme_sheaf_of_ideal_lem {X : Scheme.{u}} [IsAffine X] (I J : Ideal Γ(X, ⊤)) :
    Scheme.IdealSheafData.ofIdealTop (I ⊔ J) =
      Scheme.IdealSheafData.ofIdealTop I ⊔ Scheme.IdealSheafData.ofIdealTop J := by
  ext U : 2
  simp [Scheme.IdealSheafData.ofIdealTop, Ideal.map_sup]

theorem of_finset_lem_344 (k : Type u) [Field k] (m : ℕ) (j : Fin m)
    (S : Finset (Fin m)) :
    schemeSheafIdealDef k m (insert j S) =
      schemeSheafIdealDef k m {j} ⊔ schemeSheafIdealDef k m S := by
  classical
  rw [scheme_sheaf_of_finset_lem, scheme_sheaf_of_finset_lem, scheme_sheaf_of_finset_lem,
    Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, Finset.coe_singleton,
    Set.image_singleton, scheme_sheaf_of_ideal_lem]

theorem i_sup_eq_of_finset_lem_3 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    schemeSheafIdealDef k m S = ⨆ j ∈ S, schemeSheafIdealDef k m {j} := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [finset_eq_lem_152]
  · intro a s _ ih
    rw [of_finset_lem_344, ih, Finset.iSup_insert]

theorem i_sup_eq_of_scheme_finset_lem {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (m : ℕ) (c : AuxNs4495 p U m)
    (S : Finset (Fin m)) :
    c.finsetDef_119 S = ⨆ j ∈ S, c.finsetDef_119 {j} := by
  rw [AuxNs4495.comap_eq_of_scheme_finset_lem_2, i_sup_eq_of_finset_lem_3, comap_i_sup_eq_of_scheme_lem_4]
  exact iSup_congr fun j => iSup_congr fun _ => (c.comap_eq_of_scheme_finset_lem_2 {j}).symm

theorem aux_sym_8383 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ D ∈ T.boundary, ∀ x : ↥T.scheme, x ∈ D.support → aux_sym_9990 D x = 1 := by
  intro T hT D hD x hx
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := hT.smooth
  obtain ⟨_, hpos⟩ := (iff_of_scheme_sheaf_lem_39 T.aux_sym_535 T.boundary).1 hT.aux_sym_2968
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := (hpos x).aux_lem_7012
  obtain ⟨i, hi, h_step_44711⟩ := List.mem_iff_getElem.1 hD
  cases hai : a i with
  | none =>
      refine absurd hx (of_scheme_sheaf_lem_19 D U ?_ x hxU)
      rw [← h_step_44711]
      exact hnone i hi hai
  | some t =>
      obtain ⟨V, m', hxV, hVU', hV, -⟩ := le_of_scheme_lem_46 T.aux_sym_535 x U hxU
      have h_step_36136 : schemeSheafComapDef_13 D U = c.finsetDef_119 {t} := by
        rw [← h_step_44711]
        exact hsome i hi t hai
      have h_step_8360 : schemeSheafComapDef_13 D V = (c.aux_decl_105 hVU').finsetDef_119 {t} :=
        eq_of_sheaf_finset_lem_3 hVU' c D {t} h_step_36136
      exact eq_of_sheaf_lem_38 T.aux_sym_535 hV
        (c.aux_decl_105 hVU') t D h_step_8360 x hxV hx

theorem aux_sym_10052 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ J : Finset (Fin T.boundary.length),
      AlgebraicGeometry.Smooth ((sheafFinsetListDef T.boundary J).subschemeι ≫ T.aux_sym_535) := by
  classical
  intro T hT J
  refine of_sheaf_finset_lem_6 (p := T.aux_sym_535) (sheafFinsetListDef T.boundary J) ?_
  intro x hx
  obtain ⟨_, hpos⟩ := (iff_of_scheme_sheaf_lem_39 T.aux_sym_535 T.boundary).1 hT.aux_sym_2968
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := (hpos x).aux_lem_7012
  have hle : ∀ j ∈ J, T.boundary.get j ≤ sheafFinsetListDef T.boundary J := by
    intro j hj
    rw [i_sup_eq_of_sheaf_finset_lem]
    exact le_iSup₂ (f := fun j (_ : j ∈ J) => T.boundary.get j) j hj
  have hxj : ∀ j ∈ J, x ∈ (T.boundary.get j).support := by
    intro j hj
    rw [iff_of_sheaf_lem_13]
    intro hcon
    have h2 := le_of_sheaf_lem_7 (hle j hj) x
    rw [hcon] at h2
    exact (iff_of_sheaf_lem_13 _ _).1 hx (top_le_iff.1 h2)
  have h_step_4793 : ∀ j ∈ J, ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    cases haj : a (j : ℕ) with
    | none =>
        refine absurd (hxj j hj)
          (of_scheme_sheaf_lem_19 _ U ?_ x hxU)
        rw [List.get_eq_getElem]
        exact hnone (j : ℕ) j.isLt haj
    | some t => exact ⟨t, rfl⟩
  refine ⟨U, hxU, m, c, J.biUnion (fun j => (a (j : ℕ)).toFinset), ?_⟩
  have h1 : schemeSheafComapDef_13 (sheafFinsetListDef T.boundary J) U
      = ⨆ j ∈ J, schemeSheafComapDef_13 (T.boundary.get j) U := by
    rw [i_sup_eq_of_sheaf_finset_lem]
    exact i_sup_eq_of_scheme_sheaf_lem U (fun j => T.boundary.get j) J
  have h2 : c.finsetDef_119 (J.biUnion (fun j => (a (j : ℕ)).toFinset))
      = ⨆ t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset), c.finsetDef_119 {t} :=
    i_sup_eq_of_scheme_finset_lem T.aux_sym_535 U m c _
  rw [h1, h2]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j => iSup_le fun hj => ?_
    obtain ⟨t, ht⟩ := h_step_4793 j hj
    have hres : schemeSheafComapDef_13 (T.boundary.get j) U = c.finsetDef_119 {t} := by
      rw [List.get_eq_getElem]
      exact hsome (j : ℕ) j.isLt t ht
    have htS : t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset) :=
      Finset.mem_biUnion.2 ⟨j, hj, by simp [ht]⟩
    rw [hres]
    exact le_iSup₂
      (f := fun t (_ : t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset)) =>
        c.finsetDef_119 ({t} : Finset (Fin m))) t htS
  · refine iSup_le fun t => iSup_le fun htS => ?_
    obtain ⟨j, hj, aux_sym_3332⟩ := Finset.mem_biUnion.1 htS
    have ht : a (j : ℕ) = some t := Option.mem_def.1 (Option.mem_toFinset.1 aux_sym_3332)
    have hres : schemeSheafComapDef_13 (T.boundary.get j) U = c.finsetDef_119 {t} := by
      rw [List.get_eq_getElem]
      exact hsome (j : ℕ) j.isLt t ht
    rw [← hres]
    exact le_iSup₂ (f := fun j (_ : j ∈ J) => schemeSheafComapDef_13 (T.boundary.get j) U) j hj

end SchemeSheafNs8

end AuxNs6572

end
