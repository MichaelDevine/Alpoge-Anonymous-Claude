module

public import Proofs.Measure.MeasureZmodDistDefs
import Proofs.Measure.MeasureFilterEnnreal7
import Proofs.Measure.MeasureMatrixEventuallyMem2
import Proofs.Measure.MeasureMatrixSubmoduleDefs7
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterDist26
import Proofs.Measure.MeasureFilterDist32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3096.AuxNs6714.MeasureIntegralNs34

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

def finsetDef_251 (w : aux_sym_9833.AuxNs1686) (I : Finset aux_sym_247) : Sublattice (w.A.M.Sub Unit) where
  carrier := {U | AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 w.A.F I) Unit U}
  supClosed' := fun _ ha _ hb => AuxStruct26.AuxNs457.sup ha hb
  infClosed' := fun _ ha _ hb => AuxStruct26.AuxNs457.inf ha hb

theorem aux_lem_24469 {𝒰 𝒰' : Set (w.A.M.Sub Unit)} (h : 𝒰 ⊆ 𝒰') {ι : Type} [Fintype ι]
    {S : w.A.M.Sub ι} (hS : AuxStruct26.AuxNs457 𝒰 ι S) : AuxStruct26.AuxNs457 𝒰' ι S := by
  induction hS with
  | gen hU => exact AuxStruct26.AuxNs457.gen (h hU)
  | bot ι => exact AuxStruct26.AuxNs457.bot ι
  | inf _ _ ih₁ ih₂ => exact AuxStruct26.AuxNs457.inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact AuxStruct26.AuxNs457.sup ih₁ ih₂
  | map t _ ih => exact AuxStruct26.AuxNs457.map t ih
  | comap t _ ih => exact AuxStruct26.AuxNs457.comap t ih

theorem subset_of_finset_lem_11 {I I' : Finset aux_sym_247} (h : I ⊆ I') :
    finsetDef_67 aux_sym_1917.AuxNs392 w.A.F I ⊆ finsetDef_67 aux_sym_1917.AuxNs392 w.A.F I' :=
  fun _ ⟨x, a, hq, hon, hU⟩ => ⟨x, a, hq, hon.aux_lem_256 h, hU⟩

theorem integral_exp_eq_of_finset_lem {I I' : Finset aux_sym_247} (hd : Disjoint I I') {y z : w.A.M.F}
    (hy : ∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 w.A.F I) Unit (y.step a))
    (hz : ∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 w.A.F I') Unit (z.step a)) (s : ℝ) :
    ∫ t, Real.exp (s * t) ∂(y ⊞₂ z).aux_decl_3 = (∫ t, Real.exp (s * t) ∂y.aux_decl_3) * ∫ t, Real.exp (s * t) ∂z.aux_decl_3 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have h2 := aux_sym_3844.Indep.aux_eq_lem_11724 (AuxNs2568.aux_lem_150 w.A.prod hd) (AuxStruct26.aux_lem_6871 _) (AuxStruct26.aux_lem_6871 _) hm
    hy hz hy hz
  have := aux_sym_6440.aux_lem_30296 hm y y
  have := aux_sym_6440.aux_lem_30296 hm z z
  have h_step_25479 : (y ⊞₂ z).aux_decl_3 = ((aux_sym_6440.aux_decl_825 y y).prod (aux_sym_6440.aux_decl_825 z z)).map fun p => p.1.1 + p.2.1 := by
    rw [aux_sym_6440.aux_decl_3, h2, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have aux_sym_6094 := integral_prod_mul (μ := aux_sym_6440.aux_decl_825 y y) (ν := aux_sym_6440.aux_decl_825 z z)
    (fun q : ℝ × ℝ => Real.exp (s * q.1)) (fun q : ℝ × ℝ => Real.exp (s * q.1))
  simp only at aux_sym_6094
  rw [h_step_25479, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_add, Real.exp_add]
  rw [aux_sym_6094]
  simp only [aux_sym_6440.aux_decl_3]
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]

theorem integral_exp_of_finset_lem {N : ℕ} {J : Fin N → Finset aux_sym_247} (aux_sym_5952 : Pairwise fun i j => Disjoint (J i) (J j))
    {u : Fin N → w.A.M.F} (hu : ∀ i, w.A.AuxNs1526 (u i))
    (hw : ∀ i a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 w.A.F (J i)) Unit ((u i).step a)) (s : ℝ) :
    ∀ l : List (Fin N), l.Nodup →
      (∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 w.A.F (l.toFinset.biUnion J)) Unit
        (((l.map u).foldr (· ⊞₂ ·) 0).step a)) ∧
      w.A.AuxNs1526 ((l.map u).foldr (· ⊞₂ ·) 0) ∧
      ∫ t, Real.exp (s * t) ∂((l.map u).foldr (· ⊞₂ ·) 0).aux_decl_3 =
        (l.map fun i => ∫ t, Real.exp (s * t) ∂(u i).aux_decl_3).prod := by
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨fun a => ?_, aux_sym_279.AuxNs1526.aux_sym_256, ?_⟩
    · simp only [List.map_nil, List.foldr_nil, aux_sym_6440.aux_sym_8603]
      split_ifs
      · have h0 : (AuxStruct26.Sub.aux_sym_254 (0 : Matrix Unit Unit ℚ) (⊥ : w.A.M.Sub Unit) : w.A.M.Sub Unit) = ⊤ :=
          AuxStruct26.Sub.matrix_eq_lem _
        exact h0 ▸ AuxStruct26.AuxNs457.comap (0 : Matrix Unit Unit ℚ) (AuxStruct26.AuxNs457.bot Unit)
      · exact AuxStruct26.AuxNs457.bot Unit
    · simp only [List.map_nil, List.foldr_nil, List.prod_nil]
      rw [aux_sym_6440.aux_decl_3, aux_sym_6440.measure_eq_lem_9 (aux_eq_lem_4943 w.A), integral_map (by fun_prop) (by fun_prop),
        integral_dirac]
      simp
  | cons a l ih =>
    intro hnd
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    obtain ⟨ih1, ih2, ih3⟩ := ih hl
    have hd : Disjoint (J a) (l.toFinset.biUnion J) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact aux_sym_5952 (by rintro rfl; exact ha (List.mem_toFinset.mp hi))
    simp only [List.map_cons, List.foldr_cons, List.prod_cons, List.toFinset_cons, Finset.biUnion_insert]
    refine ⟨fun b => ?_, aux_sym_279.AuxNs1526.box (hu a) ih2, ?_⟩
    · exact (aux_sym_6440.aux_le_lem_3885 (fun _ => (0 : ℝ)) (finsetDef_251 w (J a ∪ l.toFinset.biUnion J)) rfl
        (fun _ _ _ _ => le_rfl) (hu a).1 ih2.1
        (fun c => aux_lem_24469 (subset_of_finset_lem_11 Finset.subset_union_left) (hw a c))
        (fun c => aux_lem_24469 (subset_of_finset_lem_11 Finset.subset_union_right) (ih1 c))).2 b
    · rw [integral_exp_eq_of_finset_lem hd (hw a) ih1 s, ih3]

end aux_sym_10207.AuxNs3096.AuxNs6714.MeasureIntegralNs34
