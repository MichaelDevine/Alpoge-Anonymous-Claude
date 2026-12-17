module

public import Proofs.Measure.MeasureZmodDistDefs
import Proofs.Measure.MeasureIntegralMatrix17

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3096.AuxNs6714

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

theorem integral_exp_eq_lem_2 {N : ℕ} {J : Fin N → Finset aux_sym_247} (aux_sym_5952 : Pairwise fun i j => Disjoint (J i) (J j))
    {u : Fin N → w.A.M.F} {R : ℝ} (hu : ∀ i, w.A.AuxNs1526 (u i)) (hR : ∀ i, aux_sym_740 (u i) R)
    (hw : ∀ i a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 w.A.F (J i)) Unit ((u i).step a)) (s : ℝ) :
    ∫ t, Real.exp (s * t) ∂(aux_sym_4518 Finset.univ u).aux_decl_3 = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).aux_decl_3 := by
  have h := (MeasureIntegralNs34.integral_exp_of_finset_lem aux_sym_5952 hu hw s Finset.univ.toList (Finset.nodup_toList _)).2.2
  rw [Finset.prod_map_toList] at h
  exact h

end aux_sym_10207.AuxNs3096.AuxNs6714
