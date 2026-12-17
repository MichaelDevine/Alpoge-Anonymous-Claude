module

public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasurePolyMatrixEq20
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasureFilterDist32

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs4379

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem aux_ne_zero_lem_658 {k : ℕ} {ν : Fin k → ℤ} {q : ℤ × ℤ} (hq : auxDef_4804 ν q) :
    (((q.1 : ℚ), (q.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
  intro h
  have h1 : (q.1 : ℚ) = 0 := congrArg Prod.fst h
  have h2 : (q.2 : ℚ) = 0 := congrArg Prod.snd h
  have e1 : q.1 = 0 := by exact_mod_cast h1
  have e2 : q.2 = 0 := by exact_mod_cast h2
  have := hq.1
  rw [e1, e2] at this
  simp at this

theorem of_nnreal_lem_298 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {pt aux_sym_2431 : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt) (h_step_32494 : auxDef_4804 ν aux_sym_2431)
    (t : ℝ≥0) (R : ℕ) (z : Fin k → AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) :
    aux_sym_2804 ((nnrealDef_29 hν t R z X).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728 =
      aux_sym_2804 ((nnrealDef_29 hν t R z X).aux_sym_228.aux_sym_347 ((aux_sym_2431.1 : ℚ), (aux_sym_2431.2 : ℚ))).aux_sym_2728 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  set D := nnrealDef_29 hν t R z X
  have s1 := aux_sym_6440.aux_eq_lem_10909 hm (D.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have s2 := aux_sym_6440.aux_eq_lem_10909 hm (D.aux_sym_228.aux_sym_347 ((aux_sym_2431.1 : ℚ), (aux_sym_2431.2 : ℚ)))
  rw [← aux_sym_10033.AuxStruct209.aux_eq_lem_7502 _ (aux_ne_zero_lem_658 aux_sym_2202), aux_sym_10033.AuxStruct29.sum_eq_lem_765 D (aux_ne_zero_lem_658 aux_sym_2202)] at s1
  rw [← aux_sym_10033.AuxStruct209.aux_eq_lem_7502 _ (aux_ne_zero_lem_658 h_step_32494), aux_sym_10033.AuxStruct29.sum_eq_lem_765 D (aux_ne_zero_lem_658 h_step_32494)] at s2
  have hsq : aux_sym_2804 (D.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728 ^ 2 =
      aux_sym_2804 (D.aux_sym_228.aux_sym_347 ((aux_sym_2431.1 : ℚ), (aux_sym_2431.2 : ℚ))).aux_sym_2728 ^ 2 := by rw [s1, s2]
  exact (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 hsq

end aux_sym_10207.aux_sym_5838.AuxNs4379
