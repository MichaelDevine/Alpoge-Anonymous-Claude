module
public import Proofs.Polynomial.PolyMatrix4
public import Proofs.Measure.MeasureMatrixSubmoduleIff2
public import Proofs.Measure.MeasureFilterDist26
public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.Measure.MeasureIntegrableIntegralEq46

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675.PolyMatrixNs5

open aux_sym_4249 aux_sym_4249.aux_sym_10033 Matrix Polynomial

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem poly_le_lem_182 {e : ℕ} (A : M.Sub (Fin e)) (k q : ℕ) :
    A.map (polyMatrixCoeffDef_3 ((X : K[X]) ^ k) e q) ≤ (auxDef_6773 (0 : M.F) q).step (k : ℝ) := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro y hy
  obtain ⟨x, -, rfl⟩ := AuxStruct26.Sub.aux_sym_206.mp hy
  rw [aux_eq_lem_14953, aux_iff_lem_857]
  intro j
  rw [aux_sym_6440.aux_sym_8603]
  split_ifs with hj
  · exact Submodule.mem_top
  · have hjk : (j : ℕ) < k := by
      push_neg at hj
      exact_mod_cast (by linarith : (((j : ℕ) : ℝ)) < k)
    have h0 : aux_sym_47 M.W (polyMatrixCoeffDef_3 ((X : K[X]) ^ k) e q) x j = 0 := by
      rw [aux_sym_9294]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [polyMatrixCoeffDef_3, ← pow_add, Polynomial.coeff_X_pow]
      rw [if_neg (by omega), zero_smul]
    exact (Submodule.mem_bot K).mpr (funext fun _ => h0)

end aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675.PolyMatrixNs5
