module
public import Proofs.Prime.PrimeNnrealLe

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem le_of_nnreal_lem_11 (w : OnePoint K) (t : ℝ≥0) {F : M.F} {hb : aux_sym_3096 p M} (hfin : hb.AuxNs1207)
    {D o o' h_step_31678 aux_sym_8267 S : ℝ} (h0 : D - o ≤ AuxNs4528.aux_sym_281 ((0 : K) : OnePoint K) (t • F) hb + aux_sym_8267)
    (hw : aux_sym_6129 (hb.aux_sym_347 w) F ≤ o') (aux_sym_4448 : hb.aux_sym_92 + S ≤ D + o) (hS : h_step_31678 ≤ S) :
    h_step_31678 ≤ aux_sym_8267 + 2 * o + t * o' := by
  have h1 := aux_le_lem_9159 p ((0 : K) : OnePoint K) w (t • F) hfin
  have h2 : aux_sym_6129 (hb.aux_sym_347 w) (t • F) = t * aux_sym_6129 (hb.aux_sym_347 w) F := eq_of_nnreal_lem_359 _ _ _
  have h3 : (t : ℝ) * aux_sym_6129 (hb.aux_sym_347 w) F ≤ t * o' := mul_le_mul_of_nonneg_left hw t.2
  linarith

end aux_sym_9833.Field.AuxNs6869
