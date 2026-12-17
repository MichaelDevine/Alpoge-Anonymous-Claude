module
public import Proofs.Measure.MeasureZmodPrimeLe83

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs4250
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (N : Finset (OnePoint (ZMod p)))

theorem nnreal_card_eq_of_zmod_lem_7 (y : M.F) (s : OnePoint (ZMod p)) : aux_sym_312 p N (fun _ => y) s = (N.card : ℝ≥0) • y := by
  have h := nnreal_card_eq_of_zmod_lem_6 N (z := fun _ => (0 : M.F)) (V := y) s (by simp [AuxNs5099.aux_eq_zero_lem_2115 N s])
  simpa [AuxNs5099.aux_eq_zero_lem_2115 N s] using h

theorem nnreal_card_eq_lem_2 (y : M.F) : aux_sym_8794 N (fun _ => y) = AuxNs4528.aux_sym_2745 _ ((N.card : ℝ≥0) • y) := by
  have H := of_zmod_lem_193 N (fun _ => y)
  have hfin : (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) ((N.card : ℝ≥0) • y)).AuxNs1207 := by
    unfold AuxNs4528.AuxNs1207
    rw [AuxNs4528.aux_eq_zero_lem_167]
    exact ENNReal.zero_ne_top
  refine (H.aux_eq_lem_154 hfin ?_).symm
  have hn : aux_sym_2804 (aux_sym_8794 N fun _ => y) = (N.card : ℝ) * aux_sym_2804 y := by
    unfold aux_sym_8794
    rw [aux_eq_lem_12179 p _ _ (aux_sym_138 (K := aux_sym_7932 p) p (OnePoint.infty))]
    have e := nnreal_card_eq_of_zmod_lem_7 N y OnePoint.infty
    unfold aux_sym_312 at e
    rw [e, aux_eq_lem_14871]
    simp
  rw [AuxNs4528.sum_eq_lem_863, Finset.sum_const, Finset.card_map, hn,
    ← aux_sym_2604 (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) ((N.card : ℝ≥0) • y)), AuxNs4528.aux_eq_lem_8995, aux_sym_3973, eq_of_nnreal_lem_359, aux_sym_2604]
  simp only [nsmul_eq_mul, NNReal.coe_natCast]
  nlinarith [sq_nonneg ((N.card : ℝ) * aux_sym_2804 y)]

end aux_sym_9833.Cone.AuxNs4250
