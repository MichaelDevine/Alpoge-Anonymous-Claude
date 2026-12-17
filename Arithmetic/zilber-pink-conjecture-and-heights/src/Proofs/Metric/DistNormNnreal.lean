import Proofs.General.AuxLemmas597
import Proofs.Topology.TendstoNhdsFilterEq4
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureFilterContinuousEq3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355

theorem aux_lem_11313 : auxDef_11045 := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu aux_sym_3679 close aux_sym_7714
  have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
  have aux_sym_6612 : 0 ≤ r := hr ▸ aux_sym_6881 _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.aux_sym_68 q).b (t • x) n = t * (A.aux_sym_68 q).b x n := fun t x n => by
    rw [← (A.aux_sym_68 q).aux_sym_1544 t 0, aux_sym_6440.aux_eq_lem_6083]
  have aux_sym_10973 : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.aux_sym_68 q).b x ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) - (A.aux_sym_68 q).b x' ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y))| ≤ e * (m * r) := fun x x' e he => by
    have := ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem x x').2.2.2.2 _ AuxNs423.o ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem ((m : ℝ≥0) • y) x).2.1 (A.aux_sym_68 q).aux_eq_zero_lem_1065
    rw [(A.aux_sym_68 q).aux_eq_zero_lem_492, (A.aux_sym_68 q).aux_eq_zero_lem_492, sub_zero, sub_zero, (A.aux_sym_68 q).dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871, hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((aux_sym_6440.dist_le_lem_184 hm _ _).trans he) (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤ (A.aux_sym_68 q).b (u i) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) := fun i => by
    have norm : aux_sym_2804 (g i • y).aux_sym_2728 = r := by
      rw [← hr, ← (A.aux_sym_68 q).dist_eq_lem_21, ← (A.aux_sym_68 q).dist_eq_lem_21, show (A.aux_sym_68 q).aux_sym_344 (g i • y) = g i • (A.aux_sym_68 q).aux_sym_344 y from
        (A.aux_eq_lem_8588 q (g i) y y AuxNs423.o).1, ← _root_.dist_smul (g i) ((A.aux_sym_68 q).aux_sym_344 y), (A.aux_eq_lem_12039 q (g i) AuxNs423.o).2]
    have own := ((A.aux_sym_68 q).dist_eq_zero_lem_4 (g i • y) ((m : ℝ≥0) • g i • y)).1
    have aux_sym_864 := (abs_le.1 (E.AuxNs124.dist_le_lem_233 (A.aux_sym_68 q) (g i • y) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y))
      ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • g i • y)))).1
    rw [aux_sym_6440.eq_of_nnreal_lem_268, eq_of_nnreal_lem_359, aux_sym_2604, norm, NNReal.coe_natCast] at own
    rw [norm] at aux_sym_864
    have low : m * (r ^ 2 - δ * r) ≤ (A.aux_sym_68 q).b (g i • y) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (aux_sym_3679 i) aux_sym_6612]
    have := (abs_le.1 (aux_sym_10973 _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have aux_sym_4169 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at aux_sym_4169
  have fibre := (abs_le.1 (aux_sym_10973 _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.aux_sym_68 q).b h ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) - ∑ i, (A.aux_sym_68 q).b (u i) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left aux_sym_7714 (∑ i, c i).coe_nonneg]
  simp only [AuxStruct6.logDef_120, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
