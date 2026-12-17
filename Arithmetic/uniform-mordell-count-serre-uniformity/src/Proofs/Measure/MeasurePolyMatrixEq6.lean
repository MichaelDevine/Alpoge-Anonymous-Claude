module

public import Proofs.Measure.MeasureIntegrableIntegralEq4
public import Proofs.Measure.MeasurePolyMatrix2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_eq_lem_10808 {J : Type} [Fintype J] (x y : J → M.F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    aux_sym_3431 (auxDef_11050 x) (auxDef_11050 y) t = auxDef_11050 fun j => aux_sym_3431 (x j) (y j) t := by
  simp only [aux_eq_lem_15348 _ _ ht, eq_of_nnreal_lem_24, aux_eq_lem_11135]

theorem aux_eq_lem_12097 (z : M.F) (a : ℝ) (q : ℕ) : auxDef_6773 (z.aux_sym_366 a) q = (auxDef_6773 z q).aux_sym_366 a := by
  ext1
  funext b
  simp only [aux_sym_6440.aux_sym_3903, aux_eq_lem_14953, sub_right_comm]

namespace AuxNs4727
variable (𝔟 h_step_20252 : AuxNs4727 M) {g : Matrix (Fin 2) (Fin 2) K}

theorem eq_of_det_lem_37 (hg : g.det ≠ 0) (z : M.F) (a : ℝ) (q : ℕ) :
    𝔟.matrixDef_181 g (z.aux_sym_366 a) q = 𝔟.matrixDef_181 g z q + a * 𝔟.aux_sym_332 * q := by
  rw [matrixDef_181, matrixDef_181, aux_eq_lem_12097, aux_sym_6440.aux_eq_lem_2540, aux_sym_6440.aux_eq_lem_8348, aux_sym_3844.aux_eq_lem_4150, 𝔟.aux_eq_lem_8157 hg]
  ring

theorem eq_of_det_lem_55 (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (const S).matrixDef_181 g z q = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) z * q := by
  rw [matrixDef_181, aux_eq_lem_8431 S hg, aux_eq_lem_2091, auxDef_6773, auxDef_6773, sum_eq_lem_72, sum_eq_lem_72, ← Finset.sum_sub_distrib]
  simp [aux_sym_6440.aux_eq_lem_2540, aux_sym_876 z, mul_comm]

theorem aux_le_lem_1642 (q : ℕ) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (a : ℝ) :
    𝔟.matrixDef_223 g q z a ≤ 𝔟.matrixDef_223 g q z' a :=
  aux_sym_3844.aux_sym_4351.monotone (inf_le_inf_left _ (aux_le_lem_1151 fun _ => h _))

theorem aux_le_lem_9886 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) : 𝔟.matrixDef_181 g z q ≤ 𝔟.matrixDef_181 g z' q := by
  rw [← sub_nonneg, integral_eq_of_matrix_lem]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.aux_le_lem_1642 q h a)

theorem aux_le_lem_9601 (h_step_1602 : h_step_20252 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) :
    h_step_20252.matrixDef_181 g z' q - h_step_20252.matrixDef_181 g z q ≤ 𝔟.matrixDef_181 g z' q - 𝔟.matrixDef_181 g z q := by
  rw [integral_eq_of_matrix_lem, integral_eq_of_matrix_lem]
  refine integral_mono (h_step_20252.integrable_of_matrix_lem g q z' z) (𝔟.integrable_of_matrix_lem g q z' z) fun a => ?_
  have le := AuxStruct315.aux_le_lem_5168 (inf_le_inf_left (𝔟.aux_sym_3864 g q) ((aux_le_lem_1151 fun _ => h _ :
    (auxDef_6773 z q).step a ≤ (auxDef_6773 z' q).step a))) (h_step_20252.aux_sym_3864 g q)
  simp only [AuxStruct315.rel, inf_right_comm _ _ (h_step_20252.aux_sym_3864 g q), inf_eq_right.2 (le_of_matrix_lem_142 h_step_1602 g q)] at le
  exact sub_le_sub_iff.2 ((add_comm _ _).trans_le (sub_le_sub_iff.1 le))

theorem eq_of_matrix_det_lem_24 {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (z : M.F) (q : ℕ) : 𝔟.matrixDef_181 g' z q = 𝔟.matrixDef_181 g z q := by
  have step : ∀ (y : M.F) b, 𝔟.matrixDef_223 g' q y b = 𝔟.matrixDef_223 g q y b := fun y b =>
    𝔟.eq_of_matrix_det_lem_78 hg hg' h q fun i j hij => y.anti (sub_le_sub_left (Nat.cast_le.2 hij) b)
  simp only [integral_of_matrix_lem, step]

theorem aux_eq_lem_4746 {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (z : M.F) (q : ℕ) :
    (𝔟.hom φ).matrixDef_181 g (aux_sym_3844.aux_decl_926 φ hφ z) q = 𝔟.matrixDef_181 g z q := by
  have step : ∀ (y : M.F) b, (𝔟.hom φ).matrixDef_223 g q (aux_sym_3844.aux_decl_926 φ hφ y) b = 𝔟.matrixDef_223 g q y b := fun y b =>
    𝔟.eq_of_matrix_lem_649 φ hφ g q fun i => y.step (b - i)
  have zero : (0 : N.F) = aux_sym_3844.aux_decl_926 φ hφ 0 := (aux_sym_6440.aux_eq_lem_8661 _ _ _ 0).symm
  simp only [integral_of_matrix_lem, zero, step]

theorem nnreal_sum_lem_5 (Λ : AuxNs1460 K) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).matrixDef_223 (aux_sym_439 s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.matrixDef_223 (aux_sym_439 (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [matrixDef_223, sum_lem_127]
  refine Finset.sum_congr rfl fun r _ => congrArg _ (funext fun j => ?_)
  rw [aux_sym_6440.aux_sym_10291 (by exact_mod_cast Λ.q_pos.ne')]
  congr 1
  push_cast
  field_simp
  ring

theorem nnreal_lem_7 (Λ : AuxNs1460 K) (s : OnePoint K) (m : ℕ) (z : M.F) :
    (𝔟.pull Λ).matrixDef_181 (aux_sym_439 s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.matrixDef_181 (aux_sym_439 (Λ.up 1 s)) z m) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  have int := 𝔟.integrable_of_matrix_lem (aux_sym_439 (Λ.up 1 s)) m z 0
  rw [integral_of_matrix_lem, ← aux_sym_10020.eq_zero_of_nnreal_lem (X := M.F) (Λ.q : ℝ≥0)]
  simp only [nnreal_sum_lem_5, ← Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun (r : Fin Λ.q) _ => (int.comp_div hq).comp_sub_right (r : ℕ),
    Finset.sum_congr rfl fun (r : Fin Λ.q) _ => (integral_sub_right_eq_self (fun a =>
      𝔟.matrixDef_223 (aux_sym_439 (Λ.up 1 s)) m z (a / Λ.q) - 𝔟.matrixDef_223 (aux_sym_439 (Λ.up 1 s)) m 0 (a / Λ.q)) (r : ℕ)),
    Measure.integral_comp_div fun a => 𝔟.matrixDef_223 (aux_sym_439 (Λ.up 1 s)) m z a - 𝔟.matrixDef_223 (aux_sym_439 (Λ.up 1 s)) m 0 a,
    ← integral_of_matrix_lem]
  simp

theorem eq_of_matrix_det_lem_92 {N : aux_sym_3844.{0} K} {𝔠 : AuxNs4727 N} {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z : M.F} {z' : N.F} {m : ℝ} (h : ∀ q, 𝔠.matrixDef_181 g' z' q = 𝔟.matrixDef_181 g z q + m * q) :
    𝔠.aux_sym_281 g' z' = 𝔟.aux_sym_281 g z + m := by
  refine tendsto_nhds_unique (𝔠.tendsto_nhds_lem_103 hg' z') (((𝔟.tendsto_nhds_lem_103 hg z).add_const m).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [h, add_div, mul_div_cancel_right₀ _ (by positivity)]

theorem aux_le_lem_7068 : 𝔟.aux_sym_332 ≤ M.aux_sym_127 := by
  rw [← 𝔟.aux_sym_5305 (p := (1, 0)) (by simp)]
  exact aux_sym_3844.aux_sym_4351.monotone le_top

end AuxNs4727
end aux_sym_10033
end aux_sym_4249
