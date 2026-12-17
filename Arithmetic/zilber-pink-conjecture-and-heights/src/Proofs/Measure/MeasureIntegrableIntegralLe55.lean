module
public import Proofs.Measure.MeasureIntegrableIntegralEq46
public import Proofs.Measure.MeasurePolyMatrix10

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

private theorem aux_le_lem_9945 {ι : Type} [Fintype ι] {J J' X X' : M.Sub ι} (aux_sym_5952 : J' ≤ J) (hX : X ≤ X') :
    aux_sym_3844.aux_sym_6360 (J' ⊓ X') - aux_sym_3844.aux_sym_6360 (J' ⊓ X) ≤ aux_sym_3844.aux_sym_6360 (J ⊓ X') - aux_sym_3844.aux_sym_6360 (J ⊓ X) := by
  have hm := aux_sym_3844.aux_eq_lem_14465 (J ⊓ X) (J' ⊓ X')
  rw [inf_inf_inf_comm, inf_eq_right.2 aux_sym_5952, inf_eq_left.2 hX] at hm
  linarith [aux_sym_3844.aux_sym_4351.monotone (sup_le (inf_le_inf_left J hX) (inf_le_inf_right X' aux_sym_5952))]

theorem aux_eq_lem_10808 {J : Type} [Fintype J] (x y : J → M.F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    aux_sym_3431 (auxDef_11050 x) (auxDef_11050 y) t = auxDef_11050 fun j => aux_sym_3431 (x j) (y j) t := by
  have hD (u v : J → M.F) : dist (auxDef_11050 u) (auxDef_11050 v) = √(∑ j, dist (u j) (v j) ^ 2) := by
    rw [← dist_sum_eq_lem_7, Real.sqrt_sq dist_nonneg]
  refine (eq_of_dist_lem_12 ht (le_of_eq ?_) (le_of_eq ?_)).symm <;>
    simp only [hD, dist_eq_lem_81 _ _ ht, dist_eq_lem_7 _ _ ht, mul_pow, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.1, Real.sqrt_sq (sub_nonneg.2 ht.2)]

theorem aux_eq_lem_12097 (z : M.F) (a : ℝ) (q : ℕ) : auxDef_6773 (z.aux_sym_366 a) q = (auxDef_6773 z q).aux_sym_366 a :=
  aux_sym_6440.ext (funext fun b => by simp only [aux_sym_6440.aux_sym_3903, aux_eq_lem_14953, sub_right_comm])

namespace AuxNs4727
variable (𝔟 h_step_20252 : AuxNs4727 M) {g : Matrix (Fin 2) (Fin 2) K}

theorem eq_of_det_lem_37 (hg : g.det ≠ 0) (z : M.F) (a : ℝ) (q : ℕ) :
    𝔟.matrixDef_181 g (z.aux_sym_366 a) q = 𝔟.matrixDef_181 g z q + a * 𝔟.aux_sym_332 * q := by
  simp only [matrixDef_181, aux_eq_lem_12097, aux_sym_6440.aux_eq_lem_2540, aux_sym_6440.aux_eq_lem_8348, aux_sym_3844.aux_eq_lem_4150, 𝔟.aux_eq_lem_8157 hg]
  ring

theorem eq_of_det_lem_55 (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (const S).matrixDef_181 g z q = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) z * q := by
  simp [matrixDef_181, AuxNs4727.aux_eq_lem_8431 S hg, aux_eq_lem_2091, auxDef_6773, sum_eq_lem_72, ← Finset.sum_sub_distrib, aux_sym_6440.aux_eq_lem_2540,
    aux_sym_876 z]
  ring

theorem aux_le_lem_1642 (q : ℕ) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (a : ℝ) :
    𝔟.matrixDef_223 g q z a ≤ 𝔟.matrixDef_223 g q z' a :=
  aux_sym_3844.aux_sym_4351.monotone (inf_le_inf_left _ (aux_le_lem_1151 fun _ => h _))

theorem aux_le_lem_9886 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) : 𝔟.matrixDef_181 g z q ≤ 𝔟.matrixDef_181 g z' q := by
  rw [← sub_nonneg, integral_eq_of_matrix_lem]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.aux_le_lem_1642 q h a)

theorem aux_le_lem_9601 (h_step_1602 : h_step_20252 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) :
    h_step_20252.matrixDef_181 g z' q - h_step_20252.matrixDef_181 g z q ≤ 𝔟.matrixDef_181 g z' q - 𝔟.matrixDef_181 g z q := by
  rw [integral_eq_of_matrix_lem, integral_eq_of_matrix_lem]
  exact integral_mono (integrable_of_matrix_lem ..) (integrable_of_matrix_lem ..) fun a =>
    aux_le_lem_9945 (AuxNs4727.le_of_matrix_lem_142 h_step_1602 g q) (aux_le_lem_1151 fun _ => h _)

theorem eq_of_matrix_det_lem_24 {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (z : M.F) (q : ℕ) : 𝔟.matrixDef_181 g' z q = 𝔟.matrixDef_181 g z q := by
  have hX (w : M.F) (b : ℝ) : Monotone fun i : ℕ => w.step (b - i) := fun i j hij =>
    w.anti (by gcongr)
  simp only [integral_of_matrix_lem, matrixDef_223, 𝔟.eq_of_matrix_det_lem_78 hg hg' h q (hX _ _)]

theorem aux_eq_lem_4746 {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (z : M.F) (q : ℕ) :
    (𝔟.hom φ).matrixDef_181 g (aux_sym_3844.aux_decl_926 φ hφ z) q = 𝔟.matrixDef_181 g z q := by
  rw [← sub_zero ((𝔟.hom φ).matrixDef_181 g _ q), ← (𝔟.hom φ).eq_zero_of_matrix_lem_22 g q, ← aux_sym_3844.aux_eq_zero_lem_1355 φ hφ,
    integral_eq_of_matrix_lem, integral_of_matrix_lem]
  congr 1 with b
  exact congrArg₂ _ (𝔟.eq_of_matrix_lem_649 φ hφ g q _) (𝔟.eq_of_matrix_lem_649 φ hφ g q _)

theorem nnreal_sum_lem_5 (Λ : AuxNs1460 K) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).matrixDef_223 (aux_sym_439 s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.matrixDef_223 (aux_sym_439 (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Λ.q_pos.ne'
  simp only [matrixDef_223, 𝔟.sum_lem_127 Λ s m, aux_sym_6440.aux_sym_10291 (mod_cast hq : (Λ.q : ℝ≥0) ≠ 0)]
  congr! 4 with r j
  push_cast
  field_simp
  ring

theorem nnreal_lem_7 (Λ : AuxNs1460 K) (s : OnePoint K) (m : ℕ) (z : M.F) :
    (𝔟.pull Λ).matrixDef_181 (aux_sym_439 s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.matrixDef_181 (aux_sym_439 (Λ.up 1 s)) z m) := by
  set g' := aux_sym_439 (Λ.up 1 s)
  set F : ℝ → ℝ := fun b => 𝔟.matrixDef_223 g' m z b - 𝔟.matrixDef_223 g' m 0 b
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hF : Integrable F := 𝔟.integrable_of_matrix_lem g' m z 0
  have key : ∀ a, (𝔟.pull Λ).matrixDef_223 (aux_sym_439 s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a -
      (𝔟.pull Λ).matrixDef_223 (aux_sym_439 s) (Λ.q * m) 0 a = ∑ r : Fin Λ.q, F ((a - (r : ℕ)) / Λ.q) := fun a => by
    simpa [F, aux_sym_10020.eq_zero_of_nnreal_lem] using congrArg₂ (· - ·) (𝔟.nnreal_sum_lem_5 Λ s m z a) (𝔟.nnreal_sum_lem_5 Λ s m 0 a)
  have hr : ∀ r : ℝ, ∫ a, F ((a - r) / Λ.q) = Λ.q * ∫ b, F b := fun r => by
    rw [integral_sub_right_eq_self (fun a => F (a / Λ.q)) r, Measure.integral_comp_div F, abs_of_pos hq,
      smul_eq_mul]
  rw [integral_of_matrix_lem, integral_of_matrix_lem]
  simp_rw [key]
  rw [integral_finsetSum _ fun r _ => (hF.comp_div hq.ne').comp_sub_right _]
  simp [hr, F]

theorem eq_of_matrix_det_lem_92 {N : aux_sym_3844.{0} K} {𝔠 : AuxNs4727 N} {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z : M.F} {z' : N.F} {m : ℝ} (h : ∀ q, 𝔠.matrixDef_181 g' z' q = 𝔟.matrixDef_181 g z q + m * q) :
    𝔠.aux_sym_281 g' z' = 𝔟.aux_sym_281 g z + m := by
  refine tendsto_nhds_unique (𝔠.tendsto_nhds_lem_103 hg' z') (((𝔟.tendsto_nhds_lem_103 hg z).add_const m).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with q hq
  rw [h q, add_div, mul_div_cancel_right₀ _ (mod_cast hq)]

theorem aux_le_lem_7068 : 𝔟.aux_sym_332 ≤ M.aux_sym_127 := by
  simpa [aux_sym_3844.aux_eq_lem_930, 𝔟.aux_eq_lem_8157 (g := (1 : Matrix (Fin 2) (Fin 2) K)) (by simp)] using
    aux_sym_3844.aux_sym_4351.monotone (le_top : 𝔟.aux_sym_3864 1 1 ≤ ⊤)

end AuxNs4727
end aux_sym_10033
end aux_sym_4249
