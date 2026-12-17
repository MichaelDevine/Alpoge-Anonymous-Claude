module

public import Proofs.Measure.MeasurePolyMatrixLt
public import Proofs.Measure.MeasurableMeasureIntegrable43
public import Proofs.Measure.MeasureIntegrableIntegralDefs
public import Proofs.Measure.MeasureIntegralFilterEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

private theorem integral_eq_of_integrable_lem_3 {f f' : ℝ → ℝ} (hf : Integrable f) (R : ℝ) (low : ∀ a ≤ R, f' a = f a)
    (high : ∀ a > R, f' a = f (a - 1)) : ∫ a, f' a = (∫ a, f a) + ∫ a in (R - 1)..R, f a := by
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := funext fun a => by
    rcases le_or_gt a R with h | h
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 h), Set.indicator_of_notMem (by simpa using h), low a h, add_zero]
    · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_mem (by simpa using h), high a h, zero_add]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self ((Set.Ioi (R - 1)).indicator f) 1, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  ring

private theorem tendsto_nhds_lem_160 {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N - N * m + q * m := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => ring
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).add_const m
  rw [zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with q hq h0
  have : (q : ℝ) ≠ 0 := by positivity
  rw [lin q hq]
  field_simp

private theorem tendsto_nhds_exists_lem_18 {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, lim, aux_sym_3679⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun q hq => ?_⟩
  have h₁ := abs_le.1 (aux_sym_3679 q)
  have h₂ := abs_le.1 (aux_sym_3679 N)
  have h₃ := abs_lt.1 (hN q hq)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

section
variable {J : Type} [Fintype J]
theorem dist_sum_eq_lem_7 (x y : J → M.F) : dist (auxDef_11050 x) (auxDef_11050 y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [dist_lem, ← aux_sym_2604, sum_eq_lem_72, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem aux_eq_lem_2091 (S : J → M.Sub Unit) : aux_sym_6440.aux_sym_294 (aux_sym_3244 S) = auxDef_11050 fun j => aux_sym_6440.aux_sym_294 (S j) := by
  ext1
  funext a
  change _ = aux_sym_3244 fun j => (aux_sym_6440.aux_sym_294 (S j)).step a
  simp only [aux_sym_6440.aux_sym_4019]
  split_ifs
  exacts [aux_eq_lem_13467.symm, rfl, aux_eq_lem_12432.symm]
end

theorem aux_eq_lem_14953 (z : M.F) (q : ℕ) (a : ℝ) : (auxDef_6773 z q).step a = aux_sym_3244 fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem dist_eq_lem_117 (z z' : M.F) (q : ℕ) : dist (auxDef_6773 z q) (auxDef_6773 z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, auxDef_6773, auxDef_6773, dist_sum_eq_lem_7]
  simp [aux_sym_6440.dist_eq_lem_94]

theorem aux_lem_3694 {z : M.F} {R : ℕ} (h : AuxNs2652 z R) : z.AuxNs381 R where
  low a ha := top_le_iff.1 (h.2.1 ▸ z.anti ha)
  high a ha := by
    rw [h.1 a, ← le_bot_iff, ← h.2.2]
    refine z.anti ?_
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this

namespace AuxNs4727
variable (𝔟 : AuxNs4727 M) {g : Matrix (Fin 2) (Fin 2) K}

def matrixDef_181 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) : ℝ :=
  aux_sym_6129 (auxDef_6773 z q) (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_3864 g q)) - aux_sym_6129 (auxDef_6773 (0 : M.F) q) (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_3864 g q))

def matrixDef_223 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) (a : ℝ) : ℝ := 𝔟.matrixDef_212 g q fun i => z.step (a - i)

theorem integrable_of_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F) :
    Integrable fun a => 𝔟.matrixDef_223 g q z a - 𝔟.matrixDef_223 g q z' a := by
  have := (aux_sym_6440.integrable_le_lem_2 (𝔟.aux_sym_3864 g q) (auxDef_6773 z q)).sub
    (aux_sym_6440.integrable_le_lem_2 (𝔟.aux_sym_3864 g q) (auxDef_6773 z' q))
  exact this.congr (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem integral_eq_of_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) (z z' : M.F) (q : ℕ) :
    𝔟.matrixDef_181 g z q - 𝔟.matrixDef_181 g z' q = ∫ a, (𝔟.matrixDef_223 g q z a - 𝔟.matrixDef_223 g q z' a) := by
  rw [matrixDef_181, matrixDef_181, sub_sub_sub_cancel_right, aux_sym_876, aux_sym_876 (auxDef_6773 z' q), aux_sym_6440.integral_le_lem_47,
    aux_sym_6440.integral_le_lem_47, ← integral_sub (aux_sym_6440.integrable_le_lem_2 _ _) (aux_sym_6440.integrable_le_lem_2 _ _)]
  exact integral_congr_ae (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem eq_zero_of_matrix_lem_22 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.matrixDef_181 g 0 q = 0 := sub_self _

theorem integral_of_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) :
    𝔟.matrixDef_181 g z q = ∫ a, (𝔟.matrixDef_223 g q z a - 𝔟.matrixDef_223 g q 0 a) := by
  rw [← integral_eq_of_matrix_lem, eq_zero_of_matrix_lem_22, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem aux_eq_lem_13791 {z : M.F} {R : ℝ} (hz : z.AuxNs381 R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.matrixDef_223 g (q + n) z a = 𝔟.matrixDef_223 g q z a + n * 𝔟.aux_sym_332 :=
  𝔟.eq_of_det_lem_49 hg (fun i hi => hz.low _ (by linarith [(Nat.cast_le (α := ℝ)).2 hi])) n

theorem aux_eq_lem_10502 {z : M.F} {R : ℝ} (hz : z.AuxNs381 R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.matrixDef_223 g (q + 1) z a = 𝔟.matrixDef_223 g q z (a - 1) := by
  rw [matrixDef_223, 𝔟.eq_of_det_lem_56 hg (hz.high _ (by simpa using h)), matrixDef_223]
  simp only [Nat.cast_succ, sub_sub, add_comm]

theorem aux_eq_lem_3958 {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.matrixDef_223 g (2 * R) 0 a = R * 𝔟.aux_sym_332 := by
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    have : (i : ℝ) + 1 ≤ R := by exact_mod_cast hi
    exact aux_sym_6440.aux_eq_lem_3421 (by linarith [h.1])
  have top := 𝔟.eq_of_det_lem_49 hg (q := 0) (X := fun i => (0 : M.F).step (a - (i + R : ℕ)))
    (fun i _ => aux_sym_6440.aux_eq_lem_12571 (by push_cast; linarith [h.2, i.cast_nonneg (α := ℝ)])) R
  rw [aux_eq_zero_lem_1605, zero_add, zero_add] at top
  rw [two_mul, matrixDef_223, 𝔟.eq_of_det_lem_45 hg R bot, top]

theorem integral_lem_14 {z : M.F} {R : ℕ} (hz : z.AuxNs381 R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.matrixDef_181 g z (q + 1) =
    𝔟.matrixDef_181 g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.matrixDef_223 g (2 * R) z a - R * 𝔟.aux_sym_332) := by
  have h0 : (0 : M.F).AuxNs381 R := aux_sym_6440.aux_lem_2976.mono R.cast_nonneg
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [integral_of_matrix_lem, integral_of_matrix_lem, integral_eq_of_integrable_lem_3 (𝔟.integrable_of_matrix_lem g (2 * R + n) z 0) R]
  · congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
    rw [Set.uIoc_of_le (by linarith)] at ha
    have le : a ≤ (2 * R : ℕ) - R := by push_cast; linarith [ha.2]
    rw [𝔟.aux_eq_lem_13791 hg hz le, 𝔟.aux_eq_lem_13791 hg h0 le, 𝔟.aux_eq_lem_3958 hg ha]
    ring
  · intro a ha
    have le : a ≤ (2 * R + n : ℕ) - R := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
    rw [𝔟.aux_eq_lem_13791 hg hz le, 𝔟.aux_eq_lem_13791 hg h0 le]
    ring
  · intro a ha
    rw [𝔟.aux_eq_lem_10502 hg hz _ ha, 𝔟.aux_eq_lem_10502 hg h0 _ ha]

theorem dist_le_lem_122 (z z' : M.F) (q : ℕ) :
    |𝔟.matrixDef_181 g z q / q - 𝔟.matrixDef_181 g z' q / q| ≤ √𝔟.aux_sym_332 * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp only [Nat.cast_zero, div_zero, sub_zero, abs_zero]
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h := aux_le_lem_3977 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_3864 g q)) (auxDef_6773 z q) (auxDef_6773 z' q)
  rw [← Real.sqrt_sq (aux_sym_6881 _), aux_sym_6440.aux_eq_lem_10643, aux_sym_3844.aux_eq_lem_4150, 𝔟.aux_eq_lem_8157 hg, dist_eq_lem_117,
    Real.sqrt_mul hq'.le, mul_mul_mul_comm, Real.mul_self_sqrt hq'.le] at h
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀' hq', matrixDef_181, matrixDef_181, sub_sub_sub_cancel_right, aux_sym_876,
    aux_sym_876 (auxDef_6773 z' q)]
  exact h

theorem integral_tendsto_lem {z : M.F} {R : ℕ} (hz : z.AuxNs381 R) : Tendsto (fun q : ℕ => 𝔟.matrixDef_181 g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.matrixDef_223 g (2 * R) z a - R * 𝔟.aux_sym_332))) :=
  tendsto_nhds_lem_160 fun _ hq => 𝔟.integral_lem_14 hg hz hq

theorem tendsto_nhds_lem_103 (z : M.F) : Tendsto (fun q : ℕ => 𝔟.matrixDef_181 g z q / q) atTop (𝓝 (𝔟.aux_sym_281 g z)) := by
  refine tendsto_nhds_limUnder (tendsto_nhds_exists_lem_18 fun ε hε => ?_)
  have lim := (aux_sym_6440.tendsto_nhds_lem_263 z).const_mul √𝔟.aux_sym_332
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hε).exists
  exact ⟨_, _, 𝔟.integral_tendsto_lem hg (R := n) (aux_sym_6440.of_nnreal_lem_371 z n),
    fun q => (𝔟.dist_le_lem_122 hg _ _ q).trans hn.le⟩

theorem integral_eq_lem_81 {z : M.F} {R : ℕ} (hz : z.AuxNs381 R) :
    𝔟.aux_sym_281 g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.matrixDef_223 g (2 * R) z a - R * 𝔟.aux_sym_332) :=
  tendsto_nhds_unique (𝔟.tendsto_nhds_lem_103 hg z) (𝔟.integral_tendsto_lem hg hz)

theorem dist_le_lem_35 (z z' : M.F) : |𝔟.aux_sym_281 g z - 𝔟.aux_sym_281 g z'| ≤ √𝔟.aux_sym_332 * dist z z' :=
  le_of_tendsto' ((𝔟.tendsto_nhds_lem_103 hg z).sub (𝔟.tendsto_nhds_lem_103 hg z')).abs (𝔟.dist_le_lem_122 hg z z')

end AuxNs4727
end aux_sym_10033
end aux_sym_4249
