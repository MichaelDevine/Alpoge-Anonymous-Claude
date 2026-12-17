module
public import Proofs.Measure.MeasurePolyMatrixLt2
public import Proofs.Measure.MeasurableMeasureIntegrable148
public import Proofs.Measure.MeasurableMeasureIntegrableDefs4
public import Proofs.Measure.MeasureIntegralFilterMem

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
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := by
    funext a
    rcases le_or_gt a R with h | h
    · simp [h, h.not_gt, low a h]
    · simp [h, h.not_ge, high a h]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self (fun a => (Set.Ioi (R - 1)).indicator f a), integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi, ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn]
  ring

private theorem tendsto_nhds_lem_160 {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N + (q - N) * m := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => simp
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).const_add m
  refine (add_zero m ▸ lim).congr' ((eventually_gt_atTop N).mono fun q hq => ?_)
  have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  dsimp only
  rw [lin q hq.le]
  field_simp
  ring

private theorem tendsto_nhds_exists_lem_18 {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, hm, hc⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hm.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := abs_le.1 (hc n)
  have h2 := abs_le.1 (hc N)
  have h3 := abs_lt.1 (Real.dist_eq _ _ ▸ hN n hn)
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

section
variable {J : Type} [Fintype J]
theorem dist_sum_eq_lem_7 (x y : J → M.F) : dist (auxDef_11050 x) (auxDef_11050 y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [dist_lem, ← aux_sym_2604, sum_eq_lem_72]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem aux_eq_lem_2091 (S : J → M.Sub Unit) : aux_sym_6440.aux_sym_294 (aux_sym_3244 S) = auxDef_11050 fun j => aux_sym_6440.aux_sym_294 (S j) := by
  ext1; funext a
  show _ = aux_sym_3244 fun j => (aux_sym_6440.aux_sym_294 (S j)).step a
  by_cases h0 : a ≤ 0 <;> by_cases h1 : a ≤ 1 <;> simp [aux_sym_6440.aux_sym_4019, h0, h1, aux_eq_lem_13467, aux_eq_lem_12432]
end

theorem aux_eq_lem_14953 (z : M.F) (q : ℕ) (a : ℝ) : (auxDef_6773 z q).step a = aux_sym_3244 fun i : Fin q => z.step (a - (i : ℕ)) := by
  simp only [auxDef_6773, ← aux_sym_6440.aux_sym_3903]
  rfl

theorem dist_eq_lem_117 (z z' : M.F) (q : ℕ) : dist (auxDef_6773 z q) (auxDef_6773 z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, auxDef_6773, auxDef_6773, dist_sum_eq_lem_7]
  simp only [aux_sym_6440.dist_eq_lem_94, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg]

theorem aux_lem_3694 {z : M.F} {R : ℕ} (h : AuxNs2652 z R) : z.AuxNs381 R := by
  refine ⟨fun a ha => eq_top_iff.2 (h.2.1 ▸ z.anti ha), fun a ha => ?_⟩
  have c : (R : ℝ) + 1 ≤ ⌈a⌉ := by
    exact_mod_cast (Int.add_one_le_iff.2 (Int.lt_ceil.2 (by exact_mod_cast ha)) : (R : ℤ) + 1 ≤ ⌈a⌉)
  rw [h.1 a]
  exact eq_bot_iff.2 (h.2.2 ▸ z.anti c)

namespace AuxNs4727
variable (𝔟 : AuxNs4727 M) {g : Matrix (Fin 2) (Fin 2) K}

def matrixDef_181 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) : ℝ :=
  aux_sym_6129 (auxDef_6773 z q) (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_3864 g q)) - aux_sym_6129 (auxDef_6773 (0 : M.F) q) (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_3864 g q))

def matrixDef_223 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) (a : ℝ) : ℝ := 𝔟.matrixDef_212 g q fun i => z.step (a - i)

private theorem aux_eq_lem_2173 (q : ℕ) (z : M.F) (a : ℝ) :
    AuxStruct315.val (𝔟.aux_sym_3864 g q ⊓ (auxDef_6773 z q).step a) = 𝔟.matrixDef_223 g q z a := by
  rw [aux_eq_lem_14953]
  rfl

theorem integrable_of_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F) :
    Integrable fun a => 𝔟.matrixDef_223 g q z a - 𝔟.matrixDef_223 g q z' a := by
  refine ((aux_sym_6440.integrable_le_lem_2 (𝔟.aux_sym_3864 g q) (auxDef_6773 z q)).sub
    (aux_sym_6440.integrable_le_lem_2 (𝔟.aux_sym_3864 g q) (auxDef_6773 z' q))).congr (.of_forall fun a => ?_)
  simp only [Pi.sub_apply, aux_eq_lem_2173, sub_sub_sub_cancel_right]

theorem integral_eq_of_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) (z z' : M.F) (q : ℕ) :
    𝔟.matrixDef_181 g z q - 𝔟.matrixDef_181 g z' q = ∫ a, (𝔟.matrixDef_223 g q z a - 𝔟.matrixDef_223 g q z' a) := by
  rw [matrixDef_181, matrixDef_181, sub_sub_sub_cancel_right, aux_sym_876, aux_sym_876 (auxDef_6773 z' q), aux_sym_6440.integral_le_lem_47,
    aux_sym_6440.integral_le_lem_47, ← integral_sub (aux_sym_6440.integrable_le_lem_2 _ _) (aux_sym_6440.integrable_le_lem_2 _ _)]
  simp only [aux_eq_lem_2173, sub_sub_sub_cancel_right]

theorem eq_zero_of_matrix_lem_22 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.matrixDef_181 g 0 q = 0 := sub_self _

theorem integral_of_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) :
    𝔟.matrixDef_181 g z q = ∫ a, (𝔟.matrixDef_223 g q z a - 𝔟.matrixDef_223 g q 0 a) := by
  rw [← integral_eq_of_matrix_lem, eq_zero_of_matrix_lem_22, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem aux_eq_lem_13791 {z : M.F} {R : ℝ} (hz : z.AuxNs381 R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.matrixDef_223 g (q + n) z a = 𝔟.matrixDef_223 g q z a + n * 𝔟.aux_sym_332 :=
  𝔟.eq_of_det_lem_49 hg (fun i hi => hz.low _ (by have : (q : ℝ) ≤ i := (by exact_mod_cast hi); linarith)) n

theorem aux_eq_lem_10502 {z : M.F} {R : ℝ} (hz : z.AuxNs381 R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.matrixDef_223 g (q + 1) z a = 𝔟.matrixDef_223 g q z (a - 1) := by
  rw [matrixDef_223, 𝔟.eq_of_det_lem_56 hg (X := fun i : ℕ => z.step (a - i)) (by simpa using hz.high a h)]
  simp [matrixDef_223, sub_add_eq_sub_sub_swap]

theorem aux_eq_lem_3958 {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.matrixDef_223 g (2 * R) 0 a = R * 𝔟.aux_sym_332 := by
  have top : ∀ i ≥ R, (0 : M.F).step (a - i) = ⊤ := fun i hi => by
    rw [aux_sym_6440.aux_sym_8603, ite_eq_left (by linarith [h.2, show (R : ℝ) ≤ i by exact_mod_cast hi])]
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    rw [aux_sym_6440.aux_sym_8603, ite_eq_right (not_le.2 (by linarith [h.1, show (i : ℝ) + 1 ≤ R by exact_mod_cast hi]))]
  rw [matrixDef_223, two_mul, 𝔟.eq_of_det_lem_45 hg R (X := fun i : ℕ => (0 : M.F).step (a - i)) bot]
  simpa [𝔟.aux_eq_zero_lem_1605] using 𝔟.eq_of_det_lem_49 hg (q := 0)
    (X := fun i : ℕ => (0 : M.F).step (a - ↑(i + R))) (fun i _ => top _ (by omega)) R

theorem integral_lem_14 {z : M.F} {R : ℕ} (hz : z.AuxNs381 R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.matrixDef_181 g z (q + 1) =
    𝔟.matrixDef_181 g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.matrixDef_223 g (2 * R) z a - R * 𝔟.aux_sym_332) := by
  have h0 : (0 : M.F).AuxNs381 R := aux_sym_6440.aux_lem_2976.mono (Nat.cast_nonneg R)
  have hq' : (R : ℝ) ≤ q - R := by linarith [show (2 * R : ℝ) ≤ q by exact_mod_cast hq]
  rw [integral_of_matrix_lem, integral_of_matrix_lem]
  refine (integral_eq_of_integrable_lem_3 (𝔟.integrable_of_matrix_lem g q z 0) R (fun a ha => ?_) (fun a ha => ?_)).trans
    (congrArg _ (intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)))
  · rw [𝔟.aux_eq_lem_13791 hg hz (ha.trans hq') 1, 𝔟.aux_eq_lem_13791 hg h0 (ha.trans hq') 1]
    ring
  · rw [𝔟.aux_eq_lem_10502 hg hz q ha, 𝔟.aux_eq_lem_10502 hg h0 q ha]
  rw [Set.uIoc_of_le (by linarith)] at ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  have le : a ≤ ((2 * R : ℕ) : ℝ) - R := by push_cast; linarith [ha.2]
  rw [𝔟.aux_eq_lem_13791 hg hz le, 𝔟.aux_eq_lem_13791 hg h0 le, 𝔟.aux_eq_lem_3958 hg ha]
  ring

theorem dist_le_lem_122 (z z' : M.F) (q : ℕ) :
    |𝔟.matrixDef_181 g z q / q - 𝔟.matrixDef_181 g z' q / q| ≤ √𝔟.aux_sym_332 * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : aux_sym_2804 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_3864 g q)) = √q * √𝔟.aux_sym_332 := by
    rw [← Real.sqrt_mul hq'.le, ← 𝔟.aux_eq_lem_8157 (g := g) hg q, ← Real.sqrt_sq (aux_sym_6881 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_3864 g q))),
      aux_sym_6440.aux_eq_lem_10643]
    rfl
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀ hq', matrixDef_181, matrixDef_181, sub_sub_sub_cancel_right,
    aux_sym_876 (auxDef_6773 z q), aux_sym_876 (auxDef_6773 z' q)]
  refine (aux_le_lem_3977 _ _ _).trans (le_of_eq ?_)
  rw [hn, dist_eq_lem_117]
  linear_combination (√𝔟.aux_sym_332 * dist z z') * Real.mul_self_sqrt hq'.le

theorem integral_tendsto_lem {z : M.F} {R : ℕ} (hz : z.AuxNs381 R) : Tendsto (fun q : ℕ => 𝔟.matrixDef_181 g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.matrixDef_223 g (2 * R) z a - R * 𝔟.aux_sym_332))) :=
  tendsto_nhds_lem_160 fun _ hq => 𝔟.integral_lem_14 hg hz hq

theorem tendsto_nhds_lem_103 (z : M.F) : Tendsto (fun q : ℕ => 𝔟.matrixDef_181 g z q / q) atTop (𝓝 (𝔟.aux_sym_281 g z)) := by
  refine tendsto_nhds_limUnder (tendsto_nhds_exists_lem_18 fun ε hε => ?_)
  obtain ⟨n, hn⟩ := (((aux_sym_6440.tendsto_nhds_lem_256 z).comp tendsto_natCast_atTop_atTop).eventually
    (Metric.ball_mem_nhds z (by positivity : 0 < ε / (√𝔟.aux_sym_332 + 1)))).exists
  refine ⟨_, _, 𝔟.integral_tendsto_lem hg (R := n) (by simpa using aux_sym_6440.of_nnreal_lem_371 z n), fun q => ?_⟩
  refine (𝔟.dist_le_lem_122 hg z _ q).trans
    ((mul_le_mul_of_nonneg_left (Metric.mem_ball'.1 hn).le (Real.sqrt_nonneg _)).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

theorem integral_eq_lem_81 {z : M.F} {R : ℕ} (hz : z.AuxNs381 R) :
    𝔟.aux_sym_281 g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.matrixDef_223 g (2 * R) z a - R * 𝔟.aux_sym_332) :=
  tendsto_nhds_unique (𝔟.tendsto_nhds_lem_103 hg z) (𝔟.integral_tendsto_lem hg hz)

theorem dist_le_lem_35 (z z' : M.F) : |𝔟.aux_sym_281 g z - 𝔟.aux_sym_281 g z'| ≤ √𝔟.aux_sym_332 * dist z z' :=
  le_of_tendsto ((𝔟.tendsto_nhds_lem_103 hg z).sub (𝔟.tendsto_nhds_lem_103 hg z')).abs
    (.of_forall fun q => 𝔟.dist_le_lem_122 hg z z' q)

end AuxNs4727
end aux_sym_10033
end aux_sym_4249
