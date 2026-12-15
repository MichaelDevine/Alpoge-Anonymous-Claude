module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumConvexMeasureLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs644
open MatrixLinearNs110
variable {A : MatrixLinearNs110} {σ : ConvexMeasureNs1342} {d : ConvexMeasureNs62 A} (R : (matrix_linear_ne_zero_lem_22 d σ).Real)
  {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (𝔘 : CoreArithmeticExtendNs4.TensorLiouvilleNs12 σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
  {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}

theorem tendsto_eq_of_log_lem (hl : MatrixLinearNs364 σ lam) {r' r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (h : ∀ J, A.ConvexMeasureReductionNs2 (y J) ∧ A.ConvexMeasureReductionNs2 (z J) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y J) (r' J) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (z J) (r J) ∧
      r' J ≤ c * lam J ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => d.logAbsSumDef_2 (y J) (z J) (r' J) (r J) (x J) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam y) ((norm_iff_lem R 𝔘).nu_2 (ξ • IsSubmoduleIffPred 𝔘 lam z)))) := by
  obtain ⟨l, tendsto_log_abs_le_lem, hU, hb⟩ := convex_measure_eq_of_tendsto_log_lem (d := d) R 𝔘 hl (c := c)
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2⟩) hx
  have convex_measure_eq_lem_7024 : R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U l) = (ξ • IsSubmoduleIffPred 𝔘 lam z).integrable_integral_eq_of_tendsto_lem := hU ▸ (norm_iff_lem R 𝔘).convex_measure_eq_lem_324 _
  have hz : A.TensorLiouvilleNs118 lam c z := convex_measure_prop_lem_1482 fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  refine (tendsto_sum_mem_lem_10 R 𝔘 hl tendsto_log_abs_le_lem (c := c) (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _
    (by rw [convex_measure_eq_lem_7024, hU]; exact (norm_iff_lem R 𝔘).convex_measure_eq_lem_2114 _) (convex_measure_eq_lem_7024 ▸ tendsto_log_abs_eq_lem_4 𝔘 hl hz hx)).congr fun J => ?_
  simp only [hb J _ ((h J).1.2 _), ConvexMeasureNs62.logAbsSumDef_2]

theorem card_sum_le_of_matrix_lem_2 {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.ConvexMeasureNs104 S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z)
    (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y r) (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.matrixDef_590 S₀ t (y.step i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.matrixDef_590 S₀ t (z.step i) -
        d.logPrimeSumDef_4 y z - 24 * coreArithmeticDef_2634 r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.matrixDef_590 S₀ t ((y ⊞₂ z).step i) := by
  have merge := d.IsInjProdExistsPred one_pos (Nat.one_le_cast.2 hr) polynomial_rings_eq_lem_7266 abelianHeightsDef_16 (convex_measure_iff_lem_166.2 hy) (convex_measure_iff_lem_166.2 hz)
    (fun U => d.matrixDef_590 S₀ t U + d.deg U) (by rw [d.convex_measure_eq_zero_lem_276 h₀, d.matrix_linear_eq_zero_lem_1686, add_zero]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι) (by positivity)
    fun _ _ => d.log_prime_le_of_sum_lem_2 h₀ ht
  have D : ∀ {w : A.M.F} {r : ℕ}, ConvexMeasureNs2026.ConvexMeasureNs836 w r → d.D w = -∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.deg (w.step i) :=
    fun hw => by rw [ConvexMeasureNs62.D, hw.sum_integral_mem_lem_10 _ d.matrix_linear_eq_zero_lem_1686 d.matrix_log_prime_eq_zero_lem]
  simp only [div_one, Nat.floor_natCast, one_mul, mul_one, Finset.sum_add_distrib] at merge
  rw [ConvexMeasureNs62.logPrimeSumDef_4, D hy, D hz, D (hy.convex_measure_eq_lem_6082 hz), coreArithmeticDef_2634, Nat.cast_add, ← two_mul]
  linarith

theorem convex_measure_le_lem_2612 (hl : MatrixLinearNs364 σ lam) (hc : 1 ≤ c) (hy : A.TensorLiouvilleNs118 lam c y) (hz : A.TensorLiouvilleNs118 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.logPrimeSumDef_4 (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ points_2 R) (h0 : R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n.pt.1 = 0) :
    (norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam y) n + (norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam z) n - κ ≤
      (norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam y ⊞₂ IsSubmoduleIffPred 𝔘 lam z) n := by
  obtain ⟨l, tendsto_log_abs_le_lem, hU⟩ := hn
  rw [hU] at h0
  have lim : ∀ {c : ℕ} {w : ℕ → A.M.F} {r : ℕ → ℕ}, (∀ J, r J = c * lam J) → A.TensorLiouvilleNs118 lam c w → Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), d.matrixDef_590 (l.S J) (l.t J) ((w J).step i)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam w) n)) := fun hr hw => by
    simpa only [h0, zero_mul, mul_zero, sub_zero] using tendsto_sum_mem_lem_6 R 𝔘 hl tendsto_log_abs_le_lem
      (fun J => ⟨(hw J).1, hr J ▸ (hw J).2, (hr J).le⟩) n (by rw [h0, Closed2.convex_measure_mem_lem_46 (R.mem l), hU])
  have err : Tendsto (fun J => 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine (ConvexMeasureNs1342.ConvexMeasureNs70.add l.rank (ConvexMeasureNs1342.ConvexMeasureNs70.sum_mem_lem_8 hl.le c)).tendsto_abs_eventually_lem (C := 96 * c) ?_
    filter_upwards [hl.matrix_linear_ne_zero_lem_18] with J matrix_eq_zero_lem_168
    have one : (1 : ℝ) ≤ (c * lam J : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos hc (Nat.pos_of_ne_zero matrix_eq_zero_lem_168))
    have m₀ : (0 : ℝ) ≤ l.m J := Nat.cast_nonneg _
    have log : 0 ≤ Real.log (2 * (c * lam J : ℕ)) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg (by positivity), coreArithmeticDef_2634, Nat.cast_add, ← one_mul (Real.log _)]
    gcongr <;> linarith
  have left := (((lim (fun _ => rfl) hy).add (lim (fun _ => rfl) hz)).sub_const κ).sub err
  rw [sub_zero] at left
  rw [← convex_measure_eq_lem_6310 𝔘 hl hy hz]
  refine le_of_tendsto_of_tendsto left (lim (r := fun J => c * lam J + c * lam J) (fun _ => (add_mul ..).symm)
    (hy.box hz)) ?_
  filter_upwards [h, hl.matrix_linear_ne_zero_lem_18, tendsto_log_abs_le_lem.convex_measure_eventually_lem_134, σ.tendsto_log_eventually_lem_2] with J hκ matrix_eq_zero_lem_168 top hu
  have pos : (0 : ℝ) < lam J := by positivity
  have step := card_sum_le_of_matrix_lem_2 (d := d) (l.word J) top (Nat.mul_pos hc (Nat.pos_of_ne_zero matrix_eq_zero_lem_168)) (hy J).1 (hz J).1
    (hy J).2 (hz J).2
  have e : 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J =
      24 * coreArithmeticDef_2634 (c * lam J) * (4 * Fintype.card (Fin (l.m J))) / (lam J * σ.u J) := by
    rw [coreArithmeticDef_2634, Fintype.card_fin, Nat.cast_mul]
    field_simp
    ring
  rw [e, ← mul_div_cancel_right₀ κ (mul_pos pos hu).ne', ← add_div, ← sub_div, ← sub_div]
  gcongr
  linarith

theorem convex_measure_le_lem_172 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) (hz : A.TensorLiouvilleNs118 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.logPrimeSumDef_4 (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (norm_iff_lem R 𝔘).B) (h0 : (norm_iff_lem R 𝔘).convex_measure_eq_lem_7024 n = 0) :
    (norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam y) n + (norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam z) n - κ ≤
      (norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam y ⊞₂ IsSubmoduleIffPred 𝔘 lam z) n := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 (abs_eq_zero_lem_294 R hn h0)
  have cont : ∀ w, Tendsto (fun i => (norm_iff_lem R 𝔘).b w (a i)) atTop (𝓝 ((norm_iff_lem R 𝔘).b w n)) := fun w => by
    have sum_ne_zero_of_abs_lem := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul (2 * norm_integral_eq_of_measurable_lem w)
    rw [mul_zero] at sum_ne_zero_of_abs_lem
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (norm_iff_lem R 𝔘).abs_le_lem_950 w (ha i).2 h0) sum_ne_zero_of_abs_lem)
  exact le_of_tendsto_of_tendsto' (((cont _).add (cont _)).sub_const κ) (cont _) fun i => convex_measure_le_lem_2612 R 𝔘 hl
    (Nat.le_add_left 1 c) (hy.core_arithmetic_le_lem_78 (Nat.le_add_right c 1)) (hz.core_arithmetic_le_lem_78 (Nat.le_add_right c 1)) h (ha i).1 (ha i).2

end ConvexMeasureNs644
end PlacedTensorLiouville
