module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart30

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
namespace ConvexMeasureNs894
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

theorem convex_measure_le_lem_684 (s : OnePoint K) (z z' : M.F) (ξ val_fld_48 : ConvexMeasureNs1422 Λ M) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s z ξ - ConvexMeasureNs1422.convex_measure_le_lem_46 s z' val_fld_48 ≤ dist z z' * norm_integral_eq_of_measurable_lem ξ + norm_integral_eq_of_measurable_lem z' * dist ξ val_fld_48 := by
  linarith [ConvexMeasureNs1422.matrix_linear_le_lem_2242 ξ s z z', ConvexMeasureNs1422.convex_measure_le_lem_782 ξ val_fld_48 s z']

theorem tendsto_eq_lem_384 {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → ConvexMeasureNs1422 Λ M}
    {η : ConvexMeasureNs1422 Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => ConvexMeasureNs1422.convex_measure_le_lem_46 s (z i) (ξ i)) l (𝓝 (ConvexMeasureNs1422.convex_measure_le_lem_46 s y η)) := by
  have up : Tendsto (fun i => ConvexMeasureNs1422.convex_measure_le_lem_46 s y η + (dist (z i) y * norm_integral_eq_of_measurable_lem (ξ i) + norm_integral_eq_of_measurable_lem y * dist (ξ i) η)) l
      (𝓝 (ConvexMeasureNs1422.convex_measure_le_lem_46 s y η + (dist y y * norm_integral_eq_of_measurable_lem η + norm_integral_eq_of_measurable_lem y * dist η η))) := by
    unfold norm_integral_eq_of_measurable_lem
    exact (((hz.dist tendsto_const_nhds).mul (hξ.dist tendsto_const_nhds)).add
      ((hξ.dist tendsto_const_nhds).const_mul _)).const_add _
  have low : Tendsto (fun i => ConvexMeasureNs1422.convex_measure_le_lem_46 s y η - (dist y (z i) * norm_integral_eq_of_measurable_lem η + norm_integral_eq_of_measurable_lem (z i) * dist η (ξ i))) l
      (𝓝 (ConvexMeasureNs1422.convex_measure_le_lem_46 s y η - (dist y y * norm_integral_eq_of_measurable_lem η + norm_integral_eq_of_measurable_lem y * dist η η))) := by
    unfold norm_integral_eq_of_measurable_lem
    exact (((tendsto_const_nhds.dist hz).mul_const _).add
      ((hz.dist tendsto_const_nhds).mul (tendsto_const_nhds.dist hξ))).const_sub _
  simp only [dist_self, zero_mul, mul_zero, add_zero, sub_zero] at up low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low up
    (fun i => by linarith [convex_measure_le_lem_684 s y (z i) η (ξ i)]) fun i => by linarith [convex_measure_le_lem_684 s (z i) y (ξ i) η]

theorem tendsto_eq_lem_540 {α X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => tensorLiouvilleDef_126 (x i) (y i)) l (𝓝 (tensorLiouvilleDef_126 a b)) := by
  unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → ConvexMeasureNs1422 Λ M}

theorem convex_measure_prop_of_tendsto_lem_2 (H : ∀ n, ConvexMeasureNs1422.ConvexMeasureNs996 N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  have sum : Tendsto (fun m : ℕ × ℕ => ∑ v ∈ N, dist (z m.1 v) (z m.2 v)) atTop (𝓝 (∑ v ∈ N, dist (y v) (y v))) :=
    tendsto_finsetSum N fun v core_arithmetic_eq_lem_15176 =>
      ((hz v core_arithmetic_eq_lem_15176).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_fst)).dist
        ((hz v core_arithmetic_eq_lem_15176).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_snd))
  simp only [dist_self, Finset.sum_const_zero] at sum
  exact cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun m => (H m.1).integral_le_lem (H m.2)) sum)

theorem convex_measure_prop_of_tendsto_lem_10 (H : ∀ n, ConvexMeasureNs1422.ConvexMeasureNs996 N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : ConvexMeasureNs1422 Λ M} (hg : Tendsto h atTop (𝓝 g)) : ConvexMeasureNs1422.ConvexMeasureNs996 N y g := by
  have le : ∀ ξ : ConvexMeasureNs1422 Λ M, ξ.ConvexMeasureNs310 → ConvexMeasureNs1422.PolynomialRingsLemmasNs N y ξ ≤ tensorLiouvilleDef_126 ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto' ((tendsto_finsetSum N fun v core_arithmetic_eq_lem_15176 =>
      tendsto_eq_lem_384 v (hz v core_arithmetic_eq_lem_15176) tendsto_const_nhds).sub_const ξ.matrix_linear_le_lem_12) (tendsto_eq_lem_540 tendsto_const_nhds hg)
      fun n => (H n).le ξ hξ
  have dg : Tendsto (fun n => (h n).matrix_linear_le_lem_12) atTop (𝓝 (∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (y v) g - tensorLiouvilleDef_126 g g)) := by
    refine ((tendsto_finsetSum N fun v core_arithmetic_eq_lem_15176 => tendsto_eq_lem_384 v (hz v core_arithmetic_eq_lem_15176) hg).sub (tendsto_eq_lem_540 hg hg)).congr fun n => ?_
    have := (H n).eq
    rw [ConvexMeasureNs1422.PolynomialRingsLemmasNs] at this
    rw [convex_measure_eq_zero_lem_266]
    linarith
  have Dg : Tendsto (fun n => (h n).PolynomialRingsNs64) atTop (𝓝 (ENNReal.ofReal (∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (y v) g - tensorLiouvilleDef_126 g g))) :=
    (ENNReal.tendsto_ofReal dg).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have matrix_linear_eventually_lem_52 := (g.convex_measure_le_of_tendsto_lem_26 h hg).trans_eq Dg.liminf_eq
  have fin : g.ConvexMeasureNs310 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top matrix_linear_eventually_lem_52
  have matrix_linear_le_lem_882 : g.matrix_linear_le_lem_12 ≤ ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (y v) g - tensorLiouvilleDef_126 g g :=
    ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' dg fun n => ENNReal.toReal_nonneg) matrix_linear_eventually_lem_52
  refine ⟨fin, le, le_antisymm ((le g fin).trans_eq (convex_measure_eq_zero_lem_266 g)) ?_⟩
  rw [ConvexMeasureNs1422.PolynomialRingsLemmasNs, ← convex_measure_eq_zero_lem_266]
  linarith

omit [Infinite K] in
theorem convex_measure_lt_lem_304 (f : ℕ) (s : OnePoint K) : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
theorem tensor_liouville_eq_lem_944 (s : OnePoint K) : Λ.up 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
theorem inj_eq_lem_522 (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by simp [ConvexMeasureNs412.Q, pow_succ']

omit [Infinite K] in
theorem inj_eq_lem_326 (f : ℕ) : Function.Injective (Λ.matrix_linear_exists_of_poly_lem f) := Function.LeftInverse.injective (Λ.abs_eq_lem_736 f)

theorem abs_eq_lem_1376 (f : ℕ) (ξ : ConvexMeasureNs1422 Λ M) (s : OnePoint K) : (ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ).convex_measure_eq_lem_120 s = ξ.convex_measure_eq_lem_120 (Λ.up f s) := by
  induction f generalizing s with
  | zero => rw [tensor_liouville_eq_lem_944, Function.iterate_zero_apply]
  | succ f ih => rw [Function.iterate_succ_apply', ConvexMeasureNs1422.convex_measure_eq_lem_5028, ih, convex_measure_lt_lem_304 f]

theorem convex_measure_eq_lem_4510 (f : ℕ) (ξ η : ConvexMeasureNs1422 Λ M) (s : OnePoint K) (x : M.F) :
    tensorLiouvilleDef_126 (ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ) (ConvexMeasureNs1422.convexMeasureDef_12^[f] η) = tensorLiouvilleDef_126 ξ η ∧ (ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ).PolynomialRingsNs64 = Λ.Q f * ξ.PolynomialRingsNs64 ∧
      ConvexMeasureNs1422.convex_measure_le_lem_46 s (Λ.Q f • x) (ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ) = Λ.Q f * ConvexMeasureNs1422.convex_measure_le_lem_46 (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [ConvexMeasureNs412.Q, tensor_liouville_eq_lem_944]
  | succ f ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ConvexMeasureNs1422.convex_measure_eq_lem_4434 (ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ) (ConvexMeasureNs1422.convexMeasureDef_12^[f] η) s (Λ.Q f • x)
    obtain ⟨k₁, k₂, k₃⟩ := ih (Λ.up 1 s)
    simp only [Function.iterate_succ_apply', inj_eq_lem_522, mul_smul, convex_measure_lt_lem_304 f]
    rw [h₁, h₂, h₃, k₁, k₂, k₃]
    push_cast
    exact ⟨rfl, (mul_assoc ..).symm, (mul_assoc ..).symm⟩

variable [DecidableEq (OnePoint K)]

theorem convex_measure_eq_lem_722 {s : OnePoint K} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : ConvexMeasureNs1422 Λ M) :
    ConvexMeasureNs1422.PolynomialRingsLemmasNs (insert s N) y' ξ = ConvexMeasureNs1422.convex_measure_le_lem_46 s (y' s) ξ + ConvexMeasureNs1422.PolynomialRingsLemmasNs N y ξ := by
  rw [ConvexMeasureNs1422.PolynomialRingsLemmasNs, ConvexMeasureNs1422.PolynomialRingsLemmasNs, Finset.sum_insert hs, Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => congrArg (ConvexMeasureNs1422.convex_measure_le_lem_46 v · ξ) (e v core_arithmetic_eq_lem_15176),
    add_sub_assoc]

theorem convex_measure_eq_lem_5618 (f : ℕ) (N : Finset (OnePoint K)) (y : OnePoint K → M.F) (ξ : ConvexMeasureNs1422 Λ M) :
    ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.image (Λ.matrix_linear_exists_of_poly_lem f)) (fun v => Λ.Q f • y (Λ.up f v)) (ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ) = Λ.Q f * ConvexMeasureNs1422.PolynomialRingsLemmasNs N y ξ := by
  have con := fun s x => (convex_measure_eq_lem_4510 f ξ ξ s x).2.2
  simp only [ConvexMeasureNs1422.PolynomialRingsLemmasNs, ConvexMeasureNs1422.matrix_linear_le_lem_12, (convex_measure_eq_lem_4510 f ξ ξ OnePoint.infty 0).2.1, con, ENNReal.toReal_mul,
    ENNReal.coe_toReal, Finset.sum_image (inj_eq_lem_326 f).injOn, ConvexMeasureNs412.abs_eq_lem_736, mul_sub, Finset.mul_sum]

theorem convex_measure_prop_lem_366 (f : ℕ) {g : ConvexMeasureNs1422 Λ M}
    (H : ConvexMeasureNs1422.ConvexMeasureNs996 (N.image (Λ.matrix_linear_exists_of_poly_lem f)) (fun v => Λ.Q f • y (Λ.up f v)) (Λ.Q f • ConvexMeasureNs1422.convexMeasureDef_12^[f] g)) :
    ConvexMeasureNs1422.ConvexMeasureNs996 N y g := by
  have Q : (0 : ℝ) < Λ.Q f := Λ.core_arithmetic_le_lem_6550 f
  have spec := fun ξ η : ConvexMeasureNs1422 Λ M => convex_measure_eq_lem_4510 f ξ η OnePoint.infty 0
  have fin : ∀ ξ : ConvexMeasureNs1422 Λ M, (ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ).ConvexMeasureNs310 ↔ ξ.ConvexMeasureNs310 := fun ξ => by
    simp [ConvexMeasureNs1422.ConvexMeasureNs310, (spec ξ ξ).2.1, ENNReal.mul_eq_top, (Λ.core_arithmetic_le_lem_6550 f).ne']
  refine ⟨(fin g).1 ?_, fun ξ hξ => ?_, ?_⟩
  · simpa [← mul_smul, (Λ.core_arithmetic_le_lem_6550 f).ne'] using H.fin.smul (Λ.Q f)⁻¹
  · have := H.le _ ((fin ξ).2 hξ)
    rw [convex_measure_eq_lem_5618, convex_measure_eq_lem_5064, (spec ξ g).1] at this
    exact le_of_mul_le_mul_left this Q
  · have := H.eq
    rw [ConvexMeasureNs1422.sum_mem_lem_910, convex_measure_eq_lem_5618, ← convex_measure_eq_zero_lem_266, convex_measure_le_lem_1476, (spec g g).1, convex_measure_eq_zero_lem_266, mul_assoc] at this
    exact mul_left_cancel₀ Q.ne' (mul_left_cancel₀ Q.ne' this)

end ConvexMeasureNs894
end ConvexMeasureNs2026
end PlacedTensorLiouville
