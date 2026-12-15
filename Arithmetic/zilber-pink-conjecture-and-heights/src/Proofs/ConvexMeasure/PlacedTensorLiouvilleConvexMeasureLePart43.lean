module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart61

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
  have h₁ := ConvexMeasureNs1422.matrix_linear_le_lem_2242 ξ s z z'
  have h₂ := ConvexMeasureNs1422.convex_measure_le_lem_782 ξ val_fld_48 s z'
  linarith

theorem tendsto_eq_lem_384 {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → ConvexMeasureNs1422 Λ M}
    {η : ConvexMeasureNs1422 Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => ConvexMeasureNs1422.convex_measure_le_lem_46 s (z i) (ξ i)) l (𝓝 (ConvexMeasureNs1422.convex_measure_le_lem_46 s y η)) := by
  have mvpoly_poly_tot_deg_le_lem_236 : Tendsto (fun i => dist (z i) y) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hz
  have h_step_hyp_11046 : Tendsto (fun i => dist (ξ i) η) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hξ
  have nz : Tendsto (fun i => norm_integral_eq_of_measurable_lem (z i)) l (𝓝 (norm_integral_eq_of_measurable_lem y)) := hz.dist tendsto_const_nhds
  have h_step_hyp_53830 : Tendsto (fun i => norm_integral_eq_of_measurable_lem (ξ i)) l (𝓝 (norm_integral_eq_of_measurable_lem η)) := hξ.dist tendsto_const_nhds
  have hb : Tendsto (fun i => dist (z i) y * (norm_integral_eq_of_measurable_lem (ξ i) + norm_integral_eq_of_measurable_lem η) + (norm_integral_eq_of_measurable_lem (z i) + norm_integral_eq_of_measurable_lem y) * dist (ξ i) η) l
      (𝓝 0) := by
    simpa using (mvpoly_poly_tot_deg_le_lem_236.mul (h_step_hyp_53830.add tendsto_const_nhds)).add ((nz.add tendsto_const_nhds).mul h_step_hyp_11046)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hb)
  have a := convex_measure_le_lem_684 s (z i) y (ξ i) η
  have b := convex_measure_le_lem_684 s y (z i) η (ξ i)
  rw [dist_comm y, dist_comm η] at b
  have := convex_measure_eq_zero_lem_728 (ξ i)
  have := convex_measure_eq_zero_lem_728 η
  have := convex_measure_eq_zero_lem_728 (z i)
  have := convex_measure_eq_zero_lem_728 y
  have := dist_nonneg (x := z i) (y := y)
  have := dist_nonneg (x := ξ i) (y := η)
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith

theorem tendsto_eq_lem_540 {α X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => tensorLiouvilleDef_126 (x i) (y i)) l (𝓝 (tensorLiouvilleDef_126 a b)) :=
      by
  unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → ConvexMeasureNs1422 Λ M}

theorem convex_measure_prop_of_tendsto_lem_2 (H : ∀ n, ConvexMeasureNs1422.ConvexMeasureNs996 N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  set F : ℕ → ℝ := fun n => ∑ v ∈ N, dist (z n v) (y v)
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa using tendsto_finsetSum N fun v core_arithmetic_eq_lem_15176 => tendsto_iff_dist_tendsto_zero.1 (hz v core_arithmetic_eq_lem_15176)
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hF.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨n₀, fun n hn => ?_⟩
  have hd : dist (h n) (h n₀) ≤ F n + F n₀ := by
    refine ((H n).integral_le_lem (H n₀)).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => (dist_triangle _ _ _).trans (by rw [dist_comm (y v)])
  linarith [hn₀ n hn, hn₀ n₀ le_rfl]

theorem convex_measure_prop_of_tendsto_lem_10 (H : ∀ n, ConvexMeasureNs1422.ConvexMeasureNs996 N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : ConvexMeasureNs1422 Λ M} (hg : Tendsto h atTop (𝓝 g)) : ConvexMeasureNs1422.ConvexMeasureNs996 N y g := by
  have hle : ∀ ξ : ConvexMeasureNs1422 Λ M, ξ.ConvexMeasureNs310 → ConvexMeasureNs1422.PolynomialRingsLemmasNs N y ξ ≤ tensorLiouvilleDef_126 ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto'
      ((tendsto_finsetSum N fun v core_arithmetic_eq_lem_15176 => tendsto_eq_lem_384 v (hz v core_arithmetic_eq_lem_15176) tendsto_const_nhds).sub_const ξ.matrix_linear_le_lem_12)
      (tendsto_eq_lem_540 tendsto_const_nhds hg) fun n => (H n).le ξ hξ
  set L := ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (y v) g - norm_integral_eq_of_measurable_lem g ^ 2
  have matrix_linear_eq_lem_5466 : Tendsto (fun n => (h n).matrix_linear_le_lem_12) atTop (𝓝 L) := by
    refine ((tendsto_finsetSum N fun v core_arithmetic_eq_lem_15176 => tendsto_eq_lem_384 v (hz v core_arithmetic_eq_lem_15176) hg).sub
      ((hg.dist tendsto_const_nhds).pow 2)).congr fun n => ?_
    have := (H n).eq
    unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs norm_integral_eq_of_measurable_lem at this
    linarith
  have hL : 0 ≤ L := ge_of_tendsto' matrix_linear_eq_lem_5466 fun n => ENNReal.toReal_nonneg
  have hD : Tendsto (fun n => (h n).PolynomialRingsNs64) atTop (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.tendsto_ofReal matrix_linear_eq_lem_5466).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have h_ideal_mem_hyp_64 : g.PolynomialRingsNs64 ≤ ENNReal.ofReal L := (ConvexMeasureNs1422.convex_measure_le_of_tendsto_lem_26 g h hg).trans_eq hD.liminf_eq
  have fin : g.ConvexMeasureNs310 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_ideal_mem_hyp_64
  have hgd : g.matrix_linear_le_lem_12 ≤ L := ENNReal.toReal_le_of_le_ofReal hL h_ideal_mem_hyp_64
  refine ⟨fin, hle, le_antisymm ((hle g fin).trans_eq (convex_measure_eq_zero_lem_266 g)) ?_⟩
  delta ConvexMeasureNs1422.PolynomialRingsLemmasNs
  linarith

omit [Infinite K] in
theorem convex_measure_lt_lem_304 (f : ℕ) (s : OnePoint K) : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
theorem tensor_liouville_eq_lem_944 (s : OnePoint K) : Λ.up 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
theorem inj_eq_lem_522 (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  unfold ConvexMeasureNs412.Q
  push_cast
  ring

omit [Infinite K] in
theorem inj_eq_lem_326 (f : ℕ) : Function.Injective (Λ.matrix_linear_exists_of_poly_lem f) := fun a b hab => by
  rw [← Λ.abs_eq_lem_736 f a, hab, Λ.abs_eq_lem_736]

theorem abs_eq_lem_1376 (f : ℕ) (ξ : ConvexMeasureNs1422 Λ M) (s : OnePoint K) : (ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ).convex_measure_eq_lem_120 s = ξ.convex_measure_eq_lem_120 (Λ.up f s) :=
  by
  induction f generalizing s with
  | zero => rw [Function.iterate_zero_apply, tensor_liouville_eq_lem_944]
  | succ f ih => rw [Function.iterate_succ_apply', ConvexMeasureNs1422.convex_measure_eq_lem_5028, ih, convex_measure_lt_lem_304 f s]

theorem convex_measure_eq_lem_4510 (f : ℕ) (ξ η : ConvexMeasureNs1422 Λ M) (s : OnePoint K) (x : M.F) :
    tensorLiouvilleDef_126 (ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ) (ConvexMeasureNs1422.convexMeasureDef_12^[f] η) = tensorLiouvilleDef_126 ξ η ∧ (ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ).PolynomialRingsNs64 = Λ.Q f * ξ.PolynomialRingsNs64 ∧
      ConvexMeasureNs1422.convex_measure_le_lem_46 s (Λ.Q f • x) (ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ) = Λ.Q f * ConvexMeasureNs1422.convex_measure_le_lem_46 (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [ConvexMeasureNs412.Q, tensor_liouville_eq_lem_944]
  | succ f ih =>
    obtain ⟨core_arithmetic_le_lem_4728, d1, c1⟩ := ih (Λ.up 1 s)
    obtain ⟨core_arithmetic_le_lem_2850, d2, c2⟩ := ConvexMeasureNs1422.convex_measure_eq_lem_4434 (ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ) (ConvexMeasureNs1422.convexMeasureDef_12^[f] η) s (Λ.Q f • x)
    simp only [Function.iterate_succ_apply']
    refine ⟨core_arithmetic_le_lem_2850.trans core_arithmetic_le_lem_4728, ?_, ?_⟩
    · rw [d2, d1, inj_eq_lem_522]
      push_cast
      ring
    · rw [inj_eq_lem_522, mul_smul, c2, c1, convex_measure_lt_lem_304 f s]
      push_cast
      ring

variable [DecidableEq (OnePoint K)]

theorem convex_measure_eq_lem_722 {s : OnePoint K} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : ConvexMeasureNs1422 Λ M) :
    ConvexMeasureNs1422.PolynomialRingsLemmasNs (insert s N) y' ξ = ConvexMeasureNs1422.convex_measure_le_lem_46 s (y' s) ξ + ConvexMeasureNs1422.PolynomialRingsLemmasNs N y ξ := by
  have : ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (y' v) ξ = ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (y v) ξ :=
    Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [e v core_arithmetic_eq_lem_15176]
  delta ConvexMeasureNs1422.PolynomialRingsLemmasNs
  rw [Finset.sum_insert hs, this]
  ring

theorem convex_measure_eq_lem_5618 (f : ℕ) (N : Finset (OnePoint K)) (y : OnePoint K → M.F) (ξ : ConvexMeasureNs1422 Λ M) :
    ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.image (Λ.matrix_linear_exists_of_poly_lem f)) (fun v => Λ.Q f • y (Λ.up f v)) (ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ) = Λ.Q f * ConvexMeasureNs1422.PolynomialRingsLemmasNs N y ξ :=
      by
  have hc : ∀ v, ConvexMeasureNs1422.convex_measure_le_lem_46 (Λ.matrix_linear_exists_of_poly_lem f v) (Λ.Q f • y (Λ.up f (Λ.matrix_linear_exists_of_poly_lem f v))) (ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ) =
      Λ.Q f * ConvexMeasureNs1422.convex_measure_le_lem_46 v (y v) ξ := fun v => by
    rw [(convex_measure_eq_lem_4510 f ξ ξ _ _).2.2, Λ.abs_eq_lem_736]
  have hd : (ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ).matrix_linear_le_lem_12 = Λ.Q f * ξ.matrix_linear_le_lem_12 := by
    show ((ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ).PolynomialRingsNs64).toReal = (Λ.Q f : ℝ) * ξ.PolynomialRingsNs64.toReal
    rw [(convex_measure_eq_lem_4510 f ξ ξ OnePoint.infty 0).2.1, ENNReal.toReal_mul, ENNReal.coe_toReal]
  delta ConvexMeasureNs1422.PolynomialRingsLemmasNs
  simp only [Finset.sum_image fun a _ b _ hab => inj_eq_lem_326 f hab, hc, hd, ← Finset.mul_sum]
  ring

theorem convex_measure_prop_lem_366 (f : ℕ) {g : ConvexMeasureNs1422 Λ M}
    (H : ConvexMeasureNs1422.ConvexMeasureNs996 (N.image (Λ.matrix_linear_exists_of_poly_lem f)) (fun v => Λ.Q f • y (Λ.up f v)) (Λ.Q f • ConvexMeasureNs1422.convexMeasureDef_12^[f] g)) :
    ConvexMeasureNs1422.ConvexMeasureNs996 N y g := by
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.core_arithmetic_le_lem_6550 f
  have h_eq_hyp_986 : ∀ ξ : ConvexMeasureNs1422 Λ M, (ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ).PolynomialRingsNs64 = Λ.Q f * ξ.PolynomialRingsNs64 :=
    fun ξ => (convex_measure_eq_lem_4510 f ξ ξ OnePoint.infty 0).2.1
  have h_step_hyp_16176 : ∀ ξ : ConvexMeasureNs1422 Λ M, norm_integral_eq_of_measurable_lem (ConvexMeasureNs1422.convexMeasureDef_12^[f] ξ) = norm_integral_eq_of_measurable_lem ξ := fun ξ => by
    have := (convex_measure_eq_lem_4510 f ξ ξ OnePoint.infty 0).1
    rw [convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266] at this
    exact (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 this
  have fin : g.ConvexMeasureNs310 := by
    intro htop
    have h1 : (Λ.Q f • ConvexMeasureNs1422.convexMeasureDef_12^[f] g).PolynomialRingsNs64 ≠ ∞ := H.fin
    simp [ConvexMeasureNs1422.sum_eq_lem_966, h_eq_hyp_986, htop, (Λ.core_arithmetic_le_lem_6550 f).ne'] at h1
  refine ⟨fin, fun ξ hξ => ?_, ?_⟩
  · have h1 := H.le _ (by show _ ≠ ∞; rw [h_eq_hyp_986]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hξ)
    rw [convex_measure_eq_lem_5618, convex_measure_eq_lem_5064, (convex_measure_eq_lem_4510 f ξ g OnePoint.infty 0).1] at h1
    exact le_of_mul_le_mul_left h1 hQ
  · have h1 := H.eq
    rw [ConvexMeasureNs1422.sum_mem_lem_910, convex_measure_eq_lem_5618, convex_measure_eq_lem_6884, h_step_hyp_16176] at h1
    have h2 : (Λ.Q f : ℝ) * (Λ.Q f * ConvexMeasureNs1422.PolynomialRingsLemmasNs N y g) = Λ.Q f * (Λ.Q f * norm_integral_eq_of_measurable_lem g ^ 2) := by
      rw [h1]
      ring
    exact mul_left_cancel₀ hQ.ne' (mul_left_cancel₀ hQ.ne' h2)

end ConvexMeasureNs894
end ConvexMeasureNs2026
end PlacedTensorLiouville
