module

public import Proofs.CoreArithmetic.CoreArithmeticNs1706CoreArithmeticMemPart2

@[expose] public section

open Filter Topology Set
namespace PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs1706
variable {X : Type*} [MetricSpace X]

section
variable [CoreArithmeticNs176 X]

theorem core_arithmetic_eq_lem_7796 {K : Set X} (h : ConvexMeasureNs668 K) : ConvexMeasureNs668 (closure K) := by
  intro x hx y hy t ht
  obtain ⟨u, hu, h_step_hyp_61118⟩ := mem_closure_iff_seq_limit.1 hx
  obtain ⟨v, core_arithmetic_eq_lem_15176, hvy⟩ := mem_closure_iff_seq_limit.1 hy
  exact mem_closure_of_tendsto (tendsto_eq_lem_56 h_step_hyp_61118 hvy tendsto_const_nhds (fun _ => ht) ht)
    (Eventually.of_forall fun n => h _ (hu n) _ (core_arithmetic_eq_lem_15176 n) t ht)

theorem convex_measure_prop_lem_1142 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs176 Y] [Nonempty X] {f : X → Y}
    (hf : Isometry f) : ConvexMeasureNs650 (range f) where
  closed := hf.isClosedEmbedding.isClosed_range
  convex := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t ht
    exact ⟨polynomial_rings_eq_lem_2166 a b t, convex_measure_eq_lem_4986 hf.lipschitzWith (hf.dist_eq a b) ht⟩
  ne := range_nonempty f

theorem core_arithmetic_prop_lem_2834 {K : Set X} (h : ConvexMeasureNs650 K) : CoreArithmeticNs176 K :=
  haveI := h.closed.completeSpace_coe
  { prop_fld_756 := fun x y => ⟨⟨mid x.1 y.1, h.convex _ x.2 _ y.2 _ abelian_heights_iff_lem_62⟩,
      fun z => tendsto_le_lem_12 x.1 y.1 z.1⟩ }

end

theorem core_arithmetic_prop_of_tendsto_lem_8 {x y m : ℕ → X} {a b : X} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (hm : ∀ n, CoreArithmeticNs390 (x n) (y n) (1 / 2) (m n)) : CauchySeq m := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  have key : ∀ n k, dist (m n) (m k) ^ 2 ≤ ((dist (x n) (y n) / 2 + dist (x n) (x k)) ^ 2
      + (dist (x n) (y n) / 2 + dist (y n) (y k)) ^ 2) / 2 - dist (x k) (y k) ^ 2 / 4 := by
    intro n k
    have core_arithmetic_eq_lem_9912 := dist_triangle (m n) (x n) (x k)
    have ty := dist_triangle (m n) (y n) (y k)
    rw [dist_comm (m n) (x n), (hm n).left abelian_heights_iff_lem_62] at core_arithmetic_eq_lem_9912
    rw [(hm n).right abelian_heights_iff_lem_62] at ty
    linarith [hm k (m n), pow_le_pow_left₀ dist_nonneg core_arithmetic_eq_lem_9912 2, pow_le_pow_left₀ dist_nonneg ty 2]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun p => (le_abs_self _).trans (Real.abs_le_sqrt (key p.1 p.2))) ?_
  have x1 := hx.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have core_arithmetic_le_lem_1694 := hy.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have core_arithmetic_le_lem_5742 := hx.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  have y2 := hy.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  convert (((((x1.dist core_arithmetic_le_lem_1694).div_const 2).add (x1.dist core_arithmetic_le_lem_5742)).pow 2).add
    ((((x1.dist core_arithmetic_le_lem_1694).div_const 2).add (core_arithmetic_le_lem_1694.dist y2)).pow 2) |>.div_const 2
    |>.sub (((core_arithmetic_le_lem_5742.dist y2).pow 2).div_const 4)).sqrt using 2
  · rfl
  · rw [dist_self, dist_self]; ring_nf; simp

theorem convex_measure_prop_lem_1622 [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m,
    ∀ z ∈ D, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) :
    CoreArithmeticNs176 X := by
  refine { prop_fld_756 := fun x y => ?_ }
  obtain ⟨u, hu, h_step_hyp_61118⟩ := mem_closure_iff_seq_limit.1 (hD x)
  obtain ⟨v, core_arithmetic_eq_lem_15176, hvy⟩ := mem_closure_iff_seq_limit.1 (hD y)
  choose m hm using fun n => h _ (hu n) _ (core_arithmetic_eq_lem_15176 n)
  have core_arithmetic_eq_lem_7230 : ∀ n z, dist z (m n) ^ 2 ≤
      (dist z (u n) ^ 2 + dist z (v n) ^ 2) / 2 - dist (u n) (v n) ^ 2 / 4 := fun n =>
    hD.induction (hm n) (isClosed_le (by fun_prop) (by fun_prop))
  have matrix_linear_exists_lem_288 : ∀ n, CoreArithmeticNs390 (u n) (v n) (1 / 2) (m n) := fun n z => by linarith [core_arithmetic_eq_lem_7230 n z]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (core_arithmetic_prop_of_tendsto_lem_8 h_step_hyp_61118 hvy matrix_linear_exists_lem_288)
  exact ⟨c, fun z => le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hc).pow 2)
    ((((tendsto_const_nhds.dist h_step_hyp_61118).pow 2).add ((tendsto_const_nhds.dist hvy).pow 2)).div_const 2
      |>.sub (((h_step_hyp_61118.dist hvy).pow 2).div_const 4)) (core_arithmetic_eq_lem_7230 · z)⟩

theorem core_arithmetic_prop_lem_1936 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : CoreArithmeticNs176 E where
  prop_fld_756 x y := ⟨(1 / 2 : ℝ) • (x + y), fun z => by
    have := parallelogram_law_with_norm ℝ (z - x) (z - y)
    rw [dist_comm x y]; simp only [dist_eq_norm]
    rw [← sub_sub_sub_cancel_left x y z,
      show z - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • ((z - x) + (z - y)) by module, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    linarith⟩

end PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs1706
