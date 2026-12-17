module

public import Proofs.Topology.TendstoNhdsFilterMem3

@[expose] public section

open Filter Topology Set
namespace aux_sym_4249.AuxNs355.AuxNs2922
variable {X : Type*} [MetricSpace X]

section
variable [AuxNs355 X]

theorem aux_lem_10037 {K : Set X} (h : AuxNs2188 K) : AuxNs2188 (closure K) := by
  intro x hx y hy t ht
  obtain ⟨u, hu, h_step_54074⟩ := mem_closure_iff_seq_limit.1 hx
  obtain ⟨v, aux_sym_6589, hvy⟩ := mem_closure_iff_seq_limit.1 hy
  exact mem_closure_of_tendsto (tendsto_nhds_of_filter_lem_2 h_step_54074 hvy tendsto_const_nhds (fun _ => ht) ht)
    (Eventually.of_forall fun n => h _ (hu n) _ (aux_sym_6589 n) t ht)

theorem aux_lem_21583 {Y : Type*} [MetricSpace Y] [AuxNs355 Y] [Nonempty X] {f : X → Y}
    (hf : Isometry f) : AuxNs2133 (range f) where
  closed := hf.isClosedEmbedding.isClosed_range
  convex := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t ht
    exact ⟨aux_sym_3431 a b t, eq_of_dist_lem_13 hf.lipschitzWith (hf.dist_eq a b) ht⟩
  ne := range_nonempty f

theorem aux_lem_24302 {K : Set X} (h : AuxNs2133 K) : AuxNs355 K :=
  haveI := h.closed.completeSpace_coe
  { fld_1023 := fun x y => ⟨⟨mid x.1 y.1, h.convex _ x.2 _ y.2 _ aux_lem_11376⟩,
      fun z => dist_le_lem_113 x.1 y.1 z.1⟩ }

end

theorem of_tendsto_nhds_lem_5 {x y m : ℕ → X} {a b : X} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (hm : ∀ n, AuxNs744 (x n) (y n) (1 / 2) (m n)) : CauchySeq m := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  have key : ∀ n k, dist (m n) (m k) ^ 2 ≤ ((dist (x n) (y n) / 2 + dist (x n) (x k)) ^ 2
      + (dist (x n) (y n) / 2 + dist (y n) (y k)) ^ 2) / 2 - dist (x k) (y k) ^ 2 / 4 := by
    intro n k
    have aux_sym_4382 := dist_triangle (m n) (x n) (x k)
    have ty := dist_triangle (m n) (y n) (y k)
    rw [dist_comm (m n) (x n), (hm n).left aux_lem_11376] at aux_sym_4382
    rw [(hm n).right aux_lem_11376] at ty
    linarith [hm k (m n), pow_le_pow_left₀ dist_nonneg aux_sym_4382 2, pow_le_pow_left₀ dist_nonneg ty 2]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun p => (le_abs_self _).trans (Real.abs_le_sqrt (key p.1 p.2))) ?_
  have x1 := hx.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have aux_sym_2778 := hy.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have aux_sym_9368 := hx.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  have y2 := hy.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  convert (((((x1.dist aux_sym_2778).div_const 2).add (x1.dist aux_sym_9368)).pow 2).add
    ((((x1.dist aux_sym_2778).div_const 2).add (aux_sym_2778.dist y2)).pow 2) |>.div_const 2
    |>.sub (((aux_sym_9368.dist y2).pow 2).div_const 4)).sqrt using 2
  · rfl
  · rw [dist_self, dist_self]; ring_nf; simp

theorem of_dist_lem_16 [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m,
    ∀ z ∈ D, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) :
    AuxNs355 X := by
  refine { fld_1023 := fun x y => ?_ }
  obtain ⟨u, hu, h_step_54074⟩ := mem_closure_iff_seq_limit.1 (hD x)
  obtain ⟨v, aux_sym_6589, hvy⟩ := mem_closure_iff_seq_limit.1 (hD y)
  choose m hm using fun n => h _ (hu n) _ (aux_sym_6589 n)
  have aux_sym_3246 : ∀ n z, dist z (m n) ^ 2 ≤
      (dist z (u n) ^ 2 + dist z (v n) ^ 2) / 2 - dist (u n) (v n) ^ 2 / 4 := fun n =>
    hD.induction (hm n) (isClosed_le (by fun_prop) (by fun_prop))
  have aux_sym_2202 : ∀ n, AuxNs744 (u n) (v n) (1 / 2) (m n) := fun n z => by linarith [aux_sym_3246 n z]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (of_tendsto_nhds_lem_5 h_step_54074 hvy aux_sym_2202)
  exact ⟨c, fun z => le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hc).pow 2)
    ((((tendsto_const_nhds.dist h_step_54074).pow 2).add ((tendsto_const_nhds.dist hvy).pow 2)).div_const 2
      |>.sub (((h_step_54074.dist hvy).pow 2).div_const 4)) (aux_sym_3246 · z)⟩

theorem of_inner_prod_norm_lem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : AuxNs355 E where
  fld_1023 x y := ⟨(1 / 2 : ℝ) • (x + y), fun z => by
    have := parallelogram_law_with_norm ℝ (z - x) (z - y)
    rw [dist_comm x y]; simp only [dist_eq_norm]
    rw [← sub_sub_sub_cancel_left x y z,
      show z - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • ((z - x) + (z - y)) by module, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    linarith⟩

end aux_sym_4249.AuxNs355.AuxNs2922
