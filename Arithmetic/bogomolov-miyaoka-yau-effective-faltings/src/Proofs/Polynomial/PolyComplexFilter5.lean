import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology Metric Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs5779.PolyComplexNs8

variable {k d : ℕ}

private lemma eval_sum_of_complex_lem_3 (u : AuxNs1909 k d) (T Y : ℂ) : (u.F T).eval Y =
    Y ^ k - T ^ (k + 1) + ∑ p : AuxStruct7 k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
  simp [AuxNs1909.F, eval_finsetSum]

private lemma norm_le_lem_119 (hk : 0 < k) (u : AuxNs1909 k d) (T Y : ℂ) (h : (u.F T).IsRoot Y) :
    ‖Y‖ ≤ max 1 (‖T‖ ^ (k + 1) + ∑ p : AuxStruct7 k, ‖u.1 p‖ * ‖T‖ ^ (p.1.1 : ℕ)) := by
  rcases le_or_gt ‖Y‖ 1 with hY | hY
  · exact le_max_of_le_left hY
  refine le_max_of_le_right ?_
  have aux_sym_5102 : Y ^ k = T ^ (k + 1) - ∑ p : AuxStruct7 k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
    have := h.eq_zero
    rw [eval_sum_of_complex_lem_3] at this
    linear_combination this
  have h1 : 1 ≤ ‖Y‖ ^ (k - 1) := one_le_pow₀ hY.le
  have hbound : ‖Y‖ ^ k ≤ (‖T‖ ^ (k + 1) + ∑ p : AuxStruct7 k, ‖u.1 p‖ * ‖T‖ ^ (p.1.1 : ℕ)) * ‖Y‖ ^ (k - 1) := by
    calc ‖Y‖ ^ k = ‖Y ^ k‖ := (norm_pow _ _).symm
      _ ≤ ‖T ^ (k + 1)‖ + ‖∑ p : AuxStruct7 k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ)‖ := by
        rw [aux_sym_5102]; exact norm_sub_le _ _
      _ ≤ ‖T‖ ^ (k + 1) + ∑ p : AuxStruct7 k, ‖u.1 p‖ * ‖T‖ ^ (p.1.1 : ℕ) * ‖Y‖ ^ (p.1.2 : ℕ) := by
        gcongr
        · rw [norm_pow]
        · refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp [norm_pow]
      _ ≤ ‖T‖ ^ (k + 1) * ‖Y‖ ^ (k - 1) + ∑ p : AuxStruct7 k, ‖u.1 p‖ * ‖T‖ ^ (p.1.1 : ℕ) * ‖Y‖ ^ (k - 1) := by
        gcongr with p
        · exact le_mul_of_one_le_right (by positivity) h1
        · exact hY.le
        · have := (p.1.2).isLt; omega
      _ = _ := by rw [add_mul, Finset.sum_mul]
  have hk' : ‖Y‖ ^ k = ‖Y‖ * ‖Y‖ ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hk'] at hbound
  exact le_of_mul_le_mul_right hbound (by positivity)

theorem complex_lem_341 (hk : 0 < k) :
    IsClosedMap fun z : {z : (AuxNs1909 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1 := by
  have hcont : Continuous fun z : (AuxNs1909 k d × ℂ) × ℂ => (z.1.1.F z.1.2).eval z.2 := by
    simp only [eval_sum_of_complex_lem_3]
    fun_prop
  have aux_sym_5944 : IsClosed {z : (AuxNs1909 k d × ℂ) × ℂ | (z.1.1.F z.1.2).IsRoot z.2} :=
    isClosed_eq hcont continuous_const
  have h_step_13798 := aux_sym_5944.isClosedEmbedding_subtypeVal
  refine IsProperMap.isClosedMap (isProperMap_iff_isCompact_preimage.2 ⟨by fun_prop, fun K hK => ?_⟩)
  have hbc : ContinuousOn (fun w : AuxNs1909 k d × ℂ =>
      max 1 (‖w.2‖ ^ (k + 1) + ∑ p : AuxStruct7 k, ‖w.1.1 p‖ * ‖w.2‖ ^ (p.1.1 : ℕ))) K := by
    fun_prop
  obtain ⟨B, hB⟩ := hK.bddAbove_image hbc
  refine (h_step_13798.isCompact_preimage (hK.prod (isCompact_closedBall (0 : ℂ) B))).of_isClosed_subset
    (hK.isClosed.preimage (by fun_prop)) ?_
  rintro ⟨⟨w, Y⟩, hY⟩ hw
  refine ⟨hw, ?_⟩
  simp only [mem_closedBall, dist_zero_right]
  exact (norm_le_lem_119 hk w.1 w.2 Y hY).trans (hB ⟨w, hw, rfl⟩)

end aux_sym_5167.aux_sym_7962.AuxNs5779.PolyComplexNs8
