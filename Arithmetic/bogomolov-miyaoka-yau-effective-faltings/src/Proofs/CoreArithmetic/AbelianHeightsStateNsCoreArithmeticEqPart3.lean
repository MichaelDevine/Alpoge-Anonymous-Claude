import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



theorem core_arithmetic_eq_lem_12146 {K : Type} [Field K] (s r u ideal_norm_ideal_iff_lem submoduleDef_248 η : K) (m k : ℕ)
    (hu : u ≠ 0) (hr : r ≠ 0) (h_mem_hyp_4048 : ideal_norm_ideal_iff_lem ≠ 0) (hcz : submoduleDef_248 ≠ 0) (hη : η ≠ 0) :
    s ^ m / (r ^ m * η ^ k) =
      (u * s) ^ m * ((u * ideal_norm_ideal_iff_lem ^ k * r) ^ m)⁻¹ * ((ideal_norm_ideal_iff_lem / submoduleDef_248) ^ m * (η / submoduleDef_248 ^ m)⁻¹) ^ k := by
  rw [inv_div, div_pow, div_mul_div_comm, mul_comm (submoduleDef_248 ^ m) η,
    mul_div_mul_right _ _ (pow_ne_zero m hcz), div_pow, ← pow_mul]
  field_simp
  ring

theorem core_arithmetic_eq_lem_2350 : IsCoreArithmeticEqPred312 := by
  intro _ hU X _ n n' c s r k hc hP y
  obtain ⟨u, ⟨hs, -⟩, ⟨-, j, hj⟩⟩ := hP y
  obtain ⟨t, ht, hto, polynomial_rings_le_lem_1006⟩ := eventually_nhds_iff.mp (hc y)
  set v := u * c y ^ k * r j with core_arithmetic_eq_lem_15176
  let O : X.Opens := ⟨t ∩ {z | IsUnitAt z v} ∩ ⋂ i, {z | u * s i ∈ localRing z},
    (hto.inter ((hU X).1 v).2.1).inter (isOpen_iInter_of_finite fun i => ((hU X).1 _).1)⟩
  have abs_sum_le_lem_246 : v ≠ 0 := hj.1
  have hu0 : u ≠ 0 := by rintro rfl; simp [core_arithmetic_eq_lem_15176] at abs_sum_le_lem_246
  have hr0 : r j ≠ 0 := by rintro h; simp [core_arithmetic_eq_lem_15176, h] at abs_sum_le_lem_246
  have h_mem_hyp_4048 : c y ≠ 0 := by
    intro h; have := (ht y polynomial_rings_le_lem_1006).1; simp [h] at this
  refine ⟨O, j, ⟨⟨polynomial_rings_le_lem_1006, ?_⟩, ?_⟩, hr0, ?_⟩
  · simpa [core_arithmetic_eq_lem_15176, mul_assoc, mul_comm, mul_left_comm] using hj
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact hs
  · rintro z ⟨⟨hzt, witt_subspace_prop_lem_538⟩, hzs⟩ m η i hη
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hzs
    have hcz : c z ≠ 0 := by
      intro h; have := (ht z hzt).1; simp [h] at this
    have h_lt_hyp_1032 : η ≠ 0 := by rintro rfl; simp at hη; exact hη.1 rfl
    rw [core_arithmetic_eq_lem_12146 (s i) (r j) u (c y) (c z) η m k hu0 hr0 h_mem_hyp_4048 hcz h_lt_hyp_1032]
    refine mul_mem (mul_mem (pow_mem (hzs i) _) ?_)
      (pow_mem (mul_mem (pow_mem (ht z hzt).2.1 _) hη.2.2) _)
    rw [← inv_pow]
    exact pow_mem witt_subspace_prop_lem_538.2.2 _

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
