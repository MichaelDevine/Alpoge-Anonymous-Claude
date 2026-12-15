import Proofs.WittSubspace.FlatExt

noncomputable section
namespace Arithmetic2.Flat.WittSubspaceNs1026
open MvPolynomial NumberField Arithmetic2.WittSubspaceNs70

variable {F : Type} [Field F] [NumberField F]

theorem witt_subspace_eq_of_mvpoly_poly_lem_76 {ι : Type} (w : ι → ℕ) (z : ι → 𝓞 F) (c : F) (i D : ℕ) {P : MvPolynomial ι ℤ}
    (hP : P.IsWeightedHomogeneous w D) :
    aeval (fun l => (z l : F) / c ^ (w l * i)) P = ((aeval z P : 𝓞 F) : F) / c ^ (D * i) := by
  have hc : ((aeval z P : 𝓞 F) : F) = aeval (fun l => (z l : F)) P := by
    have h := MvPolynomial.aeval_algebraMap_apply (R := ℤ) (B := F) z P
    simpa [Function.comp_def] using h.symm
  have h_eq_hyp_9734 : (fun l => (z l : F) / c ^ (w l * i)) = fun l => ((c ^ i)⁻¹) ^ w l * (z l : F) := by
    funext l
    rw [div_eq_inv_mul, inv_pow, ← pow_mul, mul_comm i]
  rw [hc, h_eq_hyp_9734]
  have key : aeval (fun l => ((c ^ i)⁻¹) ^ w l * (z l : F)) P = ((c ^ i)⁻¹) ^ D * aeval (fun l => (z l : F)) P := by
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hw : Finsupp.weight w d = D := hP (mem_support_iff.mp hd)
    rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
    simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
      Finsupp.sum, smul_eq_mul]
    simp only [mul_comm (w _) (d _)]
    ring
  rw [key, inv_pow, ← pow_mul, div_eq_inv_mul, mul_comm i D]

theorem log_height_ne_zero_lem_4 (x : 𝓞 F) : 0 ≤ logHeightFinrankDef_2 x :=
  Real.log_nonneg (le_max_left _ _)

theorem finrank_exp_le_lem_14 (x : 𝓞 F) : house (x : F) ≤ Real.exp (logHeightFinrankDef_2 x) := by
  unfold logHeightFinrankDef_2
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

theorem log_le_lem_598 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : logHeightFinrankDef_2 x ≤ Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem polynomial_rings_le_lem_316 (x y : 𝓞 F) : logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ Real.exp (logHeightFinrankDef_2 x + logHeightFinrankDef_2 y) := by
    rw [Real.exp_add]
    push_cast
    exact (house_mul_le _ _).trans (mul_le_mul (finrank_exp_le_lem_14 x) (finrank_exp_le_lem_14 y) (house_nonneg _)
      (Real.exp_pos _).le)
  have h1 : (1 : ℝ) ≤ Real.exp (logHeightFinrankDef_2 x + logHeightFinrankDef_2 y) := Real.one_le_exp (add_nonneg (log_height_ne_zero_lem_4 x) (log_height_ne_zero_lem_4 y))
  simpa using log_le_lem_598 h1 h

theorem inf_place_le_lem_24 (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem witt_subspace_le_of_inf_place_lem_12 {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem finrank_le_lem_320 {U x : 𝓞 F} {Y : ℝ} (hU : ∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) (h_le_hyp_6554 : U ≠ 0)
    (hY : 0 ≤ Y) (h : logHeightFinrankDef_2 (x * U) ≤ Y + logHeightFinrankDef_2 U) : logHeightFinrankDef_2 x ≤ Y + Real.log 3 := by
  have h_ne_zero_hyp_1588 : (U : F) ≠ 0 := by simpa using h_le_hyp_6554
  have h1 : 1 ≤ house (U : F) := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe U) h_ne_zero_hyp_1588
  have h_le_hyp_12830 : logHeightFinrankDef_2 U = Real.log (house (U : F)) := by unfold logHeightFinrankDef_2; rw [max_eq_right h1]
  have hxU : house ((x * U : 𝓞 F) : F) ≤ Real.exp Y * house (U : F) := by
    refine (finrank_exp_le_lem_14 _).trans ?_
    calc Real.exp (logHeightFinrankDef_2 (x * U)) ≤ Real.exp (Y + logHeightFinrankDef_2 U) := Real.exp_le_exp.mpr h
      _ = Real.exp Y * house (U : F) := by
        rw [Real.exp_add, h_le_hyp_12830, Real.exp_log (zero_lt_one.trans_le h1)]
  have core_arithmetic_eq_lem_15176 : ∀ v : InfinitePlace F, v (x : F) ≤ 3 * Real.exp Y := by
    intro v
    have hvU : 0 < v (U : F) := (AbsoluteValue.pos_iff _).mpr h_ne_zero_hyp_1588
    have hm : v (x : F) * v (U : F) ≤ 3 * Real.exp Y * v (U : F) := by
      calc v (x : F) * v (U : F) = v ((x * U : 𝓞 F) : F) := by push_cast; rw [map_mul]
        _ ≤ house ((x * U : 𝓞 F) : F) := inf_place_le_lem_24 v _
        _ ≤ Real.exp Y * house (U : F) := hxU
        _ ≤ Real.exp Y * (3 * v (U : F)) := mul_le_mul_of_nonneg_left (hU v) (Real.exp_pos _).le
        _ = 3 * Real.exp Y * v (U : F) := by ring
    exact le_of_mul_le_mul_right hm hvU
  have h3 : (1 : ℝ) ≤ 3 * Real.exp Y := by
    have := Real.one_le_exp hY
    linarith
  calc logHeightFinrankDef_2 x ≤ Real.log (3 * Real.exp Y) := log_le_lem_598 h3 (witt_subspace_le_of_inf_place_lem_12 core_arithmetic_eq_lem_15176)
    _ = Y + Real.log 3 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, add_comm]

theorem log_le_lem_426 {x y : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (hx : logHeightFinrankDef_2 x ≤ b) (hy : logHeightFinrankDef_2 y ≤ b) :
    logHeightFinrankDef_2 (x - y) ≤ Real.log 2 + b := by
  have h : house ((x - y : 𝓞 F) : F) ≤ 2 * Real.exp b := by
    have hs : house ((x - y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
      push_cast
      unfold house
      rw [map_sub]
      exact norm_sub_le _ _
    have h1 := (finrank_exp_le_lem_14 x).trans (Real.exp_le_exp.mpr hx)
    have h2 := (finrank_exp_le_lem_14 y).trans (Real.exp_le_exp.mpr hy)
    linarith
  have h1 : (1 : ℝ) ≤ 2 * Real.exp b := by have := Real.one_le_exp hb; linarith
  calc logHeightFinrankDef_2 (x - y) ≤ Real.log (2 * Real.exp b) := log_le_lem_598 h1 h
    _ = Real.log 2 + b := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]

theorem card_sum_le_lem_26 {α : Type} (s : Finset α) (x : α → 𝓞 F) {b : ℝ} (hb : 0 ≤ b) (h : ∀ a ∈ s, logHeightFinrankDef_2 (x a) ≤ b) :
    logHeightFinrankDef_2 (∑ a ∈ s, x a) ≤ Real.log (s.card + 1) + b := by
  have hs : house ((∑ a ∈ s, x a : 𝓞 F) : F) ≤ (s.card + 1) * Real.exp b := by
    push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    calc ∑ a ∈ s, house (x a : F) ≤ ∑ _a ∈ s, Real.exp b :=
          Finset.sum_le_sum fun a ha => (finrank_exp_le_lem_14 _).trans (Real.exp_le_exp.mpr (h a ha))
      _ = s.card * Real.exp b := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s.card + 1) * Real.exp b := by nlinarith [Real.exp_pos b]
  have h1 : (1 : ℝ) ≤ (s.card + 1) * Real.exp b := by
    have := Real.one_le_exp hb
    have : (1 : ℝ) ≤ s.card + 1 := by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]
    nlinarith
  calc logHeightFinrankDef_2 (∑ a ∈ s, x a) ≤ Real.log ((s.card + 1) * Real.exp b) := log_le_lem_598 h1 hs
    _ = Real.log (s.card + 1) + b := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]

theorem witt_subspace_eq_lem_2836 {Q : F} (a b : F) {x y T : ℕ} (h : x + y = T) :
    a / Q ^ x * (b / Q ^ y) = a * b / Q ^ T := by
  rw [div_mul_div_comm, ← pow_add, h]

end Arithmetic2.Flat.WittSubspaceNs1026
