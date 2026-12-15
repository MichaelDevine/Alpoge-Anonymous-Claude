module
public import Proofs.CoreArithmetic.ArtinGaloisNs1988CoreArithmeticExists

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.ArtinGaloisNs1988
open Dual Polynomial
open scoped NNReal

private theorem artin_galois_eq_lem_1242 {x r : ℝ≥0} {a b : ℤ} {i j : ℕ} (hx : x ≠ 0) (hr : r ≠ 0)
    (h : x ^ a * r ^ i = x ^ b * r ^ j) (hij : i < j) : r ^ (j - i) = x ^ (a - b) := by
  have hj : r ^ j = r ^ i * r ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij.le]
  rw [hj, mul_left_comm, mul_comm (x ^ a)] at h
  have h' := mul_left_cancel₀ (pow_ne_zero i hr) h
  rw [zpow_sub₀ hx, eq_div_iff (zpow_ne_zero b hx), mul_comm, h']

private theorem mvpoly_poly_sum_exists_lem (s : ArtinGaloisDefsNs6) (L : Subfield ArtinGaloisStruct462) (π : ArtinGaloisStruct462) (h_step_hyp_24042 : CombinatoricsGraphNs372 s s.v L π)
    (E : IntermediateField L ArtinGaloisStruct462) [FiniteDimensional L E] {y : ArtinGaloisStruct462} (hy : y ∈ E) (hy0 : y ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Module.finrank L E ∧ ∃ m : ℤ, s.v y ^ k = s.v π ^ m := by
  classical
  unfold CombinatoricsGraphNs372 at h_step_hyp_24042
  obtain ⟨-, nat_deg_lt_fld_2, -, zmodDef_48⟩ := h_step_hyp_24042
  have h_val_ne_zero_hyp_6 : s.v π ≠ 0 := (Valuation.ne_zero_iff _).2 nat_deg_lt_fld_2
  have hvy : s.v y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  let y' : E := ⟨y, hy⟩
  have hint : IsIntegral L y' := IsIntegral.of_finite L y'
  have hmonic : (minpoly L y').Monic := minpoly.monic hint
  have IsPolyCoeffNatDegLePred6 : (minpoly L y').natDegree ≤ Module.finrank L E := minpoly.natDegree_le y'
  set p := minpoly L y' with hp
  set D := p.natDegree with hD
  set a : ℕ → ArtinGaloisStruct462 := fun i => algebraMap L ArtinGaloisStruct462 (p.coeff i) * y ^ i with ha
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∑ i ∈ Finset.range (D + 1), a i = 0 := by
    have h0 : aeval y' p = 0 := minpoly.aeval L y'
    have h1 : aeval (E.val y') p = 0 := by rw [aeval_algHom_apply, h0, map_zero]
    rw [aeval_eq_sum_range] at h1
    simpa [a, Algebra.smul_def] using h1
  have hcoeff : ∀ i, p.coeff i ≠ 0 → ∃ m : ℤ, s.v (algebraMap L ArtinGaloisStruct462 (p.coeff i)) = s.v π ^ m := fun i hi =>
    zmodDef_48 _ (p.coeff i).2 (by simpa using hi)
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (D + 1)) (fun i => s.v (a i)) ⟨D, by simp⟩
  have hlead : p.coeff D = 1 := hmonic.coeff_natDegree
  have htop : s.v (a D) ≠ 0 := by simp [a, hlead, hy0]
  have hj0 : s.v (a j) ≠ 0 := fun h => htop (le_antisymm (h ▸ hmax D (by simp)) zero_le')
  obtain ⟨i, hi, hij, heq⟩ : ∃ i ∈ Finset.range (D + 1), i ≠ j ∧ s.v (a i) = s.v (a j) := by
    by_contra coeff_ne_zero_of_val_lem
    push_neg at coeff_ne_zero_of_val_lem
    have hlt : ∀ i ∈ Finset.range (D + 1) \ {j}, s.v (a i) < s.v (a j) := by
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      exact lt_of_le_of_ne (hmax i hi.1) (coeff_ne_zero_of_val_lem i hi.1 hi.2)
    have := Valuation.map_sum_eq_of_lt s.v hj hlt
    rw [witt_subspace_prop_of_mvpoly_poly_lem_138, map_zero] at this
    exact hj0 this.symm
  have hci : p.coeff i ≠ 0 := fun h => hj0 (by rw [← heq]; simp [a, h])
  have hcj : p.coeff j ≠ 0 := fun h => hj0 (by simp [a, h])
  obtain ⟨polynomial_rings_eq_lem, hmi⟩ := hcoeff i hci
  obtain ⟨matrix_linear_mem_of_norm_lem_8, h_le_hyp_3750⟩ := hcoeff j hcj
  have heq' : s.v π ^ polynomial_rings_eq_lem * s.v y ^ i = s.v π ^ matrix_linear_mem_of_norm_lem_8 * s.v y ^ j := by
    simpa [a, map_mul, map_pow, hmi, h_le_hyp_3750] using heq
  have zmodZmodDef_138 : i ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h_le_hyp_2832 : j ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨j - i, by omega, by omega, polynomial_rings_eq_lem - matrix_linear_mem_of_norm_lem_8, artin_galois_eq_lem_1242 h_val_ne_zero_hyp_6 hvy heq' h⟩
  · exact ⟨i - j, by omega, by omega, matrix_linear_mem_of_norm_lem_8 - polynomial_rings_eq_lem, artin_galois_eq_lem_1242 h_val_ne_zero_hyp_6 hvy heq'.symm h⟩

public theorem artin_galois_eq_lem_2100 : IsCoreArithmeticExistsPred162 := by
  intro s L π C h_step_hyp_24042
  classical
  let E := IntermediateField.adjoin L (C : Set ArtinGaloisStruct462)
  haveI : FiniteDimensional L E := IntermediateField.finiteDimensional_adjoin fun c _ =>
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).isIntegral).tower_top
  set N := (Module.finrank L E).factorial with h_step_hyp_57466
  have hN : N ≠ 0 := Nat.factorial_ne_zero _
  have h_exists_hyp_346 : ∀ y ∈ E, y ≠ 0 → ∃ m : ℤ, s.v y ^ N = s.v π ^ m := by
    intro y hy hy0
    obtain ⟨k, core_arithmetic_exists_lem_758, abs_exists_lem_270, m, hm⟩ := mvpoly_poly_sum_exists_lem s L π h_step_hyp_24042 E hy hy0
    obtain ⟨l, hl⟩ := Nat.dvd_factorial core_arithmetic_exists_lem_758 abs_exists_lem_270
    exact ⟨m * l, by rw [h_step_hyp_57466, hl, pow_mul, hm, zpow_mul, zpow_natCast]⟩
  unfold CombinatoricsGraphNs372 at h_step_hyp_24042
  obtain ⟨h_mem_hyp_882, nat_deg_lt_fld_2, h_step_hyp_15080, -⟩ := h_step_hyp_24042
  have h_val_ne_zero_hyp_6 : s.v π ≠ 0 := (Valuation.ne_zero_iff _).2 nat_deg_lt_fld_2
  let H : AddSubgroup ℤ :=
    { carrier := {m | ∃ y ∈ E, y ≠ 0 ∧ s.v y ^ N = s.v π ^ m}
      add_mem' := fun ⟨y, hy, hy0, h_step_hyp_56996⟩ ⟨z, hz, h_step_hyp_21172, h_norm_sum_le_hyp_2⟩ => ⟨y * z, mul_mem hy hz, mul_ne_zero hy0 h_step_hyp_21172,
        by rw [map_mul, mul_pow, h_step_hyp_56996, h_norm_sum_le_hyp_2, zpow_add₀ h_val_ne_zero_hyp_6]⟩
      zero_mem' := ⟨1, one_mem _, one_ne_zero, by simp⟩
      neg_mem' := fun ⟨y, hy, hy0, h_step_hyp_56996⟩ => ⟨y⁻¹, inv_mem hy, inv_ne_zero hy0,
        by rw [map_inv₀, inv_pow, h_step_hyp_56996, zpow_neg]⟩ }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic H
  have h_abs_hyp_8 : (N : ℤ) ∈ H := ⟨π, E.algebraMap_mem ⟨π, h_mem_hyp_882⟩, nat_deg_lt_fld_2, by rw [zpow_natCast]⟩
  have hdvd : ∀ m ∈ H, a ∣ m := by
    intro m hm
    rw [ha, AddSubgroup.mem_closure_singleton] at hm
    obtain ⟨n, rfl⟩ := hm
    exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hN (by exact_mod_cast zero_dvd_iff.1 (hdvd _ h_abs_hyp_8))
  obtain ⟨y₀, hy₀, h_step_hyp_30610, h_step_hyp_57638⟩ : ∃ y ∈ E, y ≠ 0 ∧ s.v y ^ N = s.v π ^ a := by
    have : a ∈ H := by rw [ha]; exact AddSubgroup.subset_closure rfl
    exact this
  obtain ⟨y₁, e, hy₁, h_step_hyp_9550, h_step_hyp_6160, he0, h_dvd_hyp_160⟩ : ∃ (y₁ : ArtinGaloisStruct462) (e : ℤ), y₁ ∈ E ∧ y₁ ≠ 0 ∧
      s.v y₁ ^ N = s.v π ^ e ∧ 0 < e ∧ ∀ m ∈ H, e ∣ m := by
    rcases lt_or_gt_of_ne ha0 with h | h
    · exact ⟨y₀⁻¹, -a, inv_mem hy₀, inv_ne_zero h_step_hyp_30610, by rw [map_inv₀, inv_pow, h_step_hyp_57638, zpow_neg], by omega,
        fun m hm => neg_dvd.2 (hdvd m hm)⟩
    · exact ⟨y₀, a, hy₀, h_step_hyp_30610, h_step_hyp_57638, h, hdvd⟩
  have h_lt_hyp_328 : s.v y₁ < 1 := by
    by_contra IsSumExistsPred28
    push_neg at IsSumExistsPred28
    have h1 : 1 ≤ s.v y₁ ^ N := one_le_pow₀ IsSumExistsPred28
    rw [h_step_hyp_6160, ← Int.toNat_of_nonneg he0.le, zpow_natCast] at h1
    exact absurd h1 (not_le.2 (pow_lt_one₀ zero_le' h_step_hyp_15080 (by omega)))
  refine ⟨E.toSubfield, y₁, fun c hc => E.algebraMap_mem ⟨c, hc⟩,
    fun c hc => IntermediateField.subset_adjoin L (C : Set ArtinGaloisStruct462) hc, ?_⟩
  unfold CombinatoricsGraphNs372
  refine ⟨hy₁, h_step_hyp_9550, h_lt_hyp_328, fun y hy hy0 => ?_⟩
  obtain ⟨m, hm⟩ := h_exists_hyp_346 y hy hy0
  obtain ⟨q, rfl⟩ := h_dvd_hyp_160 m ⟨y, hy, hy0, hm⟩
  refine ⟨q, (pow_left_inj₀ zero_le' zero_le' hN).1 ?_⟩
  rw [hm, zpow_mul, ← h_step_hyp_6160, ← zpow_natCast, ← zpow_natCast (s.v y₁ ^ q), ← zpow_mul, ← zpow_mul, mul_comm]

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.ArtinGaloisNs1988
