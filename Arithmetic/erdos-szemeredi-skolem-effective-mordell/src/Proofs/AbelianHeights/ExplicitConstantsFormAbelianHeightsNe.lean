module
public import Proofs.ArtinGalois.ExplicitConstantsFormArtinGaloisLe
public import Proofs.CoreArithmetic.SumProductSum614
public import Proofs.AbelianHeights.SumProductLogSumMem
public import Proofs.AbelianHeights.SumProductLogAbsSum
public import Proofs.AbelianHeights.SumProductAbelianHeightsLe
public import Proofs.WittSubspace.SumProductSubmoduleIff

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real NumberField IsDedekindDomain Module AbcStatement
open scoped Pointwise Classical

private theorem abelian_heights_ne_zero_lem_164 {y : WithZero (Multiplicative ℤ)} (hy : 0 < WithZero.log y) : 1 < y := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  rw [← WithZero.exp_log hy0]
  exact WithZero.one_lt_exp_iff.mpr hy

private theorem prime_spectrum_abs_ne_zero_lem_2 {K : Type} [Field K] [NumberField K] (x : K) :
    {q : HeightOneSpectrum (𝓞 K) | nat_deg_exists_lem q x ≠ 0}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 K) x).union
    (HeightOneSpectrum.Support.finite (𝓞 K) x⁻¹)).subset fun q hq => ?_
  simp only [Set.mem_ofPred_eq, nat_deg_exists_lem] at hq
  rcases lt_or_gt_of_ne hq with h | h
  · left
    exact abelian_heights_ne_zero_lem_164 (by omega)
  · right
    show 1 < q.valuation K x⁻¹
    apply abelian_heights_ne_zero_lem_164
    rw [map_inv₀, WithZero.log_inv]
    omega

private theorem abelian_heights_prop_lem_448 {K : Type} [Field K] [NumberField K] {κ κ' K₁ K₁' : ℝ} {R₀ : ℕ} (hκ : κ' ≤ κ)
    (hK : K₁ ≤ K₁') (hT : MatrixLinearNs86 K κ K₁ R₀) : MatrixLinearNs86 K κ' K₁' R₀ := by
  obtain ⟨T, wt, S, Δ, m, coeff_ne_zero_of_val_lem, hwt, hsum, polynomial_rings_eq_lem_148, h_eq_hyp_6070, hS⟩ := hT
  refine ⟨T, wt, S, Δ, m, coeff_ne_zero_of_val_lem, hwt, hsum, polynomial_rings_eq_lem_148, h_eq_hyp_6070, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hS q hq
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)), hκ.trans h3⟩

private theorem sum_le_lem_402 {a b c : ℕ} (h : a + b ≤ c) : 2 ^ a * b ≤ 2 ^ c :=
  (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) h)

theorem abelian_heights_exists_lem_66 : IsWittSubspaceEqPred1020 := by
  intro h_step_hyp_14236 MatrixLinearNs2798 core_arithmetic_eventually_lem_84 h_step_hyp_14178 h_step_hyp_46272 n u R₀ hu hR₀ K _ _ IsPolyCoeffNatDegLePred6 A B C N hA hB hC h_ne_zero_hyp_1368 val_fld_5594 hAN hBN h_det_le_hyp hN
    hAB hAC
  obtain ⟨s, hs⟩ : ∃ s, s = 70 * (n + 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ (16000 * s ^ 2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (n + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, h_step_hyp_53260⟩ : ∃ X, X = 3 * 10 ^ 8 * (n + 1) ^ 2 := ⟨_, rfl⟩
  rw [← h_step_hyp_53260] at hu
  have hX : X = 300000000 * m := by rw [h_step_hyp_53260, hm]; norm_num
  have hnm : n + 1 ≤ m := hm ▸ Nat.le_self_pow (by norm_num) _
  have det_eq_lem_132 : s ^ 2 = 4900 * m := by rw [hs, hm]; ring
  have IsConvexMeasureExistsPred82 : 2 ^ 2 ^ X ≤ u := Nat.lt_two_pow_self.le.trans hu
  have hY : 2 ^ X ≤ u := Nat.lt_two_pow_self.le.trans IsConvexMeasureExistsPred82
  have val_fld_1424 : 2000000000000 * m ≤ u :=
    (Nat.mul_le_mul_right m (by norm_num : 2000000000000 ≤ 2 ^ 41)).trans ((sum_le_lem_402 (by omega)).trans hY)
  have val_fld_2760 : 2 ^ (50 * s) * (120 * (n + 1)) ≤ u := (sum_le_lem_402 (by omega)).trans hY
  have val_fld_4034 : t ≤ u := by
    rw [ht]; exact (Nat.pow_le_pow_right (by norm_num) (by rw [det_eq_lem_132]; omega)).trans hY
  have val_fld_6084 : 2 ^ 2 ^ (200 * t ^ 3) ≤ u := by
    have h1 : 200 * t ^ 3 ≤ 2 ^ X := by
      rw [ht, ← pow_mul]
      calc 200 * 2 ^ (16000 * s ^ 2 * 3) ≤ 2 ^ 8 * 2 ^ (16000 * s ^ 2 * 3) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ (8 + 16000 * s ^ 2 * 3) := by rw [pow_add]
        _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) (by rw [det_eq_lem_132]; omega)
    exact (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h1)).trans hu
  have hst : s ≤ t := Nat.lt_two_pow_self.le.trans (ht ▸ Nat.pow_le_pow_right (by norm_num) (by rw [det_eq_lem_132]; omega))
  have h_step_hyp_58476 : 2 ^ (50 * s) ≤ t := ht ▸ Nat.pow_le_pow_right (by norm_num) (by rw [det_eq_lem_132]; omega)
  set η : ℝ := 1 / ((n : ℝ) + 1) with hη
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_lt_hyp_1032 : 0 < η := by positivity
  have h_le_hyp_6070 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
  have h_lt_hyp_96 : (s : ℝ) = 70 * ((n : ℝ) + 1) := by rw [hs]; push_cast; ring
  have hs0 : (0 : ℝ) < s := by rw [h_lt_hyp_96]; positivity
  have h_norm_le_hyp_128 : (t : ℝ) = 2 ^ (16000 * s ^ 2) := by rw [ht]; push_cast; ring
  have hε0 : 0 < η / 70 := by positivity
  have prop_fld_734 : η / 70 ≤ 1 := by linarith
  have h_lt_hyp_750 : 1 ≤ η / 70 * s := le_of_eq (by rw [h_lt_hyp_96, hη]; field_simp)
  have h_step_hyp_56530 : 1 ≤ η * s := by
    have : η * s = 70 := by rw [h_lt_hyp_96, hη]; field_simp
    linarith
  have h_le_hyp_5262 : (0 : ℝ) < 1 / 2 ^ (50 * s) := by positivity
  have h_step_hyp_44066 : (1 : ℝ) / 2 ^ (50 * s) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by rw [h_norm_le_hyp_128]; positivity
  have h_tendsto_hyp_2 : 1 ≤ η / 70 * t := by
    have : η / 70 * t = t / s := by rw [h_lt_hyp_96, hη]; field_simp
    rw [this, le_div_iff₀ hs0, one_mul]; exact_mod_cast hst
  have h_step_hyp_26230 : 1 ≤ 1 / 2 ^ (50 * s) * (t : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact_mod_cast h_step_hyp_58476
  have h_step_hyp_44174 : IsAbelianHeightsNePred8 (η / 70) (1 / 2 ^ (50 * s)) := h_step_hyp_14236 s (η / 70) prop_fld_734 h_lt_hyp_750
  have h_step_hyp_63164 : CoreArithmeticNs3818 (η / 70) (1 / (t : ℝ)) t := by rw [h_norm_le_hyp_128]; exact MatrixLinearNs2798 s (η / 70) prop_fld_734 h_lt_hyp_750
  have hU : (1 : ℝ) ≤ u := by exact_mod_cast (Nat.one_le_two_pow.trans hY)
  have h_step_hyp_62530 : 2 ^ (u + 2) ^ 3 ≤ N := (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans hN
  have h_le_hyp_4398 : (10 * R₀) ^ (10 * (n + 1)) ≤ N := (Nat.le_mul_of_pos_left _ (by positivity)).trans hN
  have h_log_le_hyp_1004 : ((u : ℝ) + 2) ^ 3 * Real.log 2 ≤ Real.log N := by
    have h := Real.log_le_log (by positivity) (show (2 : ℝ) ^ ((u + 2) ^ 3) ≤ N by exact_mod_cast h_step_hyp_62530)
    rw [Real.log_pow] at h; push_cast at h; exact h
  have h_log_le_hyp_1030 : 10 * ((n : ℝ) + 1) * Real.log (10 * R₀) ≤ Real.log N := by
    have h := Real.log_le_log (by positivity)
      (show (10 * (R₀ : ℝ)) ^ (10 * (n + 1)) ≤ N by exact_mod_cast h_le_hyp_4398)
    rw [Real.log_pow] at h; push_cast at h; exact h
  have h_log_eq_hyp_6 := Real.log_two_gt_d9
  have h_le_hyp_11564 : (0 : ℝ) ≤ ((u : ℝ) + 2) ^ 3 := by positivity
  have h_le_hyp_1738 : ((u : ℝ) + 2) ^ 3 / 2 ≤ Real.log N := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤ Real.log 2) h_le_hyp_11564
    linarith
  have h_log_le_hyp_1198 : (u : ℝ) / 2 ≤ Real.log N := by
    have h1 : (u : ℝ) + 2 ≤ ((u : ℝ) + 2) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hd : (finrank ℚ K : ℝ) ≤ u := by exact_mod_cast IsPolyCoeffNatDegLePred6
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have h_log_le_hyp_1022 : 0 ≤ Real.log (2 * (finrank ℚ K : ℝ) + 2) := Real.log_nonneg (by linarith)
  have h_log_le_hyp_836 : Real.log (2 * (finrank ℚ K : ℝ) + 2) ≤ 2 * u + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (finrank ℚ K : ℝ) + 2); linarith
  have h_step_hyp_46778 : 2000000000000 * ((n : ℝ) + 1) ^ 2 ≤ u := by
    have : ((2000000000000 * m : ℕ) : ℝ) ≤ u := by exact_mod_cast val_fld_1424
    rw [hm] at this; push_cast at this; exact this
  have h_finrank_le_hyp_42 : 10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N := by
    have hq : ((u : ℝ) + 1) * (2 * u + 1) ≤ 2 * ((u : ℝ) + 2) ^ 2 := by nlinarith
    have hM : 490000000000 * ((n : ℝ) + 1) ^ 2 ≤ ((u : ℝ) + 2) / 4 := by linarith
    calc 10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2)
        ≤ 10 ^ 8 * (s : ℝ) ^ 2 * ((u : ℝ) + 1) * (2 * u + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) h_log_le_hyp_836 h_log_le_hyp_1022 (by positivity)
      _ = 490000000000 * ((n : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * (2 * u + 1)) := by rw [h_lt_hyp_96]; ring
      _ ≤ ((u : ℝ) + 2) / 4 * (2 * ((u : ℝ) + 2) ^ 2) := mul_le_mul hM hq (by positivity) (by positivity)
      _ = ((u : ℝ) + 2) ^ 3 / 2 := by ring
      _ ≤ Real.log N := h_le_hyp_1738
  have hstart := core_arithmetic_eventually_lem_84 s η h_le_hyp_6070 h_step_hyp_56530 K A B C N hA hB hC h_ne_zero_hyp_1368 val_fld_5594 hAN hBN h_det_le_hyp h_finrank_le_hyp_42 hAB
  have hR : Real.log (10 * R₀) ≤ η * Real.log N / 10 := by
    rw [hη, one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]; linarith
  have h_le_hyp_3298 : 60 / (1 / 2 ^ (50 * s) * η) ≤ Real.log N := by
    have h_le_hyp_2664 : (2 : ℝ) ^ (50 * s) * (120 * ((n : ℝ) + 1)) ≤ u := by exact_mod_cast val_fld_2760
    have : 60 / (1 / (2 : ℝ) ^ (50 * s) * η) = (2 : ℝ) ^ (50 * s) * (120 * ((n : ℝ) + 1)) / 2 := by
      rw [hη]; field_simp; ring
    rw [this]; linarith
  obtain ⟨p, hp0, hp⟩ := Ring.not_isField_iff_exists_prime.mp (RingOfIntegers.not_isField K)
  let P : Finset (HeightOneSpectrum (𝓞 K)) :=
    insert ⟨p, hp, hp0⟩ ((A ∪ C).biUnion fun x => (prime_spectrum_abs_ne_zero_lem_2 x).toFinset)
  have hP : P.Nonempty := insert_nonempty _ _
  have h_step_hyp_15192 : ∀ q ∉ P, ∀ x ∈ A ∪ C, nat_deg_exists_lem q x = 0 := by
    intro q hq x hx
    by_contra h
    exact hq (mem_insert_of_mem (mem_biUnion.mpr ⟨x, hx, (Set.Finite.mem_toFinset _).mpr h⟩))
  obtain ⟨σ, h_step_hyp_26440, hσ⟩ := abelian_heights_eq_lem_794 core_arithmetic_le_lem_932 abelian_heights_eq_lem_348 count_2 η (1 / 2 ^ (50 * s)) R₀ K P A B C N (artin_galois_le_lem_16 K)
    h_lt_hyp_1032 h_le_hyp_6070 h_le_hyp_5262 h_step_hyp_44066 hR₀ hA hB hC h_ne_zero_hyp_1368 val_fld_5594 hAN hBN h_det_le_hyp hP h_step_hyp_15192 hR h_le_hyp_3298 hstart hAB hAC
  have matrix_linear_mem_lem_1702 := witt_subspace_eq_lem_98 (η / 70) (1 / 2 ^ (50 * s)) (1 / t) t (1 / 2 ^ 2 ^ (200 * t ^ 3)) R₀ K P A B C σ h_le_hyp_5262 h_step_hyp_44066 hR₀
    hB hC h_ne_zero_hyp_1368 val_fld_5594 h_step_hyp_15192 h_step_hyp_26440 hσ fun q hq => by
      obtain ⟨Δ, m', hΔ⟩ := h_step_hyp_14178 (η / 70) (1 / 2 ^ (50 * s)) (1 / t) t hε0 prop_fld_734 (by positivity) matrix_linear_exists_lem_1318 h_step_hyp_63164 R₀ K P
        A B C σ hB hC h_ne_zero_hyp_1368 val_fld_5594 hσ q hq
      exact ⟨Δ, m', hΔ, h_step_hyp_46272 t (η / 70) (1 / 2 ^ (50 * s)) h_tendsto_hyp_2 h_step_hyp_26230 h_step_hyp_44174 R₀ K P A B C σ hB hC val_fld_5594 hσ q hq Δ m' hΔ⟩
  refine abelian_heights_prop_lem_448 ?_ (by exact_mod_cast val_fld_4034) matrix_linear_mem_lem_1702
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast val_fld_6084)

end Corollaries.SumProduct.ExplicitConstantsForm
