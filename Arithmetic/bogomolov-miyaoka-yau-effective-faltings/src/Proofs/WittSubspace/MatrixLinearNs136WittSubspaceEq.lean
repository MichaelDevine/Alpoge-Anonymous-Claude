import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50
import Proofs.CombinatoricsGraph.MatrixLinearNs136SubmoduleNeFinrank
import Proofs.WittSubspace.MatrixLinearNs136LogCardSum
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

noncomputable section

namespace Arithmetic2.MatrixLinearNs136

open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs
open Fintype (card)

open MatrixLinearNs136 in
theorem witt_subspace_eq_lem_708 : IsPolynomialRingsEqPred1120 := by
  intro h_step_hyp_15192 G G' hGG' hLP h_step_hyp_12012 g ι F _ _ _ x hι hd hx
  have hG := hGG'.1
  have core_arithmetic_exists_lem_828 : 0 < finrank ℚ F := Module.finrank_pos
  have hg1 : 1 ≤ g := core_arithmetic_exists_lem_828.trans_le hd
  obtain ⟨s, hsG, u, hT, hSp, -, h_step_hyp_57186⟩ := h_step_hyp_12012 g ι F x hι hd hx
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, (∑ l, ht (x l)) / ((g : ℝ) + 1) = Λ := ⟨_, rfl⟩
  rw [hΛ] at h_step_hyp_57186
  obtain ⟨n, hn, hV0⟩ := submodule_ne_of_finrank_sum_lem u g hι
  obtain ⟨V, hV⟩ : ∃ V : ι → F, ∀ l, V l = ∑ a : Fin s, (n : F) ^ (a : ℕ) * u a l := ⟨_, fun _ => rfl⟩
  refine ⟨V, fun p hp hp0 => ?_, fun l => ?_, fun aI idealDef_142 => ?_⟩
  ·
    have h := fun a => hT a p hp hp0
    unfold derivDef_6 at h ⊢
    simp only [hV, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [show ∑ l, (n : F) ^ (a : ℕ) * u a l * aeval x (pderiv l p) =
        (n : F) ^ (a : ℕ) * ∑ l, u a l * aeval x (pderiv l p) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, h a, mul_zero]
  ·
    by_cases hc : ∃ a, u a l ≠ 0
    · exact Or.inl (by rw [hV]; exact hV0 l hc)
    · right
      rcases hSp 1 hg1 (fun _ => l) with hE | h_step_hyp_15964
      · have h1 : G g ≤ G^[1] g := by rw [Function.iterate_one]
        have h2 := Lift.le hGG' (hG.abelian_heights_le_lem_2 h1) (by norm_num)
        exact ((hLP (G g) F (x l)).2 hE).trans (by exact_mod_cast h2)
      · exfalso
        obtain ⟨a, ha⟩ := Function.ne_iff.1 (h_step_hyp_15964.ne_zero 0)
        exact hc ⟨a, by simpa using ha⟩
  obtain ⟨h_step_hyp_35734, normSumDef_16, h_step_hyp_14668, h_step_hyp_50090⟩ := h_step_hyp_15192 F
  have coeff_ne_zero_of_val_lem : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have h_le_hyp_6862 : 0 ≤ Λ := by
    rw [← hΛ]
    refine div_nonneg (Finset.sum_nonneg fun l _ => ?_) (by positivity)
    unfold ht
    positivity
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  set B : ℝ := ((s : ℝ) + 1) * ((g : ℝ) * s + 1) ^ s with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
    (one_le_pow₀ (by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]))
  have hnB : ∀ a : Fin s, (n : ℝ) ^ (a : ℕ) ≤ ((g : ℝ) * s + 1) ^ s := fun a => by
    have hn' : (n : ℝ) ≤ (g : ℝ) * s + 1 := by exact_mod_cast (by omega : n ≤ g * s + 1)
    calc (n : ℝ) ^ (a : ℕ) ≤ ((g : ℝ) * s + 1) ^ (a : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hn' _
      _ ≤ ((g : ℝ) * s + 1) ^ s := pow_le_pow_right₀ (by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s),
          (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) a.2.le
  have hinf : ∀ v : InfinitePlace F, Real.log (v (V (aI v) / x (aI v))) ≤ Real.log B + Λ := fun v => by
    refine log_le_of_exp_lem_34 (by positivity) hB1 h_le_hyp_6862 ?_
    have e : V (aI v) / x (aI v) = ∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v)) := by
      rw [hV, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    calc v (∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v)))
        ≤ ∑ a : Fin s, v ((n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v))) := v.1.sum_le _ _
      _ ≤ ∑ _a : Fin s, ((g : ℝ) * s + 1) ^ s * Real.exp Λ := Finset.sum_le_sum fun a _ => by
          rw [map_mul, map_pow, InfinitePlace.map_natCast]
          exact mul_le_mul (hnB a) (h_step_hyp_57186.1 v a (aI v)) (by positivity) (by positivity)
      _ = s * (((g : ℝ) * s + 1) ^ s * Real.exp Λ) := by simp
      _ ≤ B * Real.exp Λ := by
          rw [hB, mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  simp only [infPlaceFinPlaceDef_4]
  refine le_trans (add_le_add (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _))
    (sum_le_of_supp_lem_2 hD h_step_hyp_50090 fun w => ?_)) ?_
  ·
    obtain ⟨core_arithmetic_le_lem_1142, hwr, h_dvd_hyp_224, hlt⟩ := h_step_hyp_14668 w
    haveI := Fact.mk (h_step_hyp_35734 w).2
    have hwq : w (((h_step_hyp_35734 w : ℕ) : ℚ) : F) < 1 := by
      rw [hwr, padicNorm.padicNorm_p_of_prime]
      push_cast
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast (h_step_hyp_35734 w).2.one_lt)) core_arithmetic_le_lem_1142.ne'
    rw [Rat.cast_natCast] at hwq
    obtain ⟨ρ, h_le_hyp_2926, h_weighted_homog_hyp⟩ := h_step_hyp_57186.2 (h_step_hyp_35734 w)
    obtain ⟨c, hc1, norm_le_lem_26, hc3⟩ := h_weighted_homog_hyp w hwq (idealDef_142 w)
    have hN1 : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => w.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    have h_ne_zero_hyp_118 : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ ((h_step_hyp_35734 w : ℕ) : ℝ) ^ normSumDef_16 w := by exact_mod_cast h_dvd_hyp_224
    have log_height_abs_le_lem : ∀ a : Fin s, w ((n : F) ^ (a : ℕ)) ≤ 1 := fun a => by
      rw [map_pow]
      refine pow_le_one₀ (by positivity) ?_
      have := WittSubspaceNs44.core_arithmetic_le_of_prime_lem_36 hwr (x := (n : ℚ)) (by exact_mod_cast padicNorm.of_nat (p := (h_step_hyp_35734 w : ℕ)) n)
      rwa [Rat.cast_natCast] at this
    have h_le_hyp_10960 : ∀ a, w ((ρ a : ℚ) : F) ≤ ((h_step_hyp_35734 w : ℕ) : ℝ) ^ normSumDef_16 w := fun a => by
      rw [hwr]
      exact pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast h_le_hyp_2926 a) _
    have e : V (idealDef_142 w) / x (idealDef_142 w) = ∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (idealDef_142 w) / x (idealDef_142 w) - c * ρ a) +
        c * ∑ a : Fin s, (n : F) ^ (a : ℕ) * (ρ a : F) := by
      rw [hV, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hy : w (V (idealDef_142 w) / x (idealDef_142 w)) ≤ max 1 (w c * ((h_step_hyp_35734 w : ℕ) : ℝ) ^ normSumDef_16 w) := by
      rw [e]
      refine (w.add_le _ _).trans (max_le_max ?_ ?_)
      · refine WittSubspaceNs44.log_card_sum_le_lem_2 w _ _ zero_le_one fun a _ => ?_
        rw [map_mul]
        exact mul_le_one₀ (log_height_abs_le_lem a) (by positivity) (hc3 a)
      · rw [map_mul]
        refine mul_le_mul_of_nonneg_left (WittSubspaceNs44.log_card_sum_le_lem_2 w _ _ (by positivity) fun a _ => ?_) (by positivity)
        rw [map_mul]
        calc w ((n : F) ^ (a : ℕ)) * w ((ρ a : ℚ) : F) ≤ 1 * ((h_step_hyp_35734 w : ℕ) : ℝ) ^ normSumDef_16 w :=
              mul_le_mul (log_height_abs_le_lem a) (h_le_hyp_10960 a) (by positivity) zero_le_one
          _ = _ := one_mul _
    try beta_reduce
    rw [← Real.log_pow]
    exact artin_galois_prop_of_galois_matrix_lem _ (by positivity) hy (by positivity) hc1 hN1 h_ne_zero_hyp_118 fun hp =>
      hlt c (norm_le_lem_26 (by by_contra h'; exact hp ⟨(), h'⟩))
  ·
    have h_le_hyp_5800 : g * ((s + 1) * (g * s + 1) ^ s) ≤ G' g := by
      have s1 : s ≤ G^[1] g := by rw [Function.iterate_one]; exact hsG
      have g1 : g ≤ G^[1] g := hG.core_arithmetic_le_lem_262 1 g
      have subsetLogPrice : g * s ≤ G^[1 + 1] g := hG.tensor_liouville_le_lem_8 g1 s1
      have core_arithmetic_eq_lem_18438 : 1 ≤ G^[1 + 1] g := le_trans hg1 (hG.core_arithmetic_le_lem_262 _ g)
      have val_eq_of_mvpoly_poly_lem_16 : g * s + 1 ≤ G^[1 + 1 + 1] g := hG.log_le_lem_14 subsetLogPrice core_arithmetic_eq_lem_18438
      have s2 : s ≤ G^[1 + 1] g := hG.up s1 (by norm_num)
      have matrix_linear_eq_lem_1168 : s + 1 ≤ G^[1 + 1 + 1] g := hG.log_le_lem_14 s2 core_arithmetic_eq_lem_18438
      have witt_subspace_eq_lem_2272 : s ≤ G^[1 + 1 + 1] g := hG.up s1 (by norm_num)
      have tensorPower : (g * s + 1) ^ s ≤ G^[1 + 1 + 1 + 1] g := hG.artin_galois_le_of_nat_deg_lem val_eq_of_mvpoly_poly_lem_16 witt_subspace_eq_lem_2272
      have matrix_linear_eq_lem_262 : s + 1 ≤ G^[1 + 1 + 1 + 1] g := hG.up matrix_linear_eq_lem_1168 (by norm_num)
      have pr : (s + 1) * (g * s + 1) ^ s ≤ G^[1 + 1 + 1 + 1 + 1] g := hG.tensor_liouville_le_lem_8 matrix_linear_eq_lem_262 tensorPower
      have artin_galois_eq_lem_1364 : g ≤ G^[1 + 1 + 1 + 1 + 1] g := hG.core_arithmetic_le_lem_262 _ g
      exact Lift.le hGG' (hG.tensor_liouville_le_lem_8 artin_galois_eq_lem_1364 pr) (by norm_num)
    have hbound : (g : ℝ) * B ≤ G' g := by rw [hB]; exact_mod_cast h_le_hyp_5800
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log B + Λ) = finrank ℚ F * (Real.log B + Λ) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast InfinitePlace.sum_mult_eq
    have h_le_hyp_7794 : (finrank ℚ F : ℝ) * Λ = (∑ l, logHeight₁ (x l)) / ((g : ℝ) + 1) := by
      rw [← hΛ, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by unfold ht; field_simp
    have h_log_le_hyp_1030 : Real.log B ≤ B := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have matrix_linear_eq_lem_5466 : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hd
    have h_step_hyp_38314 : (finrank ℚ F : ℝ) * Real.log B ≤ g * B :=
      mul_le_mul matrix_linear_eq_lem_5466 h_log_le_hyp_1030 (Real.log_nonneg hB1) (Nat.cast_nonneg _)
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, mul_add, h_le_hyp_7794]
    linarith

end Arithmetic2.MatrixLinearNs136
