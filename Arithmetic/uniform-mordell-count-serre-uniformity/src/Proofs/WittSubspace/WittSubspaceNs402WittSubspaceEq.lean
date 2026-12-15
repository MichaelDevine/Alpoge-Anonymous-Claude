module
public import Proofs.PolynomialRings.WittSubspaceNs402DefsEuclidNcardExists
import Proofs.WittSubspace.WittSubspaceNs936WittSubspaceNe

public section

noncomputable section

namespace Corollaries.WittSubspaceNs402

open NumberField Height IsDedekindDomain Real AbcStatement Corollaries.ArtinGaloisNs490 WittSubspaceNs936

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private lemma witt_subspace_eq_lem_500 {M : ℕ} [NeZero M] {e : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a)
    {k : Fin M} (hk : e k ≠ e (k + 1)) :
    tensorLiouvilleDef_8 (e k) (e (k + 1)) (e (k + 2)) x = (abelianHeightsDef_388 e x k - abelianHeightsDef_388 e x (k + 2)) /
      (abelianHeightsDef_388 e x k - abelianHeightsDef_388 e x (k + 1)) := by
  have h0 := sub_ne_zero.mpr (hx k)
  have h1 := sub_ne_zero.mpr (hx (k + 1))
  have h2 := sub_ne_zero.mpr (hx (k + 2))
  have matrix_linear_le_lem_662 := sub_ne_zero.mpr hk
  simp only [abelianHeightsDef_388]
  rw [witt_subspace_eq_lem_1590 (hx k) (hx (k + 2)), witt_subspace_eq_lem_1590 (hx k) (hx (k + 1)), tensorLiouvilleDef_8]
  field_simp

theorem witt_subspace_eq_lem_1776 : PolynomialRingsStruct28 := by
  intro K _ _ M e e' x hM he hx
  have : NeZero M := ⟨by omega⟩
  set d : ℕ := Module.finrank ℚ K
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  set u := abelianHeightsDef_388 e x
  set P := ∏ᶠ v : FinitePlace K, core_arithmetic_eq_lem_1110 (IsPrimeSpectrumPropPred32 e e' x) (FinitePlace.maximalIdeal v)
  set S := ∏ᶠ v : FinitePlace K, core_arithmetic_eq_lem_1110 (IsPrimeSpectrumPropPred36 e e' x) (FinitePlace.maximalIdeal v)
  have hP1 : 1 ≤ P := one_le_finprod fun _ ↦ witt_subspace_le_of_prime_spectrum_lem_6 _ _
  have hS1 : 1 ≤ S := one_le_finprod fun _ ↦ witt_subspace_le_of_prime_spectrum_lem_6 _ _
  have hk := witt_subspace_ne_lem_10 (by omega) (M := M)
  have hu : u ≠ 0 := fun h ↦ inv_ne_zero (sub_ne_zero.mpr (hx 0)) (congrFun h 0)
  have hW : ∀ k, primeSpectrumDef_32 e x k ≠ 0 := fun k h ↦ by
    have h1 := congrFun h 1
    simp only [primeSpectrumDef_32, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply,
      sub_eq_zero, abelianHeightsDef_388, inv_inj, sub_right_inj] at h1
    exact (hk k).1 (he.1 h1)
  have hI0 : ∀ y : Fin 2 → K, ∀ v : InfinitePlace K, 0 ≤ ⨆ j, v (y j) :=
    fun y v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  have hinf : ∏ k, ∏ v : InfinitePlace K, (⨆ j, v (primeSpectrumDef_32 e x k j)) ^ v.mult ≤
      (2 ^ d * ∏ v : InfinitePlace K, (⨆ a, v (u a)) ^ v.mult) ^ M := by
    have h2 : (2 : ℝ) ^ d = ∏ v : InfinitePlace K, (2 : ℝ) ^ v.mult := by
      rw [Finset.prod_pow_eq_pow_sum, ← NumberField.totalWeight_eq_sum_mult,
        NumberField.totalWeight_eq_finrank]
    rw [Finset.prod_comm, h2, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun v _ ↦ Finset.prod_nonneg fun k _ ↦ pow_nonneg (hI0 _ v) _)
      fun v _ ↦ ?_
    rw [← mul_pow]
    refine (Finset.prod_le_prod₀ (fun k _ ↦ pow_nonneg (hI0 _ v) _) fun k _ ↦
      pow_le_pow_left₀ (hI0 _ v) (witt_subspace_le_of_inf_place_lem_38 e x v k) _).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfin : (∏ k, ∏ᶠ v : FinitePlace K, ⨆ j, v (primeSpectrumDef_32 e x k j)) * P ^ M ≤
      (∏ᶠ v : FinitePlace K, ⨆ a, v (u a)) ^ M * S ^ 3 := by
    have h_step_hyp_13802 : ∀ k, (fun v : FinitePlace K ↦ ⨆ j, v (primeSpectrumDef_32 e x k j)).HasFiniteMulSupport :=
      fun k ↦ fin_place_finite_lem_2 (hW k)
    have artin_galois_eq_lem_9628 := fin_place_finite_lem_2 hu
    have hsP := fin_place_ideal_finite_of_prime_spectrum_val_lem hx (IsPrimeSpectrumPropPred32 e e' x) fun Q ⟨hg, _, h⟩ ↦
      h.elim (fun hp ↦ ⟨0, by
        rw [Valuation.map_sub_eq_of_lt_left _ (by rw [(hg 0).1]; exact hp)]
        exact hp.ne'⟩) fun ⟨a, ha⟩ ↦ ⟨a, ha.ne⟩
    have hsS := fin_place_ideal_finite_of_prime_spectrum_val_lem hx (IsPrimeSpectrumPropPred36 e e' x) fun Q ⟨_, _, a, ha⟩ ↦
      ⟨a, by simp [ha]⟩
    have h_step_hyp_21570 : (fun v : FinitePlace K ↦ ∏ k, ⨆ j, v (primeSpectrumDef_32 e x k j)).HasFiniteMulSupport :=
      Function.HasFiniteMulSupport.prod h_step_hyp_13802 _
    have h_fin_place_finite_hyp_10 : (fun v : FinitePlace K ↦
        core_arithmetic_eq_lem_1110 (IsPrimeSpectrumPropPred32 e e' x) (FinitePlace.maximalIdeal v) ^ M).HasFiniteMulSupport :=
      hsP.pow M
    have h_step_hyp_39262 : (fun v : FinitePlace K ↦ (⨆ a, v (u a)) ^ M).HasFiniteMulSupport := artin_galois_eq_lem_9628.pow M
    have h_eq_hyp_452 : (fun v : FinitePlace K ↦
        core_arithmetic_eq_lem_1110 (IsPrimeSpectrumPropPred36 e e' x) (FinitePlace.maximalIdeal v) ^ 3).HasFiniteMulSupport :=
      hsS.pow 3
    rw [prod_finprod_comm _ _ fun k _ ↦ h_step_hyp_13802 k, finprod_pow hsP, finprod_pow artin_galois_eq_lem_9628, finprod_pow hsS,
      ← finprod_mul_distrib h_step_hyp_21570 h_fin_place_finite_hyp_10, ← finprod_mul_distrib h_step_hyp_39262 h_eq_hyp_452]
    refine finprod_le_finprod₀ (h_step_hyp_21570.mul h_fin_place_finite_hyp_10)
      (fun v ↦ mul_nonneg (Finset.prod_nonneg fun k _ ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
        (pow_nonneg (zero_le_one.trans (witt_subspace_le_of_prime_spectrum_lem_6 _ _)) _))
      (h_step_hyp_39262.mul h_eq_hyp_452) fun v ↦ ?_
    obtain ⟨Q, rfl⟩ : ∃ Q, v = FinitePlace.mk Q := ⟨_, (FinitePlace.mk_maximalIdeal v).symm⟩
    simpa only [FinitePlace.maximalIdeal_mk] using fin_place_prod_le_of_prime_spectrum_lem hM hx Q
  have key : (∏ k, mulHeight (primeSpectrumDef_32 e x k)) * P ^ M ≤ (2 ^ d * mulHeight u) ^ M * S ^ 3 := by
    rw [Finset.prod_congr rfl fun k _ ↦ NumberField.mulHeight_eq (hW k), Finset.prod_mul_distrib,
      NumberField.mulHeight_eq hu, mul_assoc]
    calc _ ≤ (2 ^ d * ∏ v : InfinitePlace K, (⨆ a, v (u a)) ^ v.mult) ^ M *
          ((∏ᶠ v : FinitePlace K, ⨆ a, v (u a)) ^ M * S ^ 3) :=
          mul_le_mul hinf hfin (mul_nonneg (Finset.prod_nonneg fun k _ ↦ finprod_nonneg
            fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _) (by positivity))
            (pow_nonneg (mul_nonneg (by positivity)
              (Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun _ ↦
                apply_nonneg _ _) _)) _)
      _ = _ := by ring
  have diff_on_diff_exists_lem_8 : ∑ k, logHeight (primeSpectrumDef_32 e x k) + M * log P ≤
      M * (d * log 2 + logHeight u) + 3 * log S := by
    have mvpoly_poly_tot_deg_le_lem_206 : 0 < ∏ k, mulHeight (primeSpectrumDef_32 e x k) :=
      Finset.prod_pos fun k _ ↦ mulHeight_pos _
    have h := Real.log_le_log (mul_pos mvpoly_poly_tot_deg_le_lem_206 (by positivity)) key
    rw [Real.log_mul mvpoly_poly_tot_deg_le_lem_206.ne' (by positivity), Real.log_prod
      fun k _ ↦ (mulHeight_pos _).ne', Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (mulHeight_pos _).ne', Real.log_pow] at h
    simpa [logHeight_eq_log_mulHeight] using h
  have h_eq_hyp_7622 : ∀ k, ht (tensorLiouvilleDef_8 (e k) (e (k + 1)) (e (k + 2)) x) = logHeight (primeSpectrumDef_32 e x k) / d :=
    fun k ↦ by rw [witt_subspace_eq_lem_500 hx (he.1.ne (hk k).1), ht, logHeight₁_div_eq_logHeight]; rfl
  have hex : matrixLinearDef_792 e e' x = logHeight u / d - log P / d := by
    rw [← prime_spectrum_fin_place_ideal_norm_eq_lem]
    rfl
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : IsValExistsPred58 e e' x = log S / d := by
    rw [← prime_spectrum_fin_place_ideal_norm_eq_lem]
    rfl
  have hsum : ∑ k, ht (tensorLiouvilleDef_8 (e k) (e (k + 1)) (e (k + 2)) x) ≤
      ∑ _k : Fin M, (matrixLinearDef_792 e e' x + 3 * IsValExistsPred58 e e' x / M + log 2) := by
    have prop_fld_1538 : (0 : ℝ) < M := by positivity
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [h_eq_hyp_7622, hex, polynomial_rings_eq_of_mvpoly_poly_lem_560]
    rw [← Finset.sum_div, div_le_iff₀ hd]
    have coreArithmeticDef_2274 : (M : ℝ) * (logHeight u / d - log P / d + 3 * (log S / d) / M + log 2) * d =
        M * (d * log 2 + logHeight u) + 3 * log S - M * log P := by
      field_simp
      ring
    linarith
  obtain ⟨k, -, hk'⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨k, k + 1, k + 2, (hk k).1, (hk k).2.1, (hk k).2.2, hk'⟩

end Corollaries.WittSubspaceNs402
