import Proofs.WittSubspace.FPolynomialRingsNs1980
import Proofs.PolynomialRings.WittSubspaceNs70PolyPolynomialRingsPoly

noncomputable section
namespace Arithmetic2.F
open NumberField Module Arithmetic2.WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

theorem abs_le_lem_1850 (x : ℤ) : ∀ n : ℕ, artinGaloisDef (x ^ n) ≤ n * artinGaloisDef x
  | 0 => by simp [artinGaloisDef]
  | n + 1 => by
    rw [pow_succ]
    have h1 := log_abs_le_lem_66 (x ^ n) x
    have h2 := abs_le_lem_1850 x n
    push_cast
    linarith

theorem log_abs_le_lem_196 (n : ℤ) (hn : n ≠ 0) : artinGaloisDef n = Real.log |(n : ℝ)| := by
  unfold artinGaloisDef
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs hn

theorem core_arithmetic_ne_zero_lem_450 (r : ℕ) (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega

set_option maxHeartbeats 1000000 in
theorem core_arithmetic_eq_lem_21444 : IsWittSubspaceEqPred732 := by
  intro hL F _ _ r hr X R hB hh
  obtain ⟨hX, ha, hb, complexAnalyticDef_134, poly_prop_of_coeff_lem_4, matrix_det_ne_zero_of_lin_indep_lem_4, h_step_hyp_6804, gcd, sum_mem_of_ideal_lem_10, ⟨h_step_hyp_5964, h_step_hyp_39554, h_step_hyp_11880⟩, ⟨norm_le_lem_826, h_eq_hyp_4126, h_step_hyp_49480⟩, ⟨core_arithmetic_eq_lem_10570, core_arithmetic_eq_lem_23130, h_step_hyp_24044⟩,
    ⟨h_step_hyp_62448, h_step_hyp_42078, h_step_hyp_54298⟩, ⟨h_step_hyp_12538, h_step_hyp_39368, h_step_hyp_30132⟩, ideal_norm_ideal_le_fld_2, finrank_le_fld⟩ := hB
  obtain ⟨hna, hnb, hnc, hsa, finrank_le_lem_260, prop_fld_1538⟩ := R.hn
  have lmul : ∀ x y : 𝓞 F, logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y := fun x y => (hL F x y).1
  have core_arithmetic_eq_lem_22556 : ∀ x y : 𝓞 F, logHeightFinrankDef_2 (x + y) ≤ max (logHeightFinrankDef_2 x) (logHeightFinrankDef_2 y) + 1 := fun x y => (hL F x y).2.1
  have core_arithmetic_eq_lem_9904 : ∀ x : 𝓞 F, logHeightFinrankDef_2 (-x) = logHeightFinrankDef_2 x := fun x => (hL F x 0).2.2.1
  have h_step_hyp_32454 : ∀ x : 𝓞 F, 0 ≤ logHeightFinrankDef_2 x := fun x => (hL F x 0).2.2.2.1
  have artin_galois_dvd_of_ideal_norm_ideal_lem : ∀ x y : 𝓞 F, y ≠ 0 → logHeightFinrankDef_2 x ≤ logHeightFinrankDef_2 (x * y) + ((finrank ℚ F : ℝ) - 1) * logHeightFinrankDef_2 y :=
    fun x y hy => (hL F x y).2.2.2.2.1 hy
  have h_step_hyp_54748 : ∀ x : 𝓞 F, x ≠ 0 → logNorm x ≤ (finrank ℚ F : ℝ) * logHeightFinrankDef_2 x :=
    fun x hx => ((hL F x x).2.2.2.2.2.1 hx).2
  have lint : ∀ n : ℤ, logHeightFinrankDef_2 (n : 𝓞 F) = artinGaloisDef n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have lsub : ∀ x y : 𝓞 F, logHeightFinrankDef_2 (x - y) ≤ max (logHeightFinrankDef_2 x) (logHeightFinrankDef_2 y) + 1 := fun x y => by
    have := core_arithmetic_eq_lem_22556 x (-y)
    rw [core_arithmetic_eq_lem_9904 y, ← sub_eq_add_neg] at this
    exact this
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have val_fld_5668 : 1 ≤ discrLogAbsDef_6 F := discr_abs_le_lem_18 F
  have norm_le_lem_480 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hE : ((abelianHeightsDef_740 (finrank ℚ F) : ℕ) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    unfold abelianHeightsDef_740; push_cast; ring
  have hcF : ((wittSubspaceDef_370 (finrank ℚ F) r : ℕ) : ℝ) =
      100 * (((abelianHeightsDef_740 (finrank ℚ F) : ℕ) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    unfold wittSubspaceDef_370; push_cast; ring
  set L : ℝ := discrLogAbsDef_6 F with h_finrank_le_hyp_46
  set H : ℝ := AbcStatement.ht X with h_iff_hyp_86
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((abelianHeightsDef_740 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) * L := ⟨_, rfl⟩
  have core_arithmetic_exists_lem_828 : 0 ≤ (finrank ℚ F : ℝ) := by linarith
  have h_le_hyp_4022 : 0 ≤ L := by linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have h_le_hyp_5428 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have h_step_hyp_51420 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    calc (r : ℝ) = r * 1 := by ring
      _ ≤ r * r ^ 3 := mul_le_mul_of_nonneg_left h_le_hyp_5428 hr0
      _ = r ^ 4 := by ring
  have h_le_hyp_4638 : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have h_poly_hyp_102 : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have h1 : (1 : ℝ) ≤ ((finrank ℚ F : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    calc (finrank ℚ F : ℝ) + 1 = ((finrank ℚ F : ℝ) + 1) * 1 := by ring
      _ ≤ ((finrank ℚ F : ℝ) + 1) * ((finrank ℚ F : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ((finrank ℚ F : ℝ) + 1) ^ 3 := by ring
  have val_fld_2826 : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (abelianHeightsDef_740 (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have hQ : ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 = (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 + (r : ℝ) ^ 4 := by ring
  have h_le_hyp_13992 : 0 ≤ (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 := mul_nonneg core_arithmetic_exists_lem_828 h_le_hyp_4638
  have hrd : (r : ℝ) * (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) := mul_le_mul_of_nonneg_right h_step_hyp_51420 core_arithmetic_exists_lem_828
  have tof : ∀ c : ℝ, c ≤ (abelianHeightsDef_740 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 → c * L ≤ T := fun c hc => by
    rw [hT]; exact mul_le_mul_of_nonneg_right hc h_le_hyp_4022
  have h_step_hyp_60490 : 1 * L ≤ T := tof 1 (by linarith)
  have h_finrank_le_hyp_100 : (finrank ℚ F : ℝ) * L ≤ T := tof (finrank ℚ F : ℝ) (by linarith)
  have IsMatrixMatrixEqPred4 : (r : ℝ) * L ≤ T := tof r (by linarith)
  have h_finrank_le_hyp_12 : (r : ℝ) * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have h_le_hyp_3002 : (r : ℝ) ^ 4 * L ≤ T := tof _ (by linarith)
  have h_finrank_le_hyp_10 : (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have h_finrank_le_hyp_150 : (abelianHeightsDef_740 (finrank ℚ F) : ℝ) * L ≤ T := tof (abelianHeightsDef_740 (finrank ℚ F) : ℝ) (by linarith)
  have h_finrank_le_hyp_120 : (finrank ℚ F : ℝ) ≤ (finrank ℚ F : ℝ) * L := le_mul_of_one_le_right core_arithmetic_exists_lem_828 val_fld_5668
  have t1 : 1 ≤ T := by linarith
  have h_step_hyp_43554 : 3 * (finrank ℚ F : ℝ) + 1 ≤ 4 * T := by linarith
  have MatrixLinearNs2180 : 0 ≤ T := by linarith
  have h_le_hyp_11280 : 100 * T ≤ H := by
    have : 100 * T = ((wittSubspaceDef_370 (finrank ℚ F) r : ℕ) : ℝ) * L := by rw [hcF, hT]; ring
    linarith
  have H0 : 0 ≤ H := by linarith
  have h_finrank_le_hyp_58 : (finrank ℚ F : ℝ) * T ≤ (finrank ℚ F : ℝ) * H / 100 := by
    have := mul_le_mul_of_nonneg_left (show T ≤ H / 100 by linarith) core_arithmetic_exists_lem_828
    linarith [show (finrank ℚ F : ℝ) * (H / 100) = (finrank ℚ F : ℝ) * H / 100 by ring]
  have h_le_hyp_11054 : H ≤ (finrank ℚ F : ℝ) * H := le_mul_of_one_le_left H0 hd
  have h_le_hyp_4728 : T ≤ (finrank ℚ F : ℝ) * T := le_mul_of_one_le_left MatrixLinearNs2180 hd
  have core_arithmetic_eq_lem_3242 : 0 ≤ (finrank ℚ F : ℝ) - 1 := by linarith
  have h_le_hyp_14150 : 0 ≤ (finrank ℚ F : ℝ) * H := mul_nonneg core_arithmetic_exists_lem_828 H0
  have h_le_hyp_8216 : 0 ≤ (finrank ℚ F : ℝ) * T := mul_nonneg core_arithmetic_exists_lem_828 MatrixLinearNs2180
  have hla : logHeightFinrankDef_2 R.a ≤ H + 6 * T := by linarith
  have hlc : logHeightFinrankDef_2 R.c ≤ H + 6 * T := by linarith
  have hlb : logHeightFinrankDef_2 (R.c - R.a) ≤ H + 6 * T := by linarith
  have h_le_hyp_14788 : artinGaloisDef R.M₀ ≤ 2 * T := by rw [log_abs_le_lem_196 _ prop_fld_1538]; linarith
  have matrix_linear_mem_lem_62 : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (finrank ℚ F : ℝ) * L → artinGaloisDef (s ^ r) ≤ T := fun s hs h1 => by
    have h2 := abs_le_lem_1850 s r
    rw [log_abs_le_lem_196 _ hs] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 hr0
    linarith
  have h_step_hyp_6528 : artinGaloisDef (R.polynomialRingsDef_692 ^ r) ≤ T := matrix_linear_mem_lem_62 _ hsa h_step_hyp_62448
  have h_step_hyp_35134 : artinGaloisDef (R.artin_galois_le_lem_2234 ^ r) ≤ T := matrix_linear_mem_lem_62 _ finrank_le_lem_260 h_step_hyp_12538
  have suppCoeffSumDef_2 : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L → artinGaloisDef s ≤ T := fun s hs h1 => by
    rw [log_abs_le_lem_196 _ hs]; linarith
  have h_le_hyp_1298 : artinGaloisDef R.sum_le_lem_288 ≤ T := suppCoeffSumDef_2 _ hna h_step_hyp_5964
  have h_le_hyp_784 : artinGaloisDef R.nb ≤ T := suppCoeffSumDef_2 _ hnb norm_le_lem_826
  have h_le_hyp_1100 : artinGaloisDef R.core_arithmetic_le_lem_4224 ≤ T := suppCoeffSumDef_2 _ hnc core_arithmetic_eq_lem_10570
  have pm := log_abs_le_lem_66
  have h_le_hyp_6998 : artinGaloisDef R.M₁ ≤ 5 * T := by
    unfold PolynomialRingsNs1980.M₁
    have := pm (R.polynomialRingsDef_692 ^ r * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb) R.core_arithmetic_le_lem_4224
    have := pm (R.polynomialRingsDef_692 ^ r * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288) R.nb
    have := pm (R.polynomialRingsDef_692 ^ r * R.artin_galois_le_lem_2234 ^ r) R.sum_le_lem_288
    have := pm (R.polynomialRingsDef_692 ^ r) (R.artin_galois_le_lem_2234 ^ r)
    linarith
  have h_lt_hyp_1418 : artinGaloisDef R.μ ≤ 7 * T := by
    unfold PolynomialRingsNs1980.μ; have := pm R.M₀ R.M₁; linarith
  have submoduleDef_248 : ∀ n : ℤ, n ≠ 0 → (n : 𝓞 F) ≠ 0 := fun n hn => Int.cast_ne_zero.mpr hn
  have matrix_linear_eq_lem_13958 : (R.sum_le_lem_288 : 𝓞 F) * R.a = R.U * R.a₂ := R.matrix_linear_eq_lem_13958
  have artin_galois_le_lem_2990 : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.artin_galois_le_lem_2990
  have mvpoly_poly_eq_lem_1066 : (R.core_arithmetic_le_lem_4224 : 𝓞 F) * R.c = R.W * R.c₂ := R.mvpoly_poly_eq_lem_1066
  have core_arithmetic_le_lem_5014 : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.core_arithmetic_le_lem_5014
  have hc0 : R.c ≠ 0 := R.hc
  have hU : R.U ≠ 0 := fun h0 => mul_ne_zero (submoduleDef_248 _ hna) ha (by rw [matrix_linear_eq_lem_13958, h0, zero_mul])
  have hV : R.V ≠ 0 := fun h0 => mul_ne_zero (submoduleDef_248 _ hnb) hb (by rw [artin_galois_le_lem_2990, h0, zero_mul])
  have hW : R.W ≠ 0 := fun h0 => mul_ne_zero (submoduleDef_248 _ hnc) hc0 (by rw [mvpoly_poly_eq_lem_1066, h0, zero_mul])
  have h_eq_hyp_106 : logHeightFinrankDef_2 R.U ≤ H + 7 * T := by
    have : logHeightFinrankDef_2 R.U ≤ logHeightFinrankDef_2 R.a + (r : ℝ) ^ 4 * L := h_step_hyp_39554 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have h_step_hyp_14250 : logHeightFinrankDef_2 R.V ≤ H + 7 * T := by
    have : logHeightFinrankDef_2 R.V ≤ logHeightFinrankDef_2 (R.c - R.a) + (r : ℝ) ^ 4 * L := h_eq_hyp_4126 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have ideal_mem_lem_64 : logHeightFinrankDef_2 R.W ≤ H + 7 * T := by
    have : logHeightFinrankDef_2 R.W ≤ logHeightFinrankDef_2 R.c + (r : ℝ) ^ 4 * L := core_arithmetic_eq_lem_23130 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have h_step_hyp_22052 : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → logHeightFinrankDef_2 (∏ j, u j ^ k j) ≤ logHeightFinrankDef_2 y + (r : ℝ) ^ 4 * L) →
      logHeightFinrankDef_2 y ≤ H + 6 * T → logHeightFinrankDef_2 (∏ j, u j ^ (ex r j - 1)) ≤ H + 7 * T := fun u y hs hy => by
    have := hs (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    linarith
  have IsSubmoduleAbsExistsPred58 : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → logHeightFinrankDef_2 (∏ j, u j ^ k j) ≤ logHeightFinrankDef_2 y + (r : ℝ) ^ 4 * L) →
      logHeightFinrankDef_2 y ≤ H + 6 * T → ∀ j, logHeightFinrankDef_2 (u j) ≤ H + 7 * T := fun u y hs hy j => by
    have h1 := hs (fun i => if i = j then 1 else 0) (fun i => by
      split_ifs with hij
      · subst hij; exact core_arithmetic_ne_zero_lem_450 r hr i
      · exact Nat.zero_le _)
    have h2 : (∏ i, u i ^ (if i = j then 1 else 0)) = u j := by
      rw [Finset.prod_eq_single j (fun i _ hij => by simp [hij]) (fun hj => absurd (Finset.mem_univ j) hj)]
      simp
    rw [h2] at h1
    linarith
  have h_step_hyp_39792 : logHeightFinrankDef_2 (R.a * R.ζ ^ r) ≤ H + 7 * T := by
    have h1 : logNorm R.a / (finrank ℚ F : ℝ) ≤ logHeightFinrankDef_2 R.a := by
      rw [div_le_iff₀ (by linarith)]; have := h_step_hyp_54748 R.a ha; linarith
    linarith
  have h_step_hyp_45512 : logHeightFinrankDef_2 ((R.c - R.a) * R.ξ ^ r) ≤ H + 7 * T := by
    have h1 : logNorm (R.c - R.a) / (finrank ℚ F : ℝ) ≤ logHeightFinrankDef_2 (R.c - R.a) := by
      rw [div_le_iff₀ (by linarith)]; have := h_step_hyp_54748 _ hb; linarith
    linarith
  have polynomial_rings_mem_of_val_lem_4 : ∀ s : ℝ, 0 ≤ s → (H + s) / r ≤ H / r + s / 2 := fun s hs => by
    rw [add_div]
    have : s / r ≤ s / 2 := div_le_div_of_nonneg_left hs (by norm_num) norm_le_lem_480
    linarith
  have h_step_hyp_41880 : logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.polynomial_rings_exists_lem_10) ≤ H / r + 4 * T := by
    show logHeightFinrankDef_2 R.α ≤ _
    have h1 : logHeightFinrankDef_2 R.a / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hla hr0
    have := polynomial_rings_mem_of_val_lem_4 (6 * T) (by linarith)
    linarith
  have h_step_hyp_30870 : logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.artinGaloisDef_44) ≤ H / r + 4 * T := by
    show logHeightFinrankDef_2 R.β ≤ _
    have h1 : logHeightFinrankDef_2 (R.c - R.a) / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hlb hr0
    have := polynomial_rings_mem_of_val_lem_4 (6 * T) (by linarith)
    linarith
  have matrix_eq_zero_lem_126 : logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.absDef_20) ≤ H + 18 * T := by
    have e : mvpolyPolyDef_268 R ArtinGaloisFramesNs.absDef_20 = ((R.μ * (R.artin_galois_le_lem_2234 ^ r * R.nb * R.core_arithmetic_le_lem_4224 * R.sum_le_lem_288) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      show (R.μ : 𝓞 F) * R.U * R.a₁ = _
      unfold PolynomialRingsNs1980.a₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.nb * R.core_arithmetic_le_lem_4224)) * matrix_linear_eq_lem_13958
    rw [e]
    have h1 := lmul ((R.μ * (R.artin_galois_le_lem_2234 ^ r * R.nb * R.core_arithmetic_le_lem_4224 * R.sum_le_lem_288) : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.artin_galois_le_lem_2234 ^ r * R.nb * R.core_arithmetic_le_lem_4224 * R.sum_le_lem_288)
    have := pm (R.artin_galois_le_lem_2234 ^ r * R.nb * R.core_arithmetic_le_lem_4224) R.sum_le_lem_288
    have := pm (R.artin_galois_le_lem_2234 ^ r * R.nb) R.core_arithmetic_le_lem_4224
    have := pm (R.artin_galois_le_lem_2234 ^ r) R.nb
    linarith
  have core_arithmetic_mem_lem_308 : logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.matrix_linear_eq_lem_4104) ≤ H + 18 * T := by
    have e : mvpolyPolyDef_268 R ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 = ((R.μ * (R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224 * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      show (R.μ : 𝓞 F) * R.V * R.b₁ = _
      unfold PolynomialRingsNs1980.b₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.polynomialRingsDef_692 : 𝓞 F) ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224)) * artin_galois_le_lem_2990
    rw [e]
    have h1 := lmul ((R.μ * (R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224 * R.nb) : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224 * R.nb)
    have := pm (R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224) R.nb
    have := pm (R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288) R.core_arithmetic_le_lem_4224
    have := pm (R.polynomialRingsDef_692 ^ r) R.sum_le_lem_288
    linarith
  have h_step_hyp_42456 : ∀ y : 𝓞 F, logHeightFinrankDef_2 y ≤ H + 6 * T → logHeightFinrankDef_2 ((R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y) ≤ H + 18 * T := fun y hy => by
    have e : (R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y = ((R.μ * R.M₁ : ℤ) : 𝓞 F) * y := by push_cast; ring
    rw [e]
    have h1 := lmul ((R.μ * R.M₁ : ℤ) : 𝓞 F) y
    rw [lint] at h1
    have := pm R.μ R.M₁
    linarith
  have abelianHeightsDef_64 : logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.a) ≤ H + 18 * T := h_step_hyp_42456 _ hla
  have h_le_hyp_10052 : logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.b) ≤ H + 18 * T := h_step_hyp_42456 _ hlb
  have h_step_hyp_906 : logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.c) ≤ H + 18 * T := h_step_hyp_42456 _ hlc
  have lm : logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.m) ≤ 14 * T := by
    show logHeightFinrankDef_2 ((R.μ : 𝓞 F) ^ 2) ≤ _
    rw [pow_two]
    have := lmul (R.μ : 𝓞 F) (R.μ : 𝓞 F)
    rw [lint] at this
    linarith
  have matrix_linear_eq_lem_1078 : logHeightFinrankDef_2 (R.ζ ^ r * R.a₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ζ ^ r * R.a₂ * R.U = (R.sum_le_lem_288 : 𝓞 F) * (R.a * R.ζ ^ r) := by
      linear_combination (-(R.ζ ^ r)) * matrix_linear_eq_lem_13958
    have h1 := artin_galois_dvd_of_ideal_norm_ideal_lem (R.ζ ^ r * R.a₂) R.U hU
    rw [e] at h1
    have h2 := lmul (R.sum_le_lem_288 : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left h_eq_hyp_106 core_arithmetic_eq_lem_3242
    linarith
  have artinGaloisDef_500 : logHeightFinrankDef_2 (R.ξ ^ r * R.b₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ξ ^ r * R.b₂ * R.V = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      linear_combination (-(R.ξ ^ r)) * artin_galois_le_lem_2990
    have h1 := artin_galois_dvd_of_ideal_norm_ideal_lem (R.ξ ^ r * R.b₂) R.V hV
    rw [e] at h1
    have h2 := lmul (R.nb : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left h_step_hyp_14250 core_arithmetic_eq_lem_3242
    linarith
  have h_le_hyp_5356 : logHeightFinrankDef_2 R.c₂ ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₂ * R.W = (R.core_arithmetic_le_lem_4224 : 𝓞 F) * R.c := by linear_combination (-1 : 𝓞 F) * mvpoly_poly_eq_lem_1066
    have h1 := artin_galois_dvd_of_ideal_norm_ideal_lem R.c₂ R.W hW
    rw [e] at h1
    have h2 := lmul (R.core_arithmetic_le_lem_4224 : 𝓞 F) R.c
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left ideal_mem_lem_64 core_arithmetic_eq_lem_3242
    linarith
  have matrix_linear_exists_of_zmod_lem : logHeightFinrankDef_2 R.a₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.a₁ = ((R.artin_galois_le_lem_2234 ^ r * R.nb * R.core_arithmetic_le_lem_4224 : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) := by
      unfold PolynomialRingsNs1980.a₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.artin_galois_le_lem_2234 ^ r * R.nb * R.core_arithmetic_le_lem_4224 : ℤ) : 𝓞 F) (R.ζ ^ r * R.a₂)
    rw [lint] at h1
    have := pm (R.artin_galois_le_lem_2234 ^ r * R.nb) R.core_arithmetic_le_lem_4224
    have := pm (R.artin_galois_le_lem_2234 ^ r) R.nb
    linarith
  have lb1 : logHeightFinrankDef_2 R.b₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.b₁ = ((R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224 : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) := by
      unfold PolynomialRingsNs1980.b₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224 : ℤ) : 𝓞 F) (R.ξ ^ r * R.b₂)
    rw [lint] at h1
    have := pm (R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288) R.core_arithmetic_le_lem_4224
    have := pm (R.polynomialRingsDef_692 ^ r) R.sum_le_lem_288
    linarith
  have sum_eq_lem_1140 : logHeightFinrankDef_2 R.c₁ ≤ (finrank ℚ F : ℝ) * H + 12 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₁ = ((R.polynomialRingsDef_692 ^ r * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb : ℤ) : 𝓞 F) * R.c₂ := by
      unfold PolynomialRingsNs1980.c₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.polynomialRingsDef_692 ^ r * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb : ℤ) : 𝓞 F) R.c₂
    rw [lint] at h1
    have := pm (R.polynomialRingsDef_692 ^ r * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288) R.nb
    have := pm (R.polynomialRingsDef_692 ^ r * R.artin_galois_le_lem_2234 ^ r) R.sum_le_lem_288
    have := pm (R.polynomialRingsDef_692 ^ r) (R.artin_galois_le_lem_2234 ^ r)
    linarith
  have h_le_hyp_6384 : logHeightFinrankDef_2 R.s₀ ≤ (finrank ℚ F : ℝ) * H + 7 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := mul_le_mul_of_nonneg_left hlc core_arithmetic_exists_lem_828
    linarith only [finrank_le_fld, h1, h_finrank_le_hyp_150, h_le_hyp_4728]
  have core_arithmetic_ne_zero_lem_778 : logHeightFinrankDef_2 R.t₀ ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) := by linear_combination core_arithmetic_le_lem_5014
    have h1 := artin_galois_dvd_of_ideal_norm_ideal_lem R.t₀ R.c hc0
    rw [e] at h1
    have h2 := core_arithmetic_eq_lem_22556 (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [lint, core_arithmetic_eq_lem_9904] at h2
    have h3 := lmul R.s₀ R.a
    have h4 : max (artinGaloisDef R.M₀) (logHeightFinrankDef_2 (R.s₀ * R.a)) ≤ artinGaloisDef R.M₀ + logHeightFinrankDef_2 (R.s₀ * R.a) :=
      max_le (by linarith [h_step_hyp_32454 (R.s₀ * R.a)]) (by linarith [log_le_lem_1324 R.M₀])
    have h5 := mul_le_mul_of_nonneg_left hlc core_arithmetic_eq_lem_3242
    linarith
  have matrix_linear_eq_zero_lem_982 : logHeightFinrankDef_2 (R.s₀ + R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 17 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := core_arithmetic_eq_lem_22556 R.s₀ R.t₀
    have h2 : max (logHeightFinrankDef_2 R.s₀) (logHeightFinrankDef_2 R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) core_arithmetic_ne_zero_lem_778
    linarith
  have h_step_hyp_36554 : logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.IsSuppAbsLePred) ≤ 3 * H + 21 * T := by
    show logHeightFinrankDef_2 R.φ ≤ _
    unfold PolynomialRingsNs1980.φ
    have h1 := h_step_hyp_22052 R.matrixLinearDef_96 R.a h_step_hyp_39554 hla
    have h2 := h_step_hyp_22052 R.ub (R.c - R.a) h_eq_hyp_4126 hlb
    have h3 := h_step_hyp_22052 R.IsSubmoduleAbsExistsPred82 R.c core_arithmetic_eq_lem_23130 hlc
    have := lmul ((∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1))) (∏ j, R.IsSubmoduleAbsExistsPred82 j ^ (ex r j - 1))
    have := lmul (∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
    linarith
  have h_step_hyp_11422 : logHeightFinrankDef_2 (mvpolyPolyDef_268 R (ArtinGaloisFramesNs.q 0)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := by
    show logHeightFinrankDef_2 (R.t₀ * R.b₁ * R.c₁) ≤ _
    have := lmul (R.t₀ * R.b₁) R.c₁
    have := lmul R.t₀ R.b₁
    linarith
  have h_step_hyp_63346 : logHeightFinrankDef_2 (mvpolyPolyDef_268 R (ArtinGaloisFramesNs.q 1)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show logHeightFinrankDef_2 ((R.s₀ + R.t₀) * R.a₁ * R.c₁) ≤ _
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.c₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    linarith
  have h_step_hyp_62346 : logHeightFinrankDef_2 (mvpolyPolyDef_268 R (ArtinGaloisFramesNs.q 2)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show logHeightFinrankDef_2 (R.t₀ * R.b₁ * R.a₁ - (R.s₀ + R.t₀) * R.a₁ * R.b₁) ≤ _
    have h1 := lsub (R.t₀ * R.b₁ * R.a₁) ((R.s₀ + R.t₀) * R.a₁ * R.b₁)
    have := lmul (R.t₀ * R.b₁) R.a₁
    have := lmul R.t₀ R.b₁
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.b₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    have h2 : max (logHeightFinrankDef_2 (R.t₀ * R.b₁ * R.a₁)) (logHeightFinrankDef_2 ((R.s₀ + R.t₀) * R.a₁ * R.b₁)) ≤
        4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) (by linarith)
    linarith
  have h_eq_hyp_5040 := IsSubmoduleAbsExistsPred58 R.matrixLinearDef_96 R.a h_step_hyp_39554 hla
  have lub := IsSubmoduleAbsExistsPred58 R.ub (R.c - R.a) h_eq_hyp_4126 hlb
  have h_eq_hyp_6158 := IsSubmoduleAbsExistsPred58 R.IsSubmoduleAbsExistsPred82 R.c core_arithmetic_eq_lem_23130 hlc
  have h_ne_zero_hyp_174 : H / r ≤ H := div_le_self H0 (by linarith)
  have h_finrank_eq_hyp_8 : ((wittSubspaceDef_370 (finrank ℚ F) r : ℕ) : ℝ) * L = 100 * T := by rw [hcF, hT]; ring
  refine ⟨fun x => ?_, fun x hx => ?_, ⟨?_, ?_⟩, ?_⟩
  · rcases x with i | i | ⟨v, j⟩
    · fin_cases i
      · exact le_trans h_step_hyp_41880 (by linarith)
      · exact le_trans h_step_hyp_30870 (by linarith)
      · exact le_trans matrix_eq_zero_lem_126 (by linarith)
      · exact le_trans core_arithmetic_mem_lem_308 (by linarith)
      · exact le_trans abelianHeightsDef_64 (by linarith)
      · exact le_trans h_le_hyp_10052 (by linarith)
      · exact le_trans h_step_hyp_906 (by linarith)
      · exact le_trans lm (by linarith)
      · exact le_trans (core_arithmetic_ne_zero_lem_778 : logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.s) ≤ _) (by linarith)
      · exact le_trans (matrix_linear_eq_zero_lem_982 : logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.t) ≤ _) (by linarith)
      · exact le_trans h_step_hyp_36554 (by linarith)
    · fin_cases i
      · exact le_trans h_step_hyp_11422 (by linarith)
      · exact le_trans h_step_hyp_63346 (by linarith)
      · exact le_trans h_step_hyp_62346 (by linarith)
    · fin_cases v
      · exact le_trans (h_eq_hyp_5040 j : logHeightFinrankDef_2 (mvpolyPolyDef_268 R (ArtinGaloisFramesNs.u 0 j)) ≤ _) (by linarith)
      · exact le_trans (lub j : logHeightFinrankDef_2 (mvpolyPolyDef_268 R (ArtinGaloisFramesNs.u 1 j)) ≤ _) (by linarith)
      · exact le_trans (h_eq_hyp_6158 j : logHeightFinrankDef_2 (mvpolyPolyDef_268 R (ArtinGaloisFramesNs.u 2 j)) ≤ _) (by linarith)
  · rw [h_finrank_eq_hyp_8]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · rw [h_finrank_eq_hyp_8]; linarith
  · rw [h_finrank_eq_hyp_8]; linarith
  · rw [h_finrank_eq_hyp_8]; linarith

end Arithmetic2.F
