import Proofs.PolynomialRings.WittSubspaceComplexNsPolynomialRingsNs1704
import Proofs.WittSubspace.WittSubspaceComplexNsPolynomialRingsLe
import Proofs.CombinatoricsGraph.ExplicitBoundsMono

section

noncomputable section

namespace ExplicitBounds.WittSubspaceComplexNs

open NumberField Module
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

variable {F : Type} [Field F] [NumberField F]

private def mvpolyPolyFinrankDef (F : Type) [Field F] [NumberField F] (r : ℕ) : ℝ :=
  ((abelianHeightsDef_740 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F

private theorem finrank_eq_lem_60 (r : ℕ) :
    (wittSubspaceDef_410 (finrank ℚ F) r : ℝ) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F = 100 * mvpolyPolyFinrankDef F r := by
  have h : (wittSubspaceDef_410 (finrank ℚ F) r : ℝ) =
      100 * ((abelianHeightsDef_740 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4) := by
    simp only [wittSubspaceDef_410]
    push_cast
    ring
  rw [mvpolyPolyFinrankDef, h, mul_assoc]

private theorem finrank_le_lem_208 : (1 : ℝ) ≤ finrank ℚ F :=
  Nat.one_le_cast.mpr Module.finrank_pos

private theorem finrank_le_lem_100 {r : ℕ} (hr : 2 ≤ r) :
    Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ mvpolyPolyFinrankDef F r ∧ finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ mvpolyPolyFinrankDef F r ∧
      r * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ mvpolyPolyFinrankDef F r ∧
      r * finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ mvpolyPolyFinrankDef F r ∧
      (r : ℝ) ^ 4 * finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ mvpolyPolyFinrankDef F r ∧
      (r : ℝ) ^ 4 * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ mvpolyPolyFinrankDef F r ∧
      abelianHeightsDef_740 (finrank ℚ F) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ mvpolyPolyFinrankDef F r := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have h_step_hyp_51420 : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ hr1 (by norm_num)
  have h1 : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right h_step_hyp_51420 (by linarith)
  have h2 : (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    le_mul_of_one_le_left (by linarith) (hr1.trans h_step_hyp_51420)
  have key : ∀ c : ℝ, c ≤ (abelianHeightsDef_740 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4 →
      c * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ mvpolyPolyFinrankDef F r :=
    fun c hc => mul_le_mul_of_nonneg_right hc (by linarith [combinatorics_graph_le_lem_1950 F])
  have h_step_hyp_60490 := key 1 (by linarith)
  rw [one_mul] at h_step_hyp_60490
  refine ⟨h_step_hyp_60490, key _ (by linarith), key _ (by linarith),
    key _ (by linarith), key _ (by linarith), key _ (by linarith), key _ (by linarith)⟩

private theorem convex_measure_le_lem_2222 {r : ℕ} (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega

private theorem core_arithmetic_le_lem_4122 (n : ℤ) (y : 𝓞 F) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((n : 𝓞 F) * y) ≤ Arithmetic2.artinGaloisDef n + Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y := by
  have := polynomial_rings_le_lem_316 (n : 𝓞 F) y
  rwa [combinatorics_graph_eq_lem_2140] at this

private theorem prod_le_lem_244 {r : ℕ} (hr : 2 ≤ r) {u : Fin (r ^ 2 + 1) → 𝓞 F} {n : ℤ}
    {y : 𝓞 F} (h : IsIdealFinrankLogLePred r u n y) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (∏ j, u j ^ ex r j) ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y + (r : ℝ) ^ 4 * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (∏ j, u j ^ (ex r j - 1)) ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y + (r : ℝ) ^ 4 * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ∧
      ∀ j, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (u j) ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y + (r : ℝ) ^ 4 * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
  refine ⟨h.2.1 _ fun _ => le_rfl, h.2.1 _ fun _ => Nat.sub_le _ _, fun j => ?_⟩
  have := h.2.1 (Pi.single j 1) fun i => by
    rcases eq_or_ne i j with rfl | hij
    · simpa using convex_measure_le_lem_2222 hr i
    · simp [hij]
  rwa [show ∏ i, u i ^ (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i = u j by
    simp [Pi.single_apply, pow_ite]] at this

private theorem core_arithmetic_le_lem_4610 {r : ℕ} {ζ α y : 𝓞 F} {s : ℤ}
    (h : IsFinrankLogAbsLePred r ζ α s y) (hy : y ≠ 0) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (y * ζ ^ r) ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y + r * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
  have : logNorm y / finrank ℚ F ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y := by
    rw [div_le_iff₀ (by linarith [finrank_le_lem_208 (F := F)]), mul_comm]
    exact (finrank_le_lem_138 y hy).2
  exact h.2.1.trans (add_le_add_left this _)

section CoreArithmeticNs2822

variable {r : ℕ} {X : F} {R : PolynomialRingsNs1704 F r}

private theorem core_arithmetic_le_lem_4124 (hr : 2 ≤ r) (hR : R.CoreArithmeticNs190 X) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.a ≤ AbcStatement.ht X + 6 * mvpolyPolyFinrankDef F r ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (R.c - R.a) ≤ AbcStatement.ht X + 6 * mvpolyPolyFinrankDef F r ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.c ≤ AbcStatement.ht X + 6 * mvpolyPolyFinrankDef F r := by
  obtain ⟨h_step_hyp_60490, h_finrank_le_hyp_100, -⟩ := finrank_le_lem_100 (F := F) hr
  have hd : (finrank ℚ F : ℝ) ≤ finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F :=
    le_mul_of_one_le_right (by positivity) (combinatorics_graph_le_lem_1950 F)
  have := combinatorics_graph_le_lem_1950 F
  exact ⟨by linarith [hR.poly_prop_of_coeff_lem_4], by linarith [hR.matrix_det_ne_zero_of_lin_indep_lem_4], by linarith [hR.complexAnalyticDef_134]⟩

private theorem core_arithmetic_le_lem_690 (hr : 2 ≤ r) (hR : R.CoreArithmeticNs190 X) :
    Arithmetic2.artinGaloisDef (R.polynomialRingsDef_692 ^ r) ≤ mvpolyPolyFinrankDef F r ∧ Arithmetic2.artinGaloisDef (R.artin_galois_le_lem_2234 ^ r) ≤ mvpolyPolyFinrankDef F r ∧
      Arithmetic2.artinGaloisDef R.sum_le_lem_288 ≤ mvpolyPolyFinrankDef F r ∧ Arithmetic2.artinGaloisDef R.nb ≤ mvpolyPolyFinrankDef F r ∧
      Arithmetic2.artinGaloisDef R.core_arithmetic_le_lem_4224 ≤ mvpolyPolyFinrankDef F r ∧ Arithmetic2.artinGaloisDef R.M₀ ≤ 2 * mvpolyPolyFinrankDef F r := by
  obtain ⟨-, h_finrank_le_hyp_100, -, h_finrank_le_hyp_12, h_finrank_le_hyp_10, -, h_step_hyp_37884⟩ := finrank_le_lem_100 (F := F) hr
  obtain ⟨hna, hnb, hnc, hsa, finrank_le_lem_260, h_step_hyp_8892⟩ := R.hn
  have deriv_coeff_nat_deg_le_lem_6 (s : ℤ) (hs : s ≠ 0) (h : Real.log |(s : ℝ)| ≤ finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) :
      Arithmetic2.artinGaloisDef (s ^ r) ≤ mvpolyPolyFinrankDef F r := by
    have := abs_le_lem_678 s r
    rw [log_abs_le_lem_58 _ hs] at this
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hint (s : ℤ) (hs : s ≠ 0)
      (h : Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) :
      Arithmetic2.artinGaloisDef s ≤ mvpolyPolyFinrankDef F r := by
    rw [log_abs_le_lem_58 _ hs]
    linarith
  refine ⟨deriv_coeff_nat_deg_le_lem_6 _ hsa hR.val_fld_3494.1, deriv_coeff_nat_deg_le_lem_6 _ finrank_le_lem_260 hR.val_fld_3656.1, hint _ hna hR.polynomialRingsDef_692.1, hint _ hnb hR.artin_galois_le_lem_2234.1,
    hint _ hnc hR.sc.1, ?_⟩
  rw [log_abs_le_lem_58 _ h_step_hyp_8892]
  linarith [hR.ideal_norm_ideal_le_fld_2, hR.gcd]

private theorem core_arithmetic_le_lem_6414 (hr : 2 ≤ r) (hR : R.CoreArithmeticNs190 X) :
    Arithmetic2.artinGaloisDef R.polynomialRingsDef_472 ≤ 5 * mvpolyPolyFinrankDef F r ∧ Arithmetic2.artinGaloisDef R.tensorLiouvilleDef_6 ≤ 7 * mvpolyPolyFinrankDef F r := by
  obtain ⟨h_step_hyp_6528, h_step_hyp_35134, h_le_hyp_1298, h_le_hyp_784, h_le_hyp_1100, h_step_hyp_13620⟩ := core_arithmetic_le_lem_690 hr hR
  have h : Arithmetic2.artinGaloisDef R.polynomialRingsDef_472 ≤ 5 * mvpolyPolyFinrankDef F r := by
    unfold PolynomialRingsNs1704.polynomialRingsDef_472
    linarith [log_abs_le_lem_188 (R.polynomialRingsDef_692 ^ r * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb) R.core_arithmetic_le_lem_4224,
      log_abs_le_lem_188 (R.polynomialRingsDef_692 ^ r * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288) R.nb, log_abs_le_lem_188 (R.polynomialRingsDef_692 ^ r * R.artin_galois_le_lem_2234 ^ r) R.sum_le_lem_288,
      log_abs_le_lem_188 (R.polynomialRingsDef_692 ^ r) (R.artin_galois_le_lem_2234 ^ r)]
  refine ⟨h, ?_⟩
  unfold PolynomialRingsNs1704.tensorLiouvilleDef_6
  linarith [log_abs_le_lem_188 R.M₀ R.polynomialRingsDef_472]

private theorem core_arithmetic_le_lem_3766 (hr : 2 ≤ r) (hR : R.CoreArithmeticNs190 X) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10) ≤ AbcStatement.ht X / r + 4 * mvpolyPolyFinrankDef F r ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44) ≤ AbcStatement.ht X / r + 4 * mvpolyPolyFinrankDef F r := by
  obtain ⟨hla, hlb, -⟩ := core_arithmetic_le_lem_4124 hr hR
  obtain ⟨h_step_hyp_60490, h_finrank_le_hyp_100, -⟩ := finrank_le_lem_100 (F := F) hr
  have norm_le_lem_480 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hT : 0 ≤ mvpolyPolyFinrankDef F r := by linarith [combinatorics_graph_le_lem_1950 F]
  have log_height_le_lem_26 (y : 𝓞 F) (hy : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y ≤ AbcStatement.ht X + 6 * mvpolyPolyFinrankDef F r) :
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y / r ≤ AbcStatement.ht X / r + 3 * mvpolyPolyFinrankDef F r := by
    have h2 : 6 * mvpolyPolyFinrankDef F r / r ≤ 3 * mvpolyPolyFinrankDef F r := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left norm_le_lem_480 hT]
    calc Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y / r ≤ (AbcStatement.ht X + 6 * mvpolyPolyFinrankDef F r) / r :=
          div_le_div_of_nonneg_right hy (by linarith)
      _ = AbcStatement.ht X / r + 6 * mvpolyPolyFinrankDef F r / r := add_div _ _ _
      _ ≤ AbcStatement.ht X / r + 3 * mvpolyPolyFinrankDef F r := add_le_add_right h2 _
  constructor
  · calc Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.α ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.a / r + finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := hR.val_fld_3494.2.2
      _ ≤ AbcStatement.ht X / r + 3 * mvpolyPolyFinrankDef F r + mvpolyPolyFinrankDef F r := add_le_add (log_height_le_lem_26 _ hla) h_finrank_le_hyp_100
      _ = AbcStatement.ht X / r + 4 * mvpolyPolyFinrankDef F r := by ring
  · calc Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.β ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (R.c - R.a) / r + finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := hR.val_fld_3656.2.2
      _ ≤ AbcStatement.ht X / r + 3 * mvpolyPolyFinrankDef F r + mvpolyPolyFinrankDef F r := add_le_add (log_height_le_lem_26 _ hlb) h_finrank_le_hyp_100
      _ = AbcStatement.ht X / r + 4 * mvpolyPolyFinrankDef F r := by ring

private theorem core_arithmetic_le_lem_4880 (hr : 2 ≤ r) (hR : R.CoreArithmeticNs190 X) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (R.a * R.ζ ^ r) ≤ AbcStatement.ht X + 7 * mvpolyPolyFinrankDef F r ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((R.c - R.a) * R.ξ ^ r) ≤ AbcStatement.ht X + 7 * mvpolyPolyFinrankDef F r := by
  obtain ⟨hla, hlb, -⟩ := core_arithmetic_le_lem_4124 hr hR
  obtain ⟨-, -, IsMatrixMatrixEqPred4, -⟩ := finrank_le_lem_100 (F := F) hr
  exact ⟨by linarith [core_arithmetic_le_lem_4610 hR.val_fld_3494 hR.ha],
    by linarith [core_arithmetic_le_lem_4610 hR.val_fld_3656 hR.hb]⟩

private theorem core_arithmetic_le_lem_5444 (hr : 2 ≤ r) (hR : R.CoreArithmeticNs190 X) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20) ≤ AbcStatement.ht X + 18 * mvpolyPolyFinrankDef F r ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104) ≤ AbcStatement.ht X + 18 * mvpolyPolyFinrankDef F r := by
  obtain ⟨h_step_hyp_6528, h_step_hyp_35134, h_le_hyp_1298, h_le_hyp_784, h_le_hyp_1100, -⟩ := core_arithmetic_le_lem_690 hr hR
  obtain ⟨-, h_lt_hyp_1418⟩ := core_arithmetic_le_lem_6414 hr hR
  obtain ⟨h_step_hyp_14710, h_eq_hyp_9744⟩ := core_arithmetic_le_lem_4880 hr hR
  constructor
  · have e : mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 =
        ((R.tensorLiouvilleDef_6 * (R.artin_galois_le_lem_2234 ^ r * R.nb * R.core_arithmetic_le_lem_4224 * R.sum_le_lem_288) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      change (R.tensorLiouvilleDef_6 : 𝓞 F) * R.prodDef_84 * R.polynomialRingsDef_1006 = _
      unfold PolynomialRingsNs1704.polynomialRingsDef_1006 PolynomialRingsNs1704.prodDef_84
      push_cast
      linear_combination (-((R.tensorLiouvilleDef_6 : 𝓞 F) * R.ζ ^ r * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.nb * R.core_arithmetic_le_lem_4224)) * R.matrix_linear_eq_lem_13958
    rw [e]
    linarith [core_arithmetic_le_lem_4122 (R.tensorLiouvilleDef_6 * (R.artin_galois_le_lem_2234 ^ r * R.nb * R.core_arithmetic_le_lem_4224 * R.sum_le_lem_288)) (R.a * R.ζ ^ r),
      log_abs_le_lem_188 R.tensorLiouvilleDef_6 (R.artin_galois_le_lem_2234 ^ r * R.nb * R.core_arithmetic_le_lem_4224 * R.sum_le_lem_288),
      log_abs_le_lem_188 (R.artin_galois_le_lem_2234 ^ r * R.nb * R.core_arithmetic_le_lem_4224) R.sum_le_lem_288,
      log_abs_le_lem_188 (R.artin_galois_le_lem_2234 ^ r * R.nb) R.core_arithmetic_le_lem_4224, log_abs_le_lem_188 (R.artin_galois_le_lem_2234 ^ r) R.nb]
  · have e : mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 =
        ((R.tensorLiouvilleDef_6 * (R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224 * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      change (R.tensorLiouvilleDef_6 : 𝓞 F) * R.artin_galois_prop_lem_472 * R.polynomialRingsDef_1100 = _
      unfold PolynomialRingsNs1704.polynomialRingsDef_1100 PolynomialRingsNs1704.artin_galois_prop_lem_472
      push_cast
      linear_combination (-((R.tensorLiouvilleDef_6 : 𝓞 F) * R.ξ ^ r * (R.polynomialRingsDef_692 : 𝓞 F) ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224)) * R.artin_galois_le_lem_2990
    rw [e]
    linarith [core_arithmetic_le_lem_4122 (R.tensorLiouvilleDef_6 * (R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224 * R.nb)) ((R.c - R.a) * R.ξ ^ r),
      log_abs_le_lem_188 R.tensorLiouvilleDef_6 (R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224 * R.nb),
      log_abs_le_lem_188 (R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224) R.nb,
      log_abs_le_lem_188 (R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288) R.core_arithmetic_le_lem_4224, log_abs_le_lem_188 (R.polynomialRingsDef_692 ^ r) R.sum_le_lem_288]

private theorem core_arithmetic_le_lem_1924 (hr : 2 ≤ r) (hR : R.CoreArithmeticNs190 X) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a) ≤ AbcStatement.ht X + 18 * mvpolyPolyFinrankDef F r ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.b) ≤ AbcStatement.ht X + 18 * mvpolyPolyFinrankDef F r ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c) ≤ AbcStatement.ht X + 18 * mvpolyPolyFinrankDef F r ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.m) ≤ 14 * mvpolyPolyFinrankDef F r := by
  obtain ⟨hla, hlb, hlc⟩ := core_arithmetic_le_lem_4124 hr hR
  obtain ⟨h_step_hyp_7326, h_lt_hyp_1418⟩ := core_arithmetic_le_lem_6414 hr hR
  have h (y : 𝓞 F) (hy : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y ≤ AbcStatement.ht X + 6 * mvpolyPolyFinrankDef F r) :
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((R.tensorLiouvilleDef_6 : 𝓞 F) * (R.polynomialRingsDef_472 : 𝓞 F) * y) ≤
        AbcStatement.ht X + 18 * mvpolyPolyFinrankDef F r := by
    rw [← Int.cast_mul]
    linarith [core_arithmetic_le_lem_4122 (R.tensorLiouvilleDef_6 * R.polynomialRingsDef_472) y, log_abs_le_lem_188 R.tensorLiouvilleDef_6 R.polynomialRingsDef_472]
  refine ⟨h _ hla, h _ hlb, h _ hlc, ?_⟩
  change Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((R.tensorLiouvilleDef_6 : 𝓞 F) ^ 2) ≤ _
  rw [← Int.cast_pow, combinatorics_graph_eq_lem_2140]
  have := abs_le_lem_678 R.tensorLiouvilleDef_6 2
  norm_num at this
  linarith

private theorem finrank_le_lem_184 (hr : 2 ≤ r) (hR : R.CoreArithmeticNs190 X) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.polynomialRingsDef_1006 ≤ finrank ℚ F * AbcStatement.ht X + 11 * (finrank ℚ F * mvpolyPolyFinrankDef F r) ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.polynomialRingsDef_1100 ≤ finrank ℚ F * AbcStatement.ht X + 11 * (finrank ℚ F * mvpolyPolyFinrankDef F r) ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.polynomialRingsDef_810 ≤ finrank ℚ F * AbcStatement.ht X + 12 * (finrank ℚ F * mvpolyPolyFinrankDef F r) := by
  obtain ⟨h_step_hyp_60490, -, -, -, -, h_le_hyp_3002, -⟩ := finrank_le_lem_100 (F := F) hr
  obtain ⟨h_step_hyp_6528, h_step_hyp_35134, h_le_hyp_1298, h_le_hyp_784, h_le_hyp_1100, -⟩ := core_arithmetic_le_lem_690 hr hR
  obtain ⟨hla, hlb, hlc⟩ := core_arithmetic_le_lem_4124 hr hR
  obtain ⟨h_step_hyp_14710, h_eq_hyp_9744⟩ := core_arithmetic_le_lem_4880 hr hR
  obtain ⟨hU, -⟩ := prod_le_lem_244 hr hR.polynomialRingsDef_692
  obtain ⟨hV, -⟩ := prod_le_lem_244 hr hR.artin_galois_le_lem_2234
  obtain ⟨hW, -⟩ := prod_le_lem_244 hr hR.sc
  obtain ⟨hna, hnb, hnc, -⟩ := R.hn
  have hd := finrank_le_lem_208 (F := F)
  have core_arithmetic_eq_lem_3242 : (0 : ℝ) ≤ finrank ℚ F - 1 := by linarith
  have h_step_hyp_60940 : mvpolyPolyFinrankDef F r ≤ finrank ℚ F * mvpolyPolyFinrankDef F r :=
    le_mul_of_one_le_left (by linarith [combinatorics_graph_le_lem_1950 F]) hd
  have h_le_hyp_6554 : ∏ j, R.matrixLinearDef_96 j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.matrix_linear_eq_lem_13958 ▸ mul_ne_zero (Int.cast_ne_zero.mpr hna) hR.ha)
  have hV0 : ∏ j, R.ub j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.artin_galois_le_lem_2990 ▸ mul_ne_zero (Int.cast_ne_zero.mpr hnb) hR.hb)
  have h_prod_ne_zero_hyp_6 : ∏ j, R.IsSubmoduleAbsExistsPred82 j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.mvpoly_poly_eq_lem_1066 ▸ mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc)
  have la₂ : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (R.ζ ^ r * R.a₂) ≤
      finrank ℚ F * AbcStatement.ht X + 8 * (finrank ℚ F * mvpolyPolyFinrankDef F r) := by
    have := finrank_le_lem_80 (R.ζ ^ r * R.a₂) _ h_le_hyp_6554
    rw [show R.ζ ^ r * R.a₂ * ∏ j, R.matrixLinearDef_96 j ^ ex r j = (R.sum_le_lem_288 : 𝓞 F) * (R.a * R.ζ ^ r) by
      linear_combination (-(R.ζ ^ r)) * R.matrix_linear_eq_lem_13958] at this
    linarith [core_arithmetic_le_lem_4122 R.sum_le_lem_288 (R.a * R.ζ ^ r),
      mul_le_mul_of_nonneg_left (hU.trans (by linarith : _ ≤ AbcStatement.ht X + 7 * mvpolyPolyFinrankDef F r)) core_arithmetic_eq_lem_3242]
  have lb₂ : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (R.ξ ^ r * R.b₂) ≤
      finrank ℚ F * AbcStatement.ht X + 8 * (finrank ℚ F * mvpolyPolyFinrankDef F r) := by
    have := finrank_le_lem_80 (R.ξ ^ r * R.b₂) _ hV0
    rw [show R.ξ ^ r * R.b₂ * ∏ j, R.ub j ^ ex r j = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) by
      linear_combination (-(R.ξ ^ r)) * R.artin_galois_le_lem_2990] at this
    linarith [core_arithmetic_le_lem_4122 R.nb ((R.c - R.a) * R.ξ ^ r),
      mul_le_mul_of_nonneg_left (hV.trans (by linarith : _ ≤ AbcStatement.ht X + 7 * mvpolyPolyFinrankDef F r)) core_arithmetic_eq_lem_3242]
  have h_finrank_le_hyp_110 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.c₂ ≤ finrank ℚ F * AbcStatement.ht X + 8 * (finrank ℚ F * mvpolyPolyFinrankDef F r) := by
    have := finrank_le_lem_80 R.c₂ _ h_prod_ne_zero_hyp_6
    rw [show R.c₂ * ∏ j, R.IsSubmoduleAbsExistsPred82 j ^ ex r j = (R.core_arithmetic_le_lem_4224 : 𝓞 F) * R.c by rw [R.mvpoly_poly_eq_lem_1066, mul_comm]] at this
    linarith [core_arithmetic_le_lem_4122 R.core_arithmetic_le_lem_4224 R.c, combinatorics_graph_le_lem_1950 F,
      mul_le_mul_of_nonneg_left (hW.trans (by linarith : _ ≤ AbcStatement.ht X + 7 * mvpolyPolyFinrankDef F r)) core_arithmetic_eq_lem_3242]
  refine ⟨?_, ?_, ?_⟩
  · rw [show R.polynomialRingsDef_1006 = ((R.artin_galois_le_lem_2234 ^ r * R.nb * R.core_arithmetic_le_lem_4224 : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) by
      unfold PolynomialRingsNs1704.polynomialRingsDef_1006; push_cast; ring]
    linarith [core_arithmetic_le_lem_4122 (R.artin_galois_le_lem_2234 ^ r * R.nb * R.core_arithmetic_le_lem_4224) (R.ζ ^ r * R.a₂),
      log_abs_le_lem_188 (R.artin_galois_le_lem_2234 ^ r * R.nb) R.core_arithmetic_le_lem_4224, log_abs_le_lem_188 (R.artin_galois_le_lem_2234 ^ r) R.nb]
  · rw [show R.polynomialRingsDef_1100 = ((R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224 : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) by
      unfold PolynomialRingsNs1704.polynomialRingsDef_1100; push_cast; ring]
    linarith [core_arithmetic_le_lem_4122 (R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224) (R.ξ ^ r * R.b₂),
      log_abs_le_lem_188 (R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288) R.core_arithmetic_le_lem_4224, log_abs_le_lem_188 (R.polynomialRingsDef_692 ^ r) R.sum_le_lem_288]
  · rw [show R.polynomialRingsDef_810 = ((R.polynomialRingsDef_692 ^ r * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb : ℤ) : 𝓞 F) * R.c₂ by
      unfold PolynomialRingsNs1704.polynomialRingsDef_810; push_cast; ring]
    linarith [core_arithmetic_le_lem_4122 (R.polynomialRingsDef_692 ^ r * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb) R.c₂,
      log_abs_le_lem_188 (R.polynomialRingsDef_692 ^ r * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288) R.nb, log_abs_le_lem_188 (R.polynomialRingsDef_692 ^ r * R.artin_galois_le_lem_2234 ^ r) R.sum_le_lem_288,
      log_abs_le_lem_188 (R.polynomialRingsDef_692 ^ r) (R.artin_galois_le_lem_2234 ^ r)]

private theorem finrank_le_lem_130 (hr : 2 ≤ r) (hR : R.CoreArithmeticNs190 X) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.t₀ ≤ 2 * (finrank ℚ F * AbcStatement.ht X) + 11 * (finrank ℚ F * mvpolyPolyFinrankDef F r) ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (R.s₀ + R.t₀) ≤
        2 * (finrank ℚ F * AbcStatement.ht X) + 12 * (finrank ℚ F * mvpolyPolyFinrankDef F r) := by
  obtain ⟨h_step_hyp_60490, h_finrank_le_hyp_100, -, -, -, -, h_step_hyp_37884⟩ := finrank_le_lem_100 (F := F) hr
  obtain ⟨-, -, -, -, -, h_step_hyp_13620⟩ := core_arithmetic_le_lem_690 hr hR
  obtain ⟨hla, -, hlc⟩ := core_arithmetic_le_lem_4124 hr hR
  have hd := finrank_le_lem_208 (F := F)
  have h_step_hyp_60940 : mvpolyPolyFinrankDef F r ≤ finrank ℚ F * mvpolyPolyFinrankDef F r :=
    le_mul_of_one_le_left (by linarith [combinatorics_graph_le_lem_1950 F]) hd
  have hc := mul_le_mul_of_nonneg_left hR.complexAnalyticDef_134 (by linarith : (0 : ℝ) ≤ finrank ℚ F)
  have hc0 := mul_nonneg (by linarith : (0 : ℝ) ≤ finrank ℚ F) (log_le_lem_1108 R.c)
  have ls₀ : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.s₀ ≤ finrank ℚ F * AbcStatement.ht X + 2 * (finrank ℚ F * mvpolyPolyFinrankDef F r) := by
    linarith [hR.finrank_le_fld]
  have h_step_hyp_56188 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.t₀ ≤
      2 * (finrank ℚ F * AbcStatement.ht X) + 11 * (finrank ℚ F * mvpolyPolyFinrankDef F r) := by
    have := finrank_le_lem_80 R.t₀ R.c R.hc
    rw [show R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) by linear_combination R.core_arithmetic_le_lem_5014] at this
    have hsum := witt_subspace_le_lem_850 (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [combinatorics_graph_eq_lem_2140, combinatorics_graph_eq_lem_1380] at hsum
    linarith [max_le_add_of_nonneg (log_le_lem_1486 R.M₀) (log_le_lem_1108 (R.s₀ * R.a)),
      polynomial_rings_le_lem_316 R.s₀ R.a, mul_le_mul_of_nonneg_left hlc (by linarith : (0 : ℝ) ≤ finrank ℚ F - 1),
      combinatorics_graph_le_lem_1950 F]
  have hmax : max (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.s₀) (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.t₀) ≤
      2 * (finrank ℚ F * AbcStatement.ht X) + 11 * (finrank ℚ F * mvpolyPolyFinrankDef F r) :=
    max_le (by linarith [combinatorics_graph_le_lem_1950 F]) h_step_hyp_56188
  exact ⟨h_step_hyp_56188, by linarith [witt_subspace_le_lem_850 R.s₀ R.t₀, combinatorics_graph_le_lem_1950 F]⟩

private theorem finrank_le_lem_28 (hr : 2 ≤ r) (hR : R.CoreArithmeticNs190 X)
    (h_eq_hyp_6070 : 100 * mvpolyPolyFinrankDef F r ≤ AbcStatement.ht X) (x : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R x) ≤ 10 * finrank ℚ F * AbcStatement.ht X := by
  obtain ⟨h_step_hyp_60490, -, -, -, -, h_le_hyp_3002, -⟩ := finrank_le_lem_100 (F := F) hr
  obtain ⟨hla, hlb, hlc⟩ := core_arithmetic_le_lem_4124 hr hR
  obtain ⟨h_step_hyp_20980, h_step_hyp_25546⟩ := core_arithmetic_le_lem_5444 hr hR
  obtain ⟨la, lb, lc, lm⟩ := core_arithmetic_le_lem_1924 hr hR
  obtain ⟨la₁, lb₁, h_step_hyp_7154⟩ := finrank_le_lem_184 hr hR
  obtain ⟨h_step_hyp_56188, matrix_linear_eq_zero_lem_982⟩ := finrank_le_lem_130 hr hR
  obtain ⟨-, ga, matrixLinearDef_96⟩ := prod_le_lem_244 hr hR.polynomialRingsDef_692
  obtain ⟨-, gb, ub⟩ := prod_le_lem_244 hr hR.artin_galois_le_lem_2234
  obtain ⟨-, gc, IsSubmoduleAbsExistsPred82⟩ := prod_le_lem_244 hr hR.sc
  have hd := finrank_le_lem_208 (F := F)
  have hL := combinatorics_graph_le_lem_1950 F
  have hT : 0 ≤ mvpolyPolyFinrankDef F r := by linarith
  have hH : 0 ≤ AbcStatement.ht X := by linarith
  have h_step_hyp_60940 : mvpolyPolyFinrankDef F r ≤ finrank ℚ F * mvpolyPolyFinrankDef F r := le_mul_of_one_le_left hT hd
  have h_le_hyp_11054 : AbcStatement.ht X ≤ finrank ℚ F * AbcStatement.ht X := le_mul_of_one_le_left hH hd
  have h_step_hyp_55000 : 100 * (finrank ℚ F * mvpolyPolyFinrankDef F r) ≤ finrank ℚ F * AbcStatement.ht X := by
    linarith [mul_le_mul_of_nonneg_left h_eq_hyp_6070 (by linarith : (0 : ℝ) ≤ finrank ℚ F)]
  obtain ⟨lα, h_eq_hyp_9620⟩ : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10) ≤ AbcStatement.ht X + 4 * mvpolyPolyFinrankDef F r ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44) ≤ AbcStatement.ht X + 4 * mvpolyPolyFinrankDef F r := by
    have h_ne_zero_hyp_174 : AbcStatement.ht X / r ≤ AbcStatement.ht X :=
      div_le_self hH (by exact_mod_cast (by omega : 1 ≤ r))
    obtain ⟨lα, h_eq_hyp_9620⟩ := core_arithmetic_le_lem_3766 hr hR
    exact ⟨lα.trans (add_le_add_left h_ne_zero_hyp_174 _), h_eq_hyp_9620.trans (add_le_add_left h_ne_zero_hyp_174 _)⟩
  rcases x with i | i | ⟨v, j⟩
  · fin_cases i
    · exact lα.trans (by linarith)
    · exact h_eq_hyp_9620.trans (by linarith)
    · exact h_step_hyp_20980.trans (by linarith)
    · exact h_step_hyp_25546.trans (by linarith)
    · exact la.trans (by linarith)
    · exact lb.trans (by linarith)
    · exact lc.trans (by linarith)
    · exact lm.trans (by linarith)
    · exact h_step_hyp_56188.trans (by linarith)
    · exact matrix_linear_eq_zero_lem_982.trans (by linarith)
    · change Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.prodDef_128 ≤ _
      unfold PolynomialRingsNs1704.prodDef_128
      linarith [polynomial_rings_le_lem_316 ((∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1)) * ∏ j, R.ub j ^ (ex r j - 1))
          (∏ j, R.IsSubmoduleAbsExistsPred82 j ^ (ex r j - 1)),
        polynomial_rings_le_lem_316 (∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))]
  · fin_cases i
    · change Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (R.t₀ * R.polynomialRingsDef_1100 * R.polynomialRingsDef_810) ≤ _
      linarith [polynomial_rings_le_lem_316 (R.t₀ * R.polynomialRingsDef_1100) R.polynomialRingsDef_810, polynomial_rings_le_lem_316 R.t₀ R.polynomialRingsDef_1100]
    · change Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((R.s₀ + R.t₀) * R.polynomialRingsDef_1006 * R.polynomialRingsDef_810) ≤ _
      linarith [polynomial_rings_le_lem_316 ((R.s₀ + R.t₀) * R.polynomialRingsDef_1006) R.polynomialRingsDef_810,
        polynomial_rings_le_lem_316 (R.s₀ + R.t₀) R.polynomialRingsDef_1006]
    · change Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (R.t₀ * R.polynomialRingsDef_1100 * R.polynomialRingsDef_1006 -
        (R.s₀ + R.t₀) * R.polynomialRingsDef_1006 * R.polynomialRingsDef_1100) ≤ _
      have hsub := witt_subspace_le_lem_850 (R.t₀ * R.polynomialRingsDef_1100 * R.polynomialRingsDef_1006)
        (-((R.s₀ + R.t₀) * R.polynomialRingsDef_1006 * R.polynomialRingsDef_1100))
      rw [combinatorics_graph_eq_lem_1380, ← sub_eq_add_neg] at hsub
      have hmax : max (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (R.t₀ * R.polynomialRingsDef_1100 * R.polynomialRingsDef_1006))
          (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((R.s₀ + R.t₀) * R.polynomialRingsDef_1006 * R.polynomialRingsDef_1100)) ≤
          4 * (finrank ℚ F * AbcStatement.ht X) + 34 * (finrank ℚ F * mvpolyPolyFinrankDef F r) :=
        max_le
          (by linarith [polynomial_rings_le_lem_316 (R.t₀ * R.polynomialRingsDef_1100) R.polynomialRingsDef_1006, polynomial_rings_le_lem_316 R.t₀ R.polynomialRingsDef_1100])
          (by linarith [polynomial_rings_le_lem_316 ((R.s₀ + R.t₀) * R.polynomialRingsDef_1006) R.polynomialRingsDef_1100,
            polynomial_rings_le_lem_316 (R.s₀ + R.t₀) R.polynomialRingsDef_1006])
      linarith
  · fin_cases v
    · exact (matrixLinearDef_96 j).trans (by linarith)
    · exact (ub j).trans (by linarith)
    · exact (IsSubmoduleAbsExistsPred82 j).trans (by linarith)

end CoreArithmeticNs2822

theorem finrank_le_lem_116 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (X : F)
    (R : PolynomialRingsNs1704 F r) (hR : R.CoreArithmeticNs190 X)
    (h_eq_hyp_6070 : (wittSubspaceDef_410 (finrank ℚ F) r : ℝ) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ AbcStatement.ht X) :
    (∀ x, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R x) ≤ 10 * finrank ℚ F * AbcStatement.ht X) ∧
      (∀ x ∈ ({Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.b, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c} :
          Set (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)),
        Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R x) ≤ AbcStatement.ht X + wittSubspaceDef_410 (finrank ℚ F) r * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) ∧
      (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10) ≤
          AbcStatement.ht X / r + wittSubspaceDef_410 (finrank ℚ F) r * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ∧
        Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44) ≤
          AbcStatement.ht X / r + wittSubspaceDef_410 (finrank ℚ F) r * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.m) ≤ wittSubspaceDef_410 (finrank ℚ F) r * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
  rw [finrank_eq_lem_60] at h_eq_hyp_6070 ⊢
  obtain ⟨h_step_hyp_20980, h_step_hyp_25546⟩ := core_arithmetic_le_lem_5444 hr hR
  obtain ⟨la, lb, lc, lm⟩ := core_arithmetic_le_lem_1924 hr hR
  have hT : 0 ≤ mvpolyPolyFinrankDef F r := by
    linarith [(finrank_le_lem_100 (F := F) hr).1, combinatorics_graph_le_lem_1950 F]
  refine ⟨finrank_le_lem_28 hr hR h_eq_hyp_6070, fun x hx => ?_, ?_, by linarith⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> linarith
  · have h4 : 4 * mvpolyPolyFinrankDef F r ≤ 100 * mvpolyPolyFinrankDef F r := by linarith
    obtain ⟨lα, h_eq_hyp_9620⟩ := core_arithmetic_le_lem_3766 hr hR
    exact ⟨lα.trans (add_le_add_right h4 _), h_eq_hyp_9620.trans (add_le_add_right h4 _)⟩

end ExplicitBounds.WittSubspaceComplexNs
