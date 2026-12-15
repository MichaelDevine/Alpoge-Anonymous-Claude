module
public import Proofs.AbelianHeights.MatrixLinearNs12PrimeSpectrum68

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module

namespace WittSubspaceNs442

variable {L : Type} [Field L] [NumberField L]

lemma log_ne_zero_lem_22 (w : HeightOneSpectrum (𝓞 L)) : 0 ≤ log (Ideal.absNorm w.asIdeal : ℝ) :=
  log_natCast_nonneg _

lemma ideal_val_ne_zero_of_fin_place_lem (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    log (FinitePlace.mk w x) = -(valPrimeSpectrumDef_6 w x : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
  have core_arithmetic_eq_lem_15176 : w.valuation L x ≠ 0 := by simpa using hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176]
  push_cast
  rw [Real.log_zpow]
  have key : ∀ (y : WithZero (Multiplicative ℤ)) (hy : y ≠ 0), Multiplicative.toAdd (WithZero.unzero hy) = WithZero.log y := by
    intro y hy
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd rfl hy
    | coe n => rfl
  rw [key, valPrimeSpectrumDef_6]
  push_cast
  ring

lemma fin_place_ideal_norm_eq_of_prime_spectrum_lem_4 (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    posLog (FinitePlace.mk w x) = -(min 0 (valPrimeSpectrumDef_6 w x) : ℤ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valPrimeSpectrumDef_6]
  simp only [posLog_def, Pi.sup_apply, Pi.zero_apply]
  rw [ideal_val_ne_zero_of_fin_place_lem w hx]
  have h := log_ne_zero_lem_22 w
  rcases le_total 0 (valPrimeSpectrumDef_6 w x) with h0 | h0
  · rw [min_eq_left h0]; simp only [Int.cast_zero, neg_zero, zero_mul]
    exact max_eq_left (by nlinarith [(by exact_mod_cast h0 : (0:ℝ) ≤ valPrimeSpectrumDef_6 w x)])
  · rw [min_eq_right h0]; exact max_eq_right (by nlinarith [(by exact_mod_cast h0 : (valPrimeSpectrumDef_6 w x : ℝ) ≤ 0)])

lemma fin_place_eq_zero_of_inf_place_sum_lem {x : L} (hx : x ≠ 0) :
    ∑ v : InfinitePlace L, v.mult * log (v x) + ∑ᶠ v : FinitePlace L, log (v x) = 0 := by
  have hpos : ∀ v : FinitePlace L, v x ≠ 0 := fun v => (FinitePlace.pos_iff.mpr hx).ne'
  have hfin : (Function.mulSupport fun v : FinitePlace L => v x).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : Function.support (fun v : FinitePlace L => log (v x)) ⊆ hfin.toFinset := by
    intro v core_arithmetic_eq_lem_15176
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact core_arithmetic_eq_lem_15176 (by simp [h1])
  have h := congrArg Real.log (prod_abs_eq_one hx)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp), Real.log_mul, Real.log_prod,
    Real.log_prod, Real.log_one] at h
  · rw [finsum_eq_sum_of_support_subset _ hsub, ← h]
    simp [Real.log_pow]
  all_goals simp [Finset.prod_ne_zero_iff, hpos, hx]

lemma log_supp_eq_lem_4 {x : L} (hx : x ≠ 0) :
    (Function.support fun v : FinitePlace L => log (v x)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun v core_arithmetic_eq_lem_15176 => ?_
  rw [Function.mem_mulSupport]
  intro h1
  exact core_arithmetic_eq_lem_15176 (by simp [h1])

lemma fin_place_supp_eq_lem_8 (x : L) :
    (Function.support fun v : FinitePlace L => posLog (v x)).Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun v core_arithmetic_eq_lem_15176 => ?_
  rw [Function.mem_mulSupport]
  intro h1
  exact core_arithmetic_eq_lem_15176 (by simp [h1])

lemma artin_galois_prop_of_galois_matrix_lem {φ j : L} {p : ℕ} (hφ : φ ≠ 0) (hp : (p : L) ≠ 0) {g : HeightOneSpectrum (𝓞 L) → ℕ}
    (hg : ∀ w, 3 * min 0 (valPrimeSpectrumDef_6 w j) - 144 * valPrimeSpectrumDef_6 w (p : L) + g w ≤ valPrimeSpectrumDef_6 w φ) (v : FinitePlace L) :
    (g (FinitePlace.maximalIdeal v) : ℝ) * log (Ideal.absNorm (FinitePlace.maximalIdeal v).asIdeal : ℝ) ≤
      -log (v φ) + 3 * posLog (v j) - 144 * log (v p) := by
  set w := FinitePlace.maximalIdeal v
  have core_arithmetic_eq_lem_15176 : FinitePlace.mk w = v := FinitePlace.mk_maximalIdeal v
  rw [← core_arithmetic_eq_lem_15176, ideal_val_ne_zero_of_fin_place_lem w hφ, ideal_val_ne_zero_of_fin_place_lem w hp, fin_place_ideal_norm_eq_of_prime_spectrum_lem_4 w j]
  have hN := log_ne_zero_lem_22 w
  have h' : ((3 * min 0 (valPrimeSpectrumDef_6 w j) - 144 * valPrimeSpectrumDef_6 w (p : L) + g w : ℤ) : ℝ) ≤ valPrimeSpectrumDef_6 w φ := by
    exact_mod_cast hg w
  have h'' := mul_le_mul_of_nonneg_right h' hN
  push_cast at h'' ⊢
  linarith

omit [NumberField L] in
lemma mvpoly_poly_inf_place_exists_lem (v : InfinitePlace L) (p : ℕ) : v (p : L) = p := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField L] in
lemma coeff_norm_le_lem_16 {φ j : L} {p : ℕ} (hφ : φ ≠ 0) (hp : 1 ≤ p)
    (h : ∀ σ : L →+* ℂ, ‖σ φ‖ ≤ (p : ℝ) ^ 300 * max 1 ‖σ j‖ ^ 3) (v : InfinitePlace L) :
    log (v φ) ≤ 300 * log p + 3 * posLog (v j) := by
  have hb := h v.embedding
  rw [InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq] at hb
  have hpos : 0 < v φ := InfinitePlace.pos_iff.mpr hφ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  calc log (v φ) ≤ log ((p : ℝ) ^ 300 * max 1 (v j) ^ 3) := log_le_log hpos hb
    _ = 300 * log p + 3 * posLog (v j) := by
        rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
          posLog_eq_log_max_one (by positivity)]
        push_cast
        ring

end WittSubspaceNs442

open WittSubspaceNs442 in
theorem witt_subspace_ne_zero_lem_220 : WittSubspaceNs442 := by
  intro L _ _ φ j p g hφ hp hg hσ
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hn, ← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := L))]
  simp only [FinitePlace.equivHeightOneSpectrum_apply]
  have hle := artin_galois_prop_of_galois_matrix_lem hφ hp0 hg
  have h_step_hyp_23680 : (Function.support fun v : FinitePlace L =>
      -log (v φ) + 3 * posLog (v j) - 144 * log (v p)).Finite := by
    refine (((log_supp_eq_lem_4 hφ).union (fin_place_supp_eq_lem_8 j)).union
      (log_supp_eq_lem_4 hp0)).subset fun v core_arithmetic_eq_lem_15176 => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact core_arithmetic_eq_lem_15176 (by dsimp only; rw [hc.1.1, hc.1.2, hc.2]; ring)
  have hsub : (Function.support fun v : FinitePlace L => (g (FinitePlace.maximalIdeal v) : ℝ) *
      log (Ideal.absNorm (FinitePlace.maximalIdeal v).asIdeal : ℝ)) ⊆
      Function.support fun v : FinitePlace L => -log (v φ) + 3 * posLog (v j) - 144 * log (v p) := by
    intro v core_arithmetic_eq_lem_15176 hR
    apply core_arithmetic_eq_lem_15176
    have h0 := hle v
    dsimp only at hR ⊢
    rw [hR] at h0
    exact le_antisymm h0 (mul_nonneg (Nat.cast_nonneg _) (log_ne_zero_lem_22 _))
  have hsum := finsum_le_finsum (h_step_hyp_23680.subset hsub) h_step_hyp_23680 hle
  rw [finsum_sub_distrib, finsum_add_distrib, finsum_neg_distrib, ← mul_finsum, ← mul_finsum] at hsum
  · have h_eq_hyp_5824 := fin_place_eq_zero_of_inf_place_sum_lem hφ
    have pp := fin_place_eq_zero_of_inf_place_sum_lem hp0
    have hH := NumberField.logHeight₁_eq j
    have hinf : ∑ v : InfinitePlace L, (v.mult : ℝ) * log (v φ) ≤
        ∑ v : InfinitePlace L, (v.mult : ℝ) * (300 * log p + 3 * posLog (v j)) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (coeff_norm_le_lem_16 hφ hp hσ v) (Nat.cast_nonneg _)
    have h_step_hyp_6248 : ∑ v : InfinitePlace L, (v.mult : ℝ) = finrank ℚ L := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hpp : ∑ v : InfinitePlace L, (v.mult : ℝ) * log (v (p : L)) = finrank ℚ L * log p := by
      simp only [mvpoly_poly_inf_place_exists_lem, ← Finset.sum_mul, h_step_hyp_6248]
    have h_abs_hyp_36 : ∀ v : InfinitePlace L, (v.mult : ℝ) * (300 * log p + 3 * posLog (v j)) =
        300 * log p * v.mult + 3 * (v.mult * posLog (v j)) := fun v => by ring
    have hsplit : ∑ v : InfinitePlace L, (v.mult : ℝ) * (300 * log p + 3 * posLog (v j)) =
        300 * log p * finrank ℚ L + 3 * ∑ v : InfinitePlace L, (v.mult : ℝ) * posLog (v j) := by
      simp only [h_abs_hyp_36, Finset.sum_add_distrib, ← Finset.mul_sum, h_step_hyp_6248]
    have h_eq_hyp_7622 : ht j * finrank ℚ L = Height.logHeight₁ j := by
      rw [ht]
      field_simp
    have key : (3 * ht j + 444 * log p) * finrank ℚ L =
        3 * Height.logHeight₁ j + 444 * (finrank ℚ L * log p) := by
      rw [← h_eq_hyp_7622]
      ring
    rw [key]
    linarith
  all_goals
    refine Set.Finite.subset (((log_supp_eq_lem_4 hφ).union (fin_place_supp_eq_lem_8 j)).union
      (log_supp_eq_lem_4 hp0)) fun v core_arithmetic_eq_lem_15176 => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact core_arithmetic_eq_lem_15176 (by simp [hc])

end Arithmetic2.Variants.MatrixLinearNs12
