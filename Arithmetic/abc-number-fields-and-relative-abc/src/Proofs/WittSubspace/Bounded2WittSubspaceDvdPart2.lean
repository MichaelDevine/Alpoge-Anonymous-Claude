import Proofs.WittSubspace.Bounded2ConvexMeasureNs1442Part2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70

namespace WittSubspaceNs506

theorem witt_subspace_dvd_of_prime_coprime_lem {F : Type} [Field F] [NumberField F] {u : 𝓞 F} {p : ℕ} (hp : p.Prime)
    (hu : u ≠ 0) (h : IsCoprime u (p : 𝓞 F)) : ¬ (p : ℤ) ∣ Algebra.norm ℤ u := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hN : Nat.card (𝓞 F ⧸ Ideal.span {u}) = (Algebra.norm ℤ u).natAbs := by
    rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have coeff_ne_zero_of_val_lem : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hu)
  have : Finite (𝓞 F ⧸ Ideal.span {u}) := Nat.finite_of_card_ne_zero (hN ▸ coeff_ne_zero_of_val_lem)
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 F ⧸ Ideal.span {u}) p
    (hN ▸ Int.natCast_dvd.1 hdvd)
  obtain ⟨a, b, hab⟩ := h
  have hu0 : Ideal.Quotient.mk (Ideal.span {u}) u = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self u)
  have hunit : Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) = 1 := by
    have := congrArg (Ideal.Quotient.mk (Ideal.span {u})) hab
    simpa [hu0] using this
  have hpx : (p : 𝓞 F ⧸ Ideal.span {u}) * x = 0 := by
    rw [← nsmul_eq_mul]; exact hx ▸ addOrderOf_nsmul_eq_zero x
  have : x = 0 := by
    calc x = Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) * x := by
          rw [hunit, one_mul]
      _ = 0 := by rw [mul_assoc, hpx, mul_zero]
  rw [this, addOrderOf_zero] at hx
  exact hp.one_lt.ne hx

theorem witt_subspace_le_of_inf_place_abs_lem {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) {s : F} {c : ℤ}
    {Q H : ℝ}
    (h1 : Q ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house s ≤ Q) :
    Q / 2 ≤ w (s - c) ∧ w (s - c) ≤ H * Q + Q / 2 := by
  have hw : w (s - c) = ‖w.embedding s - (c : ℂ)‖ := by
    rw [← InfinitePlace.norm_embedding_eq, map_sub, map_intCast]
  have hc : ‖(c : ℂ)‖ = |(c : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hh := norm_embedding_le_house s w.embedding
  rw [hw]
  constructor
  · have := norm_sub_norm_le (c : ℂ) (w.embedding s)
    rw [norm_sub_rev] at this
    linarith
  · have := norm_sub_le (w.embedding s) (c : ℂ)
    linarith

theorem log_le_of_abs_lem_8 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {c : ℤ} {Q H : ℕ} (hQ : 0 < Q)
    (h1 : (Q : ℝ) ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house (s : F) ≤ Q) :
    Real.log Q - Real.log 2 ≤ logNorm (s - (c : 𝓞 F)) ∧ logNorm (s - (c : 𝓞 F)) ≤
        Real.log Q + Real.log (2 * H) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hH : (1 : ℝ) ≤ H := by
    by_contra! hH
    nlinarith
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| = ∏ w : InfinitePlace F,
      w ((s : F) - c) ^ w.mult := by
    have e : (s : F) - c = ((s - (c : 𝓞 F) : 𝓞 F) : F) := by simp
    rw [e, InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have hb := fun w : InfinitePlace F => witt_subspace_le_of_inf_place_abs_lem w h1 h2 hs
  have deriv_coeff_nat_deg_le_lem_6 : ∀ x : ℝ, ∏ w : InfinitePlace F, x ^ w.mult = x ^ Module.finrank ℚ F := fun x => by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have lo : (Q / 2 : ℝ) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| := by
    rw [hn, ← deriv_coeff_nat_deg_le_lem_6]
    gcongr with w
    exact (hb w).1
  have hi : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| ≤
      (2 * H * Q : ℝ) ^ Module.finrank ℚ F := by
    rw [hn, ← deriv_coeff_nat_deg_le_lem_6]
    gcongr with w
    linarith [(hb w).2]
  unfold logNorm Arithmetic2.artinGaloisDef
  constructor
  · rw [le_div_iff₀ hd, ← Real.log_div (by positivity) (by norm_num), mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (lo.trans (le_max_right _ _))
  · rw [div_le_iff₀ hd, ← Real.log_mul (by positivity) (by positivity), mul_comm, ← Real.log_pow]
    refine Real.log_le_log (by positivity)
        (max_le (one_le_pow₀ ?_) (by rw [mul_comm (Q : ℝ)]; exact hi))
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith

theorem abs_le_lem_2132 {A : ConvexMeasureReductionNs} {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) : norm_integral_eq_of_measurable_lem y ≤ R :=
  (convex_measure_iff_lem_166.2 hy).computable_exists_lem_38.abs_le_lem_2132 R.cast_nonneg A.mass_2.le

theorem matrix_linear_le_lem_668 {A : ConvexMeasureReductionNs} {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ R :=
  (FilteredRingGrading.matrix_linear_le_lem_668 (L := A.M.Sub Unit) A.mass_2 y).trans (abs_le_lem_2132 hy)

theorem abs_le_lem_1222 {A : ConvexMeasureReductionNs} {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) : |y.integrable_integral_eq_of_tendsto_lem| ≤ R :=
  (FilteredRingGrading.abs_le_lem_1098 (L := A.M.Sub Unit) A.mass_2 y).trans (abs_le_lem_2132 hy)

theorem sum_le_of_abs_lem_28 {k : ℕ} (t L B : ℝ) (x M : Fin k → ℝ) (hx : ∀ v, |x v - t| ≤ L)
    (hM : ∀ v, |M v| ≤ B) :
    -∑ v, x v * M v ≤ -t * ∑ v, M v + k * (L * B) := by
  have h : ∀ v, -(x v * M v) ≤ -t * M v + L * B := fun v => by
    have e : x v * M v = t * M v + (x v - t) * M v := by ring
    have := neg_abs_le ((x v - t) * M v)
    rw [abs_mul] at this
    have := mul_le_mul (hx v) (hM v) (abs_nonneg _) ((abs_nonneg _).trans (hx v))
    linarith
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h v
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

theorem log_abs_le_lem_158 (F : Type) [Field F] [NumberField F] (K : ℕ) :
    ∑ j ∈ Finset.range (2 * K), finrankLogDef_12 F (j + 2) 1 + ∑ j ∈ Finset.range (2 * K),
        finrankLogDef_12 F (2 * j + 1) j ≤
      60 * (K : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ F)) ^ 2 + 8 * K * coreArithmeticDef_2634 (4 * K + 1) := by
  set l := 1 + Real.log (Module.finrank ℚ F) with h_step_hyp_316
  have hl : 1 ≤ l := by
    have : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have := Real.log_nonneg this
    linarith
  have ideal_iff_lem_88 : 0 ≤ coreArithmeticDef_2634 (4 * K + 1) := by
    unfold coreArithmeticDef_2634
    exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]))
  have one : ∀ j ∈ Finset.range (2 * K), finrankLogDef_12 F (j + 2) 1 + finrankLogDef_12 F (2 * j + 1) j ≤
      30 * K * l ^ 2 + 4 * coreArithmeticDef_2634 (4 * K + 1) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have h_step_hyp_45132 : (j : ℝ) + 1 ≤ 2 * K := by exact_mod_cast hj
    have m1 := mono_abs_le_lem_30 (show j + 2 ≤ 4 * K + 1 by omega)
    have log_sum_prod_exists_lem := mono_abs_le_lem_30 (show 2 * j + 1 ≤ 4 * K + 1 by omega)
    unfold finrankLogDef_12 idealFinrankLogDef
    push_cast
    rw [← h_step_hyp_316]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have a1 := mul_le_mul_of_nonneg_left h_step_hyp_45132 (sq_nonneg l)
    have a2 : l ≤ l ^ 2 := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 6 * j + 6)
    have polynomial_rings_le_lem_1128 := mul_le_mul_of_nonneg_left h_step_hyp_45132 (by positivity : (0 : ℝ) ≤ 6 * l ^ 2)
    nlinarith
  have := Finset.sum_le_card_nsmul _ _ _ one
  rw [← Finset.sum_add_distrib]
  refine this.trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  nlinarith

theorem log_abs_le_lem_134 (K : ℕ) : (K : ℝ) * coreArithmeticDef_2634 (4 * K + 1) ≤ 20 * (K : ℝ) ^ 2 * Real.log (2 * K) := by
  rcases K.eq_zero_or_pos with rfl | hK
  · simp
  have h : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h₁ : Real.log (2 * (4 * K + 1)) ≤ 4 * Real.log (2 * K) := by
    have : (K : ℝ) ≤ K ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * K + 1)) ≤ Real.log ((2 * K) ^ 4) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = 4 * Real.log (2 * K) := by rw [Real.log_pow]; norm_num
  have h₂ : coreArithmeticDef_2634 (4 * K + 1) ≤ 5 * K * (4 * Real.log (2 * K)) := by
    rw [coreArithmeticDef_2634, show ((4 * K + 1 : ℕ) : ℝ) = 4 * K + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  have := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ K)
  nlinarith

theorem coprime_prop_of_prime_lem_2 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {q m H : ℕ} {c : ℤ}
    (hq : q.Prime)
    (hH : H < q) (hc : c ≠ 0) (h_le_hyp_11060 : |c| ≤ H) (hcop : IsCoprime s ((q : 𝓞 F) ^ m))
    (hs : 2 * house (s : F) ≤ (q : ℝ) ^ m) : IsCoprime (s - c * ((q ^ m : ℕ) : 𝓞 F)) (q : 𝓞 F) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have s0 : s = 0 := by
      by_contra h
      have := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe s) (by simpa using h)
      norm_num at hs
      linarith
    have core_arithmetic_eq_of_prime_lem_4 : IsCoprime c (q : ℤ) := by
      have hab : c.natAbs ≤ H := by rw [Int.abs_eq_natAbs] at h_le_hyp_11060; omega
      have hpos : 0 < c.natAbs := Int.natAbs_pos.2 hc
      have nd : ¬ q ∣ c.natAbs := fun h => by have := Nat.le_of_dvd hpos h; omega
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
      exact ((Nat.Prime.coprime_iff_not_dvd hq).2 nd).symm
    simpa [s0] using (core_arithmetic_eq_of_prime_lem_4.neg_left.map (Int.castRingHom (𝓞 F)))
  · have h1 : IsCoprime s (q : 𝓞 F) := hcop.of_isCoprime_of_dvd_right (dvd_pow_self _ hm.ne')
    have e : s - c * ((q ^ m : ℕ) : 𝓞 F) = s + (q : 𝓞 F) * (-(c * (q : 𝓞 F) ^ (m - 1))) := by
      rw [show m = m - 1 + 1 by omega]
      push_cast
      rw [pow_succ]
      ring
    rw [e]
    exact h1.add_mul_left_left _

theorem matrix_eq_lem_1346 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] :
    A.B.IsPolynomialRingsExistsPred102 ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (CoreArithmeticNs1216.core_arithmetic_eq_lem_12322 CoreArithmeticNs1216.convex_measure_eq_zero_lem_876 (A.B.prop_fld_224 ℓ ⊥).1 bot_le
    (by rw [(A.B.prop_fld_224 ℓ ⊥).2, CoreArithmeticNs1216.core_arithmetic_eq_zero_lem_786, ConvexMeasureNs826.convex_measure_eq_zero_lem_754])).symm

end WittSubspaceNs506

open WittSubspaceNs506 in
theorem witt_subspace_eq_lem_2982 : WittSubspaceNs506 := by
  intro h_step_hyp_6654 h_step_hyp_7826 hDiv h_step_hyp_61088 core_arithmetic_le_lem_4802 h_step_hyp_61142 h_step_hyp_24732 A hA
  refine ⟨fun C s Q hs hQ => ⟨(core_arithmetic_le_lem_4802 A C s Q hs hQ).1, (core_arithmetic_le_lem_4802 A C s Q hs hQ).2.1⟩, ?_, fun C =>
      h_step_hyp_24732 A C⟩
  intro k R H N z C q m R' s y hy hyR h_le_hyp_4384 hN hcop h_step_hyp_7268
  set Q : ℕ := (q : ℕ) ^ m with h_step_hyp_55996
  set n := (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 y
  have hQ : 0 < Q := pow_pos q.2.pos m
  have h_eq_hyp_6570 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have matrix_linear_eq_lem_12664 : ((Q : ℕ) : ℝ) = ((q : ℕ) : ℝ) ^ m := by simp [h_step_hyp_55996]
  have core_arithmetic_le_lem_1142 : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0 := ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 y y).2.1
  have hst : A.B.IsStable q n := hA.1.nu q y hy
  have infPlaceFinPlaceDiscrDef := house_nonneg (s : A.F)
  have hs : ∀ v, s ≠ N v * Q := fun v e => by
    have h1 : house (s : A.F) = |((N v * Q : ℤ) : ℝ)| := by
      have c : (((N v : A.CoreArithmeticNs16) * (Q : A.CoreArithmeticNs16) : A.CoreArithmeticNs16) : A.F) = ((N v * Q : ℤ) : A.F) := by simp
      rw [e, c, house_intCast, Int.cast_abs]
    have h2 : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos h_eq_hyp_6570] at h1
    rw [← matrix_linear_eq_lem_12664] at h_step_hyp_7268
    nlinarith
  have h_coprime_hyp_12 : IsCoprime s (Q : A.CoreArithmeticNs16) := by simpa [h_step_hyp_55996] using hcop
  have discrLogAbsDef_8 : house (s : A.F) ≤ Q := by rw [matrix_linear_eq_lem_12664]; linarith
  have h_step_hyp_38392 : ∀ e, A.B.toConvexMeasureNs210.ConvexMeasureNs104 (C.E.polynomialRingsDef_1168 e) :=
      fun e => (C.E.matrix_linear_prop_lem_1748 (fun v => (C.E.fin v).2) e e).2
  obtain ⟨fin, convexMeasureDef_462, mean, steps, h_step_hyp_39604⟩ := core_arithmetic_le_lem_4802 A C s Q hs hQ
  obtain ⟨𝔓, x, h_step_hyp_63464, hx, tor⟩ := h_step_hyp_61142 A C s Q hA hs hQ h_coprime_hyp_12
  have h_step_hyp_38184 : q ∉ 𝔓 := fun hq => by
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_63464 q hq
    have hu : s - (N v : A.CoreArithmeticNs16) * (Q : A.CoreArithmeticNs16) ≠ 0 := sub_ne_zero.2 (hs v)
    refine witt_subspace_dvd_of_prime_coprime_lem q.2 hu ?_ core_arithmetic_eq_lem_15176
    exact coprime_prop_of_prime_lem_2 q.2 h_le_hyp_4384 (hN v) (C.le v) hcop h_step_hyp_7268
  have hsum := h_step_hyp_6654 A q n (coreArithmeticDef_210 C s Q) (k * R) core_arithmetic_le_lem_1142 fin convexMeasureDef_462
  have h_step_hyp_7254 := h_step_hyp_7826 A C.E q n core_arithmetic_le_lem_1142
  have ev := fun j => h_step_hyp_61088 A q n s Q j (C.E.polynomialRingsDef_1168 (j + 1)) 𝔓 hA hst hQ h_coprime_hyp_12 discrLogAbsDef_8 (h_step_hyp_38392 _) h_step_hyp_38184
  have val_iff_lem_160 := fun j => hDiv A q n s Q j (C.E.polynomialRingsDef_1168 j) hA hst hQ h_coprime_hyp_12 discrLogAbsDef_8 (h_step_hyp_38392 _)
  have step : ∀ j : ℕ, -logPrimeDef_4 A q n ((coreArithmeticDef_210 C s Q).step (((k * R : ℕ) : ℝ) - j)) ≤
      logPrimeDef_4 A q n (C.E.polynomialRingsDef_1168 j) - logPrimeDef_4 A q n (C.E.polynomialRingsDef_1168 (j + 1)) -
      Real.log Q * (ConvexMeasureNs826.matrixLinearDef_900 (C.E.polynomialRingsDef_1168 j) - j * ConvexMeasureNs826.matrixLinearDef_900
          ((coreArithmeticDef_210 C s Q).step (((k * R : ℕ) : ℝ) - j))) -
      ∑ ℓ ∈ 𝔓, Real.log ℓ * (A.B.primeMatrixPrimeDef ℓ (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1))
          (C.E.polynomialRingsDef_1168 (j + 1))).toReal +
      (finrankLogDef_12 A.F (j + 2) 1 + finrankLogDef_12 A.F (2 * j + 1) j) := by
    intro j
    have e := ev j
    have d := val_iff_lem_160 j
    obtain ⟨hk, hi⟩ := steps j
    dsimp only at e
    rw [hk, hi] at e
    linarith
  have A1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 * (k * R))) => step j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum] at A1
  have matrix_linear_mem_lem_122 : ∑ j ∈ Finset.range (2 * (k * R)), logPrimeDef_4 A q n (C.E.polynomialRingsDef_1168 j) -
      ∑ j ∈ Finset.range (2 * (k * R)), logPrimeDef_4 A q n (C.E.polynomialRingsDef_1168 (j + 1)) =
      logPrimeDef_4 A q n (C.E.polynomialRingsDef_1168 0) - logPrimeDef_4 A q n (C.E.polynomialRingsDef_1168 (2 * (k * R))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_range_sub' _ _
  simp only [Finset.sum_sub_distrib] at h_step_hyp_39604
  rw [← hsum, matrix_linear_mem_lem_122, h_step_hyp_39604] at A1
  have h_eq_hyp_1778 : C.E.PolynomialRingsNs1248 = k * R := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, C.range]
  rw [h_eq_hyp_1778, C.convex_measure_eq_lem_4866] at h_step_hyp_7254
  simp only [C.convexMeasureDef_462, Finset.sum_neg_distrib] at h_step_hyp_7254
  have artin_galois_eq_zero_lem_292 : logPrimeDef_4 A q n (C.E.polynomialRingsDef_1168 0) ≤ 0 := by
    have d0 := A.dg.nonpos _ (h_step_hyp_38392 0)
    have matrix_linear_eq_lem_4104 : A.B.primePrimeDef_26 q (C.E.polynomialRingsDef_1168 0) n = 0 := by
      rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 (C.E.polynomialRingsDef_1168 0) ⊥, CoreArithmeticNs2482.primePrimeDef_26, matrix_eq_lem_1346, Closed2.card_abs_eq_zero_lem_12 n.pt.2]
    unfold logPrimeDef_4
    rw [matrix_linear_eq_lem_4104, mul_zero, add_zero]
    exact d0
  have artin_galois_eq_lem_4962 := log_abs_le_lem_158 A.F (k * R)
  have h_eq_hyp_982 := log_abs_le_lem_134 (k * R)
  set f := coreArithmeticDef_210 C s Q with hf
  set t := Real.log (Q : ℝ) with ht
  set L := Real.log (2 * (H : ℝ)) with h_log_abs_hyp_20
  have hK : (((k * R : ℕ)) : ℝ) = k * R := by push_cast; ring
  rw [hK] at h_step_hyp_7254 artin_galois_eq_lem_4962 h_eq_hyp_982
  have h_step_hyp_41922 : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R := fun v => by
    have := C.E.int v
    rwa [C.convexMeasureDef_462, C.range] at this
  have hmf := abs_le_lem_1222 convexMeasureDef_462
  have submodule_le_lem_172 := matrix_linear_le_lem_668 convexMeasureDef_462
  rw [hK] at hmf submodule_le_lem_172
  have h_le_hyp_4022 : 0 ≤ L := by
    have := Real.log_natCast_nonneg (2 * H)
    push_cast at this
    exact this
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_hyp_14068 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h_step_hyp_28732 : ∀ v, |x v - t| ≤ (k + 1) * L := fun v => by
    have h_step_hyp_38658 : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    have h_abs_hyp_8 : |(N v : ℝ)| ≤ H := by exact_mod_cast C.le v
    have sqrtNormIntegralDef : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have h1 : (Q : ℝ) ≤ |((N v * Q : ℤ) : ℝ)| := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos h_eq_hyp_6570]
      exact le_mul_of_one_le_left h_eq_hyp_6570.le h_step_hyp_38658
    have h2 : |((N v * Q : ℤ) : ℝ)| ≤ H * Q := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos h_eq_hyp_6570]
      exact mul_le_mul_of_nonneg_right h_abs_hyp_8 h_eq_hyp_6570.le
    obtain ⟨lo, hi⟩ := log_le_of_abs_lem_8 (s := s) hQ h1 h2 (by rw [matrix_linear_eq_lem_12664]; exact h_step_hyp_7268)
    have cast : s - ((N v * Q : ℤ) : A.CoreArithmeticNs16) = s - (N v : A.CoreArithmeticNs16) * (Q : A.CoreArithmeticNs16) := by push_cast; ring
    rw [cast] at lo hi
    obtain ⟨x1, core_arithmetic_le_lem_5742⟩ := hx v
    have := mul_nonneg core_arithmetic_exists_lem_758 h_le_hyp_4022
    rw [abs_le]
    constructor <;> linarith
  have hM : ∀ v, |(k * R + f.integrable_integral_eq_of_tendsto_lem) * (R - (z v).integrable_integral_eq_of_tendsto_lem) - norm_integral_eq_of_measurable_lem f.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254| ≤
      5 * (k * R) * R :=
    fun v => by
    have a1 : |k * R + f.integrable_integral_eq_of_tendsto_lem| ≤ 2 * (k * R) :=
        (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)]; linarith)
    have a2 : |R - (z v).integrable_integral_eq_of_tendsto_lem| ≤ 2 * R :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg h_step_hyp_14068]; linarith [abs_le_lem_1222 (h_step_hyp_41922 v)])
    have a3 := matrix_linear_le_lem_668 (h_step_hyp_41922 v)
    have p1 := mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul submodule_le_lem_172 a3 (convex_measure_eq_zero_lem_728 _) (by positivity)
    have core_arithmetic_ne_zero_lem_70 := mul_nonneg (convex_measure_eq_zero_lem_728 f.matrix_linear_eq_lem_3254) (convex_measure_eq_zero_lem_728 (z v).matrix_linear_eq_lem_3254)
    rw [← abs_mul] at p1
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg core_arithmetic_ne_zero_lem_70]
    linarith
  have key := sum_le_of_abs_lem_28 t ((k + 1) * L) (5 * (k * R) * R) x
    (fun v => (k * R + f.integrable_integral_eq_of_tendsto_lem) * (R - (z v).integrable_integral_eq_of_tendsto_lem) - norm_integral_eq_of_measurable_lem f.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254) h_step_hyp_28732 hM
  have matrix_sum_mem_lem_16 : ∑ v, ((k * R + f.integrable_integral_eq_of_tendsto_lem) * (R - (z v).integrable_integral_eq_of_tendsto_lem) - norm_integral_eq_of_measurable_lem f.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254) =
      (k * R + f.integrable_integral_eq_of_tendsto_lem) * (k * R - f.integrable_integral_eq_of_tendsto_lem) - norm_integral_eq_of_measurable_lem f.matrix_linear_eq_lem_3254 * ∑ v, norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  rw [matrix_sum_mem_lem_16] at key
  have h_step_hyp_16176 := FilteredRingGrading.convex_measure_eq_lem_4926 (L := A.M.Sub Unit) A.mass_2 f
  have alg : -t * (norm_integral_eq_of_measurable_lem f ^ 2 - (k * R) ^ 2) - t * ((k * R + f.integrable_integral_eq_of_tendsto_lem) * (k * R - f.integrable_integral_eq_of_tendsto_lem) -
      norm_integral_eq_of_measurable_lem f.matrix_linear_eq_lem_3254 * ∑ v, norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254) = t * (norm_integral_eq_of_measurable_lem f.matrix_linear_eq_lem_3254 * (∑ v, norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem f.matrix_linear_eq_lem_3254)) := by
    rw [show norm_integral_eq_of_measurable_lem f ^ 2 = norm_integral_eq_of_measurable_lem f.matrix_linear_eq_lem_3254 ^ 2 + f.integrable_integral_eq_of_tendsto_lem ^ 2 by linarith]
    ring
  have h_log_hyp_64 : t = m * Real.log (q : ℕ) := by rw [ht, matrix_linear_eq_lem_12664, Real.log_pow]
  have core_arithmetic_eq_lem_1694 : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rcases k.eq_zero_or_pos with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      exact pow_le_pow_right₀ this (by norm_num)
  have hmid : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) ≤ 10 * (k ^ 3 * R ^ 2 * L) := by
    have := mul_nonneg (sub_nonneg.2 core_arithmetic_eq_lem_1694) (mul_nonneg (sq_nonneg (R : ℝ)) h_le_hyp_4022)
    have e : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) =
        5 * (k ^ 3 * R ^ 2 * L) + 5 * (k ^ 2 * R ^ 2 * L) := by ring
    linarith
  have h_log_le_hyp_182 : 0 ≤ Real.log (2 * k * R) := by
    have := Real.log_natCast_nonneg (2 * k * R)
    push_cast at this
    exact this
  have hHK : ((k : ℝ) * R) ^ 2 * Real.log (2 * H * (k * R)) ≤ k ^ 3 * R ^ 2 * L +
      ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by
    rcases Nat.eq_zero_or_pos (k * R) with h0 | h1
    · have : (k : ℝ) * R = 0 := by exact_mod_cast h0
      have h3 := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3 * R ^ 2) h_le_hyp_4022
      rw [this]
      linarith
    · have schemes_curves_mem_lem_272 : 1 ≤ k := Nat.pos_of_ne_zero fun e => by simp [e] at h1
      have hH : (1 : ℝ) ≤ H := by
        have h3 : (1 : ℤ) ≤ H := (Int.one_le_abs (hN ⟨0, schemes_curves_mem_lem_272⟩)).trans (C.le ⟨0, schemes_curves_mem_lem_272⟩)
        exact_mod_cast h3
      have hKr : (1 : ℝ) ≤ k * R := by exact_mod_cast h1
      have e : Real.log (2 * H * (k * R)) = L + Real.log (k   * R) := by
        rw [h_log_abs_hyp_20, Real.log_mul (by positivity) (by positivity)]
      have e2 : Real.log ((k : ℝ) * R) ≤ Real.log (2 * k *    R) :=
          Real.log_le_log (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_1694 (mul_nonneg (sq_nonneg (R : ℝ)) h_le_hyp_4022)
      rw [e]
      have := mul_le_mul_of_nonneg_left e2 (sq_nonneg ((k     : ℝ) * R))
      linarith
  have h_sum_hyp_8 : 0 ≤ logDef_2 2000 k R H := by unfold logDef_2; positivity
  have h_le_hyp_7422 : logDef_2 2000 k R H ≤ (k + 1) * logDef_2 2000 k R H :=
      le_mul_of_one_le_left h_sum_hyp_8 (by linarith)
  have h_step_hyp_36490 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  have hsq : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by positivity
  have hdl : 0 ≤ ((k : ℝ) * R) ^ 2 * finrankLogDef_6 A.F := by unfold finrankLogDef_6; positivity
  have h_step_hyp_48498 : logDef_2 2000 k R H = 2000 * ((k : ℝ) ^ 3 * R ^ 2 * L) + 2000 *
      (((k : ℝ) * R) ^ 2 * Real.log (2 * k * R)) := by
    unfold logDef_2; ring
  have h_log_eq_hyp_42 : ((k : ℝ) * R) ^ 2 * finrankLogDef_6 A.F =
      100 * ((k : ℝ) ^ 2 * R ^ 2 * (1 + Real.log (Module.finrank ℚ A.F)) ^ 2) := by
    unfold finrankLogDef_6; ring
  rw [show (2 : ℝ) * (k * R) = 2 * k * R by ring] at h_eq_hyp_982
  rw [← h_log_hyp_64]
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
