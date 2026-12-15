import Proofs.CoreArithmetic.IntegralPointsNatDegLt

noncomputable section
namespace Arithmetic2.IntegralPoints
open Arithmetic2.D hiding CoreArithmeticNs448 CoreArithmeticNs3798 linear_recurrence_eq_lem_486 PolynomialRingsNs1498 DerivPrimeStruct DerivPrimeStruct2 TensorLiouvilleNs20 PrimeStruct2 PrimeStruct8 PrimeStruct28
open Polynomial

private theorem coeff_eq_lem_896 {K : Type} [Field K] (u : K[X][X]) (h : K[X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  refine ⟨∑ i ∈ u.support, monomial i (u.coeff i / h), ∑ i ∈ u.support, monomial i (u.coeff i % h), ?_,
    fun j => ?_⟩
  · ext1 j
    rw [coeff_add, coeff_C_mul, finset_sum_coeff, finset_sum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · exact (EuclideanDomain.div_add_mod _ _).symm
    · rw [notMem_support_iff.1 hj]; simp
  · rw [finset_sum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · rfl
    · rw [notMem_support_iff.1 hj, EuclideanDomain.zero_mod]

private theorem core_arithmetic_eq_of_deg_lem_2 {K : Type} [Field K] {G x y : K[X][X]} (h : G ∣ x - y)
    (hx : x.degree < G.degree) (hy : y.degree < G.degree) : x = y :=
  sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt h ((degree_sub_le x y).trans_lt (max_lt hx hy)))

theorem core_arithmetic_eq_lem_21172 (h0 : WittSubspaceStruct126) : PrimeStruct50 := by
  unfold PrimeStruct50
  intro K _ _ p _ _ a N G b c Δ hA hp q qs core_arithmetic_eq_lem_856 R R' hrep polynomial_rings_eq_of_mvpoly_poly_lem_560
  unfold WittSubspaceStruct126 at h0
  obtain ⟨hmul, matrix_linear_le_lem_250, hmono, hdt, diff_deriv_eq_lem_12, absDef_164, h_step_hyp_11598, h_step_hyp_18768⟩ := h0 K a
  obtain ⟨r1, r2⟩ := hrep
  obtain ⟨h_step_hyp_61294, h_step_hyp_41758⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hG := hA.monic
  have hpp : p.Prime := Fact.out
  have val_fld_2938 : G ≠ 1 := by
    intro h; have h1 := hA.deg; rw [h, natDegree_one] at h1; have := hA.N2; omega
  have h_zmod_eq_hyp_14 : (Δ ^ p).natDegree = p * Δ.natDegree := natDegree_pow _ _
  have h_nat_deg_ne_zero_hyp_8 : (Δ ^ p).natDegree ≠ 0 := by
    have := hA.nat_deg_lt_lem_12
    have : 0 < p * Δ.natDegree := Nat.mul_pos hpp.pos (by omega)
    omega
  have infPlaceFinPlaceDiscrDef : Δ ^ p ≠ 0 := fun h => h_nat_deg_ne_zero_hyp_8 (by rw [h, natDegree_zero])
  rw [← h_zmod_eq_hyp_14] at h_step_hyp_61294 h_step_hyp_41758
  have hp' : (30 : ℤ) * a * N ^ 2 < p := by exact_mod_cast hp
  have polynomial_rings_lt_lem_106 : (1 : ℤ) ≤ a := by exact_mod_cast hA.a1
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.N2
  have haN : (0 : ℤ) ≤ a * N := by positivity
  have key : (a : ℤ) * N < p := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 30 * N by linarith) haN]
  have h_le_hyp_4774 : (0 : ℤ) ≤ p * a * N := by positivity
  have h_le_hyp_9190 : (1 : ℤ) ≤ a * (N - 1) := by nlinarith
  have h_step_hyp_2520 : (0 : ℤ) ≤ artinGaloisDef_26 p N := Nat.cast_nonneg _
  have CoreArithmeticNs1616 : ConvexMeasureNs1494 a 0 (1 : K[X][X]) := by simpa using h_step_hyp_18768 0 0
  have h_step_hyp_11144 : ∀ (k : ℕ) (n : ℤ) (x : K[X][X]), ConvexMeasureNs1494 a n x → ConvexMeasureNs1494 a (k * n) (x ^ k) := by
    intro k n x hx
    induction k with
    | zero => simpa using CoreArithmeticNs1616
    | succ k ih =>
      rw [pow_succ, show ((k + 1 : ℕ) : ℤ) * n = k * n + n by push_cast; ring]
      exact hmul _ _ _ _ ih hx
  have IsComplexAnalyticEqPred180 : ConvexMeasureNs1494 a (a * N - a) (derivative G) := diff_deriv_eq_lem_12 _ _ hA.wittMvpolyDef_14
  have h_step_hyp_40090 : ConvexMeasureNs1494 a (a * N - 1) (matrix_det_sum_eq_lem G) := hdt _ _ hA.wittMvpolyDef_14
  have h_step_hyp_38162 : ∀ (n : ℤ) (x Y : K[X][X]), C (Δ ^ p) * x = Y → ConvexMeasureNs1494 a n Y →
      ConvexMeasureNs1494 a (n - (Δ ^ p).natDegree) x := fun n x Y h_step_hyp_23250 hY =>
    (h_step_hyp_11598 (n - (Δ ^ p).natDegree) (Δ ^ p) x infPlaceFinPlaceDiscrDef).1 (by rw [sub_add_cancel, h_step_hyp_23250]; exact hY)
  obtain ⟨m, ρ, hu, hρ⟩ := coeff_eq_lem_896 ((b ^ p * qs) %ₘ G) (Δ ^ p)
  have h_step_hyp_912 : ConvexMeasureNs1494 a ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1)) ρ := by
    intro i hi
    have hui : ((b ^ p * qs) %ₘ G).coeff i ≠ 0 := by
      intro h; apply hi; rw [hρ, h, EuclideanDomain.zero_mod]
    have h1 : (ρ.coeff i).natDegree < (Δ ^ p).natDegree := by
      rw [hρ]; exact natDegree_mod_lt _ h_nat_deg_ne_zero_hyp_8
    have h2 := le_natDegree_of_ne_zero hui
    have h3 := natDegree_modByMonic_lt (b ^ p * qs) hG val_fld_2938
    rw [hA.deg] at h3
    have h4 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ (Δ ^ p).natDegree := by exact_mod_cast h1
    have h5 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    nlinarith
  have artin_galois_eq_lem_782 : ∀ x : K[X][X], AdjoinRoot.mk G (x %ₘ G) = AdjoinRoot.mk G x := fun x =>
    AdjoinRoot.mk_eq_mk.2 ⟨-(x /ₘ G), by linear_combination modByMonic_add_div x G⟩
  have hD : AdjoinRoot.mk G (C Δ) ^ p = AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (derivative G) ^ p := by
    rw [AdjoinRoot.mk_eq_mk.2 hA.hb, map_mul, mul_pow]
  have e1 := AdjoinRoot.mk_eq_zero.2 r1
  have e2 := AdjoinRoot.mk_eq_zero.2 r2
  have norm_sum_le_lem_4 := congrArg (AdjoinRoot.mk G) hu
  simp only [map_sub, map_mul, map_pow, map_add, artin_galois_eq_lem_782] at e1 e2 norm_sum_le_lem_4
  have hlt : ∀ x : K[X][X], (C (Δ ^ p) * (x %ₘ G)).degree < G.degree := fun x => by
    rw [degree_C_mul infPlaceFinPlaceDiscrDef]; exact degree_modByMonic_lt _ hG
  have hq : C (Δ ^ p) * ((q - c * m) %ₘ G) = (R + c * ρ) %ₘ G := by
    refine core_arithmetic_eq_of_deg_lem_2 ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, artin_galois_eq_lem_782]
    linear_combination e1 + AdjoinRoot.mk G c * norm_sum_le_lem_4
  have hs : C (Δ ^ p) * ((qs - derivative G ^ p * m) %ₘ G) = (derivative G ^ p * ρ) %ₘ G := by
    refine core_arithmetic_eq_of_deg_lem_2 ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, artin_galois_eq_lem_782]
    linear_combination AdjoinRoot.mk G qs * hD + AdjoinRoot.mk G (derivative G) ^ p * norm_sum_le_lem_4
  have ht : C (Δ ^ p) * ((core_arithmetic_eq_lem_856 - matrix_det_sum_eq_lem G ^ p * m) %ₘ G) = (R' + matrix_det_sum_eq_lem G ^ p * ρ) %ₘ G := by
    refine core_arithmetic_eq_of_deg_lem_2 ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, artin_galois_eq_lem_782]
    linear_combination e2 + AdjoinRoot.mk G (matrix_det_sum_eq_lem G) ^ p * norm_sum_le_lem_4
  have h_step_hyp_42908 : ∀ x : K[X][X], G ∣ x %ₘ G - x := fun x => AdjoinRoot.mk_eq_mk.1 (artin_galois_eq_lem_782 x)
  refine ⟨(q - c * m) %ₘ G, (qs - derivative G ^ p * m) %ₘ G, (core_arithmetic_eq_lem_856 - matrix_det_sum_eq_lem G ^ p * m) %ₘ G, ρ, And.intro ?_ ?_, ?_, ?_, ?_,
    hmono _ _ _ (by rw [h_zmod_eq_hyp_14]; linarith) h_step_hyp_912, by rw [hq]; exact h_step_hyp_42908 _, by rw [hs]; exact h_step_hyp_42908 _, by rw [ht]; exact h_step_hyp_42908 _⟩
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, artin_galois_eq_lem_782]
    linear_combination e1 - AdjoinRoot.mk G c * AdjoinRoot.mk G m * hD
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, artin_galois_eq_lem_782]
    linear_combination e2 - AdjoinRoot.mk G (matrix_det_sum_eq_lem G) ^ p * AdjoinRoot.mk G m * hD
  · have h_step_hyp_780 : ConvexMeasureNs1494 a (p * a * N + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R :=
      hmono _ _ _ (by linarith) h_step_hyp_61294
    have W := h_step_hyp_38162 _ _ _ hq (absDef_164 N _ G _ hG hA.deg hA.wittMvpolyDef_14 (matrix_linear_le_lem_250 _ _ _ h_step_hyp_780 (hmul _ _ _ _ hA.cont_eq_lem_72 h_step_hyp_912)).1).1
    refine hmono _ _ _ ?_ W
    unfold D.PolynomialRingsNs1498; push_cast; nlinarith
  · have W := h_step_hyp_38162 _ _ _ hs (absDef_164 N _ G _ hG hA.deg hA.wittMvpolyDef_14 (hmul _ _ _ _ (h_step_hyp_11144 p _ _ IsComplexAnalyticEqPred180) h_step_hyp_912)).1
    refine hmono _ _ _ ?_ W
    unfold D.PolynomialRingsNs1498; push_cast; nlinarith
  · have h_step_hyp_780 : ConvexMeasureNs1494 a (p * (a * N - 1) + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R' :=
      hmono _ _ _ (by nlinarith) h_step_hyp_41758
    have W := h_step_hyp_38162 _ _ _ ht
      (absDef_164 N _ G _ hG hA.deg hA.wittMvpolyDef_14 (matrix_linear_le_lem_250 _ _ _ h_step_hyp_780 (hmul _ _ _ _ (h_step_hyp_11144 p _ _ h_step_hyp_40090) h_step_hyp_912)).1).1
    refine hmono _ _ _ ?_ W
    unfold D.PolynomialRingsNs1498; push_cast; nlinarith

end Arithmetic2.IntegralPoints
