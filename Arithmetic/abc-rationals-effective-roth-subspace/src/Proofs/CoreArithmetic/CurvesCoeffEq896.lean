import Proofs.CoreArithmetic.CurvesMvpolyPolyEq

noncomputable section
namespace ExplicitBounds.Curves
open Polynomial

private theorem coeff_eq_lem_896 {K : Type} [Field K] (u : K[X][X]) (h : K[X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  refine ⟨∑ i ∈ u.support, monomial i (u.coeff i / h),
    ∑ i ∈ u.support, monomial i (u.coeff i % h), ?_, fun j => ?_⟩
  · ext1 j
    rw [coeff_add, coeff_C_mul, finsetSum_coeff, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · exact (EuclideanDomain.div_add_mod _ _).symm
    · rw [notMem_support_iff.1 hj]; simp
  · rw [finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · rfl
    · rw [notMem_support_iff.1 hj, EuclideanDomain.zero_mod]

private theorem core_arithmetic_prop_lem_1518 {K : Type} [Field K] {a : ℕ} {n : ℤ} {x : K[X][X]}
    (hx : CombinatoricsGraphNs552 a n x) (k : ℕ) : CombinatoricsGraphNs552 a (k * n) (x ^ k) := by
  induction k with
  | zero => simpa using CombinatoricsGraphNs552.coeff_nat_deg_exists_lem_2 (K := K) (a := a) 0 0
  | succ k ih => simpa [pow_succ, add_mul] using ih.mul hx

theorem core_arithmetic_prop_of_prime_lem_66 {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : DerivDerivIrredStruct p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {q qs core_arithmetic_eq_lem_856 R R' : K[X][X]}
    (h : CoreArithmeticNs2784 p G b c Δ q qs core_arithmetic_eq_lem_856 R R') (hR : IsPolynomialRingsEqPred902 p a N 0 R R') :
    ∃ q' h_step_hyp_59804 h_step_hyp_35726 : K[X][X], CoreArithmeticNs2784 p G b c Δ q' h_step_hyp_59804 h_step_hyp_35726 R R' ∧
      CombinatoricsGraphNs552 a (polynomialRingsDef_322 p a N : ℕ) q' ∧
      CombinatoricsGraphNs552 a ((polynomialRingsDef_322 p a N : ℤ) - (a + 1) * p) h_step_hyp_59804 ∧
      CombinatoricsGraphNs552 a ((polynomialRingsDef_322 p a N : ℤ) - 2 * p) h_step_hyp_35726 := by
  obtain ⟨r1, r2⟩ := h
  obtain ⟨h_step_hyp_61294, h_step_hyp_41758⟩ := hR
  have hG := hA.monic
  have hpp : p.Prime := Fact.out
  have polynomial_rings_lt_lem_106 := hA.one_le
  have hN2 := hA.two_le
  have val_fld_2938 : G ≠ 1 := by
    rintro rfl; have := hA.natDegree_eq; rw [natDegree_one] at this; omega
  have h_zmod_eq_hyp_14 : (Δ ^ p).natDegree = p * (a * N * (N - 1)) := by
    rw [natDegree_pow, hA.nat_deg_eq_fld]
  have h_nat_deg_ne_zero_hyp_8 : (Δ ^ p).natDegree ≠ 0 := by
    rw [h_zmod_eq_hyp_14]
    exact (Nat.mul_pos hpp.pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))).ne'
  have infPlaceFinPlaceDiscrDef : Δ ^ p ≠ 0 := fun h => h_nat_deg_ne_zero_hyp_8 (by rw [h, natDegree_zero])
  rw [← h_zmod_eq_hyp_14] at h_step_hyp_61294 h_step_hyp_41758
  have hp' : (12 : ℤ) * a * N ^ 2 < p := by exact_mod_cast hp
  have h_le_hyp_6916 : (1 : ℤ) ≤ a := by exact_mod_cast polynomial_rings_lt_lem_106
  have h_eq_hyp_1908 : (2 : ℤ) ≤ N := by exact_mod_cast hN2
  have haN : (0 : ℤ) ≤ a * N := by positivity
  have key : (a : ℤ) * N < p := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 12 * N by linarith) haN]
  have h_le_hyp_4774 : (0 : ℤ) ≤ p * a * N := by positivity
  have h_le_hyp_9190 : (1 : ℤ) ≤ a * (N - 1) := by nlinarith
  have IsComplexAnalyticEqPred180 : CombinatoricsGraphNs552 a (a * N - a) (derivative G) := hA.val_fld_2416.deriv_coeff_eq_lem_20
  have h_step_hyp_40090 : CombinatoricsGraphNs552 a (a * N - 1) (derivDef_132 G) := hA.val_fld_2416.core_arithmetic_prop_lem_1600
  have h_step_hyp_38162 : ∀ (n : ℤ) (x Y : K[X][X]), C (Δ ^ p) * x = Y → CombinatoricsGraphNs552 a n Y →
      CombinatoricsGraphNs552 a (n - (Δ ^ p).natDegree) x := fun n x Y h_step_hyp_23250 hY =>
    (CombinatoricsGraphNs552.nat_deg_iff_lem_4 infPlaceFinPlaceDiscrDef).1 (by rw [sub_add_cancel, h_step_hyp_23250]; exact hY)
  have absDef_164 : ∀ {n : ℤ} {u : K[X][X]}, CombinatoricsGraphNs552 a n u → CombinatoricsGraphNs552 a n (u %ₘ G) := fun hu =>
    (CombinatoricsGraphNs552.core_arithmetic_prop_of_nat_deg_lem_8 hG hA.natDegree_eq hA.val_fld_2416 hu).1
  obtain ⟨m, ρ, hu, hρ⟩ := coeff_eq_lem_896 ((b ^ p * qs) %ₘ G) (Δ ^ p)
  have h_step_hyp_912 : CombinatoricsGraphNs552 a ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1)) ρ := by
    intro i hi
    have hui : ((b ^ p * qs) %ₘ G).coeff i ≠ 0 := by
      intro h; apply hi; rw [hρ, h, EuclideanDomain.zero_mod]
    have h1 : (ρ.coeff i).natDegree < (Δ ^ p).natDegree := by
      rw [hρ]; exact natDegree_mod_lt _ h_nat_deg_ne_zero_hyp_8
    have h2 := le_natDegree_of_ne_zero hui
    have h3 := natDegree_modByMonic_lt (b ^ p * qs) hG val_fld_2938
    rw [hA.natDegree_eq] at h3
    have h4 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ (Δ ^ p).natDegree := by exact_mod_cast h1
    have h5 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    nlinarith
  have artin_galois_eq_lem_782 : ∀ x : K[X][X], AdjoinRoot.mk G (x %ₘ G) = AdjoinRoot.mk G x := fun x =>
    AdjoinRoot.mk_eq_mk.2 ⟨-(x /ₘ G), by linear_combination modByMonic_add_div x G⟩
  have hD : AdjoinRoot.mk G (C Δ) ^ p =
      AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (derivative G) ^ p := by
    rw [AdjoinRoot.mk_eq_mk.2 hA.deriv_dvd_fld, map_mul, mul_pow]
  have e1 := AdjoinRoot.mk_eq_zero.2 r1
  have e2 := AdjoinRoot.mk_eq_zero.2 r2
  have norm_sum_le_lem_4 := congrArg (AdjoinRoot.mk G) hu
  simp only [map_sub, map_mul, map_pow, map_add, artin_galois_eq_lem_782] at e1 e2 norm_sum_le_lem_4
  have hlt : ∀ x : K[X][X], (C (Δ ^ p) * (x %ₘ G)).degree < G.degree := fun x => by
    rw [degree_C_mul infPlaceFinPlaceDiscrDef]; exact degree_modByMonic_lt _ hG
  have heq : ∀ x y : K[X][X], AdjoinRoot.mk G (C (Δ ^ p) * x - y) = 0 →
      C (Δ ^ p) * (x %ₘ G) = y %ₘ G := fun x y hxy => by
    refine sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt ?_
      ((degree_sub_le _ _).trans_lt (max_lt (hlt x) (degree_modByMonic_lt _ hG))))
    rw [← AdjoinRoot.mk_eq_zero]; simpa only [map_sub, map_mul, artin_galois_eq_lem_782] using hxy
  have hq : C (Δ ^ p) * ((q - c * m) %ₘ G) = (R + c * ρ) %ₘ G := heq _ _ (by
    simp only [map_sub, map_mul, map_pow, map_add]
    linear_combination e1 + AdjoinRoot.mk G c * norm_sum_le_lem_4)
  have hs : C (Δ ^ p) * ((qs - derivative G ^ p * m) %ₘ G) = (derivative G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow]
      linear_combination AdjoinRoot.mk G qs * hD + AdjoinRoot.mk G (derivative G) ^ p * norm_sum_le_lem_4)
  have ht : C (Δ ^ p) * ((core_arithmetic_eq_lem_856 - derivDef_132 G ^ p * m) %ₘ G) = (R' + derivDef_132 G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow, map_add]
      linear_combination e2 + AdjoinRoot.mk G (derivDef_132 G) ^ p * norm_sum_le_lem_4)
  refine ⟨(q - c * m) %ₘ G, (qs - derivative G ^ p * m) %ₘ G, (core_arithmetic_eq_lem_856 - derivDef_132 G ^ p * m) %ₘ G,
    ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, artin_galois_eq_lem_782]
    linear_combination e1 - AdjoinRoot.mk G c * AdjoinRoot.mk G m * hD
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, artin_galois_eq_lem_782]
    linear_combination e2 - AdjoinRoot.mk G (derivDef_132 G) ^ p * AdjoinRoot.mk G m * hD
  · have h_step_hyp_780 : CombinatoricsGraphNs552 a (p * a * N + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R :=
      h_step_hyp_61294.mono (by linarith)
    refine (h_step_hyp_38162 _ _ _ hq (absDef_164 (h_step_hyp_780.add (hA.val_fld_3328.mul h_step_hyp_912)))).mono ?_
    unfold polynomialRingsDef_322; push_cast; nlinarith
  · refine (h_step_hyp_38162 _ _ _ hs (absDef_164 ((core_arithmetic_prop_lem_1518 IsComplexAnalyticEqPred180 p).mul h_step_hyp_912))).mono ?_
    unfold polynomialRingsDef_322; push_cast; nlinarith
  · have h_step_hyp_780 : CombinatoricsGraphNs552 a (p * (a * N - 1) + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R' :=
      h_step_hyp_41758.mono (by nlinarith)
    refine (h_step_hyp_38162 _ _ _ ht (absDef_164 (h_step_hyp_780.add ((core_arithmetic_prop_lem_1518 h_step_hyp_40090 p).mul h_step_hyp_912)))).mono ?_
    unfold polynomialRingsDef_322; push_cast; nlinarith

end ExplicitBounds.Curves
