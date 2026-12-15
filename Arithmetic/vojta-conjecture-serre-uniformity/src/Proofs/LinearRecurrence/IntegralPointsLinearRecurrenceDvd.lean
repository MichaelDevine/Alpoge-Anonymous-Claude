import Proofs.CoreArithmetic.IntegralPointsNatDegLt

noncomputable section
namespace Arithmetic2.IntegralPoints
open Arithmetic2.D hiding CoreArithmeticNs448 CoreArithmeticNs3798 linear_recurrence_eq_lem_486 PolynomialRingsNs1498 DerivPrimeStruct DerivPrimeStruct2 TensorLiouvilleNs20 PrimeStruct2 PrimeStruct8 PrimeStruct28
open Polynomial

section
variable {K : Type} [Field K]

private theorem linear_recurrence_dvd_lem_4 {a : ℕ} {n m : ℤ} {u : K[X][X]} (h : n = m) (hu : ConvexMeasureNs1494 a n u) : ConvexMeasureNs1494 a m u := h ▸ hu

private theorem linear_recurrence_dvd_lem {G : K[X][X]} (u : K[X][X]) : G ∣ u %ₘ G - u := by
  have e := modByMonic_add_div u G
  exact ⟨-(u /ₘ G), by linear_combination e⟩

private theorem linear_recurrence_eq_lem_756 {G : K[X][X]} {t0 s0 : K} (h0 : linearRecurrenceDef_156 G t0 s0 = 0) (u : K[X][X]) :
    linearRecurrenceDef_156 (u %ₘ G) t0 s0 = linearRecurrenceDef_156 u t0 s0 := by
  conv_rhs => rw [← modByMonic_add_div u G]
  simp only [linearRecurrenceDef_156, eval_add, eval_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

private theorem linear_recurrence_prop_lem_164 {p : ℕ} {G b c : K[X][X]} {Δ : K[X]} {q qs core_arithmetic_eq_lem_856 R R' : K[X][X]}
    (h : CoreArithmeticNs42 p G b c Δ q qs core_arithmetic_eq_lem_856 R R') : CoreArithmeticNs42 p G b c Δ q qs core_arithmetic_eq_lem_856 (R %ₘ G) (R' %ₘ G) := by
  unfold D.CoreArithmeticNs42 at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have e := dvd_sub h1 (linear_recurrence_dvd_lem R)
    rwa [sub_sub, add_sub_cancel] at e
  · have e := dvd_sub h2 (linear_recurrence_dvd_lem R')
    rwa [sub_sub, add_sub_cancel] at e

private theorem coeff_eq_lem_896 (h : K[X]) (u : K[X][X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  classical
  have hc : ∀ f : K[X] → K[X], f 0 = 0 → ∀ i,
      (∑ j ∈ u.support, monomial j (f (u.coeff j))).coeff i = f (u.coeff i) := by
    intro f hf i
    rw [finset_sum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · have hz : u.coeff i = 0 := by simpa using hi
      rw [hz, hf]
  have log_height_le_lem_26 : ∀ i, (∑ j ∈ u.support, monomial j (u.coeff j / h)).coeff i = u.coeff i / h :=
    hc (fun x => x / h) (by simp)
  have absDef_164 : ∀ i, (∑ j ∈ u.support, monomial j (u.coeff j % h)).coeff i = u.coeff i % h :=
    hc (fun x => x % h) (by simp)
  refine ⟨∑ j ∈ u.support, monomial j (u.coeff j / h), _, ?_, absDef_164⟩
  ext1 i
  rw [coeff_add, coeff_C_mul, log_height_le_lem_26, absDef_164]
  exact (EuclideanDomain.div_add_mod _ _).symm

private theorem nat_deg_prop_of_coeff_lem_4 {a N : ℕ} {h : K[X]} (hh : h ≠ 0) {u ρ : K[X][X]} (hu : u.natDegree < N)
    (hρ : ∀ i, ρ.coeff i = u.coeff i % h) : ConvexMeasureNs1494 a (((h.natDegree + a * (N - 1) : ℕ) : ℤ) - 1) ρ := by
  intro i hi
  have hui : u.coeff i ≠ 0 := by
    intro h0
    apply hi
    rw [hρ, h0, EuclideanDomain.zero_mod]
  have convexMeasureDef_912 : i ≤ N - 1 := by
    have := le_natDegree_of_ne_zero hui
    omega
  have IsPolyCoeffNatDegLePred6 : (ρ.coeff i).natDegree < h.natDegree := by
    apply natDegree_lt_natDegree hi
    rw [hρ]
    exact degree_mod_lt _ hh
  have hai : a * i ≤ a * (N - 1) := Nat.mul_le_mul_left a convexMeasureDef_912
  have key : (((ρ.coeff i).natDegree + a * i + 1 : ℕ) : ℤ) ≤ ((h.natDegree + a * (N - 1) : ℕ) : ℤ) := by
    exact_mod_cast (by omega : (ρ.coeff i).natDegree + a * i + 1 ≤ h.natDegree + a * (N - 1))
  push_cast at key ⊢
  linarith

private theorem linear_recurrence_eq_lem_252 {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R S) (x : S) :
    ∃ y : S, x * y = algebraMap R S (Algebra.norm R x) := by
  have hχ : aeval x (Algebra.leftMulMatrix b x).charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  refine ⟨-((-1) ^ Fintype.card ι * aeval x (Algebra.leftMulMatrix b x).charpoly.divX), ?_⟩
  have e := congrArg (aeval x) (X_mul_divX_add (Algebra.leftMulMatrix b x).charpoly)
  rw [hχ, map_add, map_mul, aeval_X, aeval_C] at e
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-(-1 : S) ^ Fintype.card ι) * e

private theorem linear_recurrence_dvd_of_irred_lem {G H : K[X][X]} (hG : G.Monic) (hirr : Irreducible G) (hH : ¬ G ∣ H) :
    ∃ h : K[X], h ≠ 0 ∧ ∃ CoreArithmeticNs1650 : K[X][X], G ∣ C h - H * CoreArithmeticNs1650 := by
  haveI : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hirr.prime
  let pb := AdjoinRoot.powerBasis' hG
  haveI : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis pb.basis
  haveI : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis pb.basis
  refine ⟨Algebra.norm K[X] (AdjoinRoot.mk G H), ?_, ?_⟩
  · rw [Ne, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
    exact hH
  · obtain ⟨y, hy⟩ := linear_recurrence_eq_lem_252 pb.basis (AdjoinRoot.mk G H)
    obtain ⟨CoreArithmeticNs1650, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨CoreArithmeticNs1650, AdjoinRoot.mk_eq_mk.mp ?_⟩
    rw [map_mul, hy, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private theorem linear_recurrence_prop_lem_152 (h0 : WittSubspaceStruct126) {a N : ℕ} {G u : K[X][X]} {n : ℤ} (hG : ConvexMeasureNs1494 a (a * N) G) (hu : ConvexMeasureNs1494 a n u) :
    ConvexMeasureNs1494 a (n + a * N - a - 1) (convex_measure_eq_zero_lem_18 G u) := by
  obtain ⟨hmul, matrix_linear_le_lem_250, -, hdt, diff_deriv_eq_lem_12, -⟩ := h0 K a
  have e1 := hmul _ _ _ _ (diff_deriv_eq_lem_12 _ _ hG) (hdt _ _ hu)
  have e2 := hmul _ _ _ _ (hdt _ _ hG) (diff_deriv_eq_lem_12 _ _ hu)
  exact (matrix_linear_le_lem_250 _ _ _ (linear_recurrence_dvd_lem_4 (by ring) e1) (linear_recurrence_dvd_lem_4 (by ring) e2)).2

private theorem nat_deg_prop_lem_16 (h0 : WittSubspaceStruct126) {a N : ℕ} {G X Y : K[X][X]} {h : K[X]} {n : ℤ} (hG : G.Monic)
    (hN : G.natDegree = N) (hwG : ConvexMeasureNs1494 a (a * N) G) (hh : h ≠ 0) (hd : G ∣ C h * Y - X) (hX : ConvexMeasureNs1494 a n X) :
    ConvexMeasureNs1494 a (n - h.natDegree) (Y %ₘ G) := by
  obtain ⟨-, -, -, -, -, absDef_164, hC, -⟩ := h0 K a
  have e : C h * (Y %ₘ G) = X %ₘ G := by
    have e1 : C h * (Y %ₘ G) = (C h * Y) %ₘ G := by
      simpa only [smul_eq_C_mul] using (smul_modByMonic h Y).symm
    rw [e1]
    exact modByMonic_eq_of_dvd_sub hG hd
  have hw := (absDef_164 N n G X hG hN hwG hX).1
  rw [← e] at hw
  exact (hC _ h _ hh).mp (linear_recurrence_dvd_lem_4 (by ring) hw)

end

theorem linear_recurrence_eq_lem_976 (h0 : WittSubspaceStruct126) (h2 : PrimeStruct2) (h3 : DerivPrimeStruct) (h4 : DerivPrimeStruct2) : PrimeStruct8 := by
  intro K _ _ p _ _ a N G b c Δ hA hp t0 s0 t1 h_ne_zero_hyp_1506 hΔ
  obtain ⟨hmul, matrix_linear_le_lem_250, hmono, -, diff_deriv_eq_lem_12, -, -, h_step_hyp_18768⟩ := h0 K a
  obtain ⟨q, qs, core_arithmetic_eq_lem_856, R, R', hrep, ⟨h_step_hyp_28538, h_mem_hyp_1108⟩, hR'⟩ := h2 K p a N G b c Δ hA hp
  obtain ⟨core_arithmetic_exists_lem_828, matrixLinearDef_1242, hsum, matrix_linear_le_lem_796⟩ := h3 K p a N G b c Δ hA
  have hH := h4 K p a N G b c Δ hA hp R R' hR'
  have polynomial_rings_lt_lem_106 : (1 : ℤ) ≤ a := by exact_mod_cast hA.a1
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.N2
  have haN : (1 : ℤ) ≤ (a : ℤ) * N - a := by nlinarith
  have hp0 : (1 : ℤ) ≤ p := by
    have := (Fact.out : p.Prime).one_lt
    omega
  have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by omega
  have h_step_hyp_2520 : (p : ℤ) ≤ artinGaloisDef_26 p N := by exact_mod_cast Nat.le_add_right p _
  have hk : ((linear_recurrence_eq_lem_486 p N + 2 * a * N : ℕ) : ℤ) = (linear_recurrence_eq_lem_486 p N : ℤ) + 2 * a * N := by push_cast; ring
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by
    have := hA.N2
    omega
  have matrixDef_798 : ConvexMeasureNs1494 a (a * N - a) (derivative G) := diff_deriv_eq_lem_12 _ _ hA.wittMvpolyDef_14
  have matrix_linear_eq_zero_lem_1320 : ConvexMeasureNs1494 a ((p - 1 : ℕ) : ℤ) (submoduleDef_184 p : K[X][X]) := by
    have := h_step_hyp_18768 (p - 1) 0
    rwa [pow_zero, mul_one, mul_zero, add_zero] at this
  have h_eq_hyp_5510 := (matrix_linear_le_lem_250 _ _ _ (linear_recurrence_prop_lem_152 h0 hA.wittMvpolyDef_14 h_step_hyp_28538)
    (hmono _ _ _ (by linarith) (hmul _ _ _ _ (hmul _ _ _ _ matrixDef_798 matrix_linear_eq_zero_lem_1320) h_mem_hyp_1108))).2
  have h_eq_hyp_2904 := linear_recurrence_prop_lem_152 h0 hA.wittMvpolyDef_14 h_mem_hyp_1108
  obtain ⟨h, hh, CoreArithmeticNs1650, hHs⟩ := linear_recurrence_dvd_of_irred_lem hA.monic hA.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 hH
  obtain ⟨A1, h_step_hyp_33852⟩ : ∃ A1, A1 = (C (Δ ^ p) * CoreArithmeticNs1650 * R') %ₘ G := ⟨_, rfl⟩
  obtain ⟨A2, h_step_hyp_18894⟩ : ∃ A2, A2 = (-(C (Δ ^ p) * CoreArithmeticNs1650 * convex_measure_eq_zero_lem_18 G R')) %ₘ G := ⟨_, rfl⟩
  obtain ⟨m1, h_step_hyp_18308, hA1, h_le_hyp_10326⟩ := coeff_eq_lem_896 h A1
  obtain ⟨log_sum_prod_exists_lem, matrix_linear_eq_zero_lem_828, hA2, h_le_hyp_5268⟩ := coeff_eq_lem_896 h A2
  have val_fld_2938 : G ≠ 1 := by
    intro e
    have h1 := hA.deg
    rw [e, natDegree_one] at h1
    have := hA.N2
    omega
  have h_nat_deg_lt_hyp_12 : A1.natDegree < N := by
    rw [h_step_hyp_33852, ← hA.deg]
    exact natDegree_modByMonic_lt _ hA.monic val_fld_2938
  have h_nat_deg_lt_hyp_2 : A2.natDegree < N := by
    rw [h_step_hyp_18894, ← hA.deg]
    exact natDegree_modByMonic_lt _ hA.monic val_fld_2938
  have h_eq_hyp_4708 := nat_deg_prop_of_coeff_lem_4 (a := a) hh h_nat_deg_lt_hyp_12 h_le_hyp_10326
  have h_eq_hyp_6720 := nat_deg_prop_of_coeff_lem_4 (a := a) hh h_nat_deg_lt_hyp_2 h_le_hyp_5268
  have hcast : ((h.natDegree + a * (N - 1) : ℕ) : ℤ) = h.natDegree + a * N - a := by
    rw [Nat.cast_add, Nat.cast_mul, hN1]
    ring
  have d1 : G ∣ A1 - C (Δ ^ p) * CoreArithmeticNs1650 * R' := by
    rw [h_step_hyp_33852]
    exact linear_recurrence_dvd_lem _
  have d2 : G ∣ A2 + C (Δ ^ p) * CoreArithmeticNs1650 * convex_measure_eq_zero_lem_18 G R' := by
    rw [h_step_hyp_18894, ← sub_neg_eq_add]
    exact linear_recurrence_dvd_lem _
  have h_eq_hyp_3874 := core_arithmetic_exists_lem_828 q qs core_arithmetic_eq_lem_856 R R' hrep
  have abelianHeightsDef_526 := linear_recurrence_prop_lem_164 (hsum _ _ _ _ _ _ _ _ _ _ (hsum _ _ _ _ _ _ _ _ _ _ matrix_linear_le_lem_796 (matrixLinearDef_1242 (-m1) _ _ _ _ _ h_eq_hyp_3874))
    (matrixLinearDef_1242 (-log_sum_prod_exists_lem) _ _ _ _ _ hrep))
  have dX : G ∣ C h * (C (Δ ^ p) + -m1 * (convex_measure_eq_zero_lem_18 G R - derivative G * submoduleDef_184 p * R') + -log_sum_prod_exists_lem * R) -
      (h_step_hyp_18308 * (convex_measure_eq_zero_lem_18 G R - derivative G * submoduleDef_184 p * R') + matrix_linear_eq_zero_lem_828 * R) := by
    have e : C h * (C (Δ ^ p) + -m1 * (convex_measure_eq_zero_lem_18 G R - derivative G * submoduleDef_184 p * R') + -log_sum_prod_exists_lem * R) -
        (h_step_hyp_18308 * (convex_measure_eq_zero_lem_18 G R - derivative G * submoduleDef_184 p * R') + matrix_linear_eq_zero_lem_828 * R) =
        C (Δ ^ p) * (C h - (R' * convex_measure_eq_zero_lem_18 G R - R * convex_measure_eq_zero_lem_18 G R' - derivative G * submoduleDef_184 p * R' ^ 2) * CoreArithmeticNs1650) -
          (convex_measure_eq_zero_lem_18 G R - derivative G * submoduleDef_184 p * R') * (A1 - C (Δ ^ p) * CoreArithmeticNs1650 * R') -
          R * (A2 + C (Δ ^ p) * CoreArithmeticNs1650 * convex_measure_eq_zero_lem_18 G R') := by
      rw [hA1, hA2]
      ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hHs _) (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have derivCoeffDef_4 : G ∣ C h * (0 + -m1 * convex_measure_eq_zero_lem_18 G R' + -log_sum_prod_exists_lem * R') - (h_step_hyp_18308 * convex_measure_eq_zero_lem_18 G R' + matrix_linear_eq_zero_lem_828 * R') := by
    have e : C h * (0 + -m1 * convex_measure_eq_zero_lem_18 G R' + -log_sum_prod_exists_lem * R') - (h_step_hyp_18308 * convex_measure_eq_zero_lem_18 G R' + matrix_linear_eq_zero_lem_828 * R') =
        -(convex_measure_eq_zero_lem_18 G R' * (A1 - C (Δ ^ p) * CoreArithmeticNs1650 * R')) - R' * (A2 + C (Δ ^ p) * CoreArithmeticNs1650 * convex_measure_eq_zero_lem_18 G R') := by
      rw [hA1, hA2]
      ring
    rw [e]
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have h_eq_hyp_9278 := (matrix_linear_le_lem_250 _ _ _ (hmul _ _ _ _ h_eq_hyp_4708 h_eq_hyp_5510) (hmono _ _ _ (by linarith) (hmul _ _ _ _ h_eq_hyp_6720 h_step_hyp_28538))).1
  have h_eq_hyp_5300 := (matrix_linear_le_lem_250 _ _ _ (hmul _ _ _ _ h_eq_hyp_4708 h_eq_hyp_2904) (hmono _ _ _ (by linarith) (hmul _ _ _ _ h_eq_hyp_6720 h_mem_hyp_1108))).1
  have h_eq_hyp_2970 := nat_deg_prop_lem_16 h0 hA.monic hA.deg hA.wittMvpolyDef_14 hh dX h_eq_hyp_9278
  have h_eq_hyp_8138 := nat_deg_prop_lem_16 h0 hA.monic hA.deg hA.wittMvpolyDef_14 hh derivCoeffDef_4 h_eq_hyp_5300
  by_cases core_arithmetic_eq_lem_15176 : linearRecurrenceDef_156 R t0 s0 + linearRecurrenceDef_156 R' t0 s0 * t1 = 0
  swap
  · exact ⟨q, qs, core_arithmetic_eq_lem_856, R, R', hrep, And.intro (hmono _ _ _ (by linarith) h_step_hyp_28538) (hmono _ _ _ (by linarith) h_mem_hyp_1108), core_arithmetic_eq_lem_15176⟩
  by_cases h_step_hyp_42908 : linearRecurrenceDef_156 (convex_measure_eq_zero_lem_18 G R - derivative G * submoduleDef_184 p * R') t0 s0 + linearRecurrenceDef_156 (convex_measure_eq_zero_lem_18 G R') t0 s0 * t1 = 0
  swap
  · exact ⟨_, _, _, _, _, h_eq_hyp_3874, And.intro (hmono _ _ _ (by linarith) h_eq_hyp_5510) (hmono _ _ _ (by linarith) h_eq_hyp_2904), h_step_hyp_42908⟩
  refine ⟨_, _, _, _, _, abelianHeightsDef_526, And.intro (hmono _ _ _ (by linarith) h_eq_hyp_2970) (hmono _ _ _ (by linarith) h_eq_hyp_8138), ?_⟩
  rw [linear_recurrence_eq_lem_756 h_ne_zero_hyp_1506, linear_recurrence_eq_lem_756 h_ne_zero_hyp_1506]
  intro hz
  apply pow_ne_zero p hΔ
  simp only [linearRecurrenceDef_156, eval_add, eval_mul, eval_neg, eval_sub, eval_C, eval_pow, eval_zero] at hz core_arithmetic_eq_lem_15176 h_step_hyp_42908
  linear_combination hz + ((m1.eval (C s0)).eval t0) * h_step_hyp_42908 + ((log_sum_prod_exists_lem.eval (C s0)).eval t0) * core_arithmetic_eq_lem_15176

end Arithmetic2.IntegralPoints
