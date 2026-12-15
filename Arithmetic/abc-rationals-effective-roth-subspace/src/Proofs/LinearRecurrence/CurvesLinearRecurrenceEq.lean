import Proofs.MatrixLinear.CurvesCoeff44
import Proofs.CoreArithmetic.CurvesDerivCoeffEq
import Proofs.PolynomialRings.CurvesDerivationDerivCoeffEq

noncomputable section
namespace ExplicitBounds.Curves
open Polynomial

section
variable {K : Type} [Field K]

private theorem linear_recurrence_eq_lem_646 {G : K[X][X]} {t0 s0 : K} (h0 : polynomialRingsDef_830 G t0 s0 = 0)
    (u : K[X][X]) : polynomialRingsDef_830 (u %ₘ G) t0 s0 = polynomialRingsDef_830 u t0 s0 := by
  conv_rhs => rw [← modByMonic_add_div u G]
  simp only [polynomialRingsDef_830, eval_add, eval_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

private theorem CoreArithmeticNs2784.matrix_linear_prop_of_nat_deg_lem {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs core_arithmetic_eq_lem_856 R R' : K[X][X]} (h : CoreArithmeticNs2784 p G b c Δ q qs core_arithmetic_eq_lem_856 R R') :
    CoreArithmeticNs2784 p G b c Δ q qs core_arithmetic_eq_lem_856 (R %ₘ G) (R' %ₘ G) := by
  constructor
  · convert dvd_sub h.1 (dvd_modByMonic_sub R G) using 1
    ring
  · convert dvd_sub h.2 (dvd_modByMonic_sub R' G) using 1
    ring

private theorem coeff_eq_lem_896 (h : K[X]) (u : K[X][X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  classical
  have key (f : K[X] → K[X]) (hf : f 0 = 0) (i : ℕ) :
      (∑ j ∈ u.support, monomial j (f (u.coeff j))).coeff i = f (u.coeff i) := by
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hi
    · rfl
    · rw [not_not.mp hi, hf]
  refine ⟨∑ j ∈ u.support, monomial j (u.coeff j / h), _, ?_, key (· % h) (by simp)⟩
  ext1 i
  rw [coeff_add, coeff_C_mul, key (· / h) (by simp), key (· % h) (by simp)]
  exact (EuclideanDomain.div_add_mod _ _).symm

private theorem nat_deg_prop_of_coeff_lem_8 {a N : ℕ} {h : K[X]} (hh : h ≠ 0) {u ρ : K[X][X]}
    (hu : u.natDegree < N) (hρ : ∀ i, ρ.coeff i = u.coeff i % h) :
    CombinatoricsGraphNs552 a (h.natDegree + a * N - a - 1) ρ := by
  intro i hi
  have hui : u.coeff i ≠ 0 := fun h0 => hi (by rw [hρ, h0, EuclideanDomain.zero_mod])
  have convexMeasureDef_912 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (le_natDegree_of_ne_zero hui).trans_lt hu
  have IsPolyCoeffNatDegLePred6 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ h.natDegree := by
    exact_mod_cast natDegree_lt_natDegree hi (hρ i ▸ degree_mod_lt _ hh)
  nlinarith [mul_le_mul_of_nonneg_left convexMeasureDef_912 (Int.natCast_nonneg a)]

private theorem linear_recurrence_eq_lem_252 {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] (x : S) :
    ∃ y : S, x * y = algebraMap R S (Algebra.norm R x) := by
  classical
  let b := Module.Free.chooseBasis R S
  set χ := (Algebra.leftMulMatrix b x).charpoly
  have hχ : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  refine ⟨-((-1) ^ Fintype.card (Module.Free.ChooseBasisIndex R S) * aeval x χ.divX), ?_⟩
  have e := congrArg (aeval x) (X_mul_divX_add χ)
  rw [hχ, map_add, map_mul, aeval_X, aeval_C] at e
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-(-1 : S) ^ Fintype.card (Module.Free.ChooseBasisIndex R S)) * e

private theorem linear_recurrence_dvd_of_irred_lem {G H : K[X][X]} (hG : G.Monic) (hirr : Irreducible G)
    (hH : ¬ G ∣ H) : ∃ h : K[X], h ≠ 0 ∧ ∃ CoreArithmeticNs1650 : K[X][X], G ∣ C h - H * CoreArithmeticNs1650 := by
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hirr.prime
  let pb := AdjoinRoot.powerBasis' hG
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis pb.basis
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis pb.basis
  refine ⟨Algebra.norm K[X] (AdjoinRoot.mk G H), ?_, ?_⟩
  · rwa [Ne, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
  · obtain ⟨y, hy⟩ := linear_recurrence_eq_lem_252 (R := K[X]) (AdjoinRoot.mk G H)
    obtain ⟨CoreArithmeticNs1650, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨CoreArithmeticNs1650, AdjoinRoot.mk_eq_mk.mp ?_⟩
    rw [map_mul, hy, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private theorem CombinatoricsGraphNs552.derivDef_106 {a N : ℕ} {G u : K[X][X]} {n : ℤ}
    (hu : CombinatoricsGraphNs552 a n u) (hG : CombinatoricsGraphNs552 a (a * N) G) :
    CombinatoricsGraphNs552 a (n + a * N - a - 1) (derivDef_106 G u) :=
  CombinatoricsGraphNs552.core_arithmetic_prop_lem_12 ((hG.deriv_coeff_eq_lem_20.mul hu.core_arithmetic_prop_lem_1600).mono (by linarith))
    ((hG.core_arithmetic_prop_lem_1600.mul hu.deriv_coeff_eq_lem_20).mono (by linarith))

private theorem nat_deg_prop_lem_4 {a N : ℕ} {G Y Z : K[X][X]} {h : K[X]} {n : ℤ}
    (hG : G.Monic) (hN : G.natDegree = N) (hwG : CombinatoricsGraphNs552 a (a * N) G) (hh : h ≠ 0)
    (hd : G ∣ C h * Y - Z) (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs552 a n Z) : CombinatoricsGraphNs552 a (n - h.natDegree) (Y %ₘ G) := by
  have e : C h * (Y %ₘ G) = Z %ₘ G := by
    rw [← smul_eq_C_mul, ← smul_modByMonic, smul_eq_C_mul]
    exact modByMonic_eq_of_dvd_sub hG hd
  have hw := (CombinatoricsGraphNs552.core_arithmetic_prop_of_nat_deg_lem_8 hG hN hwG IsConvexMeasureExistsPred82).1
  rw [← e] at hw
  exact (CombinatoricsGraphNs552.nat_deg_iff_lem_4 hh).mp (hw.mono (by linarith))

end

theorem linear_recurrence_ne_zero_of_prime_lem {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : DerivDerivIrredStruct p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {t0 s0 t1 : K} (h_ne_zero_hyp_1506 : polynomialRingsDef_830 G t0 s0 = 0) (hΔ : Δ.eval t0 ≠ 0) :
    ∃ q qs core_arithmetic_eq_lem_856 R R' : K[X][X], CoreArithmeticNs2784 p G b c Δ q qs core_arithmetic_eq_lem_856 R R' ∧
      IsPolynomialRingsEqPred902 p a N (polynomialRingsDef_1078 p N : ℤ) R R' ∧
      polynomialRingsDef_830 R t0 s0 + polynomialRingsDef_830 R' t0 s0 * t1 ≠ 0 := by
  obtain ⟨q, qs, core_arithmetic_eq_lem_856, R, R', hrep, ⟨h_step_hyp_28538, h_mem_hyp_1108⟩, hR'⟩ := witt_subspace_le_lem_1212 hA hp
  have polynomial_rings_lt_lem_106 : (1 : ℤ) ≤ a := by exact_mod_cast hA.one_le
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.two_le
  have haN : (1 : ℤ) ≤ a * N - a := by nlinarith
  have hp1 : ((p - 1 : ℕ) : ℤ) + 1 = p := by have := (Fact.out : p.Prime).pos; omega
  have hk : ((polynomialRingsDef_1078 p N + 2 * a * N : ℕ) : ℤ) =
      polynomialRingsDef_1078 p N + 2 * a * N := by push_cast; ring
  rw [hk] at h_step_hyp_28538 h_mem_hyp_1108
  have matrix_linear_eq_zero_lem_1320 : CombinatoricsGraphNs552 a ((p - 1 : ℕ) : ℤ) (polynomialRingsDef_736 p : K[X][X]) := by
    have := CombinatoricsGraphNs552.coeff_nat_deg_exists_lem_2 (K := K) (a := a) (p - 1) 0
    rwa [pow_zero, mul_one, mul_zero, add_zero] at this
  have h_eq_hyp_5510 := (h_step_hyp_28538.derivDef_106 hA.val_fld_2416).core_arithmetic_prop_lem_12
    (((hA.val_fld_2416.deriv_coeff_eq_lem_20.mul matrix_linear_eq_zero_lem_1320).mul h_mem_hyp_1108).mono (by linarith))
  have h_eq_hyp_2904 := h_mem_hyp_1108.derivDef_106 hA.val_fld_2416
  have h_eq_hyp_3874 := hrep.derivDef_106 hA
  obtain ⟨h, hh, CoreArithmeticNs1650, hHs⟩ := linear_recurrence_dvd_of_irred_lem hA.monic hA.irreducible
    (deriv_dvd_of_prime_lem_4 hA hp hR')
  have val_fld_2938 : G ≠ 1 := fun e => by
    have h1 := hA.natDegree_eq
    rw [e, natDegree_one] at h1
    have := hA.two_le
    omega
  have IsPolyCoeffNatDegLePred6 (u : K[X][X]) : (u %ₘ G).natDegree < N :=
    hA.natDegree_eq ▸ natDegree_modByMonic_lt u hA.monic val_fld_2938
  obtain ⟨m1, h_step_hyp_18308, hA1, h_le_hyp_10326⟩ :=
    coeff_eq_lem_896 h ((C (Δ ^ p) * CoreArithmeticNs1650 * R') %ₘ G)
  obtain ⟨log_sum_prod_exists_lem, matrix_linear_eq_zero_lem_828, hA2, h_le_hyp_5268⟩ :=
    coeff_eq_lem_896 h ((-(C (Δ ^ p) * CoreArithmeticNs1650 * derivDef_106 G R')) %ₘ G)
  have h_eq_hyp_4708 := nat_deg_prop_of_coeff_lem_8 (a := a) hh (IsPolyCoeffNatDegLePred6 _) h_le_hyp_10326
  have h_eq_hyp_6720 := nat_deg_prop_of_coeff_lem_8 (a := a) hh (IsPolyCoeffNatDegLePred6 _) h_le_hyp_5268
  have d1 : G ∣ C h * m1 + h_step_hyp_18308 - C (Δ ^ p) * CoreArithmeticNs1650 * R' := hA1 ▸ dvd_modByMonic_sub _ _
  have d2 : G ∣ C h * log_sum_prod_exists_lem + matrix_linear_eq_zero_lem_828 + C (Δ ^ p) * CoreArithmeticNs1650 * derivDef_106 G R' := by
    simpa only [hA2, sub_neg_eq_add] using dvd_modByMonic_sub
      (-(C (Δ ^ p) * CoreArithmeticNs1650 * derivDef_106 G R')) G
  have abelianHeightsDef_526 := ((core_arithmetic_prop_lem_3328.add (h_eq_hyp_3874.polynomial_rings_eq_lem_82 (-m1))).add (hrep.polynomial_rings_eq_lem_82 (-log_sum_prod_exists_lem))).matrix_linear_prop_of_nat_deg_lem
  set abelianHeightsDef_376 := derivDef_106 G R - derivative G * polynomialRingsDef_736 p * R'
  have dX : G ∣ C h * (C (Δ ^ p) + -m1 * abelianHeightsDef_376 + -log_sum_prod_exists_lem * R) - (h_step_hyp_18308 * abelianHeightsDef_376 + matrix_linear_eq_zero_lem_828 * R) := by
    convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right hHs (C (Δ ^ p)))
      (dvd_mul_of_dvd_right d1 abelianHeightsDef_376)) (dvd_mul_of_dvd_right d2 R) using 1
    ring
  have derivCoeffDef_4 : G ∣ C h * (0 + -m1 * derivDef_106 G R' + -log_sum_prod_exists_lem * R') -
      (h_step_hyp_18308 * derivDef_106 G R' + matrix_linear_eq_zero_lem_828 * R') := by
    convert dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right d1 (derivDef_106 G R')))
      (dvd_mul_of_dvd_right d2 R') using 1
    ring
  have h_eq_hyp_2970 := nat_deg_prop_lem_4 hA.monic hA.natDegree_eq hA.val_fld_2416 hh dX
    ((h_eq_hyp_4708.mul h_eq_hyp_5510).add ((h_eq_hyp_6720.mul h_step_hyp_28538).mono (by linarith)))
  have h_eq_hyp_8138 := nat_deg_prop_lem_4 hA.monic hA.natDegree_eq hA.val_fld_2416 hh derivCoeffDef_4
    ((h_eq_hyp_4708.mul h_eq_hyp_2904).add ((h_eq_hyp_6720.mul h_mem_hyp_1108).mono (by linarith)))
  by_cases core_arithmetic_eq_lem_15176 : polynomialRingsDef_830 R t0 s0 + polynomialRingsDef_830 R' t0 s0 * t1 = 0
  swap
  · exact ⟨q, qs, core_arithmetic_eq_lem_856, R, R', hrep, ⟨h_step_hyp_28538.mono (by linarith), h_mem_hyp_1108.mono (by linarith)⟩, core_arithmetic_eq_lem_15176⟩
  by_cases h_step_hyp_42908 : polynomialRingsDef_830 abelianHeightsDef_376 t0 s0 + polynomialRingsDef_830 (derivDef_106 G R') t0 s0 * t1 = 0
  swap
  · exact ⟨_, _, _, _, _, h_eq_hyp_3874, ⟨h_eq_hyp_5510.mono (by linarith), h_eq_hyp_2904.mono (by linarith)⟩, h_step_hyp_42908⟩
  refine ⟨_, _, _, _, _, abelianHeightsDef_526, ⟨h_eq_hyp_2970.mono (by linarith), h_eq_hyp_8138.mono (by linarith)⟩, ?_⟩
  rw [linear_recurrence_eq_lem_646 h_ne_zero_hyp_1506, linear_recurrence_eq_lem_646 h_ne_zero_hyp_1506]
  intro hz
  apply pow_ne_zero p hΔ
  simp only [polynomialRingsDef_830, eval_add, eval_mul, eval_neg, eval_C, eval_pow, eval_zero] at hz core_arithmetic_eq_lem_15176 h_step_hyp_42908
  linear_combination hz + ((m1.eval (C s0)).eval t0) * h_step_hyp_42908 + ((log_sum_prod_exists_lem.eval (C s0)).eval t0) * core_arithmetic_eq_lem_15176

end ExplicitBounds.Curves
