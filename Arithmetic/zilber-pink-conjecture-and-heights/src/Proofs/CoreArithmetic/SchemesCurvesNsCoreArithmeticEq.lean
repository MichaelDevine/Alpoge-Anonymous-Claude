import Mathlib
import Proofs.ArtinGalois.SchemesCurvesNsCoreArithmeticNs1070

set_option autoImplicit false

namespace PureShimura.SchemesCurvesNs
open scoped Matrix

theorem core_arithmetic_eq_lem_24744 {n : ℕ} (κ A A' : CoreArithmeticNs1920 n ℤ) (j l : Fin n) :
    (Aᵀ * κ * A') j l = (fun i => A i j) ⬝ᵥ (κ *ᵥ fun i => A' i l) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem core_arithmetic_eq_lem_23320 {n : ℕ} (κ : CoreArithmeticNs1920 n ℤ) (hκ : κᵀ = κ) (v w : IsPolynomialRingsEqPred490 n ℤ) :
    v ⬝ᵥ (κ *ᵥ w) = w ⬝ᵥ (κ *ᵥ v) := by
  have h : ∀ i j, κ i j = κ j i := fun i j => by rw [← Matrix.transpose_apply κ j i, hκ]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h]; ring

theorem core_arithmetic_eq_lem_9604 {n : ℕ} (κ : CoreArithmeticNs1920 n ℤ) (hκ : κᵀ = κ) (X c c' : IsPolynomialRingsEqPred490 n ℤ) (s s' P : ℤ) :
    (s • X + P • c) ⬝ᵥ (κ *ᵥ (s' • X + P • c')) =
      s * s' * (X ⬝ᵥ (κ *ᵥ X)) + P * (s * (X ⬝ᵥ (κ *ᵥ c')) + s' * (X ⬝ᵥ (κ *ᵥ c))) +
        P ^ 2 * (c ⬝ᵥ (κ *ᵥ c')) := by
  have h := core_arithmetic_eq_lem_23320 κ hκ c X
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  linear_combination P * s' * h

theorem core_arithmetic_eq_of_matrix_zmod_lem_8 {n p : ℕ} [NeZero p] (A : CoreArithmeticNs1920 n ℤ) (x u : IsPolynomialRingsEqPred490 n (ZMod p))
    (h : A.map Int.cast = Matrix.vecMulVec x u) (j : Fin n) :
    ∃ c : IsPolynomialRingsEqPred490 n ℤ, (fun i => A i j) = ((u j).val : ℤ) • (fun i => ((x i).val : ℤ)) + (p : ℤ) • c := by
  have hd : ∀ i, (p : ℤ) ∣ A i j - ((u j).val : ℤ) * ((x i).val : ℤ) := by
    intro i
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    have h1 := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.vecMulVec_apply] at h1
    have e1 : ((((u j).val : ℕ) : ℤ) : ZMod p) = u j := by simp
    have e2 : ((((x i).val : ℕ) : ℤ) : ZMod p) = x i := by simp
    rw [Int.cast_sub, Int.cast_mul, e1, e2, h1, mul_comm, sub_self]
  choose c hc using hd
  refine ⟨c, funext fun i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [hc i]

theorem core_arithmetic_dvd_lem_118 {p : ℤ} (hp : p ≠ 0) {a b : ℤ} (h : p ^ 2 ∣ p * a + p ^ 2 * b) : p ∣ a := by
  have h2 : p ^ 2 ∣ p * a := by
    have := dvd_sub h (dvd_mul_right (p ^ 2) b)
    rwa [add_sub_cancel_right] at this
  rw [pow_two] at h2
  exact (mul_dvd_mul_iff_left hp).mp h2

theorem zmod_ne_zero_of_prime_lem_26 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

theorem core_arithmetic_prop_of_prime_zmod_lem_22 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (q u0 PolynomialRingsNs1206 h_step_hyp_57018 complex_analytic_eq_of_nat_deg_lem h_step_hyp_24916 h_step_hyp_61104 v0 artinGaloisDef_144 h_step_hyp_17406 polynomial_rings_eq_lem_1228 CoreArithmeticNs2402 h_step_hyp_10180 C : ℤ)
    (hu0 : ((u0 : ℤ) : ZMod p) ≠ 0) (abs_sum_le_lem_246 : ((v0 : ℤ) : ZMod p) ≠ 0)
    (h_step_hyp_49946 : (p : ℤ) ^ 2 ∣ u0 * u0 * q + p * (u0 * PolynomialRingsNs1206 + u0 * PolynomialRingsNs1206) + p ^ 2 * h_step_hyp_57018)
    (hj0 : (p : ℤ) ^ 2 ∣ complex_analytic_eq_of_nat_deg_lem * u0 * q + p * (complex_analytic_eq_of_nat_deg_lem * PolynomialRingsNs1206 + u0 * h_step_hyp_24916) + p ^ 2 * h_step_hyp_61104)
    (h_step_hyp_40602 : (p : ℤ) ^ 2 ∣ v0 * v0 * q + p * (v0 * artinGaloisDef_144 + v0 * artinGaloisDef_144) + p ^ 2 * h_step_hyp_17406)
    (h_le_hyp_14200 : (p : ℤ) ^ 2 ∣ polynomial_rings_eq_lem_1228 * v0 * q + p * (polynomial_rings_eq_lem_1228 * artinGaloisDef_144 + v0 * CoreArithmeticNs2402) + p ^ 2 * h_step_hyp_10180) :
    (p : ℤ) ^ 2 ∣ complex_analytic_eq_of_nat_deg_lem * polynomial_rings_eq_lem_1228 * q + p * (complex_analytic_eq_of_nat_deg_lem * CoreArithmeticNs2402 + polynomial_rings_eq_lem_1228 * h_step_hyp_24916) + p ^ 2 * C := by
  have h2 := zmod_ne_zero_of_prime_lem_26 hp2
  have hP : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have submoduleDef_248 : ∀ a : ℤ, (p : ℤ) ∣ a → ((a : ℤ) : ZMod p) = 0 :=
    fun a h => (CharP.intCast_eq_zero_iff (ZMod p) p a).mpr h
  have hq : (p : ℤ) ∣ q := by
    have h1 : (p : ℤ) ∣ u0 * u0 * q := by
      have h3 := (dvd_pow_self (p : ℤ) two_ne_zero).trans h_step_hyp_49946
      have h4 : (p : ℤ) ∣ p * (u0 * PolynomialRingsNs1206 + u0 * PolynomialRingsNs1206) + p ^ 2 * h_step_hyp_57018 :=
        dvd_add (dvd_mul_right _ _) ((dvd_pow_self (p : ℤ) two_ne_zero).trans (dvd_mul_right _ _))
      have h5 := dvd_sub h3 h4
      rwa [show u0 * u0 * q + p * (u0 * PolynomialRingsNs1206 + u0 * PolynomialRingsNs1206) + p ^ 2 * h_step_hyp_57018 -
        (p * (u0 * PolynomialRingsNs1206 + u0 * PolynomialRingsNs1206) + p ^ 2 * h_step_hyp_57018) = u0 * u0 * q by ring] at h5
    have core_arithmetic_eq_lem_23628 := submoduleDef_248 _ h1
    push_cast at core_arithmetic_eq_lem_23628
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    exact (mul_eq_zero.mp core_arithmetic_eq_lem_23628).resolve_left (mul_ne_zero hu0 hu0)
  obtain ⟨q', rfl⟩ := hq
  have linear_recurrence_eq_lem_96 := submoduleDef_248 _ (core_arithmetic_dvd_lem_118 hP (a := u0 * u0 * q' + (u0 * PolynomialRingsNs1206 + u0 * PolynomialRingsNs1206)) (b := h_step_hyp_57018)
    (by convert h_step_hyp_49946 using 1; ring))
  have fj := submoduleDef_248 _ (core_arithmetic_dvd_lem_118 hP (a := complex_analytic_eq_of_nat_deg_lem * u0 * q' + (complex_analytic_eq_of_nat_deg_lem * PolynomialRingsNs1206 + u0 * h_step_hyp_24916)) (b := h_step_hyp_61104)
    (by convert hj0 using 1; ring))
  have matrixLinearDef_936 := submoduleDef_248 _ (core_arithmetic_dvd_lem_118 hP (a := v0 * v0 * q' + (v0 * artinGaloisDef_144 + v0 * artinGaloisDef_144)) (b := h_step_hyp_17406)
    (by convert h_step_hyp_40602 using 1; ring))
  have convexMeasureDef_662 := submoduleDef_248 _ (core_arithmetic_dvd_lem_118 hP (a := polynomial_rings_eq_lem_1228 * v0 * q' + (polynomial_rings_eq_lem_1228 * artinGaloisDef_144 + v0 * CoreArithmeticNs2402)) (b := h_step_hyp_10180)
    (by convert h_le_hyp_14200 using 1; ring))
  push_cast at linear_recurrence_eq_lem_96 fj matrixLinearDef_936 convexMeasureDef_662
  have a0 : 2 * (PolynomialRingsNs1206 : ZMod p) + u0 * q' = 0 := by
    have h7 : (u0 : ZMod p) * (2 * PolynomialRingsNs1206 + u0 * q') = 0 := by linear_combination linear_recurrence_eq_lem_96
    exact (mul_eq_zero.mp h7).resolve_left hu0
  have derivMvpolyPolyDef_2 : 2 * (h_step_hyp_24916 : ZMod p) + complex_analytic_eq_of_nat_deg_lem * q' = 0 := by
    have h7 : (u0 : ZMod p) * (2 * h_step_hyp_24916 + complex_analytic_eq_of_nat_deg_lem * q') = 0 := by
      linear_combination 2 * fj - (complex_analytic_eq_of_nat_deg_lem : ZMod p) * a0
    exact (mul_eq_zero.mp h7).resolve_left hu0
  have matrix_linear_eq_lem_4104 : 2 * (artinGaloisDef_144 : ZMod p) + v0 * q' = 0 := by
    have h7 : (v0 : ZMod p) * (2 * artinGaloisDef_144 + v0 * q') = 0 := by linear_combination matrixLinearDef_936
    exact (mul_eq_zero.mp h7).resolve_left abs_sum_le_lem_246
  have matrixLinearDef_486 : 2 * (CoreArithmeticNs2402 : ZMod p) + polynomial_rings_eq_lem_1228 * q' = 0 := by
    have h7 : (v0 : ZMod p) * (2 * CoreArithmeticNs2402 + polynomial_rings_eq_lem_1228 * q') = 0 := by
      linear_combination 2 * convexMeasureDef_662 - (polynomial_rings_eq_lem_1228 : ZMod p) * matrix_linear_eq_lem_4104
    exact (mul_eq_zero.mp h7).resolve_left abs_sum_le_lem_246
  have hG : (p : ℤ) ∣ complex_analytic_eq_of_nat_deg_lem * polynomial_rings_eq_lem_1228 * q' + (complex_analytic_eq_of_nat_deg_lem * CoreArithmeticNs2402 + polynomial_rings_eq_lem_1228 * h_step_hyp_24916) := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    push_cast
    have h7 : (2 : ZMod p) * (complex_analytic_eq_of_nat_deg_lem * polynomial_rings_eq_lem_1228 * q' + (complex_analytic_eq_of_nat_deg_lem * CoreArithmeticNs2402 + polynomial_rings_eq_lem_1228 * h_step_hyp_24916)) = 0 := by
      linear_combination (complex_analytic_eq_of_nat_deg_lem : ZMod p) * matrixLinearDef_486 + (polynomial_rings_eq_lem_1228 : ZMod p) * derivMvpolyPolyDef_2
    exact (mul_eq_zero.mp h7).resolve_left h2
  obtain ⟨t, ht⟩ := hG
  exact ⟨t + C, by linear_combination (p : ℤ) * ht⟩

theorem prime_eq_lem_64 : IsPrimeZmodExistsPred14 := by
  intro n p κ B B' x hp hp2 hκ hA
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hB, u, hu, h_ne_zero_hyp_2002⟩ := hA B (Set.mem_insert _ _)
  obtain ⟨hB', u', hu', h_step_hyp_26846⟩ := hA B' (Set.mem_insert_of_mem _ rfl)
  choose c hc using core_arithmetic_eq_of_matrix_zmod_lem_8 B x u h_ne_zero_hyp_2002
  choose c' hc' using core_arithmetic_eq_of_matrix_zmod_lem_8 B' x u' h_step_hyp_26846
  have artinGaloisDef_934 : ∀ A A' : CoreArithmeticNs1920 n ℤ, MatrixLinearNs774 (p ^ 2) (Aᵀ * κ * A') 0 → ∀ j l,
      (p : ℤ) ^ 2 ∣ (fun i => A i j) ⬝ᵥ (κ *ᵥ fun i => A' i l) := by
    intro A A' h j l
    have h1 := h j l
    rw [sub_zero, core_arithmetic_eq_lem_24744] at h1
    exact_mod_cast h1
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ : ∃ j, u j ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  obtain ⟨convexMeasureDef_642, h_ne_zero_hyp_608⟩ : ∃ l, u' l ≠ 0 := by
    by_contra h; push_neg at h; exact hu' (funext h)
  have IsNormLePred22 : ∀ a : ZMod p, ((((a.val : ℕ) : ℤ)) : ZMod p) = a := fun a => by simp
  have hu0 : ((((u ideal_zmod_eventually_lem).val : ℤ)) : ZMod p) ≠ 0 := by rw [IsNormLePred22]; exact hj0
  have abs_sum_le_lem_246 : ((((u' convexMeasureDef_642).val : ℤ)) : ZMod p) ≠ 0 := by rw [IsNormLePred22]; exact h_ne_zero_hyp_608
  intro j l
  have h_step_hyp_49946 := artinGaloisDef_934 B B hB ideal_zmod_eventually_lem ideal_zmod_eventually_lem
  rw [hc ideal_zmod_eventually_lem, core_arithmetic_eq_lem_9604 κ hκ] at h_step_hyp_49946
  have h_eq_hyp_8402 := artinGaloisDef_934 B B hB j ideal_zmod_eventually_lem
  rw [hc j, hc ideal_zmod_eventually_lem, core_arithmetic_eq_lem_9604 κ hκ] at h_eq_hyp_8402
  have h_step_hyp_40602 := artinGaloisDef_934 B' B' hB' convexMeasureDef_642 convexMeasureDef_642
  rw [hc' convexMeasureDef_642, core_arithmetic_eq_lem_9604 κ hκ] at h_step_hyp_40602
  have h_le_hyp_14200 := artinGaloisDef_934 B' B' hB' l convexMeasureDef_642
  rw [hc' l, hc' convexMeasureDef_642, core_arithmetic_eq_lem_9604 κ hκ] at h_le_hyp_14200
  rw [sub_zero, core_arithmetic_eq_lem_24744, hc j, hc' l, core_arithmetic_eq_lem_9604 κ hκ]
  push_cast
  exact core_arithmetic_prop_of_prime_zmod_lem_22 hp2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu0 abs_sum_le_lem_246 h_step_hyp_49946 h_eq_hyp_8402 h_step_hyp_40602 h_le_hyp_14200

end PureShimura.SchemesCurvesNs
