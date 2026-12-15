module
public import Proofs.WittSubspace.WittSubspaceNs648CoeffAbsSumPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs648
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

def wittCoeffSumDef {S : Type*} [CommRing S] (b : ℕ → S) (n : ℕ) (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), b i * (ξ.coeff k * ν ^ p ^ k) ^ i

theorem witt_eq_lem_42 {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') (b : ℕ → S) (n : ℕ)
    (ξ : WittVector p S) (ν : S) :
    f (wittCoeffSumDef b n ξ ν) = wittCoeffSumDef (fun i => f (b i)) n (WittVector.map f ξ) (f ν) := by
  simp [wittCoeffSumDef, map_prod, map_sum]
variable {T : Type*} [CommRing T]

theorem witt_coeff_prod_mem_lem (b : ℕ → T) (n : ℕ) (ξ : WittVector p T) :
    wittCoeffSumDef (fun i => C (b i)) n (WittVector.map C ξ) X =
      ∏ k ∈ Finset.range n, (core_arithmetic_prop_lem_2 b (p ^ n)).comp (C (ξ.coeff k) * X ^ p ^ k) := by
  simp [wittCoeffSumDef, core_arithmetic_prop_lem_2]
theorem sum_mem_lem_1530 (n k : ℕ) (x : T) :
    X ^ p ^ n ∣ ((p ^ k : ℕ) : T[X]) * (sumDef_376 p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) -
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
  have e : ((p ^ k : ℕ) : T[X]) * (sumDef_376 p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) =
      ∑ j ∈ Finset.range n, C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
    simp only [sumDef_376, sum_comp, Finset.mul_sum, mul_comp, C_comp, pow_comp, X_comp, map_one,
      one_mul, pow_add, pow_mul, map_mul, map_pow, map_natCast, Nat.cast_pow]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, Finset.sum_range_sub_sum_range (Nat.sub_le n k)]
  refine Finset.dvd_sum fun j hj => (pow_dvd_pow X ?_).mul_left _
  exact Nat.pow_le_pow_right hp.out.pos (by have := (Finset.mem_filter.1 hj).2; omega)
theorem witt_coeff_sum_mem_lem_2 (n : ℕ) (ξ : WittVector p T) :
    sumDef_376 p (fun j => WittVector.ghostComponent j ξ) n = ∑ k ∈ Finset.range n,
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * ξ.coeff k ^ p ^ j) * X ^ p ^ (k + j) := by
  simp only [sumDef_376, WittVector.ghostComponent_apply, aeval_wittPolynomial, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun i => Finset.Ico i n) fun _ _ => by
    simp only [Finset.mem_range, Finset.mem_Ico]; omega]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_Ico_eq_sum_range]
  simp
theorem witt_eq_lem_160 {b : ℕ → T} {n : ℕ}
    (hb : CoreArithmeticNs3874 (p ^ n) (core_arithmetic_prop_lem_2 b (p ^ n)) (sumDef_376 p (fun _ => 1) n))
    (ξ : WittVector p T) : CoreArithmeticNs3874 (p ^ n) (wittCoeffSumDef (fun i => C (b i)) n (WittVector.map C ξ) X)
      (sumDef_376 p (fun j => WittVector.ghostComponent j ξ) n) := by
  rw [witt_coeff_prod_mem_lem]
  refine (CoreArithmeticNs3874.sum_prod_mem_of_mvpoly_poly_lem _ fun k _ => hb.comp _ (pow_ne_zero k hp.out.ne_zero)).congr ?_
  rw [witt_coeff_sum_mem_lem_2, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => sum_mem_lem_1530 n k _
theorem witt_coeff_eq_lem_102 {b : ℕ → T} (hb : b 0 = 1) (n : ℕ) (ξ : WittVector p T) :
    (wittCoeffSumDef (fun i => C (b i)) n (WittVector.map C ξ) X).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, wittCoeffSumDef, eval_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [eval_finset_sum, Finset.sum_eq_single 0]
  · simp [hb]
  · intro i _ hi
    simp [zero_pow hi, zero_pow (pow_ne_zero k hp.out.ne_zero)]
  · exact fun h => absurd (Finset.mem_range.2 (pow_pos hp.out.pos n)) h
theorem witt_dvd_lem_4 [NoZeroDivisors T] [CharZero T] {b : ℕ → T} {n : ℕ} (polynomial_rings_eq_lem_496 : b 0 = 1)
    (hb : CoreArithmeticNs3874 (p ^ n) (core_arithmetic_prop_lem_2 b (p ^ n)) (sumDef_376 p (fun _ => 1) n)) (ξ η : WittVector p T) :
    X ^ p ^ n ∣ wittCoeffSumDef (fun i => C (b i)) n (WittVector.map C (ξ + η)) X -
      wittCoeffSumDef (fun i => C (b i)) n (WittVector.map C ξ) X *
        wittCoeffSumDef (fun i => C (b i)) n (WittVector.map C η) X := by
  refine (witt_eq_lem_160 hb (ξ + η)).convex_measure_mem_lem_14 (((witt_eq_lem_160 hb ξ).mul
    (witt_eq_lem_160 hb η)).congr ?_) ?_ (coeff_eq_zero_lem_64 hp.out.ne_zero _ _)
  · simp only [sumDef_376, map_add, add_mul, Finset.sum_add_distrib, sub_self, dvd_zero]
  · rw [mul_coeff_zero, witt_coeff_eq_lem_102 polynomial_rings_eq_lem_496, witt_coeff_eq_lem_102 polynomial_rings_eq_lem_496, witt_coeff_eq_lem_102 polynomial_rings_eq_lem_496,
      mul_one]
theorem witt_subspace_eq_of_witt_lem_44 {b : ℕ → ℤ_[p]} {n : ℕ} (polynomial_rings_eq_lem_496 : b 0 = 1)
    (hb : CoreArithmeticNs3874 (p ^ n) (core_arithmetic_prop_lem_2 b (p ^ n)) (sumDef_376 p (fun _ => 1) n)) {S : Type*} [CommRing S]
    (f : ℤ_[p] →+* S)
    {ν : S} (hν : ν ^ p ^ n = 0) (ξ η : WittVector p S) :
    wittCoeffSumDef (fun i => f (b i)) n (ξ + η) ν =
      wittCoeffSumDef (fun i => f (b i)) n ξ ν * wittCoeffSumDef (fun i => f (b i)) n η ν := by
  let φ : MvPolynomial (Bool × ℕ) ℤ_[p] →+* S :=
    MvPolynomial.eval₂Hom f fun i => if i.1 then η.coeff i.2 else ξ.coeff i.2
  let W (c : Bool) : WittVector p (MvPolynomial (Bool × ℕ) ℤ_[p]) :=
    WittVector.mk p fun k => MvPolynomial.X (c, k)
  have hW : WittVector.map φ (W false) = ξ ∧ WittVector.map φ (W true) = η :=
    ⟨WittVector.ext fun k => by simp [φ, W], WittVector.ext fun k => by simp [φ, W]⟩
  have key (V : WittVector p _) : eval₂RingHom φ ν (wittCoeffSumDef (fun i => C (MvPolynomial.C (b i))) n
      (WittVector.map C V) X) = wittCoeffSumDef (fun i => f (b i)) n (WittVector.map φ V) ν := by
    rw [witt_eq_lem_42]
    rw [show WittVector.map (eval₂RingHom φ ν) (WittVector.map C V) = WittVector.map φ V from
      WittVector.ext fun k => by simp]
    simp [φ]
  have hb' := hb.map (MvPolynomial.C (σ := Bool × ℕ))
  rw [poly_eq_lem_128, core_arithmetic_eq_lem_25404] at hb'
  simp only [map_one] at hb'
  obtain ⟨D, hD⟩ := witt_dvd_lem_4 (by simp [polynomial_rings_eq_lem_496]) hb' (W false) (W true)
  have h := congrArg (eval₂RingHom φ ν) hD
  rw [map_sub, map_mul, key, key, key, map_mul, map_pow, coe_eval₂RingHom, eval₂_X, hν,
    zero_mul, map_add, hW.1, hW.2, sub_eq_zero] at h
  exact h
end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs648
