module
public import Proofs.WittSubspace.WittSubspaceNs648CoeffAbsSum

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
  simp [wittCoeffSumDef, WittVector.map_coeff]

variable {T : Type*} [CommRing T]

theorem witt_coeff_prod_mem_lem (b : ℕ → T) (n : ℕ) (ξ : WittVector p T) :
    wittCoeffSumDef (fun i => C (b i)) n (WittVector.map C ξ) X =
      ∏ k ∈ Finset.range n, (core_arithmetic_prop_lem_2 b (p ^ n)).comp (C (ξ.coeff k) * X ^ p ^ k) := by
  simp [wittCoeffSumDef, core_arithmetic_prop_lem_2, WittVector.map_coeff, sum_comp]

theorem sum_mem_lem_1530 (n k : ℕ) (x : T) :
    X ^ p ^ n ∣ ((p ^ k : ℕ) : T[X]) * (sumDef_376 p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) -
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
  have e : ((p ^ k : ℕ) : T[X]) * (sumDef_376 p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) =
      ∑ j ∈ Finset.range n, C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
    simp only [sumDef_376, sum_comp, map_one, one_mul, pow_comp, X_comp, Finset.mul_sum, mul_pow, ← pow_mul, ← pow_add,
      map_mul, map_pow, map_natCast, Nat.cast_pow, mul_assoc]
  rw [e, Finset.sum_range_sub_sum_range (Nat.sub_le n k)]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_left (pow_dvd_pow X ?_) _
  exact Nat.pow_le_pow_right hp.out.pos (by have := (Finset.mem_filter.1 hj).2; omega)

theorem witt_coeff_sum_mem_lem_2 (n : ℕ) (ξ : WittVector p T) :
    sumDef_376 p (fun j => WittVector.ghostComponent j ξ) n = ∑ k ∈ Finset.range n,
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * ξ.coeff k ^ p ^ j) * X ^ p ^ (k + j) := by
  rw [← Finset.sum_range_diag_flip n (fun k j => C ((p : T) ^ k * ξ.coeff k ^ p ^ j) * X ^ p ^ (k + j))]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

theorem witt_eq_lem_160 {b : ℕ → T} {n : ℕ} (hb : CoreArithmeticNs3874 (p ^ n) (core_arithmetic_prop_lem_2 b (p ^ n)) (sumDef_376 p (fun _ => 1) n))
    (ξ : WittVector p T) : CoreArithmeticNs3874 (p ^ n) (wittCoeffSumDef (fun i => C (b i)) n (WittVector.map C ξ) X)
      (sumDef_376 p (fun j => WittVector.ghostComponent j ξ) n) := by
  rw [witt_coeff_prod_mem_lem, witt_coeff_sum_mem_lem_2]
  exact CoreArithmeticNs3874.sum_prod_mem_of_mvpoly_poly_lem _ fun k _ =>
    (hb.comp (ξ.coeff k) (pow_ne_zero k hp.out.ne_zero)).congr (sum_mem_lem_1530 n k _)

theorem witt_coeff_eq_lem_102 {b : ℕ → T} (hb : b 0 = 1) (n : ℕ) (ξ : WittVector p T) :
    (wittCoeffSumDef (fun i => C (b i)) n (WittVector.map C ξ) X).coeff 0 = 1 := by
  rw [witt_coeff_prod_mem_lem, coeff_zero_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_pow, eval_X, zero_pow (pow_ne_zero k hp.out.ne_zero),
    mul_zero, ← coeff_zero_eq_eval_zero, coeff_eq_lem_946 b (pow_pos hp.out.pos n), hb]

theorem witt_dvd_lem_4 [NoZeroDivisors T] [CharZero T] {b : ℕ → T} {n : ℕ} (polynomial_rings_eq_lem_496 : b 0 = 1)
    (hb : CoreArithmeticNs3874 (p ^ n) (core_arithmetic_prop_lem_2 b (p ^ n)) (sumDef_376 p (fun _ => 1) n)) (ξ η : WittVector p T) :
    X ^ p ^ n ∣ wittCoeffSumDef (fun i => C (b i)) n (WittVector.map C (ξ + η)) X -
      wittCoeffSumDef (fun i => C (b i)) n (WittVector.map C ξ) X * wittCoeffSumDef (fun i => C (b i)) n (WittVector.map C η) X := by
  have h := (witt_eq_lem_160 hb ξ).mul (witt_eq_lem_160 hb η)
  have e : sumDef_376 p (fun j => WittVector.ghostComponent j ξ) n + sumDef_376 p (fun j => WittVector.ghostComponent j η) n =
      sumDef_376 p (fun j => WittVector.ghostComponent j (ξ + η)) n := by
    simp only [sumDef_376, map_add, add_mul, Finset.sum_add_distrib]
  rw [e] at h
  refine (witt_eq_lem_160 hb (ξ + η)).convex_measure_mem_lem_14 h ?_ (coeff_eq_zero_lem_64 hp.out.ne_zero _ _)
  simp only [mul_coeff_zero, witt_coeff_eq_lem_102 polynomial_rings_eq_lem_496, mul_one]

theorem witt_subspace_eq_of_witt_lem_44 {b : ℕ → ℤ_[p]} {n : ℕ} (polynomial_rings_eq_lem_496 : b 0 = 1)
    (hb : CoreArithmeticNs3874 (p ^ n) (core_arithmetic_prop_lem_2 b (p ^ n)) (sumDef_376 p (fun _ => 1) n)) {S : Type*} [CommRing S] (f : ℤ_[p] →+* S)
    {ν : S} (hν : ν ^ p ^ n = 0) (ξ η : WittVector p S) :
    wittCoeffSumDef (fun i => f (b i)) n (ξ + η) ν = wittCoeffSumDef (fun i => f (b i)) n ξ ν * wittCoeffSumDef (fun i => f (b i)) n η ν := by
  let x : WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p]) := WittVector.mk p fun k => MvPolynomial.X (.inl k)
  let y : WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p]) := WittVector.mk p fun k => MvPolynomial.X (.inr k)
  let g : MvPolynomial (ℕ ⊕ ℕ) ℤ_[p] →+* S := MvPolynomial.eval₂Hom f (Sum.elim ξ.coeff η.coeff)
  let G : (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p])[X] →+* S := eval₂RingHom g ν
  have hC (z : WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p])) :
      WittVector.map G (WittVector.map C z) = WittVector.map g z := by
    ext k
    simp [G, WittVector.map_coeff]
  have hx : WittVector.map g x = ξ := by
    ext k
    simp [g, x, WittVector.map_coeff]
  have hy : WittVector.map g y = η := by
    ext k
    simp [g, y, WittVector.map_coeff]
  have hb' := hb.map (MvPolynomial.C (σ := ℕ ⊕ ℕ))
  simp only [poly_eq_lem_128, core_arithmetic_eq_lem_25404, map_one] at hb'
  have h := map_dvd G (witt_dvd_lem_4 (by simp [polynomial_rings_eq_lem_496]) hb' x y)
  have hX : G X = ν := by simp [G]
  have hf (i : ℕ) : G (C (MvPolynomial.C (b i))) = f (b i) := by simp [G, g]
  simpa only [map_pow, map_sub, map_mul, witt_eq_lem_42, hC, map_add, hx, hy, hX, hf, hν, zero_dvd_iff,
    sub_eq_zero] using h

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs648
