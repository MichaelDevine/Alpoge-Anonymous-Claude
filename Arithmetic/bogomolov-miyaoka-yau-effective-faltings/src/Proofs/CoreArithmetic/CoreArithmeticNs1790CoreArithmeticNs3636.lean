import Mathlib

noncomputable section

open PowerSeries Finset

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.CoreArithmeticNs1790

variable {R : Type} [CommRing R]

private def CoreArithmeticNs3636 (n : ℕ) (p q : PowerSeries R) : Prop := ∀ i < n, coeff i p = coeff i q

private theorem CoreArithmeticNs3636.mono {n m : ℕ} {p q : PowerSeries R} (h : CoreArithmeticNs3636 n p q) (hm : m ≤ n) :
    CoreArithmeticNs3636 m p q := fun i hi => h i (by omega)

private theorem CoreArithmeticNs3636.trans {n : ℕ} {p q u : PowerSeries R} (h : CoreArithmeticNs3636 n p q) (h' : CoreArithmeticNs3636 n q u) :
    CoreArithmeticNs3636 n p u := fun i hi => (h i hi).trans (h' i hi)

private theorem CoreArithmeticNs3636.add {n : ℕ} {p p' q q' : PowerSeries R} (hp : CoreArithmeticNs3636 n p p') (hq : CoreArithmeticNs3636 n q q') :
    CoreArithmeticNs3636 n (p + q) (p' + q') := fun i hi => by simp [hp i hi, hq i hi]

private theorem CoreArithmeticNs3636.core_arithmetic_prop_lem_12 {n : ℕ} {p p' q q' : PowerSeries R} (hp : CoreArithmeticNs3636 n p p') (hq : CoreArithmeticNs3636 n q q') :
    CoreArithmeticNs3636 n (p - q) (p' - q') := fun i hi => by simp [hp i hi, hq i hi]

private theorem CoreArithmeticNs3636.mul {n : ℕ} {p p' q q' : PowerSeries R} (hp : CoreArithmeticNs3636 n p p') (hq : CoreArithmeticNs3636 n q q') :
    CoreArithmeticNs3636 n (p * q) (p' * q') := fun i hi => by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_antidiagonal.mp hx
  rw [hp x.1 (by omega), hq x.2 (by omega)]

private theorem CoreArithmeticNs3636.pow {n : ℕ} {p p' : PowerSeries R} (hp : CoreArithmeticNs3636 n p p') (k : ℕ) :
    CoreArithmeticNs3636 n (p ^ k) (p' ^ k) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hp

private theorem CoreArithmeticNs3636.core_arithmetic_prop_lem_8 {n : ℕ} {ι : Type} (L : Finset ι) {p p' : ι → PowerSeries R}
    (h : ∀ i ∈ L, CoreArithmeticNs3636 n (p i) (p' i)) : CoreArithmeticNs3636 n (∑ i ∈ L, p i) (∑ i ∈ L, p' i) := fun k hk => by
  rw [map_sum, map_sum]
  exact sum_congr rfl fun i hi => h i hi k hk

private theorem CoreArithmeticNs3636.core_arithmetic_prop_lem_4 {n : ℕ} {p p' q q' : PowerSeries R} (hp0 : constantCoeff p = 0)
    (h_le_hyp_9426 : constantCoeff p' = 0) (polynomial_rings_eq_lem_1442 : constantCoeff q = 0) (h_step_hyp_23164 : constantCoeff q' = 0) (hp : CoreArithmeticNs3636 n p p')
    (hq : CoreArithmeticNs3636 n q q') : CoreArithmeticNs3636 (n + 1) (p * q) (p' * q') := fun i hi => by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_antidiagonal.mp hx
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · rw [h1, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hp0, h_le_hyp_9426, zero_mul, zero_mul]
  rcases Nat.eq_zero_or_pos x.2 with h2 | h2
  · rw [h2, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, polynomial_rings_eq_lem_1442, h_step_hyp_23164, mul_zero, mul_zero]
  rw [hp x.1 (by omega), hq x.2 (by omega)]

private theorem CoreArithmeticNs3636.polynomial_rings_prop_of_mvpoly_poly_lem_16 {n e : ℕ} (he : 1 ≤ e) {p p' : PowerSeries R} (hp : CoreArithmeticNs3636 n p p') :
    CoreArithmeticNs3636 (n + 1) (X ^ e * p) (X ^ e * p') := fun i hi => by
  rw [coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs with h
  · exact hp _ (by omega)
  · rfl

theorem core_arithmetic_exists_of_coeff_lem (Ψ : PowerSeries R → PowerSeries R)
    (h0 : ∀ p, constantCoeff p = 0 → constantCoeff (Ψ p) = 0)
    (h : ∀ (n : ℕ) (p q : PowerSeries R), constantCoeff p = 0 → constantCoeff q = 0 →
      (∀ i < n, coeff i p = coeff i q) → ∀ i < n + 1, coeff i (Ψ p) = coeff i (Ψ q)) :
    ∃! p, constantCoeff p = 0 ∧ Ψ p = p := by
  set u : ℕ → PowerSeries R := fun k => Ψ^[k] 0 with hu
  have hsucc : ∀ k, u (k + 1) = Ψ (u k) := fun k => Function.iterate_succ_apply' Ψ k 0
  have hu0 : ∀ k, constantCoeff (u k) = 0 := by
    intro k
    induction k with
    | zero => simp [hu]
    | succ k ih => rw [hsucc]; exact h0 _ ih
  have core_arithmetic_exists_lem_630 : ∀ k, CoreArithmeticNs3636 k (u (k + 1)) (u k) := by
    intro k
    induction k with
    | zero => exact fun _ hi => absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      have := h k _ _ (hu0 (k + 1)) (hu0 k) ih
      intro i hi
      rw [hsucc (k + 1), this i hi, ← hsucc k]
  have h_step_hyp_23066 : ∀ k m, k ≤ m → CoreArithmeticNs3636 k (u m) (u k) := by
    intro k m artin_galois_eq_lem_8704
    induction m, artin_galois_eq_lem_8704 using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m artin_galois_eq_lem_8704 ih => exact ((core_arithmetic_exists_lem_630 m).mono artin_galois_eq_lem_8704).trans ih
  set p := PowerSeries.mk fun i => coeff i (u (i + 1)) with hp
  have hpu : ∀ n, CoreArithmeticNs3636 n p (u n) := by
    intro n i hi
    rw [hp, coeff_mk]
    exact (h_step_hyp_23066 (i + 1) n hi i (Nat.lt_succ_self i)).symm
  have hp0 : constantCoeff p = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hp, coeff_mk, coeff_zero_eq_constantCoeff_apply]
    exact hu0 1
  refine ⟨p, ⟨hp0, ?_⟩, ?_⟩
  · ext i
    rw [h i p (u i) hp0 (hu0 i) (hpu i) i (Nat.lt_succ_self i), ← hsucc, hp, coeff_mk]
  · rintro q ⟨polynomial_rings_eq_lem_1442, hq⟩
    have h_step_hyp_48690 : ∀ n, CoreArithmeticNs3636 n q p := by
      intro n
      induction n with
      | zero => exact fun _ hi => absurd hi (Nat.not_lt_zero _)
      | succ n ih =>
        have := h n q p polynomial_rings_eq_lem_1442 hp0 ih
        intro i hi
        have hpf : Ψ p = p := by
          ext j
          rw [h j p (u j) hp0 (hu0 j) (hpu j) j (Nat.lt_succ_self j), ← hsucc, hp, coeff_mk]
        rw [← hq, ← hpf]
        exact this i hi
    ext i
    exact h_step_hyp_48690 (i + 1) i (Nat.lt_succ_self i)

def coreArithmeticDef_2644 (a b : ℕ) (t : R) (Y : PowerSeries R) {ι : Type} (L : Finset ι) (c : ι → R) (e f g : ι → ℕ)
    (P : PowerSeries R) : PowerSeries R :=
  C t * ((Y ^ b - 1) - P * ∑ j ∈ range a, ((1 + P) ^ j - 1) -
    ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i)

private theorem sum_eq_zero_lem_8 {P : PowerSeries R} (hP : constantCoeff P = 0) (a : ℕ) :
    constantCoeff (∑ j ∈ range a, ((1 + P) ^ j - 1)) = 0 := by
  simp [hP]

theorem core_arithmetic_exists_lem_670 (a b : ℕ) (t : R) {Y : PowerSeries R} (hY : constantCoeff Y = 1) {ι : Type}
    (L : Finset ι) (c : ι → R) (e f g : ι → ℕ) (he : ∀ i ∈ L, 1 ≤ e i) :
    ∃! P, constantCoeff P = 0 ∧ coreArithmeticDef_2644 a b t Y L c e f g P = P := by
  have h_abs_hyp_36 : ∀ (P : PowerSeries R), ∀ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i =
      X ^ e i * (C (c i) * Y ^ f i * (1 + P) ^ g i) := fun _ _ _ => by ring
  apply core_arithmetic_exists_of_coeff_lem
  · intro P hP
    have hsum : constantCoeff (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) = 0 := by
      rw [sum_congr rfl (h_abs_hyp_36 P), map_sum]
      refine sum_eq_zero fun i hi => ?_
      rw [map_mul, map_pow, constantCoeff_X, zero_pow (by have := he i hi; omega), zero_mul]
    simp only [coreArithmeticDef_2644, map_mul, map_sub, hsum, map_pow, hY, hP, sum_eq_zero_lem_8 hP]
    simp
  · intro n P Q hP hQ hPQ
    have hPQ' : CoreArithmeticNs3636 n P Q := hPQ
    have h1 : CoreArithmeticNs3636 n (1 + P) (1 + Q) := CoreArithmeticNs3636.add (fun _ _ => rfl) hPQ'
    have hT : CoreArithmeticNs3636 n (∑ j ∈ range a, ((1 + P) ^ j - 1)) (∑ j ∈ range a, ((1 + Q) ^ j - 1)) :=
      CoreArithmeticNs3636.core_arithmetic_prop_lem_8 _ fun j _ => (h1.pow j).core_arithmetic_prop_lem_12 fun _ _ => rfl
    have h_eq_hyp_1326 : CoreArithmeticNs3636 (n + 1) (P * ∑ j ∈ range a, ((1 + P) ^ j - 1)) (Q * ∑ j ∈ range a, ((1 + Q) ^ j - 1)) :=
      CoreArithmeticNs3636.core_arithmetic_prop_lem_4 hP hQ (sum_eq_zero_lem_8 hP a) (sum_eq_zero_lem_8 hQ a) hPQ' hT
    have hsum : CoreArithmeticNs3636 (n + 1) (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i)
        (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + Q) ^ g i) := by
      rw [sum_congr rfl (h_abs_hyp_36 P), sum_congr rfl (h_abs_hyp_36 Q)]
      exact CoreArithmeticNs3636.core_arithmetic_prop_lem_8 _ fun i hi =>
        CoreArithmeticNs3636.polynomial_rings_prop_of_mvpoly_poly_lem_16 (he i hi) (CoreArithmeticNs3636.mul (fun _ _ => rfl) (h1.pow _))
    have core_arithmetic_eq_lem_7230 : CoreArithmeticNs3636 (n + 1) (coreArithmeticDef_2644 a b t Y L c e f g P) (coreArithmeticDef_2644 a b t Y L c e f g Q) :=
      CoreArithmeticNs3636.mul (fun _ _ => rfl) (CoreArithmeticNs3636.core_arithmetic_prop_lem_12 (CoreArithmeticNs3636.core_arithmetic_prop_lem_12 (fun _ _ => rfl) h_eq_hyp_1326) hsum)
    exact core_arithmetic_eq_lem_7230

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.CoreArithmeticNs1790
