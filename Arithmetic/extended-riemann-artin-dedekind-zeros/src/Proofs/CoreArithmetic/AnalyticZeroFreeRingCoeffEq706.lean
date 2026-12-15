module

public import Proofs.CoreArithmetic.AnalyticZeroFreeRingNatDegLe

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
namespace CoreArithmeticVecNs
open Polynomial

section Ring
variable {R : Type} [CommRing R]

theorem coeff_eq_lem_706 (p : R × R) (Q : R[X]) : (IsNatDegLePred6 p * Q).coeff 0 = p.2 * Q.coeff 0 := by
  simp [IsNatDegLePred6, add_mul, mul_assoc]

theorem coeff_eq_lem_840 (p : R × R) (Q : R[X]) (r : ℕ) :
    (IsNatDegLePred6 p * Q).coeff (r + 1) = p.1 * Q.coeff r + p.2 * Q.coeff (r + 1) := by
  simp [IsNatDegLePred6, add_mul, mul_assoc, coeff_C_mul, coeff_X_mul]

theorem nat_deg_sum_prod_le_lem_6 (p : R × R) (j : ℕ) : (IsNatDegLePred6 p ^ j).natDegree ≤ j :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left j (matrix_nat_deg_le_lem_8 p))

theorem nat_deg_sum_prod_le_lem_4 {ι : Type} (S : Finset ι) (q : ι → R × R) (f : ι → ℕ) :
    (∏ u ∈ S, IsNatDegLePred6 (q u) ^ f u).natDegree ≤ ∑ u ∈ S, f u :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => nat_deg_sum_prod_le_lem_6 _ _)

theorem core_arithmetic_eq_lem_25740 (p : R × R) : reflect 1 (IsNatDegLePred6 p) = IsNatDegLePred6 (p.2, p.1) := by
  have h1 : reflect 1 (C p.1 * X) = C p.1 := by
    simp
  simp only [IsNatDegLePred6, reflect_add, h1, reflect_C]
  ring

theorem abs_sum_prod_mem_lem_4 (p : R × R) (j : ℕ) : reflect j (IsNatDegLePred6 p ^ j) = IsNatDegLePred6 (p.2, p.1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, reflect_mul _ _ (nat_deg_sum_prod_le_lem_6 p j) (matrix_nat_deg_le_lem_8 p), ih, core_arithmetic_eq_lem_25740,
      pow_succ]

theorem sum_prod_mem_lem_242 {ι : Type} [DecidableEq ι] (S : Finset ι) (q : ι → R × R) (f : ι → ℕ) :
    reflect (∑ u ∈ S, f u) (∏ u ∈ S, IsNatDegLePred6 (q u) ^ f u) = ∏ u ∈ S, IsNatDegLePred6 ((q u).2, (q u).1) ^ f u := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      reflect_mul _ _ (nat_deg_sum_prod_le_lem_6 _ _) (nat_deg_sum_prod_le_lem_4 S q f), ih, abs_sum_prod_mem_lem_4]

end Ring

section Int

theorem coeff_abs_le_lem_44 {p : ℤ × ℤ} {H B : ℤ} (h1 : |p.1| ≤ H) (h2 : |p.2| ≤ H) {Q : ℤ[X]}
    (hQ : ∀ r, |Q.coeff r| ≤ B) (r : ℕ) : |(IsNatDegLePred6 p * Q).coeff r| ≤ 2 * H * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hQ 0)
  have hH : 0 ≤ H := (abs_nonneg _).trans h1
  rcases r with _ | r
  · rw [coeff_eq_lem_706, abs_mul]
    nlinarith [abs_nonneg p.2, abs_nonneg (Q.coeff 0), hQ 0]
  · rw [coeff_eq_lem_840]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg p.1, abs_nonneg p.2, abs_nonneg (Q.coeff r), abs_nonneg (Q.coeff (r + 1)), hQ r,
      hQ (r + 1)]

theorem coeff_abs_le_lem_36 {p : ℤ × ℤ} {H B : ℤ} (h1 : |p.1| ≤ H) (h2 : |p.2| ≤ H) {Q : ℤ[X]}
    (hQ : ∀ r, |Q.coeff r| ≤ B) (j : ℕ) (r : ℕ) : |(IsNatDegLePred6 p ^ j * Q).coeff r| ≤ (2 * H) ^ j * B := by
  induction j generalizing r with
  | zero => simpa using hQ r
  | succ j ih =>
    rw [pow_succ, mul_comm (IsNatDegLePred6 p ^ j) (IsNatDegLePred6 p), mul_assoc, pow_succ]
    have := coeff_abs_le_lem_44 h1 h2 ih r
    linarith

theorem coeff_abs_sum_le_lem_4 {ι : Type} [DecidableEq ι] (S : Finset ι) (q : ι → ℤ × ℤ) (f : ι → ℕ)
    {H B : ℤ} (h1 : ∀ u, |(q u).1| ≤ H) (h2 : ∀ u, |(q u).2| ≤ H) {Q : ℤ[X]} (hQ : ∀ r, |Q.coeff r| ≤ B) (r : ℕ) :
    |((∏ u ∈ S, IsNatDegLePred6 (q u) ^ f u) * Q).coeff r| ≤ (2 * H) ^ (∑ u ∈ S, f u) * B := by
  induction S using Finset.induction_on generalizing r with
  | empty => simpa using hQ r
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc, pow_add, mul_assoc]
    exact coeff_abs_le_lem_36 (h1 a) (h2 a) ih (f a) r

end Int

section Field
variable {K : Type} [Field K]

theorem coprime_ne_zero_lem_4 {p q : K × K} (h : p.1 * q.2 ≠ p.2 * q.1) : IsCoprime (IsNatDegLePred6 p) (IsNatDegLePred6 q) := by
  have hd : p.2 * q.1 - p.1 * q.2 ≠ 0 := fun h' => h (by linear_combination -h')
  refine ⟨C (q.1 / (p.2 * q.1 - p.1 * q.2)), C (-p.1 / (p.2 * q.1 - p.1 * q.2)), ?_⟩
  have e1 : q.1 / (p.2 * q.1 - p.1 * q.2) * p.1 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.1 = 0 := by
    field_simp; ring
  have e2 : q.1 / (p.2 * q.1 - p.1 * q.2) * p.2 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.2 = 1 := by
    rw [show q.1 / (p.2 * q.1 - p.1 * q.2) * p.2 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.2 =
      (p.2 * q.1 - p.1 * q.2) / (p.2 * q.1 - p.1 * q.2) by ring, div_self hd]
  calc C (q.1 / (p.2 * q.1 - p.1 * q.2)) * IsNatDegLePred6 p + C (-p.1 / (p.2 * q.1 - p.1 * q.2)) * IsNatDegLePred6 q
      = C (q.1 / (p.2 * q.1 - p.1 * q.2) * p.1 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.1) * X +
        C (q.1 / (p.2 * q.1 - p.1 * q.2) * p.2 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.2) := by
        simp only [IsNatDegLePred6, C_add, C_mul]; ring
    _ = 1 := by rw [e1, e2]; simp

theorem core_arithmetic_dvd_lem_8 {p : K × K} (hp : p.1 ≠ 0) {c : K} (hc : c ≠ 0) : ¬ IsNatDegLePred6 p ∣ C c := by
  intro h
  have := natDegree_le_of_dvd h (C_ne_zero.2 hc)
  rw [natDegree_C, IsNatDegLePred6, natDegree_linear hp] at this
  exact absurd this (by norm_num)


theorem core_arithmetic_eq_zero_of_coprime_sum_lem_2 {k : ℕ} (m m' : Fin k → K × K) (s c : Fin k → ℕ) (hm : ∀ v, (m v).1 ≠ 0)
    (hmm' : ∀ v, IsCoprime (IsNatDegLePred6 (m v)) (IsNatDegLePred6 (m' v)))
    (hmm : Pairwise fun v u => IsCoprime (IsNatDegLePred6 (m v)) (IsNatDegLePred6 (m u))) (P : K[X]) (d : (Σ v, Fin (s v)) → K)
    (h : (∏ w, IsNatDegLePred6 (m w) ^ s w) * P + ∑ p : (Σ v, Fin (s v)), C (d p) * (IsNatDegLePred6 (m p.1) ^ (p.2 : ℕ) *
      IsNatDegLePred6 (m' p.1) ^ (c p.1 - p.2) * ∏ u ∈ Finset.univ.erase p.1, IsNatDegLePred6 (m u) ^ (3 * s u)) = 0) :
    d = 0 := by
  suffices key : ∀ v (i : ℕ) (hi : i < s v), d ⟨v, ⟨i, hi⟩⟩ = 0 by
    funext p
    exact key p.1 p.2 p.2.2
  intro v i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have h_ne_zero_hyp_608 : IsNatDegLePred6 (m v) ≠ 0 := by
    intro h0
    have := congrArg (coeff · 1) h0
    simp [IsNatDegLePred6] at this
    exact hm v this
  have hD : IsNatDegLePred6 (m v) ^ (i + 1) ∣ (∏ w, IsNatDegLePred6 (m w) ^ s w) * P :=
    dvd_mul_of_dvd_left ((pow_dvd_pow _ hi).trans
      (Finset.dvd_prod_of_mem (fun w => IsNatDegLePred6 (m w) ^ s w) (Finset.mem_univ v))) P
  have hR : ∀ p ∈ Finset.univ.erase (⟨v, ⟨i, hi⟩⟩ : Σ v, Fin (s v)), IsNatDegLePred6 (m v) ^ (i + 1) ∣
      C (d p) * (IsNatDegLePred6 (m p.1) ^ (p.2 : ℕ) * IsNatDegLePred6 (m' p.1) ^ (c p.1 - p.2) *
        ∏ u ∈ Finset.univ.erase p.1, IsNatDegLePred6 (m u) ^ (3 * s u)) := by
    rintro ⟨u, ⟨j, hj⟩⟩ hp
    have coeff_ne_zero_of_val_lem := Finset.ne_of_mem_erase hp
    by_cases hu : u = v
    · subst hu
      have hji : j ≠ i := fun e => coeff_ne_zero_of_val_lem (by subst e; rfl)
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [ih j hlt hj]
        simp
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hgt) _) _) _
    · have core_arithmetic_eq_lem_15176 : v ∈ Finset.univ.erase u := Finset.mem_erase.2 ⟨fun e => hu e.symm, Finset.mem_univ v⟩
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : i + 1 ≤ 3 * s v)).trans
        (Finset.dvd_prod_of_mem (fun u' => IsNatDegLePred6 (m u') ^ (3 * s u')) core_arithmetic_eq_lem_15176)) _) _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨v, ⟨i, hi⟩⟩ : Σ v, Fin (s v)))] at h
  have h0 : IsNatDegLePred6 (m v) ^ (i + 1) ∣ IsNatDegLePred6 (m v) ^ i * (C (d ⟨v, ⟨i, hi⟩⟩) * (IsNatDegLePred6 (m' v) ^ (c v - i) *
      ∏ u ∈ Finset.univ.erase v, IsNatDegLePred6 (m u) ^ (3 * s u))) := by
    have e : IsNatDegLePred6 (m v) ^ i * (C (d ⟨v, ⟨i, hi⟩⟩) * (IsNatDegLePred6 (m' v) ^ (c v - i) *
        ∏ u ∈ Finset.univ.erase v, IsNatDegLePred6 (m u) ^ (3 * s u))) = -((∏ w, IsNatDegLePred6 (m w) ^ s w) * P +
        ∑ p ∈ Finset.univ.erase (⟨v, ⟨i, hi⟩⟩ : Σ v, Fin (s v)), C (d p) * (IsNatDegLePred6 (m p.1) ^ (p.2 : ℕ) *
          IsNatDegLePred6 (m' p.1) ^ (c p.1 - p.2) * ∏ u ∈ Finset.univ.erase p.1, IsNatDegLePred6 (m u) ^ (3 * s u))) := by
      linear_combination h
    rw [e]
    exact (dvd_neg).2 (dvd_add hD (Finset.dvd_sum hR))
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero i h_ne_zero_hyp_608)] at h0
  have hcop : IsCoprime (IsNatDegLePred6 (m v)) (IsNatDegLePred6 (m' v) ^ (c v - i) *
      ∏ u ∈ Finset.univ.erase v, IsNatDegLePred6 (m u) ^ (3 * s u)) :=
    ((hmm' v).pow_right).mul_right (IsCoprime.prod_right fun u hu =>
      (hmm (Finset.ne_of_mem_erase hu).symm).pow_right)
  by_contra hd
  exact core_arithmetic_dvd_lem_8 (hm v) hd (hcop.dvd_of_dvd_mul_right h0)

end Field

end CoreArithmeticVecNs

end AnalyticZeroFree
