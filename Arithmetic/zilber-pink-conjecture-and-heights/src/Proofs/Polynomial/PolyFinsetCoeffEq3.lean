module

public import Proofs.Polynomial.PolyMatrix2

@[expose] public section

noncomputable section
namespace aux_sym_9833
namespace AuxNs4795
open Polynomial

section Ring
variable {R : Type} [CommRing R]

theorem coeff_eq_of_poly_lem_51 (p : R × R) (Q : R[X]) : (polyDef_48 p * Q).coeff 0 = p.2 * Q.coeff 0 := by
  simp [polyDef_48, add_mul, mul_assoc]

theorem coeff_eq_of_poly_lem_58 (p : R × R) (Q : R[X]) (r : ℕ) :
    (polyDef_48 p * Q).coeff (r + 1) = p.1 * Q.coeff r + p.2 * Q.coeff (r + 1) := by
  simp [polyDef_48, add_mul, mul_assoc, coeff_C_mul, coeff_X_mul]

theorem poly_le_lem_114 (p : R × R) (j : ℕ) : (polyDef_48 p ^ j).natDegree ≤ j :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left j (poly_le_lem_158 p))

theorem poly_sum_le_of_finset_lem_3 {ι : Type} (S : Finset ι) (q : ι → R × R) (f : ι → ℕ) :
    (∏ u ∈ S, polyDef_48 (q u) ^ f u).natDegree ≤ ∑ u ∈ S, f u :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => poly_le_lem_114 _ _)

theorem aux_eq_lem_16603 (p : R × R) : reflect 1 (polyDef_48 p) = polyDef_48 (p.2, p.1) := by
  have h1 : reflect 1 (C p.1 * X) = C p.1 := by
    simp
  simp only [polyDef_48, reflect_add, h1, reflect_C]
  ring

theorem aux_eq_lem_916 (p : R × R) (j : ℕ) : reflect j (polyDef_48 p ^ j) = polyDef_48 (p.2, p.1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, reflect_mul _ _ (poly_le_lem_114 p j) (poly_le_lem_158 p), ih, aux_eq_lem_16603,
      pow_succ]

theorem sum_prod_eq_of_finset_lem_36 {ι : Type} [DecidableEq ι] (S : Finset ι) (q : ι → R × R) (f : ι → ℕ) :
    reflect (∑ u ∈ S, f u) (∏ u ∈ S, polyDef_48 (q u) ^ f u) = ∏ u ∈ S, polyDef_48 ((q u).2, (q u).1) ^ f u := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      reflect_mul _ _ (poly_le_lem_114 _ _) (poly_sum_le_of_finset_lem_3 S q f), ih, aux_eq_lem_916]

end Ring

section Int

theorem coeff_le_of_poly_lem_27 {p : ℤ × ℤ} {H B : ℤ} (h1 : |p.1| ≤ H) (h2 : |p.2| ≤ H) {Q : ℤ[X]}
    (hQ : ∀ r, |Q.coeff r| ≤ B) (r : ℕ) : |(polyDef_48 p * Q).coeff r| ≤ 2 * H * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hQ 0)
  have hH : 0 ≤ H := (abs_nonneg _).trans h1
  rcases r with _ | r
  · rw [coeff_eq_of_poly_lem_51, abs_mul]
    nlinarith [abs_nonneg p.2, abs_nonneg (Q.coeff 0), hQ 0]
  · rw [coeff_eq_of_poly_lem_58]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg p.1, abs_nonneg p.2, abs_nonneg (Q.coeff r), abs_nonneg (Q.coeff (r + 1)), hQ r,
      hQ (r + 1)]

theorem coeff_le_of_poly_lem_24 {p : ℤ × ℤ} {H B : ℤ} (h1 : |p.1| ≤ H) (h2 : |p.2| ≤ H) {Q : ℤ[X]}
    (hQ : ∀ r, |Q.coeff r| ≤ B) (j : ℕ) (r : ℕ) : |(polyDef_48 p ^ j * Q).coeff r| ≤ (2 * H) ^ j * B := by
  induction j generalizing r with
  | zero => simpa using hQ r
  | succ j ih =>
    rw [pow_succ, mul_comm (polyDef_48 p ^ j) (polyDef_48 p), mul_assoc, pow_succ]
    have := coeff_le_of_poly_lem_27 h1 h2 ih r
    linarith

theorem coeff_sum_le_of_poly_lem_2 {ι : Type} [DecidableEq ι] (S : Finset ι) (q : ι → ℤ × ℤ) (f : ι → ℕ)
    {H B : ℤ} (h1 : ∀ u, |(q u).1| ≤ H) (h2 : ∀ u, |(q u).2| ≤ H) {Q : ℤ[X]} (hQ : ∀ r, |Q.coeff r| ≤ B) (r : ℕ) :
    |((∏ u ∈ S, polyDef_48 (q u) ^ f u) * Q).coeff r| ≤ (2 * H) ^ (∑ u ∈ S, f u) * B := by
  induction S using Finset.induction_on generalizing r with
  | empty => simpa using hQ r
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc, pow_add, mul_assoc]
    exact coeff_le_of_poly_lem_24 (h1 a) (h2 a) ih (f a) r

end Int

section Field
variable {K : Type} [Field K]

theorem aux_lem_8624 {p q : K × K} (h : p.1 * q.2 ≠ p.2 * q.1) : IsCoprime (polyDef_48 p) (polyDef_48 q) := by
  have hd : p.2 * q.1 - p.1 * q.2 ≠ 0 := fun h' => h (by linear_combination -h')
  refine ⟨C (q.1 / (p.2 * q.1 - p.1 * q.2)), C (-p.1 / (p.2 * q.1 - p.1 * q.2)), ?_⟩
  have e1 : q.1 / (p.2 * q.1 - p.1 * q.2) * p.1 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.1 = 0 := by
    field_simp; ring
  have e2 : q.1 / (p.2 * q.1 - p.1 * q.2) * p.2 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.2 = 1 := by
    rw [show q.1 / (p.2 * q.1 - p.1 * q.2) * p.2 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.2 =
      (p.2 * q.1 - p.1 * q.2) / (p.2 * q.1 - p.1 * q.2) by ring, div_self hd]
  calc C (q.1 / (p.2 * q.1 - p.1 * q.2)) * polyDef_48 p + C (-p.1 / (p.2 * q.1 - p.1 * q.2)) * polyDef_48 q
      = C (q.1 / (p.2 * q.1 - p.1 * q.2) * p.1 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.1) * X +
        C (q.1 / (p.2 * q.1 - p.1 * q.2) * p.2 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.2) := by
        simp only [polyDef_48, C_add, C_mul]; ring
    _ = 1 := by rw [e1, e2]; simp

theorem aux_lem_2990 {p : K × K} (hp : p.1 ≠ 0) {c : K} (hc : c ≠ 0) : ¬ polyDef_48 p ∣ C c := by
  intro h
  have := natDegree_le_of_dvd h (C_ne_zero.2 hc)
  rw [natDegree_C, polyDef_48, natDegree_linear hp] at this
  exact absurd this (by norm_num)


theorem eq_zero_of_poly_finset_lem {k : ℕ} (m m' : Fin k → K × K) (s c : Fin k → ℕ) (hm : ∀ v, (m v).1 ≠ 0)
    (hmm' : ∀ v, IsCoprime (polyDef_48 (m v)) (polyDef_48 (m' v)))
    (hmm : Pairwise fun v u => IsCoprime (polyDef_48 (m v)) (polyDef_48 (m u))) (P : K[X]) (d : (Σ v, Fin (s v)) → K)
    (h : (∏ w, polyDef_48 (m w) ^ s w) * P + ∑ p : (Σ v, Fin (s v)), C (d p) * (polyDef_48 (m p.1) ^ (p.2 : ℕ) *
      polyDef_48 (m' p.1) ^ (c p.1 - p.2) * ∏ u ∈ Finset.univ.erase p.1, polyDef_48 (m u) ^ (3 * s u)) = 0) :
    d = 0 := by
  suffices key : ∀ v (i : ℕ) (hi : i < s v), d ⟨v, ⟨i, hi⟩⟩ = 0 by
    funext p
    exact key p.1 p.2 p.2.2
  intro v i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have h_step_17229 : polyDef_48 (m v) ≠ 0 := by
    intro h0
    have := congrArg (coeff · 1) h0
    simp [polyDef_48] at this
    exact hm v this
  have hD : polyDef_48 (m v) ^ (i + 1) ∣ (∏ w, polyDef_48 (m w) ^ s w) * P :=
    dvd_mul_of_dvd_left ((pow_dvd_pow _ hi).trans
      (Finset.dvd_prod_of_mem (fun w => polyDef_48 (m w) ^ s w) (Finset.mem_univ v))) P
  have hR : ∀ p ∈ Finset.univ.erase (⟨v, ⟨i, hi⟩⟩ : Σ v, Fin (s v)), polyDef_48 (m v) ^ (i + 1) ∣
      C (d p) * (polyDef_48 (m p.1) ^ (p.2 : ℕ) * polyDef_48 (m' p.1) ^ (c p.1 - p.2) *
        ∏ u ∈ Finset.univ.erase p.1, polyDef_48 (m u) ^ (3 * s u)) := by
    rintro ⟨u, ⟨j, hj⟩⟩ hp
    have aux_sym_8036 := Finset.ne_of_mem_erase hp
    by_cases hu : u = v
    · subst hu
      have hji : j ≠ i := fun e => aux_sym_8036 (by subst e; rfl)
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [ih j hlt hj]
        simp
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hgt) _) _) _
    · have aux_sym_6589 : v ∈ Finset.univ.erase u := Finset.mem_erase.2 ⟨fun e => hu e.symm, Finset.mem_univ v⟩
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : i + 1 ≤ 3 * s v)).trans
        (Finset.dvd_prod_of_mem (fun u' => polyDef_48 (m u') ^ (3 * s u')) aux_sym_6589)) _) _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨v, ⟨i, hi⟩⟩ : Σ v, Fin (s v)))] at h
  have h0 : polyDef_48 (m v) ^ (i + 1) ∣ polyDef_48 (m v) ^ i * (C (d ⟨v, ⟨i, hi⟩⟩) * (polyDef_48 (m' v) ^ (c v - i) *
      ∏ u ∈ Finset.univ.erase v, polyDef_48 (m u) ^ (3 * s u))) := by
    have e : polyDef_48 (m v) ^ i * (C (d ⟨v, ⟨i, hi⟩⟩) * (polyDef_48 (m' v) ^ (c v - i) *
        ∏ u ∈ Finset.univ.erase v, polyDef_48 (m u) ^ (3 * s u))) = -((∏ w, polyDef_48 (m w) ^ s w) * P +
        ∑ p ∈ Finset.univ.erase (⟨v, ⟨i, hi⟩⟩ : Σ v, Fin (s v)), C (d p) * (polyDef_48 (m p.1) ^ (p.2 : ℕ) *
          polyDef_48 (m' p.1) ^ (c p.1 - p.2) * ∏ u ∈ Finset.univ.erase p.1, polyDef_48 (m u) ^ (3 * s u))) := by
      linear_combination h
    rw [e]
    exact (dvd_neg).2 (dvd_add hD (Finset.dvd_sum hR))
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero i h_step_17229)] at h0
  have hcop : IsCoprime (polyDef_48 (m v)) (polyDef_48 (m' v) ^ (c v - i) *
      ∏ u ∈ Finset.univ.erase v, polyDef_48 (m u) ^ (3 * s u)) :=
    ((hmm' v).pow_right).mul_right (IsCoprime.prod_right fun u hu =>
      (hmm (Finset.ne_of_mem_erase hu).symm).pow_right)
  by_contra hd
  exact aux_lem_2990 (hm v) hd (hcop.dvd_of_dvd_mul_right h0)

end Field

end AuxNs4795

end aux_sym_9833
