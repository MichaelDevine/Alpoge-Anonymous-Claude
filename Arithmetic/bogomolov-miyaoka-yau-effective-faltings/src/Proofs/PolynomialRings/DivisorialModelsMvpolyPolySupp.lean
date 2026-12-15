module
public import Proofs.PolynomialRings.DivisorialModelsRing

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.CompleteVarieties

namespace PolynomialRingsNs1742

variable {σ : Type}

def IsMvpolyPolySuppLePred22 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem deg_le_lem_6 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  classical
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

theorem artin_galois_eq_lem_1954 (d : σ →₀ ℕ) (i : σ) :
    ((d + Finsupp.single i 1).sum fun _ e => e) = (d.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem supp_mem_of_mvpoly_poly_lem_14 {P : MvPolynomial σ ℤ} {i : σ} {d : σ →₀ ℕ}
    (hd : d ∈ (pderiv i P).support) : d + Finsupp.single i 1 ∈ P.support := by
  rw [mem_support_iff, coeff_pderiv] at hd
  exact mem_support_iff.mpr (left_ne_zero_of_mul hd)

theorem deriv_tot_deg_lt_of_mvpoly_poly_lem_2 {P : MvPolynomial σ ℤ} {i : σ} (coeff_ne_zero_of_val_lem : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  have hs : (pderiv i P).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp coeff_ne_zero_of_val_lem)
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup _ hs fun s : σ →₀ ℕ => s.sum fun _ e => e
  have h := le_totalDegree (supp_mem_of_mvpoly_poly_lem_14 hd)
  rw [artin_galois_eq_lem_1954] at h
  have h2 : (pderiv i P).totalDegree = d.sum fun _ e => e := he
  omega

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_18 (P : MvPolynomial σ ℤ) (i : σ) :
    IsMvpolyPolySuppLePred22 (pderiv i P) ≤ IsMvpolyPolySuppLePred22 P * P.totalDegree := by
  classical
  calc IsMvpolyPolySuppLePred22 (pderiv i P)
      ≤ ∑ d ∈ (pderiv i P).support, (P.coeff (d + Finsupp.single i 1)).natAbs * P.totalDegree := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [coeff_pderiv, Int.natAbs_mul]
        refine Nat.mul_le_mul le_rfl ?_
        have h1 := deg_le_lem_6 (d + Finsupp.single i 1) i
        have h2 := le_totalDegree (supp_mem_of_mvpoly_poly_lem_14 hd)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
        rw [← Nat.cast_add_one, Int.natAbs_natCast]
        omega
    _ = (∑ m ∈ (pderiv i P).support.image (· + Finsupp.single i 1), (P.coeff m).natAbs) *
          P.totalDegree := by
        rw [Finset.sum_mul, Finset.sum_image fun a _ b _ h => add_right_cancel h]
    _ ≤ IsMvpolyPolySuppLePred22 P * P.totalDegree := by
        refine Nat.mul_le_mul (Finset.sum_le_sum_of_subset fun m hm => ?_) le_rfl
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        exact supp_mem_of_mvpoly_poly_lem_14 hd

theorem deriv_ne_zero_of_mvpoly_poly_lem_20 {P : MvPolynomial σ ℤ} {i : σ} {m : σ →₀ ℕ} (hm : m ∈ P.support) (hi : m i ≠ 0) :
    pderiv i P ≠ 0 := by
  intro h
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  have hc : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by rw [h]; rfl
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  rcases mul_eq_zero.mp hc with h' | h'
  · exact (mem_support_iff.mp hm) h'
  · omega

theorem deriv_subset_of_mvpoly_poly_lem [DecidableEq σ] (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).vars ⊆ P.vars := by
  intro j hj
  obtain ⟨d, hd, h_lt_hyp_170⟩ := (mem_vars_iff_mem_support j).mp hj
  refine (mem_vars_iff_mem_support j).mpr ⟨_, supp_mem_of_mvpoly_poly_lem_14 hd, ?_⟩
  rw [Finsupp.mem_support_iff] at h_lt_hyp_170 ⊢
  simp only [Finsupp.add_apply]
  omega

theorem supp_exists_of_mvpoly_poly_lem {P : MvPolynomial σ ℤ} (h : P.totalDegree ≠ 0) :
    ∃ m ∈ P.support, ∃ i, m i ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_and, ne_eq, not_not] at hc
  apply h
  show P.support.sup (fun s : σ →₀ ℕ => s.sum fun _ e => e) = 0
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
  have hm0 : m = 0 := Finsupp.ext fun j => by simpa using hc m hm j
  simp [hm0]

theorem combinatorics_graph_le_lem_1964 (h : ℕ) : h.factorial ≤ 2 ^ (h * h) := by
  refine (Nat.factorial_le_pow h).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le h

variable {K : Type} [Field K]

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {ι : Type} {O : ValuationSubring K} {z : ι → K} (hz : SchemesCurvesSchemeNs O z) (c : MvPolynomial ι ℤ) :
    aeval z c ∈ O := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz.2 j)

theorem val_lt_lem_174 {O : ValuationSubring K} {a b : K} (ha : O.valuation a < 1) (hb : b ∈ O) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 hb)).trans_lt ha

theorem val_lt_lem_28 [CharZero K] {O : ValuationSubring K} (hO : ∀ q : ℚ, (q : K) ∈ O) {a : ℤ} (ha : a ≠ 0) :
    ¬ O.valuation (a : K) < 1 := by
  intro hlt
  have hinv : ((a : K))⁻¹ ∈ O := by simpa using hO (a⁻¹ : ℚ)
  have h := val_lt_lem_174 hlt hinv
  rw [mul_inv_cancel₀ (Int.cast_ne_zero.mpr ha), map_one] at h
  exact lt_irrefl _ h

theorem mvpoly_poly_deriv_exists_lem_34 [CharZero K] {O : ValuationSubring K} {n : ℕ} {z : Fin n → K} (hz : SchemesCurvesSchemeNs O z) (N : ℕ)
    (S : Finset (Fin n)) (d : ℕ) :
    ∀ q : MvPolynomial (Fin n) ℤ, q.totalDegree = d → q ≠ 0 → IsMvpolyPolySuppLePred22 q * q.totalDegree.factorial ≤ N →
      q.vars ⊆ S → O.valuation (aeval z q) < 1 → ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n),
        IsMvpolyPolySuppLePred22 p * p.totalDegree.factorial ≤ N ∧ p.totalDegree ≤ q.totalDegree ∧ i ∈ S ∧
          O.valuation (aeval z p) < 1 ∧ O.valuation (aeval z (pderiv i p)) = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
  intro q hd hq hN hS core_arithmetic_eq_lem_15176
  by_cases h0 : q.totalDegree = 0
  · exfalso
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have ha : q.coeff 0 ≠ 0 := fun h => hq (by rw [h0, h, C_0])
    rw [h0, aeval_C, eq_intCast] at core_arithmetic_eq_lem_15176
    exact val_lt_lem_28 hz.1 ha core_arithmetic_eq_lem_15176
  obtain ⟨m, hm, i, hi⟩ := supp_exists_of_mvpoly_poly_lem h0
  have hiS : i ∈ S := hS ((mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hi⟩)
  have coeff_ne_zero_of_val_lem := deriv_ne_zero_of_mvpoly_poly_lem_20 hm hi
  by_cases hu : O.valuation (aeval z (pderiv i q)) = 1
  · exact ⟨q, i, hN, le_rfl, hiS, core_arithmetic_eq_lem_15176, hu⟩
  have hlt : O.valuation (aeval z (pderiv i q)) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (artin_galois_mem_of_mvpoly_poly_lem_90 hz _)) hu
  have IsPolyCoeffNatDegLePred6 := deriv_tot_deg_lt_of_mvpoly_poly_lem_2 coeff_ne_zero_of_val_lem
  obtain ⟨k, hk⟩ : ∃ k, q.totalDegree = k + 1 := ⟨q.totalDegree - 1, by omega⟩
  have hN' : IsMvpolyPolySuppLePred22 (pderiv i q) * (pderiv i q).totalDegree.factorial ≤ N := by
    refine le_trans ?_ hN
    calc IsMvpolyPolySuppLePred22 (pderiv i q) * (pderiv i q).totalDegree.factorial
        ≤ (IsMvpolyPolySuppLePred22 q * q.totalDegree) * k.factorial :=
          Nat.mul_le_mul (deriv_tot_deg_le_of_mvpoly_poly_lem_18 q i) (Nat.factorial_le (by omega))
      _ = IsMvpolyPolySuppLePred22 q * q.totalDegree.factorial := by rw [hk, Nat.factorial_succ, Nat.mul_assoc]
  obtain ⟨p, j, hp1, hp2, hp3, h_le_hyp_6776, prop_fld_1748⟩ :=
    ih _ (by omega) (pderiv i q) rfl coeff_ne_zero_of_val_lem hN' ((deriv_subset_of_mvpoly_poly_lem q i).trans hS) hlt
  exact ⟨p, j, hp1, hp2.trans IsPolyCoeffNatDegLePred6.le, hp3, h_le_hyp_6776, prop_fld_1748⟩

end PolynomialRingsNs1742

open PolynomialRingsNs1742 in
theorem polynomial_rings_eq_lem_4522 : PolynomialRingsNs1742 := by
  intro K _ _ O n h z c hz hc hb core_arithmetic_eq_lem_15176
  obtain ⟨p, i, hp1, hp2, hp3, h_le_hyp_6776, prop_fld_1748⟩ :=
    mvpoly_poly_deriv_exists_lem_34 hz (2 ^ h * h.factorial) c.vars c.totalDegree c rfl hc
      (Nat.mul_le_mul hb.2 (Nat.factorial_le hb.1)) subset_rfl core_arithmetic_eq_lem_15176
  refine ⟨p, i, ⟨(hp2.trans hb.1).trans (Nat.le_add_left h (h * h)), ?_⟩, hp3, h_le_hyp_6776, prop_fld_1748⟩
  calc ∑ a ∈ p.support, (p.coeff a).natAbs = IsMvpolyPolySuppLePred22 p := rfl
    _ ≤ IsMvpolyPolySuppLePred22 p * p.totalDegree.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    _ ≤ 2 ^ h * h.factorial := hp1
    _ ≤ 2 ^ h * 2 ^ (h * h) := Nat.mul_le_mul le_rfl (combinatorics_graph_le_lem_1964 h)
    _ = 2 ^ (h * h + h) := by rw [← pow_add, add_comm]

end Arithmetic2.DivisorialModels
