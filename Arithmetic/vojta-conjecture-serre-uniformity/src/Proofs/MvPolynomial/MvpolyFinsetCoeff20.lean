module
public import Proofs.Derivation.DerivationMvpolyPoly35

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs416

namespace AuxNs5175

variable {σ : Type}

def mvpolyCoeffSumDef_22 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem aux_le_lem_438 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  classical
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

theorem aux_eq_lem_3248 (d : σ →₀ ℕ) (i : σ) :
    ((d + Finsupp.single i 1).sum fun _ e => e) = (d.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem finsupp_mem_of_mvpoly_lem_2 {P : MvPolynomial σ ℤ} {i : σ} {d : σ →₀ ℕ}
    (hd : d ∈ (pderiv i P).support) : d + Finsupp.single i 1 ∈ P.support := by
  rw [mem_support_iff, coeff_pderiv] at hd
  exact mem_support_iff.mpr (left_ne_zero_of_mul hd)

theorem mvpoly_lem_282 {P : MvPolynomial σ ℤ} {i : σ} (aux_sym_8036 : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  have hs : (pderiv i P).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp aux_sym_8036)
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup _ hs fun s : σ →₀ ℕ => s.sum fun _ e => e
  have h := le_totalDegree (finsupp_mem_of_mvpoly_lem_2 hd)
  rw [aux_eq_lem_3248] at h
  have h2 : (pderiv i P).totalDegree = d.sum fun _ e => e := he
  omega

theorem mvpoly_le_lem_153 (P : MvPolynomial σ ℤ) (i : σ) :
    mvpolyCoeffSumDef_22 (pderiv i P) ≤ mvpolyCoeffSumDef_22 P * P.totalDegree := by
  classical
  calc mvpolyCoeffSumDef_22 (pderiv i P)
      ≤ ∑ d ∈ (pderiv i P).support, (P.coeff (d + Finsupp.single i 1)).natAbs * P.totalDegree := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [coeff_pderiv, Int.natAbs_mul]
        refine Nat.mul_le_mul le_rfl ?_
        have h1 := aux_le_lem_438 (d + Finsupp.single i 1) i
        have h2 := le_totalDegree (finsupp_mem_of_mvpoly_lem_2 hd)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
        rw [← Nat.cast_add_one, Int.natAbs_natCast]
        omega
    _ = (∑ m ∈ (pderiv i P).support.image (· + Finsupp.single i 1), (P.coeff m).natAbs) *
          P.totalDegree := by
        rw [Finset.sum_mul, Finset.sum_image fun a _ b _ h => add_right_cancel h]
    _ ≤ mvpolyCoeffSumDef_22 P * P.totalDegree := by
        refine Nat.mul_le_mul (Finset.sum_le_sum_of_subset fun m hm => ?_) le_rfl
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        exact finsupp_mem_of_mvpoly_lem_2 hd

theorem mvpoly_ne_zero_lem_27 {P : MvPolynomial σ ℤ} {i : σ} {m : σ →₀ ℕ} (hm : m ∈ P.support) (hi : m i ≠ 0) :
    pderiv i P ≠ 0 := by
  intro h
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  have hc : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by rw [h]; rfl
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  rcases mul_eq_zero.mp hc with h' | h'
  · exact (mem_support_iff.mp hm) h'
  · omega

theorem mvpoly_subset_lem [DecidableEq σ] (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).vars ⊆ P.vars := by
  intro j hj
  obtain ⟨d, hd, h_step_4516⟩ := (mem_vars_iff_mem_support j).mp hj
  refine (mem_vars_iff_mem_support j).mpr ⟨_, finsupp_mem_of_mvpoly_lem_2 hd, ?_⟩
  rw [Finsupp.mem_support_iff] at h_step_4516 ⊢
  simp only [Finsupp.add_apply]
  omega

theorem ne_zero_of_mvpoly_lem_3 {P : MvPolynomial σ ℤ} (h : P.totalDegree ≠ 0) :
    ∃ m ∈ P.support, ∃ i, m i ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_and, ne_eq, not_not] at hc
  apply h
  show P.support.sup (fun s : σ →₀ ℕ => s.sum fun _ e => e) = 0
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
  have hm0 : m = 0 := Finsupp.ext fun j => by simpa using hc m hm j
  simp [hm0]

theorem aux_le_lem_6660 (h : ℕ) : h.factorial ≤ 2 ^ (h * h) := by
  refine (Nat.factorial_le_pow h).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le h

variable {K : Type} [Field K]

theorem aux_sym_8037 {ι : Type} {O : ValuationSubring K} {z : ι → K} (hz : AuxNs711 O z) (c : MvPolynomial ι ℤ) :
    aeval z c ∈ O := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz.2 j)

theorem aux_lt_lem_787 {O : ValuationSubring K} {a b : K} (ha : O.valuation a < 1) (hb : b ∈ O) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 hb)).trans_lt ha

theorem aux_lt_lem_110 [CharZero K] {O : ValuationSubring K} (hO : ∀ q : ℚ, (q : K) ∈ O) {a : ℤ} (ha : a ≠ 0) :
    ¬ O.valuation (a : K) < 1 := by
  intro hlt
  have hinv : ((a : K))⁻¹ ∈ O := by simpa using hO (a⁻¹ : ℚ)
  have h := aux_lt_lem_787 hlt hinv
  rw [mul_inv_cancel₀ (Int.cast_ne_zero.mpr ha), map_one] at h
  exact lt_irrefl _ h

theorem mvpoly_aeval_lem_60 [CharZero K] {O : ValuationSubring K} {n : ℕ} {z : Fin n → K} (hz : AuxNs711 O z) (N : ℕ)
    (S : Finset (Fin n)) (d : ℕ) :
    ∀ q : MvPolynomial (Fin n) ℤ, q.totalDegree = d → q ≠ 0 → mvpolyCoeffSumDef_22 q * q.totalDegree.factorial ≤ N →
      q.vars ⊆ S → O.valuation (aeval z q) < 1 → ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n),
        mvpolyCoeffSumDef_22 p * p.totalDegree.factorial ≤ N ∧ p.totalDegree ≤ q.totalDegree ∧ i ∈ S ∧
          O.valuation (aeval z p) < 1 ∧ O.valuation (aeval z (pderiv i p)) = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
  intro q hd hq hN hS aux_sym_6589
  by_cases h0 : q.totalDegree = 0
  · exfalso
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have ha : q.coeff 0 ≠ 0 := fun h => hq (by rw [h0, h, C_0])
    rw [h0, aeval_C, eq_intCast] at aux_sym_6589
    exact aux_lt_lem_110 hz.1 ha aux_sym_6589
  obtain ⟨m, hm, i, hi⟩ := ne_zero_of_mvpoly_lem_3 h0
  have hiS : i ∈ S := hS ((mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hi⟩)
  have aux_sym_8036 := mvpoly_ne_zero_lem_27 hm hi
  by_cases hu : O.valuation (aeval z (pderiv i q)) = 1
  · exact ⟨q, i, hN, le_rfl, hiS, aux_sym_6589, hu⟩
  have hlt : O.valuation (aeval z (pderiv i q)) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (aux_sym_8037 hz _)) hu
  have aux_sym_8921 := mvpoly_lem_282 aux_sym_8036
  obtain ⟨k, hk⟩ : ∃ k, q.totalDegree = k + 1 := ⟨q.totalDegree - 1, by omega⟩
  have hN' : mvpolyCoeffSumDef_22 (pderiv i q) * (pderiv i q).totalDegree.factorial ≤ N := by
    refine le_trans ?_ hN
    calc mvpolyCoeffSumDef_22 (pderiv i q) * (pderiv i q).totalDegree.factorial
        ≤ (mvpolyCoeffSumDef_22 q * q.totalDegree) * k.factorial :=
          Nat.mul_le_mul (mvpoly_le_lem_153 q i) (Nat.factorial_le (by omega))
      _ = mvpolyCoeffSumDef_22 q * q.totalDegree.factorial := by rw [hk, Nat.factorial_succ, Nat.mul_assoc]
  obtain ⟨p, j, hp1, hp2, hp3, h_step_24319, aux_sym_8215⟩ :=
    ih _ (by omega) (pderiv i q) rfl aux_sym_8036 hN' ((mvpoly_subset_lem q i).trans hS) hlt
  exact ⟨p, j, hp1, hp2.trans aux_sym_8921.le, hp3, h_step_24319, aux_sym_8215⟩

end AuxNs5175

open AuxNs5175 in
theorem aux_lem_20526 : AuxNs5175 := by
  intro K _ _ O n h z c hz hc hb aux_sym_6589
  obtain ⟨p, i, hp1, hp2, hp3, h_step_24319, aux_sym_8215⟩ :=
    mvpoly_aeval_lem_60 hz (2 ^ h * h.factorial) c.vars c.totalDegree c rfl hc
      (Nat.mul_le_mul hb.2 (Nat.factorial_le hb.1)) subset_rfl aux_sym_6589
  refine ⟨p, i, ⟨(hp2.trans hb.1).trans (Nat.le_add_left h (h * h)), ?_⟩, hp3, h_step_24319, aux_sym_8215⟩
  calc ∑ a ∈ p.support, (p.coeff a).natAbs = mvpolyCoeffSumDef_22 p := rfl
    _ ≤ mvpolyCoeffSumDef_22 p * p.totalDegree.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    _ ≤ 2 ^ h * h.factorial := hp1
    _ ≤ 2 ^ h * 2 ^ (h * h) := Nat.mul_le_mul le_rfl (aux_le_lem_6660 h)
    _ = 2 ^ (h * h + h) := by rw [← pow_add, add_comm]

end aux_sym_5167.aux_sym_6159
