module

public import Proofs.MvPolynomial.MvpolyIdealExp

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs6869
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 aux_sym_5167.AuxNs6785.AuxNs100

namespace AuxNs1371


def auxDef_13042 (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![4, 5, 6] i)

def auxDef_4201 (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![1, 2, 3] i)

def auxDef_13109 (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![7, 8, 9] i)

def aux_sym_14 (d : Fin 2 → Fin 3 → ℚ) (i j : Fin 3) : ℚ := d 0 i * d 1 j - d 0 j * d 1 i

theorem aux_eq_lem_13859 (c : Fin 3) (t : Fin 2) : auxDef_4054 c (auxDef_6039 c t) = .inl t := by
  fin_cases c <;> fin_cases t <;> rfl

theorem aux_eq_lem_3475 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : auxDef_10181 c x x₀ (auxDef_4054 c i) = x i := by
  fin_cases c <;> fin_cases i <;> simp [auxDef_10181, auxDef_4054, auxDef_6039]

theorem aux_eq_lem_3401 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : auxDef_10181 c x x₀ (auxDef_13042 i) = x i + 1 := by
  fin_cases i <;> simp [auxDef_10181, auxDef_13042]

theorem aux_eq_lem_10350 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : auxDef_10181 c x x₀ (auxDef_4201 i) = x i - x₀ i := by
  fin_cases i <;> simp [auxDef_10181, auxDef_4201]

theorem aux_eq_lem_7099 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) :
    auxDef_10181 c x x₀ (auxDef_13109 i) = x i - x₀ i + 1 := by
  fin_cases i <;> simp [auxDef_10181, auxDef_13109]

section Tangent
variable {c : Fin 3} {z : Fin 4 → ℚ} {X : Fin 2 ⊕ Fin 10 → ℚ} {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ}

theorem aux_eq_lem_3006 (h : auxDef_11051 (mvpolyDef_341 c) z X v) (s : Fin 2) (i : Fin 3) :
    v s (auxDef_13042 i) = v s (auxDef_4054 c i) ∧ v s (auxDef_4201 i) = v s (auxDef_4054 c i) ∧
      v s (auxDef_13109 i) = v s (auxDef_4054 c i) := by
  have e1 := h.2.2.2 s 1; have e2 := h.2.2.2 s 2; have aux_sym_7858 := h.2.2.2 s 3
  have aux_sym_755 := h.2.2.2 s 4; have aux_sym_6595 := h.2.2.2 s 5; have aux_sym_8197 := h.2.2.2 s 6
  have h_step_33036 := h.2.2.2 s 7; have aux_sym_8291 := h.2.2.2 s 8; have aux_sym_1340 := h.2.2.2 s 9
  simp [mvpolyDef_341, pderiv_X, Pi.single_apply, mul_sub, Finset.sum_sub_distrib] at e1 e2 aux_sym_7858 aux_sym_755 aux_sym_6595 aux_sym_8197 h_step_33036 aux_sym_8291 aux_sym_1340
  fin_cases i <;> simp [auxDef_13042, auxDef_4201, auxDef_13109] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem sum_eq_zero_lem_4 (h : auxDef_11051 (mvpolyDef_341 c) z X v) (s : Fin 2) :
    ∑ i, X (auxDef_4054 c i) * v s (auxDef_4054 c i) = 0 := by
  have := h.2.2.2 s 0
  fin_cases c <;> simp [mvpolyDef_341, auxDef_4054, pderiv_X, Pi.single_apply, Fintype.sum_sum_type,
    Fin.sum_univ_succ] at this ⊢ <;> linarith

end Tangent

theorem aux_sym_2584 (c : Fin 3) (y : Fin 3 → ℚ) (d : Fin 2 → Fin 3 → ℚ)
    (h_step_31574 : ∀ s t, d s (auxDef_6039 c t) = if s = t then 1 else 0) (hsum : ∀ s, ∑ i, y i * d s i = 0) (k : Fin 3) :
    aux_sym_14 d (auxDef_6039 k 0) (auxDef_6039 k 1) * y c = y k ∨ aux_sym_14 d (auxDef_6039 k 0) (auxDef_6039 k 1) * y c = -y k := by
  have h0 := hsum 0
  have h1 := hsum 1
  have aux_sym_2156 := h_step_31574 0 0
  have aux_sym_5877 := h_step_31574 0 1
  have aux_sym_3508 := h_step_31574 1 0
  have h_step_31304 := h_step_31574 1 1
  simp only [Fin.sum_univ_three] at h0 h1
  fin_cases c <;> fin_cases k <;> simp [auxDef_6039] at aux_sym_2156 aux_sym_5877 aux_sym_3508 h_step_31304 ⊢ <;>
    simp only [aux_sym_14, aux_sym_2156, aux_sym_5877, aux_sym_3508, h_step_31304] at h0 h1 ⊢ <;>
    first
    | (left; linear_combination h0) | (left; linear_combination -h0) | (left; linear_combination h1)
    | (left; linear_combination -h1) | (right; linear_combination h0) | (right; linear_combination -h0)
    | (right; linear_combination h1) | (right; linear_combination -h1) | (left; ring)

theorem aux_eq_lem_14553 (X : Fin 2 ⊕ Fin 10 → ℚ) (v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ) (p q : Fin 2 ⊕ Fin 10)
    (d : Fin 2 → Fin 3 → ℚ) (i j : Fin 3) (hp : ∀ s, v s p = d s i) (hq : ∀ s, v s q = d s j) :
    matrixDetDef_2 X v ![p, q] = aux_sym_14 d i j / (X p * X q) := by
  simp [matrixDetDef_2, Matrix.det_fin_two, hp, hq, aux_sym_14]
  ring



theorem log_eq_lem_71 {n : ℤ} (hn : n ≠ 0) (q : Nat.Primes) :
    -Real.log ((padicNorm q (n : ℚ) : ℚ) : ℝ) = (n.natAbs.factorization q : ℝ) * Real.log q := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hn), Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow,
    padicValRat.of_int, padicValInt, Nat.factorization_def _ q.2]
  push_cast
  simp only [padicValRat.of_nat, Int.cast_natCast]
  ring

theorem log_sum_eq_lem_9 {n : ℤ} (hn : n ≠ 0) :
    ∑ᶠ q : Nat.Primes, -Real.log ((padicNorm q (n : ℚ) : ℚ) : ℝ) = Real.log |(n : ℝ)| := by
  rw [finsum_congr (log_eq_lem_71 hn)]
  set F : ℕ → ℝ := fun p => (n.natAbs.factorization p : ℝ) * Real.log p with hF
  have hprimes : ∑ᶠ q : Nat.Primes, F q = ∑ᶠ p : ℕ, F p := by
    rw [show (∑ᶠ q : Nat.Primes, F q) = ∑ᶠ q : {p : ℕ | p.Prime}, F q from rfl, finsum_subtype_eq_finsum_cond]
    refine finsum_congr fun p => ?_
    by_cases hp : p.Prime
    · simp [hp]
    · simp [hp, hF, Nat.factorization_eq_zero_of_not_prime _ hp]
  have aux_sym_5417 : Real.log (n.natAbs : ℝ) = ∑ᶠ p : ℕ, F p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum,
      finsum_eq_sum_of_support_subset _ (s := n.natAbs.factorization.support)]
    intro p hp
    simp only [Function.mem_support, ne_eq, hF] at hp
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h
    exact hp (by simp [h])
  rw [hprimes, ← aux_sym_5417, Nat.cast_natAbs, Int.cast_abs]

theorem log_le_lem_439 (x : Fin 3 → ℤ) (c : Fin 3) (m : ℕ) (hm : 0 < m) (hnorm : aux_sym_3072 x = m)
    (hmax : ∀ i, |x i| ≤ |x c|) (hc : x c ≠ 0) : Real.log m / 2 - 1 ≤ Real.log |(x c : ℝ)| := by
  have hsq : (m : ℤ) ≤ 3 * x c ^ 2 := by
    have h0 := sq_le_sq.mpr (hmax 0)
    have h1 := sq_le_sq.mpr (hmax 1)
    have h2 := sq_le_sq.mpr (hmax 2)
    simp only [aux_sym_3072, dotProduct, Fin.sum_univ_three] at hnorm
    nlinarith
  have h_step_36302 : (m : ℝ) ≤ 3 * |(x c : ℝ)| ^ 2 := by
    rw [sq_abs]
    exact_mod_cast hsq
  have habs : 0 < |(x c : ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  have aux_sym_5417 := Real.log_le_log (by exact_mod_cast hm) h_step_36302
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at aux_sym_5417
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  push_cast at aux_sym_5417
  linarith


theorem log_ne_zero_lem_6 {c : Fin 3} {x x₀ : Fin 3 → ℤ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    (h_step_18966 : ∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ ρ) {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ} {d : Fin 2 → Fin 3 → ℚ}
    (hcols : ∀ s i, v s (auxDef_4201 i) = d s i ∧ v s (auxDef_13109 i) = d s i) {i j : Fin 3}
    (hD : aux_sym_14 d i j = 1 ∨ aux_sym_14 d i j = -1) :
    ∃ I, matrixDetDef_2 (fun l => (auxDef_10181 c x x₀ l : ℚ)) v I ≠ 0 ∧
      -(2 * Real.log ρ) ≤ Real.log |((matrixDetDef_2 (fun l => (auxDef_10181 c x x₀ l : ℚ)) v I : ℚ) : ℝ)| := by
  have entry : ∀ i, ∃ p : Fin 2 ⊕ Fin 10, (∀ s, v s p = d s i) ∧ (auxDef_10181 c x x₀ p : ℚ) ≠ 0 ∧
      |((auxDef_10181 c x x₀ p : ℚ) : ℝ)| ≤ ρ := by
    intro i
    by_cases h : x i - x₀ i = 0
    · refine ⟨auxDef_13109 i, fun s => (hcols s i).2, ?_, ?_⟩
      · rw [aux_eq_lem_7099, h]; norm_num
      · rw [aux_eq_lem_7099, h]; norm_num; exact hρ
    · refine ⟨auxDef_4201 i, fun s => (hcols s i).1, ?_, ?_⟩
      · rw [aux_eq_lem_10350]; exact_mod_cast h
      · rw [aux_eq_lem_10350, Rat.cast_intCast]; exact h_step_18966 i
  obtain ⟨p, hp, hp0, h_step_21446⟩ := entry i
  obtain ⟨p', hp', h_step_33565, h_step_30062⟩ := entry j
  refine ⟨![p, p'], ?_, ?_⟩
  · rw [aux_eq_lem_14553 _ _ p p' d i j hp hp']
    refine div_ne_zero ?_ (mul_ne_zero hp0 h_step_33565)
    rcases hD with h | h <;> rw [h] <;> norm_num
  · rw [aux_eq_lem_14553 _ _ p p' d i j hp hp', Rat.cast_div, Rat.cast_mul, abs_div, abs_mul]
    have hm : |((aux_sym_14 d i j : ℚ) : ℝ)| = 1 := by rcases hD with h | h <;> rw [h] <;> norm_num
    have ha : 0 < |((auxDef_10181 c x x₀ p : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast hp0)
    have hb : 0 < |((auxDef_10181 c x x₀ p' : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast h_step_33565)
    rw [hm, one_div, Real.log_inv, neg_le_neg_iff]
    calc Real.log (|((auxDef_10181 c x x₀ p : ℚ) : ℝ)| * |((auxDef_10181 c x x₀ p' : ℚ) : ℝ)|)
        ≤ Real.log (ρ * ρ) := Real.log_le_log (mul_pos ha hb) (mul_le_mul h_step_21446 h_step_30062 hb.le (by linarith))
      _ = 2 * Real.log ρ := by rw [Real.log_mul (by positivity) (by positivity)]; ring

theorem aux_ne_zero_lem_692 {c : Fin 3} {x x₀ : Fin 3 → ℤ} {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ} {d : Fin 2 → Fin 3 → ℚ}
    (q : Nat.Primes) (hcols : ∀ s i, v s (auxDef_4054 c i) = d s i ∧ v s (auxDef_13042 i) = d s i) {i j k : Fin 3}
    (hk : ¬ (q : ℤ) ∣ x k) (hD : aux_sym_14 d i j * x c = x k ∨ aux_sym_14 d i j * x c = -x k) :
    ∃ J, matrixDetDef_2 (fun l => (auxDef_10181 c x x₀ l : ℚ)) v J ≠ 0 ∧
      (∀ s, padicNorm q (auxDef_10181 c x x₀ (J s) : ℚ) = 1) ∧
      padicNorm q (matrixDetDef_2 (fun l => (auxDef_10181 c x x₀ l : ℚ)) v J) * padicNorm q (x c : ℚ) = 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have entry : ∀ i, ∃ p : Fin 2 ⊕ Fin 10, (∀ s, v s p = d s i) ∧ padicNorm q (auxDef_10181 c x x₀ p : ℚ) = 1 := by
    intro i
    by_cases h : (q : ℤ) ∣ x i
    · refine ⟨auxDef_13042 i, fun s => (hcols s i).2, ?_⟩
      rw [aux_eq_lem_3401, padicNorm.int_eq_one_iff]
      intro h1
      have h2 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) ((Int.dvd_add_right h).mp h1)
      exact q.2.one_lt.ne' (by exact_mod_cast h2)
    · exact ⟨auxDef_4054 c i, fun s => (hcols s i).1, by rw [aux_eq_lem_3475, padicNorm.int_eq_one_iff]; exact h⟩
  have aux_sym_8036 : ∀ r : ℚ, padicNorm q r = 1 → r ≠ 0 := fun r hr h0 => by simp [h0] at hr
  have aux_sym_6640 : padicNorm q (x k : ℚ) = 1 := (padicNorm.int_eq_one_iff _).mpr hk
  have h_step_19501 : padicNorm q (aux_sym_14 d i j) * padicNorm q (x c : ℚ) = 1 := by
    rw [← padicNorm.mul]
    rcases hD with h | h <;> rw [h]
    · exact aux_sym_6640
    · rw [padicNorm.neg]; exact aux_sym_6640
  have hm0 : aux_sym_14 d i j ≠ 0 := fun h0 => by simp [h0] at h_step_19501
  obtain ⟨p, hp, hp1⟩ := entry i
  obtain ⟨p', hp', h_step_35488⟩ := entry j
  refine ⟨![p, p'], ?_, ?_, ?_⟩
  · rw [aux_eq_lem_14553 _ _ p p' d i j hp hp']
    exact div_ne_zero hm0 (mul_ne_zero (aux_sym_8036 _ hp1) (aux_sym_8036 _ h_step_35488))
  · intro s
    fin_cases s
    · exact hp1
    · exact h_step_35488
  · rw [aux_eq_lem_14553 _ _ p p' d i j hp hp', padicNorm.div, padicNorm.mul, hp1, h_step_35488, mul_one, div_one]
    exact h_step_19501

theorem log_eq_lem_19 (q : Nat.Primes) {a b : ℚ} (hb : b ≠ 0) (h : padicNorm q a * padicNorm q b = 1) :
    Real.log ((padicNorm q a : ℚ) : ℝ) = -Real.log ((padicNorm q b : ℚ) : ℝ) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have ha : ((padicNorm q a : ℚ) : ℝ) ≠ 0 := by
    intro h0
    have : padicNorm q a = 0 := by exact_mod_cast h0
    simp [this] at h
  have hb' : ((padicNorm q b : ℚ) : ℝ) ≠ 0 := by
    have : padicNorm q b ≠ 0 := fun h0 => hb (padicNorm.zero_of_padicNorm_eq_zero h0)
    exact_mod_cast this
  rw [eq_neg_iff_add_eq_zero, ← Real.log_mul ha hb', ← Rat.cast_mul, h, Rat.cast_one, Real.log_one]

end AuxNs1371

open AuxNs1371 in
theorem aux_lem_14349 : AuxNs1371 := by
  intro c m x x₀ ρ hm hρ hnorm hcont hmax h_step_18966 v aux_sym_6589
  set d : Fin 2 → Fin 3 → ℚ := fun s i => v s (auxDef_4054 c i) with hd
  have h_step_31574 : ∀ s t, d s (auxDef_6039 c t) = if s = t then 1 else 0 := fun s t => by
    simp only [hd, aux_eq_lem_13859]
    exact aux_sym_6589.2.2.1 s t
  have hsum : ∀ s, ∑ i, (x i : ℚ) * d s i = 0 := fun s => by
    simpa [hd, aux_eq_lem_3475] using sum_eq_zero_lem_4 aux_sym_6589 s
  have hc : x c ≠ 0 := by
    intro h0
    have hz : ∀ i, x i = 0 := fun i => abs_nonpos_iff.mp (by simpa [h0] using hmax i)
    simp [aux_sym_3072, dotProduct, hz] at hnorm
    omega
  have hcols : ∀ s i, v s (auxDef_4054 c i) = d s i ∧ v s (auxDef_13042 i) = d s i ∧ v s (auxDef_4201 i) = d s i ∧
      v s (auxDef_13109 i) = d s i := fun s i => by
    obtain ⟨h1, h2, h3⟩ := aux_eq_lem_3006 aux_sym_6589 s i
    exact ⟨rfl, h1, h2, h3⟩
  have h_step_3241 := aux_sym_2584 c (fun i => (x i : ℚ)) d h_step_31574 hsum c
  have hc' : (x c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hD1 : aux_sym_14 d (auxDef_6039 c 0) (auxDef_6039 c 1) = 1 ∨ aux_sym_14 d (auxDef_6039 c 0) (auxDef_6039 c 1) = -1 := by
    rcases h_step_3241 with h | h
    · exact Or.inl ((mul_eq_right₀ hc').mp h)
    · exact Or.inr (mul_right_cancel₀ hc' (by rw [h]; ring))
  obtain ⟨I, hI0, hI⟩ := log_ne_zero_lem_6 hρ h_step_18966 (fun s i => ⟨(hcols s i).2.2.1, (hcols s i).2.2.2⟩) hD1
  have hprime : ∀ q : Nat.Primes, ∃ J, matrixDetDef_2 (fun l => (auxDef_10181 c x x₀ l : ℚ)) v J ≠ 0 ∧
      (∀ s, padicNorm q (auxDef_10181 c x x₀ (J s) : ℚ) = 1) ∧
      padicNorm q (matrixDetDef_2 (fun l => (auxDef_10181 c x x₀ l : ℚ)) v J) * padicNorm q (x c : ℚ) = 1 := by
    intro q
    obtain ⟨k, hk⟩ : ∃ k, ¬ (q : ℤ) ∣ x k := by
      by_contra aux_sym_3246
      push Not at aux_sym_3246
      have h1 : (q : ℤ) ∣ aux_sym_552 x := Finset.dvd_gcd fun k _ => aux_sym_3246 k
      rw [hcont] at h1
      have h2 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h1
      exact q.2.one_lt.ne' (by exact_mod_cast h2)
    have hD := aux_sym_2584 c (fun i => (x i : ℚ)) d h_step_31574 hsum k
    exact aux_ne_zero_lem_692 q (fun s i => ⟨(hcols s i).1, (hcols s i).2.1⟩) hk hD
  choose b aux_sym_989 h_step_14622 h_step_53266 using hprime
  refine ⟨I, b, hI0, aux_sym_989, ?_⟩
  have hnot : ∀ q : Nat.Primes, ¬ ∃ s, padicNorm q (auxDef_10181 c x x₀ (b q s) : ℚ) ≠ 1 :=
    fun q ⟨s, hs⟩ => hs (h_step_14622 q s)
  have h_step_12338 : ∀ q : Nat.Primes, Real.log ((padicNorm q (matrixDetDef_2 (fun l => (auxDef_10181 c x x₀ l : ℚ)) v (b q))
      : ℚ) : ℝ) = -Real.log ((padicNorm q (x c : ℚ) : ℚ) : ℝ) := fun q => log_eq_lem_19 q hc' (h_step_53266 q)
  simp only [logSumDef_15, hnot, and_false, ite_false, sub_zero, h_step_12338]
  rw [log_sum_eq_lem_9 hc]
  have := log_le_lem_439 x c m hm hnorm hmax hc
  linarith

end aux_sym_5167.AuxNs6785.AuxNs6869
