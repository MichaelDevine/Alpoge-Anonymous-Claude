import Proofs.Polynomial.PolyFinrankLinearMap3

noncomputable section
namespace aux_sym_4781.AuxNs6255
open Polynomial

namespace aux_sym_5568
variable {K : Type} [Field K] {a : ℕ}

theorem aux_sym_256 (n : ℤ) : aux_sym_5568 a n (0 : K[X][X]) := by
  intro i h
  simp at h

theorem mul {n m : ℤ} {u v : K[X][X]} (hu : aux_sym_5568 a n u) (aux_sym_6589 : aux_sym_5568 a m v) :
    aux_sym_5568 a (n + m) (u * v) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  have key : ∀ y ∈ Finset.HasAntidiagonal.antidiagonal k, u.coeff y.1 * v.coeff y.2 ≠ 0 →
      ((u.coeff y.1 * v.coeff y.2).natDegree + a * k : ℤ) ≤ n + m := by
    intro y hy hy0
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    have h1 := hu y.1 (left_ne_zero_of_mul hy0)
    have h2 := aux_sym_6589 y.2 (right_ne_zero_of_mul hy0)
    have h3 : ((u.coeff y.1 * v.coeff y.2).natDegree : ℤ) ≤
        (u.coeff y.1).natDegree + (v.coeff y.2).natDegree := by exact_mod_cast natDegree_mul_le
    rw [← hy]
    push_cast
    linarith
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hB : ((n + m - a * k).toNat : ℤ) = n + m - a * k :=
    Int.toNat_of_nonneg
      (by linarith [key x hx hx0, Int.natCast_nonneg (u.coeff x.1 * v.coeff x.2).natDegree])
  have hle := natDegree_sum_le_of_forall_le (Finset.HasAntidiagonal.antidiagonal k)
    (fun y ↦ u.coeff y.1 * v.coeff y.2) (n := (n + m - a * k).toNat) fun y hy ↦ by
      by_cases hy0 : u.coeff y.1 * v.coeff y.2 = 0
      · simp [hy0]
      · have := key y hy hy0
        zify
        linarith
  zify at hle
  linarith

theorem add {n : ℤ} {u v : K[X][X]} (hu : aux_sym_5568 a n u) (aux_sym_6589 : aux_sym_5568 a n v) :
    aux_sym_5568 a n (u + v) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases h1 : u.coeff i = 0
  · rw [h1, zero_add] at hi ⊢
    exact aux_sym_6589 i hi
  by_cases h2 : v.coeff i = 0
  · rw [h2, add_zero] at hi ⊢
    exact hu i hi
  have h := natDegree_add_le (u.coeff i) (v.coeff i)
  rw [max_def] at h
  split_ifs at h <;> zify at h <;> linarith [hu i h1, aux_sym_6589 i h2]

theorem aux_sym_191 {n : ℤ} {u : K[X][X]} (hu : aux_sym_5568 a n u) : aux_sym_5568 a n (-u) := by
  intro i hi
  rw [coeff_neg, neg_ne_zero] at hi
  rw [coeff_neg, natDegree_neg]
  exact hu i hi

theorem aux_sym_60 {n : ℤ} {u v : K[X][X]} (hu : aux_sym_5568 a n u) (aux_sym_6589 : aux_sym_5568 a n v) :
    aux_sym_5568 a n (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add aux_sym_6589.aux_sym_191

theorem mono {n m : ℤ} {u : K[X][X]} (h : n ≤ m) (hu : aux_sym_5568 a n u) : aux_sym_5568 a m u :=
  fun i hi ↦ (hu i hi).trans h

private theorem aux_sym_10403 (u : K[X][X]) (i : ℕ) :
    (polySumDef_37 u).coeff i = derivative (u.coeff i) := by
  rw [polySumDef_37, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem aux_sym_4671 {n : ℤ} {u : K[X][X]} (hu : aux_sym_5568 a n u) :
    aux_sym_5568 a (n - 1) (polySumDef_37 u) := by
  intro i hi
  rw [aux_sym_10403] at hi ⊢
  have hd : (u.coeff i).natDegree ≠ 0 := fun hd ↦ hi (derivative_of_natDegree_zero hd)
  have h1 := hu i fun h ↦ hi (by rw [h, derivative_zero])
  have h2 := natDegree_derivative_lt hd
  zify at h2
  linarith

theorem aux_sym_3250 {n : ℤ} {u : K[X][X]} (hu : aux_sym_5568 a n u) :
    aux_sym_5568 a (n - a) (derivative u) := by
  intro i hi
  rw [coeff_derivative] at hi ⊢
  have h1 := hu (i + 1) (left_ne_zero_of_mul hi)
  have h2 : (u.coeff (i + 1) * (i + 1)).natDegree ≤ (u.coeff (i + 1)).natDegree :=
    natDegree_mul_le.trans (by rw [← Nat.cast_succ, natDegree_natCast, add_zero])
  zify at h2
  push_cast at h1
  linarith

theorem aux_sym_691 {n : ℤ} {h : K[X]} {u : K[X][X]} (hh : h ≠ 0) :
    aux_sym_5568 a (n + h.natDegree) (C h * u) ↔ aux_sym_5568 a n u := by
  refine forall_congr' fun i ↦ ?_
  rw [coeff_C_mul, mul_ne_zero_iff, and_iff_right hh]
  refine imp_congr_right fun hi ↦ ?_
  rw [natDegree_mul hh hi]
  push_cast
  constructor <;> intro <;> linarith

theorem aux_sym_8920 (j e : ℕ) : aux_sym_5568 a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]) := by
  intro i hi
  rw [coeff_C_mul_X_pow] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h
    simp
  · exact absurd rfl hi

private theorem lt_of_poly_lem_8 {N : ℕ} {G : K[X][X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : aux_sym_5568 a (a * N) G) (k : ℕ) :
    ∀ (n : ℤ) (u : K[X][X]), u.natDegree = k → aux_sym_5568 a n u →
      ∃ f r : K[X][X], aux_sym_5568 a (n - a * N) f ∧ aux_sym_5568 a n r ∧ r.degree < G.degree ∧
        r + G * f = u := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, aux_sym_256 _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have h_step_35146 : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have h_step_41509 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact h_step_41509 (degree_eq_bot.mp (le_bot_iff.mp (degree_zero (R := K[X]) ▸ hb)))
  have hlc : u.coeff k ≠ 0 := hk ▸ leadingCoeff_ne_zero.mpr hu0
  set w : K[X][X] := C (u.coeff k) * X ^ (k - N) with h_step_21501
  have h_step_16462 : aux_sym_5568 a (n - a * N) w := by
    intro i hi
    rw [h_step_21501, coeff_C_mul_X_pow] at hi ⊢
    split_ifs at hi ⊢ with h
    · subst h
      have := hu k hlc
      rw [Nat.cast_sub h_step_35146]
      linarith
    · exact absurd rfl hi
  have h_step_9915 : aux_sym_5568 a n (u - w * G) := hu.aux_sym_60 (by simpa using h_step_16462.mul hw)
  by_cases hu' : u - w * G = 0
  · refine ⟨w, 0, h_step_16462, aux_sym_256 _, ?_, ?_⟩
    · rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]
      exact h_step_41509
    · linear_combination (-1 : K[X][X]) * hu'
  have aux_sym_8921 : (w * G).degree = u.degree := by
    rw [hG.degree_mul, h_step_21501, degree_C_mul_X_pow _ hlc, degree_eq_natDegree h_step_41509,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel h_step_35146]
  have hlead : u.leadingCoeff = (w * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, h_step_21501, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - w * G).degree < u.degree := degree_sub_lt_left aux_sym_8921.symm hu0 hlead
  obtain ⟨f, r, hf, hr, hrd, he⟩ :=
    ih _ (hk ▸ natDegree_lt_natDegree hu' hlt) n (u - w * G) rfl h_step_9915
  exact ⟨f + w, r, hf.add h_step_16462, hr, hrd, by linear_combination he⟩

theorem aux_sym_10262 {N : ℕ} {n : ℤ} {G u : K[X][X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hw : aux_sym_5568 a (a * N) G) (hu : aux_sym_5568 a n u) :
    aux_sym_5568 a n (u %ₘ G) ∧ aux_sym_5568 a (n - a * N) (u /ₘ G) := by
  obtain ⟨f, r, hf, hr, hrd, he⟩ := lt_of_poly_lem_8 hG hN hw _ n u rfl hu
  obtain ⟨hq, hm⟩ := div_modByMonic_unique f r hG ⟨he, hrd⟩
  rw [hq, hm]
  exact ⟨hr, hf⟩

end aux_sym_5568

theorem aux_lem_28977 : auxDef_5949 := fun _ _ _ ↦
  ⟨fun _ _ _ _ ↦ aux_sym_5568.mul, fun _ _ _ hu aux_sym_6589 ↦ ⟨hu.add aux_sym_6589, hu.aux_sym_60 aux_sym_6589⟩,
    fun _ _ _ h hu ↦ hu.mono h, fun _ _ hu ↦ hu.aux_sym_4671, fun _ _ hu ↦ hu.aux_sym_3250,
    fun _ _ _ _ hG hN hw hu ↦ aux_sym_5568.aux_sym_10262 hG hN hw hu,
    fun _ _ _ hh ↦ aux_sym_5568.aux_sym_691 hh, fun j e ↦ aux_sym_5568.aux_sym_8920 j e⟩

end aux_sym_4781.AuxNs6255
