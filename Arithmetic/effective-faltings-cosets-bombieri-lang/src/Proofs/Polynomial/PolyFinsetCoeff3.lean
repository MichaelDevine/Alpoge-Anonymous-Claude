import Proofs.Polynomial.PolyPrimeNorm

noncomputable section
namespace aux_sym_5167.D
open Polynomial

namespace aux_sym_7418
variable {K : Type} [Field K] {a : ℕ}

theorem aux_sym_256 (n : ℤ) : aux_sym_7418 a n (0 : K[X][X]) := by
  intro i h
  simp at h

theorem mul {n m : ℤ} {u v : K[X][X]} (hu : aux_sym_7418 a n u) (aux_sym_6589 : aux_sym_7418 a m v) :
    aux_sym_7418 a (n + m) (u * v) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hxk : x.1 + x.2 = k := by simpa using hx
  have h1 := hu x.1 (left_ne_zero_of_mul hx0)
  have h2 := aux_sym_6589 x.2 (right_ne_zero_of_mul hx0)
  have hak : (a : ℤ) * k = a * x.1 + a * x.2 := by rw [← hxk]; push_cast; ring
  have hnn : 0 ≤ n + m - a * k := by
    have : (0 : ℤ) ≤ (u.coeff x.1).natDegree := Nat.cast_nonneg _
    have : (0 : ℤ) ≤ (v.coeff x.2).natDegree := Nat.cast_nonneg _
    linarith
  have hB : ((n + m - a * k).toNat : ℤ) = n + m - a * k := Int.toNat_of_nonneg hnn
  have hle : (∑ y ∈ Finset.HasAntidiagonal.antidiagonal k, u.coeff y.1 * v.coeff y.2).natDegree ≤
      (n + m - a * k).toNat := by
    apply natDegree_sum_le_of_forall_le
    intro y hy
    have hyk : y.1 + y.2 = k := by simpa using hy
    by_cases hy0 : u.coeff y.1 * v.coeff y.2 = 0
    · rw [hy0, natDegree_zero]; exact Nat.zero_le _
    · have g1 := hu y.1 (left_ne_zero_of_mul hy0)
      have g2 := aux_sym_6589 y.2 (right_ne_zero_of_mul hy0)
      have h_step_35688 : (a : ℤ) * k = a * y.1 + a * y.2 := by rw [← hyk]; push_cast; ring
      have hm := natDegree_mul_le (p := u.coeff y.1) (q := v.coeff y.2)
      have hm' : (((u.coeff y.1) * (v.coeff y.2)).natDegree : ℤ) ≤
          (u.coeff y.1).natDegree + (v.coeff y.2).natDegree := by exact_mod_cast hm
      have : (((u.coeff y.1) * (v.coeff y.2)).natDegree : ℤ) ≤ (n + m - a * k).toNat := by
        rw [hB]; linarith
      exact_mod_cast this
  have : ((∑ y ∈ Finset.HasAntidiagonal.antidiagonal k, u.coeff y.1 * v.coeff y.2).natDegree : ℤ) ≤
      (n + m - a * k).toNat := by exact_mod_cast hle
  linarith

theorem add {n : ℤ} {u v : K[X][X]} (hu : aux_sym_7418 a n u) (aux_sym_6589 : aux_sym_7418 a n v) : aux_sym_7418 a n (u + v) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases h1 : u.coeff i = 0
  · rw [h1, zero_add] at hi ⊢; exact aux_sym_6589 i hi
  by_cases h2 : v.coeff i = 0
  · rw [h2, add_zero] at hi ⊢; exact hu i hi
  have g1 := hu i h1
  have g2 := aux_sym_6589 i h2
  have hm := natDegree_add_le (u.coeff i) (v.coeff i)
  rcases le_total (u.coeff i).natDegree (v.coeff i).natDegree with h | h
  · rw [max_eq_right h] at hm
    have : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (v.coeff i).natDegree := by exact_mod_cast hm
    linarith
  · rw [max_eq_left h] at hm
    have : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast hm
    linarith

theorem aux_sym_191 {n : ℤ} {u : K[X][X]} (hu : aux_sym_7418 a n u) : aux_sym_7418 a n (-u) := by
  intro i hi
  rw [coeff_neg, natDegree_neg]
  rw [coeff_neg, neg_ne_zero] at hi
  exact hu i hi

theorem aux_sym_60 {n : ℤ} {u v : K[X][X]} (hu : aux_sym_7418 a n u) (aux_sym_6589 : aux_sym_7418 a n v) : aux_sym_7418 a n (u - v) := by
  rw [sub_eq_add_neg]; exact add hu (aux_sym_191 aux_sym_6589)

theorem mono {n m : ℤ} {u : K[X][X]} (h : n ≤ m) (hu : aux_sym_7418 a n u) : aux_sym_7418 a m u := by
  intro i hi
  have := hu i hi
  linarith

theorem aux_sym_4573 (u : K[X][X]) (i : ℕ) : (aux_decl_179 u).coeff i = derivative (u.coeff i) := by
  unfold aux_decl_179
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [(by simpa using h : u.coeff i = 0), derivative_zero]

theorem of_poly_lem_83 {n : ℤ} {u : K[X][X]} (hu : aux_sym_7418 a n u) : aux_sym_7418 a (n - 1) (aux_decl_179 u) := by
  intro i hi
  rw [aux_sym_4573] at hi ⊢
  have hc : u.coeff i ≠ 0 := fun h => hi (by rw [h, derivative_zero])
  have g := hu i hc
  by_cases hd : (u.coeff i).natDegree = 0
  · exact absurd (derivative_of_natDegree_zero hd) hi
  · have hl := natDegree_derivative_lt hd
    have : ((derivative (u.coeff i)).natDegree : ℤ) + 1 ≤ (u.coeff i).natDegree := by
      exact_mod_cast hl
    linarith

theorem aux_sym_3250 {n : ℤ} {u : K[X][X]} (hu : aux_sym_7418 a n u) : aux_sym_7418 a (n - a) (derivative u) := by
  intro i hi
  rw [coeff_derivative] at hi ⊢
  have hC : ((i : K[X]) + 1) = C ((i : K) + 1) := by simp
  rw [hC] at hi ⊢
  have hc : u.coeff (i + 1) ≠ 0 := left_ne_zero_of_mul hi
  have g := hu (i + 1) hc
  have hm : ((u.coeff (i + 1) * C ((i : K) + 1)).natDegree : ℤ) ≤ (u.coeff (i + 1)).natDegree := by
    exact_mod_cast natDegree_mul_C_le _ _
  push_cast at g
  linarith

theorem aux_sym_691 {n : ℤ} {h : K[X]} {u : K[X][X]} (hh : h ≠ 0) :
    aux_sym_7418 a (n + h.natDegree) (C h * u) ↔ aux_sym_7418 a n u := by
  constructor
  · intro H i hi
    have hm : (C h * u).coeff i ≠ 0 := by rw [coeff_C_mul]; exact mul_ne_zero hh hi
    have g := H i hm
    rw [coeff_C_mul, natDegree_mul hh hi] at g
    push_cast at g
    linarith
  · intro H i hi
    rw [coeff_C_mul] at hi ⊢
    have hc : u.coeff i ≠ 0 := right_ne_zero_of_mul hi
    have g := H i hc
    rw [natDegree_mul hh hc]
    push_cast
    linarith

theorem aux_sym_8920 (j e : ℕ) : aux_sym_7418 a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]) := by
  intro i hi
  rw [coeff_C_mul_X_pow] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h
    rw [natDegree_X_pow]
    push_cast
    exact le_refl _
  · exact absurd rfl hi

theorem lt_of_poly_lem_8 {N : ℕ} {G : K[X][X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : aux_sym_7418 a (a * N) G) :
    ∀ (k : ℕ) (n : ℤ) (u : K[X][X]), u.natDegree = k → aux_sym_7418 a n u →
      ∃ f r : K[X][X], aux_sym_7418 a (n - a * N) f ∧ aux_sym_7418 a n r ∧ r.degree < G.degree ∧ r + G * f = u := by
  intro k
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
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact h_step_41509 hb
  have hlc : u.coeff k ≠ 0 := by
    rw [← hk]; exact leadingCoeff_ne_zero.mpr hu0
  set w : K[X][X] := C (u.coeff k) * X ^ (k - N) with h_step_21501
  have h_step_16462 : aux_sym_7418 a (n - a * N) w := by
    intro i hi
    rw [h_step_21501, coeff_C_mul_X_pow] at hi ⊢
    split_ifs at hi ⊢ with h
    · subst h
      have g := hu k hlc
      rw [Nat.cast_sub h_step_35146]
      linarith
    · exact absurd rfl hi
  have hwG : aux_sym_7418 a n (w * G) := by
    have := mul h_step_16462 hw
    rwa [sub_add_cancel] at this
  have h_step_9915 : aux_sym_7418 a n (u - w * G) := aux_sym_60 hu hwG
  by_cases hu' : u - w * G = 0
  · refine ⟨w, 0, h_step_16462, aux_sym_256 _, ?_, ?_⟩
    · rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact h_step_41509
    · linear_combination (-1 : K[X][X]) * hu'
  have aux_sym_8921 : (w * G).degree = u.degree := by
    rw [hG.degree_mul, h_step_21501, degree_C_mul_X_pow _ hlc, degree_eq_natDegree h_step_41509,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel h_step_35146]
  have hlead : u.leadingCoeff = (w * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, h_step_21501, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - w * G).degree < u.degree := degree_sub_lt_left aux_sym_8921.symm hu0 hlead
  have aux_sym_1276 : (u - w * G).natDegree < k := hk ▸ natDegree_lt_natDegree hu' hlt
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ aux_sym_1276 n (u - w * G) rfl h_step_9915
  refine ⟨f + w, r, add hf h_step_16462, hr, hrd, ?_⟩
  linear_combination he

theorem aux_sym_10262 {N : ℕ} {n : ℤ} {G u : K[X][X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : aux_sym_7418 a (a * N) G) (hu : aux_sym_7418 a n u) :
    aux_sym_7418 a n (u %ₘ G) ∧ aux_sym_7418 a (n - a * N) (u /ₘ G) := by
  obtain ⟨f, r, hf, hr, hrd, he⟩ := lt_of_poly_lem_8 hG hN hw _ n u rfl hu
  obtain ⟨hq, hm⟩ := div_modByMonic_unique f r hG ⟨he, hrd⟩
  rw [hq, hm]
  exact ⟨hr, hf⟩

end aux_sym_7418

theorem aux_lem_28977 : auxDef_5949 := by
  intro K _ a
  exact ⟨fun _ _ _ _ => aux_sym_7418.mul, fun _ _ _ hu aux_sym_6589 => ⟨aux_sym_7418.add hu aux_sym_6589, aux_sym_7418.aux_sym_60 hu aux_sym_6589⟩,
    fun _ _ _ h hu => aux_sym_7418.mono h hu, fun _ _ hu => aux_sym_7418.of_poly_lem_83 hu, fun _ _ hu => aux_sym_7418.aux_sym_3250 hu,
    fun _ _ _ _ hG hN hw hu => aux_sym_7418.aux_sym_10262 hG hN hw hu,
    fun _ _ _ hh => aux_sym_7418.aux_sym_691 hh, fun j e => aux_sym_7418.aux_sym_8920 j e⟩

end aux_sym_5167.D
