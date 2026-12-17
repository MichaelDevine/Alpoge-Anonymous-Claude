module
public import Proofs.Polynomial.PolyFinsetCardEq5

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1091

variable {p : ℕ} [Fact p.Prime]

theorem zmod_eq_lem_254 (v : ZMod p) (i : ℕ) : (C v : (ZMod p)[X]) ^ p ^ i = C v := by
  rw [← C_pow, ZMod.pow_card_pow]

theorem eq_of_zmod_lem_328 (v : OnePoint (ZMod p)) (f g : (ZMod p)[X]) (i : ℕ) :
    aux_sym_5435 v (f ^ p ^ i) (g ^ p ^ i) = aux_sym_5435 v f g ^ p ^ i := by
  induction v using OnePoint.rec with
  | infty => simp
  | coe v => simp [sub_pow_char_pow, mul_pow, zmod_eq_lem_254]

theorem eq_of_zmod_lem_43 {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

theorem aux_ne_zero_lem_754 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : aux_sym_6382 f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨n, hn⟩ : ∃ n, aux_sym_6382 f g = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
  by_cases hW : wronskian f g = 0
  · obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := eq_of_zmod_lem_43 hf
    obtain ⟨g₁, rfl⟩ := eq_of_zmod_lem_43 hg
    rw [aux_sym_4180] at hD hn
    have h_step_41229 := right_ne_zero_of_mul hD
    have hlt : aux_sym_6382 f₁ g₁ < n := by
      have := hp.two_le
      have := Nat.pos_of_ne_zero h_step_41229
      rw [← hn]
      nlinarith
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, h_step_44149⟩ :=
      ih _ hlt ((IsCoprime.pow_iff hp.pos hp.pos).1 h) h_step_41229 rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, h_step_44149⟩
  · exact ⟨0, f, g, by simp, by simp, h, hW⟩

theorem of_zmod_lem_195 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : aux_sym_6382 f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : aux_sym_7900 v (aux_sym_6382 (f ^ p ^ i) (g ^ p ^ i)) (aux_sym_5435 v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) := by
  rw [aux_sym_4180, eq_of_zmod_lem_328, aux_eq_lem_16337 fun h0 => hD (eq_zero_of_poly_lem_30 h h0)]

theorem le_of_zmod_finset_lem (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hW : wronskian f g ≠ 0) (i : ℕ) :
    (2 * aux_sym_6382 f g + 1) * aux_sym_2569 (fun _ => a) N (f ^ p ^ i) (g ^ p ^ i) ≤ 3 * a := by
  have hp := (Fact.out : p.Prime)
  have hD : aux_sym_6382 f g ≠ 0 := by
    intro h0
    apply hW
    have hf := poly_le_lem_100 f g
    have hg := poly_le_lem_95 f g
    rw [h0, Nat.le_zero] at hf hg
    simp [wronskian, derivative_of_natDegree_zero hf, derivative_of_natDegree_zero hg]
  have h_step_2868 := card_sum_le_of_poly_lem hW N
  rw [sum_mem_of_poly_finset_lem a N h.pow (by rw [aux_sym_4180]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hD)]
  simp_rw [of_zmod_lem_195 h hD i, aux_sym_4180]
  rw [h3] at h_step_2868
  set D := aux_sym_6382 f g
  have key : ∀ x ∈ N, (2 * (D : ℤ) + 1) * min (a : ℤ) (2 * ↑(p ^ i * aux_sym_7900 x D (aux_sym_5435 x f g)) - a)
      ≤ a + 2 * D * ↑(p ^ i * aux_sym_7900 x D (aux_sym_5435 x f g)) := by
    intro x _
    generalize ((p ^ i * aux_sym_7900 x D (aux_sym_5435 x f g) : ℕ) : ℤ) = y
    have : (0 : ℤ) ≤ D := Nat.cast_nonneg _
    rcases min_cases (a : ℤ) (2 * y - a) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> nlinarith
  have hsum := Finset.sum_le_sum key
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.mul_sum] at hsum
  have hS : (∑ x ∈ N, ((p ^ i * aux_sym_7900 x D (aux_sym_5435 x f g) : ℕ) : ℤ)) ≤ p ^ i * (2 * D + 1) := by
    have : ∑ x ∈ N, p ^ i * aux_sym_7900 x D (aux_sym_5435 x f g) ≤ p ^ i * (2 * D + 1) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast this
  have aux_sym_8433 := mul_le_mul_of_nonneg_left hS (show (0 : ℤ) ≤ 2 * D by positivity)
  simp only [nsmul_eq_mul] at hsum
  push_cast at hsum aux_sym_8433 ⊢
  linarith

theorem le_of_poly_finset_lem_10 {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    {f g : k[X]} (h : IsCoprime f g) (hD : aux_sym_6382 f g ≠ 0) {v : OnePoint k} (aux_sym_6589 : v ∈ N)
    (ho : aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) = 0) : aux_sym_2569 (fun _ => a) N f g ≤ 0 := by
  classical
  rw [sum_mem_of_poly_finset_lem a N h hD, ← Finset.add_sum_erase N _ aux_sym_6589, ho]
  have hle : ∀ w ∈ N.erase v, min (a : ℤ) (2 * aux_sym_7900 w (aux_sym_6382 f g) (aux_sym_5435 w f g) - a) ≤ aux_sym_6382 f g := by
    intro w _
    have := le_of_poly_lem_30 h hD w
    omega
  have := Finset.sum_le_card_nsmul _ _ _ hle
  rw [Finset.card_erase_of_mem aux_sym_6589, h3] at this
  simp at this
  omega

theorem eq_of_poly_lem_48 {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    aux_sym_6382 f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd' dvd_rfl (dvd_mul_right f _)
  rw [aux_sym_6382, natDegree_mul hu.ne_zero (pow_ne_zero _ X_ne_zero), natDegree_eq_zero_of_isUnit hu,
    natDegree_X_pow]
  simp

theorem le_of_poly_finset_lem_4 {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    aux_sym_2569 (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have hD := eq_of_poly_lem_48 h
  have := card_le_of_poly_finset_lem_6 a N h (by rw [hD]; exact hn)
  rw [hD, h3] at this
  push_cast at this
  omega

theorem aux_sym_5534 (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * aux_sym_2569 (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  have hp := (Fact.out : p.Prime)
  by_cases hD : aux_sym_6382 f g = 0
  · have := card_le_of_poly_finset_lem_7 a N h hD
    rw [h3] at this
    left
    push_cast at this
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, h_step_44149⟩ := aux_ne_zero_lem_754 h hD
  have h_step_19176 : aux_sym_6382 f₀ g₀ ≠ 0 := by
    rw [aux_sym_4180] at hD
    exact right_ne_zero_of_mul hD
  have hb := le_of_zmod_finset_lem a h3 h₀ h_step_44149 i
  by_cases h1 : aux_sym_6382 f₀ g₀ = 1
  · by_cases hz : ∃ v ∈ N, aux_sym_7900 v (aux_sym_6382 f₀ g₀) (aux_sym_5435 v f₀ g₀) = 0
    · obtain ⟨v, aux_sym_6589, ho⟩ := hz
      have := le_of_poly_finset_lem_10 a h3 h hD aux_sym_6589 (by rw [of_zmod_lem_195 h₀ h_step_19176, ho, mul_zero])
      left
      omega
    · push Not at hz
      obtain rfl := eq_of_poly_finset_lem_3 h1 h3 fun v aux_sym_6589 => h1 ▸ hz v aux_sym_6589
      rw [mul_pow] at h ⊢
      have := le_of_poly_finset_lem_4 a h3 (pow_ne_zero i hp.ne_zero) h
      by_cases hw : 2 * p ^ i < 3 * a ∧ 3 * a < 4 * p ^ i
      · exact Or.inr ⟨i, rfl, hw⟩
      · left
        generalize p ^ i = q at *
        omega
  · left
    have h2 : (2 : ℤ) ≤ aux_sym_6382 f₀ g₀ := by omega
    rcases le_or_gt 0 (aux_sym_2569 (fun _ => a) N (f₀ ^ p ^ i) (g₀ ^ p ^ i)) with hg | hg <;> nlinarith

theorem card_eq_of_zmod_finset_lem (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    aux_sym_2569 (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hD : aux_sym_6382 (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [aux_sym_6382]
  have ho : ∀ v : OnePoint (ZMod p), aux_sym_7900 v (p ^ e) (aux_sym_5435 v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [eq_of_poly_lem_56, aux_eq_lem_7340, mul_one, ← zmod_eq_lem_254 v e, ← sub_pow_char_pow,
        rootMultiplicity_X_sub_C_pow]
  rw [sum_mem_of_poly_finset_lem a N isCoprime_one_left (by rw [hD]; exact hq), hD]
  simp [ho]

theorem zmod_eq_lem_242 (e : ℕ) : polyCoeffEvalDef_11 (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [polyCoeffEvalDef_11, aux_sym_6382, aux_sym_177, coeff_one, (Fact.out : p.Prime).ne_zero]
  | coe v => simp [polyCoeffEvalDef_11, aux_sym_177, ZMod.pow_card_pow]

end aux_sym_4249.aux_sym_1256.AuxNs1091
