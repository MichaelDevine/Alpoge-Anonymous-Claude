module

public import Proofs.Polynomial.PolyFinsetCardEq3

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
  | infty => rfl
  | coe v => rw [eq_of_poly_lem_56, eq_of_poly_lem_56, sub_pow_char_pow, mul_pow, zmod_eq_lem_254]

theorem eq_of_zmod_lem_43 {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

theorem aux_ne_zero_lem_754 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : aux_sym_6382 f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  induction hn : aux_sym_6382 f g using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
    by_cases hW : wronskian f g = 0
    swap
    · exact ⟨0, f, g, by simp, by simp, h, hW⟩
    obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := eq_of_zmod_lem_43 hf
    obtain ⟨g₁, rfl⟩ := eq_of_zmod_lem_43 hg
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    rw [aux_sym_4180] at hD hn
    have h_step_41229 : aux_sym_6382 f₁ g₁ ≠ 0 := right_ne_zero_of_mul hD
    have h₁ : IsCoprime f₁ g₁ := (IsCoprime.pow_iff (by omega) (by omega)).1 h
    have hlt : aux_sym_6382 f₁ g₁ < n := hn ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero h_step_41229) hp
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, h_step_44149⟩ := ih _ hlt h₁ h_step_41229 rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, h_step_44149⟩

theorem of_zmod_lem_195 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : aux_sym_6382 f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : aux_sym_7900 v (aux_sym_6382 (f ^ p ^ i) (g ^ p ^ i)) (aux_sym_5435 v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) := by
  rw [aux_sym_4180, eq_of_zmod_lem_328, aux_eq_lem_16337 fun e => hD (eq_zero_of_poly_lem_30 h e)]

theorem le_of_zmod_finset_lem (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hW : wronskian f g ≠ 0) (i : ℕ) :
    (2 * aux_sym_6382 f g + 1) * aux_sym_2569 (fun _ => a) N (f ^ p ^ i) (g ^ p ^ i) ≤ 3 * a := by
  have aux_sym_8921 := poly_le_lem_37 hW
  have hD : aux_sym_6382 f g ≠ 0 := by omega
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hsum := card_sum_le_of_poly_lem hW N
  rw [sum_mem_of_poly_finset_lem a N h.pow (by rw [aux_sym_4180]; exact mul_ne_zero hq hD)]
  simp only [of_zmod_lem_195 h hD]
  rw [aux_sym_4180]
  set D := aux_sym_6382 f g
  set q := p ^ i
  set o : OnePoint (ZMod p) → ℕ := fun v => aux_sym_7900 v D (aux_sym_5435 v f g)
  have h_step_12338 : ∀ v ∈ N, (2 * D + 1 : ℤ) * min (a : ℤ) (2 * (q * o v : ℕ) - a) ≤ a + 2 * D * q * o v := by
    intro v _
    have h₁ := min_le_left (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₂ := min_le_right (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℤ) ≤ D + 1 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0 : ℤ) ≤ D by positivity)
    push_cast at h₃ h₄ ⊢
    linarith
  have hs := Finset.sum_le_sum h_step_12338
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.mul_sum] at hs
  have hsum' : (∑ v ∈ N, (o v : ℤ)) ≤ 2 * D + 1 := by
    have : ∑ v ∈ N, o v ≤ 2 * D + 1 := by
      change ∑ v ∈ N, o v + 2 ≤ 2 * D + N.card at hsum
      omega
    exact_mod_cast this
  have h₅ := mul_le_mul_of_nonneg_left hsum' (show (0 : ℤ) ≤ 2 * D * q by positivity)
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  linarith

theorem le_of_poly_finset_lem_10 {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    {f g : k[X]} (h : IsCoprime f g) (hD : aux_sym_6382 f g ≠ 0) {v : OnePoint k} (aux_sym_6589 : v ∈ N)
    (ho : aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) = 0) : aux_sym_2569 (fun _ => a) N f g ≤ 0 := by
  classical
  rw [sum_mem_of_poly_finset_lem a N h hD, ← Finset.add_sum_erase N _ aux_sym_6589, ho]
  have h_step_12338 : ∀ w ∈ N.erase v, min (a : ℤ) (2 * aux_sym_7900 w (aux_sym_6382 f g) (aux_sym_5435 w f g) - a) ≤ aux_sym_6382 f g := by
    intro w _
    have := le_of_poly_lem_30 h hD w
    omega
  have hs := Finset.sum_le_sum h_step_12338
  rw [Finset.sum_const, Finset.card_erase_of_mem aux_sym_6589, h3] at hs
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  omega

theorem eq_of_poly_lem_48 {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    aux_sym_6382 f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd (dvd_mul_right _ _)
  rw [aux_sym_6382, natDegree_mul_X_pow _ hu.ne_zero, natDegree_eq_zero_of_isUnit hu]
  simp

theorem le_of_poly_finset_lem_4 {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    aux_sym_2569 (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have := card_le_of_poly_finset_lem_6 a N h (by rwa [eq_of_poly_lem_48 h])
  rw [eq_of_poly_lem_48 h, h3] at this
  omega

theorem aux_sym_5534 (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * aux_sym_2569 (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  by_cases hD : aux_sym_6382 f g = 0
  · have := card_le_of_poly_finset_lem_7 a N h hD
    rw [h3] at this
    left
    omega
  by_cases hneg : aux_sym_2569 (fun _ => a) N f g ≤ 0
  · left
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hW⟩ := aux_ne_zero_lem_754 h hD
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h_step_19176 : aux_sym_6382 f₀ g₀ ≠ 0 := fun e => hD (by rw [aux_sym_4180, e, mul_zero])
  by_cases h₁ : aux_sym_6382 f₀ g₀ = 1
  · have hfix : ∀ v ∈ N, aux_sym_7900 v 1 (aux_sym_5435 v f₀ g₀) ≠ 0 := fun v aux_sym_6589 e =>
      hneg (le_of_poly_finset_lem_10 a h3 h hD aux_sym_6589 (by rw [of_zmod_lem_195 h₀ h_step_19176, h₁, e, mul_zero]))
    obtain rfl := eq_of_poly_finset_lem_3 h₁ h3 hfix
    rw [mul_pow] at h hneg ⊢
    have := le_of_poly_finset_lem_4 a h3 hq h
    exact Or.inr ⟨i, rfl, by omega, by omega⟩
  · have hb := le_of_zmod_finset_lem a h3 h₀ hW i
    have h₂ : (2 : ℤ) ≤ aux_sym_6382 f₀ g₀ := by omega
    left
    nlinarith

theorem card_eq_of_zmod_finset_lem (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    aux_sym_2569 (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hX : aux_sym_6382 (1 : (ZMod p)[X]) X = 1 := by simp [aux_sym_6382]
  have hD : aux_sym_6382 (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [aux_sym_6382]
  have ho : ∀ v : OnePoint (ZMod p), aux_sym_7900 v (p ^ e) (aux_sym_5435 v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [aux_eq_lem_7340, eq_of_poly_lem_56, mul_one, ← zmod_eq_lem_254 v e, ← sub_pow_char_pow, rootMultiplicity_X_sub_C_pow]
  rw [sum_mem_of_poly_finset_lem a N isCoprime_one_left (by rwa [hD]), hD]
  simp [ho]

theorem zmod_eq_lem_242 (e : ℕ) : polyCoeffEvalDef_11 (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  have hD : aux_sym_6382 (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [aux_sym_6382]
  funext s
  induction s using OnePoint.rec with
  | infty => simp [polyCoeffEvalDef_11, hD, aux_sym_177, coeff_one, (Fact.out : p.Prime).ne_zero]
  | coe v => simp [polyCoeffEvalDef_11, aux_sym_177, ZMod.pow_card_pow]

end aux_sym_4249.aux_sym_1256.AuxNs1091
