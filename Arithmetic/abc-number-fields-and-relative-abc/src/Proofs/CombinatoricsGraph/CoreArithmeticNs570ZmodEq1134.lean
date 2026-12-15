module

public import Proofs.CoreArithmetic.CoreArithmeticNs570DerivNatDeg

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570

variable {p : ℕ} [Fact p.Prime]

theorem zmod_eq_lem_1134 (v : ZMod p) (i : ℕ) : (C v : (ZMod p)[X]) ^ p ^ i = C v := by
  rw [← C_pow, ZMod.pow_card_pow]

theorem combinatorics_graph_eq_of_zmod_lem_136 (v : OnePoint (ZMod p)) (f g : (ZMod p)[X]) (i : ℕ) :
    convexMeasureDef_430 v (f ^ p ^ i) (g ^ p ^ i) = convexMeasureDef_430 v f g ^ p ^ i := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => rw [nat_deg_eq_lem_40, nat_deg_eq_lem_40, sub_pow_char_pow, mul_pow, zmod_eq_lem_1134]

theorem prime_coprime_exists_of_deriv_lem {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

theorem poly_eq_zero_of_mvpoly_lem_4 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : natDegDef_16 f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  induction hn : natDegDef_16 f g using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
    by_cases hW : wronskian f g = 0
    swap
    · exact ⟨0, f, g, by simp, by simp, h, hW⟩
    obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := prime_coprime_exists_of_deriv_lem hf
    obtain ⟨g₁, rfl⟩ := prime_coprime_exists_of_deriv_lem hg
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    rw [coprime_nat_deg_eq_zero_lem] at hD hn
    have h_le_hyp_11480 : natDegDef_16 f₁ g₁ ≠ 0 := right_ne_zero_of_mul hD
    have h₁ : IsCoprime f₁ g₁ := (IsCoprime.pow_iff (by omega) (by omega)).1 h
    have hlt : natDegDef_16 f₁ g₁ < n := hn ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero h_le_hyp_11480) hp
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, h_step_hyp_49882⟩ := ih _ hlt h₁ h_le_hyp_11480 rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, h_step_hyp_49882⟩

theorem combinatorics_graph_eq_of_coprime_zmod_lem {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : natDegDef_16 f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : valPrimeSpectrumDef_6 v (natDegDef_16 (f ^ p ^ i) (g ^ p ^ i)) (convexMeasureDef_430 v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) := by
  rw [coprime_nat_deg_eq_zero_lem, combinatorics_graph_eq_of_zmod_lem_136, val_iff_lem_470 fun e => hD (combinatorics_graph_eq_zero_of_coprime_lem h e)]

theorem combinatorics_graph_le_of_coprime_card_lem (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hW : wronskian f g ≠ 0) (i : ℕ) :
    (2 * natDegDef_16 f g + 1) * convexMeasureDef_200 (fun _ => a) N (f ^ p ^ i) (g ^ p ^ i) ≤ 3 * a := by
  have IsPolyCoeffNatDegLePred6 := nat_deg_le_lem_48 hW
  have hD : natDegDef_16 f g ≠ 0 := by omega
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hsum := card_sum_le_lem_130 hW N
  rw [sum_mem_of_coprime_lem a N h.pow (by rw [coprime_nat_deg_eq_zero_lem]; exact mul_ne_zero hq hD)]
  simp only [combinatorics_graph_eq_of_coprime_zmod_lem h hD]
  rw [coprime_nat_deg_eq_zero_lem]
  set D := natDegDef_16 f g
  set q := p ^ i
  set o : OnePoint (ZMod p) → ℕ := fun v => valPrimeSpectrumDef_6 v D (convexMeasureDef_430 v f g)
  have h_abs_hyp_36 : ∀ v ∈ N, (2 * D + 1 : ℤ) * min (a : ℤ) (2 * (q * o v : ℕ) - a) ≤ a + 2 * D * q * o v := by
    intro v _
    have h₁ := min_le_left (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₂ := min_le_right (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℤ) ≤ D + 1 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0 : ℤ) ≤ D by positivity)
    push_cast at h₃ h₄ ⊢
    linarith
  have hs := Finset.sum_le_sum h_abs_hyp_36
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

theorem combinatorics_graph_le_of_coprime_card_lem_8 {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    {f g : k[X]} (h : IsCoprime f g) (hD : natDegDef_16 f g ≠ 0) {v : OnePoint k} (core_arithmetic_eq_lem_15176 : v ∈ N)
    (ho : valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) = 0) : convexMeasureDef_200 (fun _ => a) N f g ≤ 0 := by
  classical
  rw [sum_mem_of_coprime_lem a N h hD, ← Finset.add_sum_erase N _ core_arithmetic_eq_lem_15176, ho]
  have h_abs_hyp_36 : ∀ w ∈ N.erase v, min (a : ℤ) (2 * valPrimeSpectrumDef_6 w (natDegDef_16 f g) (convexMeasureDef_430 w f g) - a) ≤ natDegDef_16 f g := by
    intro w _
    have := combinatorics_graph_le_of_coprime_lem_2 h hD w
    omega
  have hs := Finset.sum_le_sum h_abs_hyp_36
  rw [Finset.sum_const, Finset.card_erase_of_mem core_arithmetic_eq_lem_15176, h3] at hs
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  omega

theorem combinatorics_graph_eq_of_coprime_lem_4 {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    natDegDef_16 f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd (dvd_mul_right _ _)
  rw [natDegDef_16, natDegree_mul_X_pow _ hu.ne_zero, natDegree_eq_zero_of_isUnit hu]
  simp

theorem combinatorics_graph_le_of_coprime_card_lem_4 {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    convexMeasureDef_200 (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have := card_le_of_coprime_lem_8 a N h (by rwa [combinatorics_graph_eq_of_coprime_lem_4 h])
  rw [combinatorics_graph_eq_of_coprime_lem_4 h, h3] at this
  omega

theorem combinatorics_graph_exists_of_coprime_card_lem (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * convexMeasureDef_200 (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  by_cases hD : natDegDef_16 f g = 0
  · have := card_le_of_coprime_lem_10 a N h hD
    rw [h3] at this
    left
    omega
  by_cases hneg : convexMeasureDef_200 (fun _ => a) N f g ≤ 0
  · left
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hW⟩ := poly_eq_zero_of_mvpoly_lem_4 h hD
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h_eq_hyp_3386 : natDegDef_16 f₀ g₀ ≠ 0 := fun e => hD (by rw [coprime_nat_deg_eq_zero_lem, e, mul_zero])
  by_cases h₁ : natDegDef_16 f₀ g₀ = 1
  · have hfix : ∀ v ∈ N, valPrimeSpectrumDef_6 v 1 (convexMeasureDef_430 v f₀ g₀) ≠ 0 := fun v core_arithmetic_eq_lem_15176 e =>
      hneg (combinatorics_graph_le_of_coprime_card_lem_8 a h3 h hD core_arithmetic_eq_lem_15176 (by rw [combinatorics_graph_eq_of_coprime_zmod_lem h₀ h_eq_hyp_3386, h₁, e, mul_zero]))
    obtain rfl := core_arithmetic_eq_of_card_lem_12 h₁ h3 hfix
    rw [mul_pow] at h hneg ⊢
    have := combinatorics_graph_le_of_coprime_card_lem_4 a h3 hq h
    exact Or.inr ⟨i, rfl, by omega, by omega⟩
  · have hb := combinatorics_graph_le_of_coprime_card_lem a h3 h₀ hW i
    have h₂ : (2 : ℤ) ≤ natDegDef_16 f₀ g₀ := by omega
    left
    nlinarith

theorem card_eq_of_zmod_lem_18 (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    convexMeasureDef_200 (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hX : natDegDef_16 (1 : (ZMod p)[X]) X = 1 := by simp [natDegDef_16]
  have hD : natDegDef_16 (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [natDegDef_16]
  have ho : ∀ v : OnePoint (ZMod p), valPrimeSpectrumDef_6 v (p ^ e) (convexMeasureDef_430 v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [nat_deg_le_lem_122, nat_deg_eq_lem_40, mul_one, ← zmod_eq_lem_1134 v e, ← sub_pow_char_pow, rootMultiplicity_X_sub_C_pow]
  rw [sum_mem_of_coprime_lem a N isCoprime_one_left (by rwa [hD]), hD]
  simp [ho]

theorem zmod_eq_lem_1088 (e : ℕ) : coeffDef_78 (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  have hD : natDegDef_16 (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [natDegDef_16]
  funext s
  induction s using OnePoint.rec with
  | infty => simp [coeffDef_78, hD, artin_galois_eq_lem_56, coeff_one, (Fact.out : p.Prime).ne_zero]
  | coe v => simp [coeffDef_78, artin_galois_eq_lem_56, ZMod.pow_card_pow]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570
