module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs570DerivNatDeg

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
  | infty => simp
  | coe v => simp [sub_pow_char_pow, mul_pow, zmod_eq_lem_1134]

theorem prime_coprime_exists_of_deriv_lem {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

theorem poly_eq_zero_of_mvpoly_lem_4 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : natDegDef_16 f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨n, hn⟩ : ∃ n, natDegDef_16 f g = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
  by_cases hW : wronskian f g = 0
  · obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := prime_coprime_exists_of_deriv_lem hf
    obtain ⟨g₁, rfl⟩ := prime_coprime_exists_of_deriv_lem hg
    rw [coprime_nat_deg_eq_zero_lem] at hD hn
    have h_le_hyp_11480 := right_ne_zero_of_mul hD
    have hlt : natDegDef_16 f₁ g₁ < n := by
      have := hp.two_le
      have := Nat.pos_of_ne_zero h_le_hyp_11480
      rw [← hn]
      nlinarith
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, h_step_hyp_49882⟩ :=
      ih _ hlt ((IsCoprime.pow_iff hp.pos hp.pos).1 h) h_le_hyp_11480 rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, h_step_hyp_49882⟩
  · exact ⟨0, f, g, by simp, by simp, h, hW⟩

theorem combinatorics_graph_eq_of_coprime_zmod_lem {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : natDegDef_16 f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : valPrimeSpectrumDef_6 v (natDegDef_16 (f ^ p ^ i) (g ^ p ^ i)) (convexMeasureDef_430 v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) := by
  rw [coprime_nat_deg_eq_zero_lem, combinatorics_graph_eq_of_zmod_lem_136, val_iff_lem_470 fun h0 => hD (combinatorics_graph_eq_zero_of_coprime_lem h h0)]

theorem combinatorics_graph_le_of_coprime_card_lem (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hW : wronskian f g ≠ 0) (i : ℕ) :
    (2 * natDegDef_16 f g + 1) * convexMeasureDef_200 (fun _ => a) N (f ^ p ^ i) (g ^ p ^ i) ≤ 3 * a := by
  have hp := (Fact.out : p.Prime)
  have hD : natDegDef_16 f g ≠ 0 := by
    intro h0
    apply hW
    have hf := nat_deg_le_lem_150 f g
    have hg := coeff_nat_deg_le_lem_52 f g
    rw [h0, Nat.le_zero] at hf hg
    simp [wronskian, derivative_of_natDegree_zero hf, derivative_of_natDegree_zero hg]
  have h_step_hyp_3308 := card_sum_le_lem_130 hW N
  rw [sum_mem_of_coprime_lem a N h.pow (by rw [coprime_nat_deg_eq_zero_lem]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hD)]
  simp_rw [combinatorics_graph_eq_of_coprime_zmod_lem h hD i, coprime_nat_deg_eq_zero_lem]
  rw [h3] at h_step_hyp_3308
  set D := natDegDef_16 f g
  have key : ∀ x ∈ N, (2 * (D : ℤ) + 1) * min (a : ℤ) (2 * ↑(p ^ i * valPrimeSpectrumDef_6 x D (convexMeasureDef_430 x f g)) - a)
      ≤ a + 2 * D * ↑(p ^ i * valPrimeSpectrumDef_6 x D (convexMeasureDef_430 x f g)) := by
    intro x _
    generalize ((p ^ i * valPrimeSpectrumDef_6 x D (convexMeasureDef_430 x f g) : ℕ) : ℤ) = y
    have : (0 : ℤ) ≤ D := Nat.cast_nonneg _
    rcases min_cases (a : ℤ) (2 * y - a) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> nlinarith
  have hsum := Finset.sum_le_sum key
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.mul_sum] at hsum
  have hS : (∑ x ∈ N, ((p ^ i * valPrimeSpectrumDef_6 x D (convexMeasureDef_430 x f g) : ℕ) : ℤ)) ≤ p ^ i * (2 * D + 1) := by
    have : ∑ x ∈ N, p ^ i * valPrimeSpectrumDef_6 x D (convexMeasureDef_430 x f g) ≤ p ^ i * (2 * D + 1) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast this
  have val_fld_5152 := mul_le_mul_of_nonneg_left hS (show (0 : ℤ) ≤ 2 * D by positivity)
  simp only [nsmul_eq_mul] at hsum
  push_cast at hsum val_fld_5152 ⊢
  linarith

theorem combinatorics_graph_le_of_coprime_card_lem_8 {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    {f g : k[X]} (h : IsCoprime f g) (hD : natDegDef_16 f g ≠ 0) {v : OnePoint k} (core_arithmetic_eq_lem_15176 : v ∈ N)
    (ho : valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) = 0) : convexMeasureDef_200 (fun _ => a) N f g ≤ 0 := by
  classical
  rw [sum_mem_of_coprime_lem a N h hD, ← Finset.add_sum_erase N _ core_arithmetic_eq_lem_15176, ho]
  have hle : ∀ w ∈ N.erase v, min (a : ℤ) (2 * valPrimeSpectrumDef_6 w (natDegDef_16 f g) (convexMeasureDef_430 w f g) - a) ≤ natDegDef_16 f g := by
    intro w _
    have := combinatorics_graph_le_of_coprime_lem_2 h hD w
    omega
  have := Finset.sum_le_card_nsmul _ _ _ hle
  rw [Finset.card_erase_of_mem core_arithmetic_eq_lem_15176, h3] at this
  simp at this
  omega

theorem combinatorics_graph_eq_of_coprime_lem_4 {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    natDegDef_16 f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd' dvd_rfl (dvd_mul_right f _)
  rw [natDegDef_16, natDegree_mul hu.ne_zero (pow_ne_zero _ X_ne_zero), natDegree_eq_zero_of_isUnit hu,
    natDegree_X_pow]
  simp

theorem combinatorics_graph_le_of_coprime_card_lem_4 {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    convexMeasureDef_200 (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have hD := combinatorics_graph_eq_of_coprime_lem_4 h
  have := card_le_of_coprime_lem_8 a N h (by rw [hD]; exact hn)
  rw [hD, h3] at this
  push_cast at this
  omega

theorem combinatorics_graph_exists_of_coprime_card_lem (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * convexMeasureDef_200 (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  have hp := (Fact.out : p.Prime)
  by_cases hD : natDegDef_16 f g = 0
  · have := card_le_of_coprime_lem_10 a N h hD
    rw [h3] at this
    left
    push_cast at this
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, h_step_hyp_49882⟩ := poly_eq_zero_of_mvpoly_lem_4 h hD
  have h_eq_hyp_3386 : natDegDef_16 f₀ g₀ ≠ 0 := by
    rw [coprime_nat_deg_eq_zero_lem] at hD
    exact right_ne_zero_of_mul hD
  have hb := combinatorics_graph_le_of_coprime_card_lem a h3 h₀ h_step_hyp_49882 i
  by_cases h1 : natDegDef_16 f₀ g₀ = 1
  · by_cases hz : ∃ v ∈ N, valPrimeSpectrumDef_6 v (natDegDef_16 f₀ g₀) (convexMeasureDef_430 v f₀ g₀) = 0
    · obtain ⟨v, core_arithmetic_eq_lem_15176, ho⟩ := hz
      have := combinatorics_graph_le_of_coprime_card_lem_8 a h3 h hD core_arithmetic_eq_lem_15176 (by rw [combinatorics_graph_eq_of_coprime_zmod_lem h₀ h_eq_hyp_3386, ho, mul_zero])
      left
      omega
    · push Not at hz
      obtain rfl := core_arithmetic_eq_of_card_lem_12 h1 h3 fun v core_arithmetic_eq_lem_15176 => h1 ▸ hz v core_arithmetic_eq_lem_15176
      rw [mul_pow] at h ⊢
      have := combinatorics_graph_le_of_coprime_card_lem_4 a h3 (pow_ne_zero i hp.ne_zero) h
      by_cases hw : 2 * p ^ i < 3 * a ∧ 3 * a < 4 * p ^ i
      · exact Or.inr ⟨i, rfl, hw⟩
      · left
        generalize p ^ i = q at *
        omega
  · left
    have h2 : (2 : ℤ) ≤ natDegDef_16 f₀ g₀ := by omega
    rcases le_or_gt 0 (convexMeasureDef_200 (fun _ => a) N (f₀ ^ p ^ i) (g₀ ^ p ^ i)) with hg | hg <;> nlinarith

theorem card_eq_of_zmod_lem_18 (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    convexMeasureDef_200 (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hD : natDegDef_16 (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [natDegDef_16]
  have ho : ∀ v : OnePoint (ZMod p), valPrimeSpectrumDef_6 v (p ^ e) (convexMeasureDef_430 v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [nat_deg_eq_lem_40, nat_deg_le_lem_122, mul_one, ← zmod_eq_lem_1134 v e, ← sub_pow_char_pow,
        rootMultiplicity_X_sub_C_pow]
  rw [sum_mem_of_coprime_lem a N isCoprime_one_left (by rw [hD]; exact hq), hD]
  simp [ho]

theorem zmod_eq_lem_1088 (e : ℕ) : coeffDef_78 (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [coeffDef_78, natDegDef_16, artin_galois_eq_lem_56, coeff_one, (Fact.out : p.Prime).ne_zero]
  | coe v => simp [coeffDef_78, artin_galois_eq_lem_56, ZMod.pow_card_pow]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570
