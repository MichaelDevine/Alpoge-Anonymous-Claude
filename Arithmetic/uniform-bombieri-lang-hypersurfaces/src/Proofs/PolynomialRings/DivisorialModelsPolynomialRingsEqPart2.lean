module
public import Proofs.PolynomialRings.DivisorialModelsRing

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.CompleteVarieties

namespace PolynomialRingsNs2116

variable {K : Type} [Field K] [CharZero K] {O : ValuationSubring K}

private theorem polynomial_rings_eq_lem_54 (d : Derivation ℚ K K) (M : ℕ) (a b : K) :
    (⇑d)^[M] (a + b) = (⇑d)^[M] a + (⇑d)^[M] b := by
  induction M generalizing a b with
  | zero => rfl
  | succ M ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, map_add, ih]

private theorem val_ne_zero_lem_42 (d : Derivation ℚ K K) (q : ℚ) (k : ℕ) : (⇑d)^[k + 1] (q : K) = 0 := by
  rw [Function.iterate_succ_apply, ← eq_ratCast (algebraMap ℚ K) q, d.map_algebraMap]
  exact Function.iterate_fixed (map_zero d) k

private theorem val_eq_lem_120 (hq : ∀ q : ℚ, (q : K) ∈ O) {q : ℚ} (h : q ≠ 0) : O.valuation (q : K) = 1 := by
  apply le_antisymm ((O.valuation_le_one_iff _).2 (hq q))
  have := (O.valuation_le_one_iff _).2 (hq q⁻¹)
  rwa [Rat.cast_inv, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (Rat.cast_ne_zero.2 h))] at this

private theorem polynomial_rings_le_lem_252 {d : Derivation ℚ K K} {M : ℕ} {a b : K} (ha : ∀ k ≤ M, (⇑d)^[k] a ∈ O)
    (hb : ∀ k ≤ M, (⇑d)^[k] b ∈ O) : ∀ k ≤ M, (⇑d)^[k] (a + b) ∈ O := fun k hk => by
  rw [polynomial_rings_eq_lem_54]; exact add_mem (ha k hk) (hb k hk)

private theorem polynomial_rings_eq_zero_of_abs_lem_2 {d : Derivation ℚ K K} : ∀ (M : ℕ) {a b : K}, (∀ k ≤ M, (⇑d)^[k] a ∈ O) →
    (∀ k ≤ M, (⇑d)^[k] b ∈ O) → ∀ k ≤ M, (⇑d)^[k] (a * b) ∈ O
  | 0, a, b, ha, hb, k, hk => by
    obtain rfl : k = 0 := by omega
    exact mul_mem (ha 0 le_rfl) (hb 0 le_rfl)
  | M + 1, a, b, ha, hb, k, hk => by
    cases k with
    | zero => exact mul_mem (ha 0 (Nat.zero_le _)) (hb 0 (Nat.zero_le _))
    | succ k =>
      have ha' : ∀ k ≤ M, (⇑d)^[k] a ∈ O := fun k hk => ha k (by omega)
      have hb' : ∀ k ≤ M, (⇑d)^[k] b ∈ O := fun k hk => hb k (by omega)
      have hda : ∀ k ≤ M, (⇑d)^[k] (d a) ∈ O := fun k hk => by
        rw [← Function.iterate_succ_apply]; exact ha (k + 1) (by omega)
      have hdb : ∀ k ≤ M, (⇑d)^[k] (d b) ∈ O := fun k hk => by
        rw [← Function.iterate_succ_apply]; exact hb (k + 1) (by omega)
      rw [Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact polynomial_rings_le_lem_252 (polynomial_rings_eq_zero_of_abs_lem_2 M ha' hdb) (polynomial_rings_eq_zero_of_abs_lem_2 M hb' hda) k (by omega)

private theorem polynomial_rings_le_lem_1776 {n M : ℕ} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n} {y : K}
    (hq : ∀ q : ℚ, (q : K) ∈ O) (hz : ∀ l, z l ∈ O) (hD : IsPolynomialRingsEqPred858 D z) (hy : ∀ k ≤ M, (⇑(D i))^[k] y ∈ O)
    {c : K} (hc : c ∈ Algebra.adjoin ℚ (insert y (Set.range z))) : ∀ k ≤ M, (⇑(D i))^[k] c ∈ O := by
  have log_height_finrank_le_lem_62 : ∀ (q : ℚ) (k : ℕ), (⇑(D i))^[k] (q : K) ∈ O := fun q k => by
    cases k with
    | zero => exact hq q
    | succ k => rw [val_ne_zero_lem_42]; exact zero_mem O
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨l, rfl⟩
    · exact hy
    · intro k _
      cases k with
      | zero => exact hz l
      | succ k =>
        rw [Function.iterate_succ_apply, hD i l]
        split_ifs
        · simpa using log_height_finrank_le_lem_62 1 k
        · simpa using log_height_finrank_le_lem_62 0 k
  | algebraMap q => intro k _; rw [eq_ratCast]; exact log_height_finrank_le_lem_62 q k
  | add x x' _ _ hx hx' => exact polynomial_rings_le_lem_252 hx hx'
  | mul x x' _ _ hx hx' => exact polynomial_rings_eq_zero_of_abs_lem_2 M hx hx'

variable {n : ℕ} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

private theorem val_eq_lem_74 (hS : ConvexMeasureNs2232) (hO : WittSubspaceNs1140) (hL : PolynomialRingsStruct372) (ht : IsTranscendenceBasis ℚ z)
    (hD : IsPolynomialRingsEqPred858 D z) (hA : IsMvpolyPolyEqPred2 O z i) {a : K} (ha : a ≠ 0) (hlt : O.valuation a < 1) :
    O.valuation a = O.valuation (z i) * O.valuation (D i a) := by
  obtain ⟨h, hh⟩ := (hS K n z).2 ht a
  obtain ⟨e, c, he, hc, artin_galois_eq_lem_7246⟩ := (hO K O n h z i a ht.1 (hA h) hh ha).2 hlt
  obtain ⟨⟨hq, -⟩, -, -⟩ := hA 0
  have h_step_hyp_21172 : z i ≠ 0 := ht.1.ne_zero i
  have h_val_hyp_132 : O.valuation (z i) ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_hyp_21172
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  set η := a ^ (e + 1) / z i ^ (c + 1) with hη
  have h_lt_hyp_1032 : η ≠ 0 := div_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ h_step_hyp_21172)
  have h_val_hyp_118 : O.valuation η = 1 := by
    rw [hη, map_div₀, map_pow, map_pow, artin_galois_eq_lem_7246, div_self (pow_ne_zero _ h_val_hyp_132)]
  have diff_on_diff_exists_lem_8 := hL K O n z D i ht hD hA
  obtain ⟨h_step_hyp_3008, -⟩ := diff_on_diff_exists_lem_8 a |>.1
  obtain ⟨-, h_step_hyp_278⟩ := diff_on_diff_exists_lem_8 η |>.1
  replace h_step_hyp_278 := h_step_hyp_278 trivial h_val_hyp_118
  simp only [Derivation.smul_apply, smul_eq_mul] at h_step_hyp_3008 h_step_hyp_278
  have h_ne_zero_hyp_1520 : η * z i ^ (c + 1) = a ^ (e + 1) := div_mul_cancel₀ _ (pow_ne_zero _ h_step_hyp_21172)
  have h_norm_lt_hyp_44 : D i (z i) = 1 := by simpa using hD i i
  have h1 : D i (a ^ (e + 1)) = D i (η * z i ^ (c + 1)) := by rw [h_ne_zero_hyp_1520]
  rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow, h_norm_lt_hyp_44] at h1
  simp only [nsmul_eq_mul, smul_eq_mul, mul_one, Nat.add_sub_cancel] at h1
  push_cast at h1
  set w := z i * D i η / η
  set u := z i * D i a / a with hu'
  have hw : w * η = z i * D i η := div_mul_cancel₀ _ h_lt_hyp_1032
  have hu : u * a = z i * D i a := div_mul_cancel₀ _ ha
  have coreArithmeticDef_2274 : (((c + 1 : ℕ) : ℚ) : K) = ((e : K) + 1) * u - w := by
    have coeff_ne_zero_of_val_lem : η * a * z i ^ (c + 1) ≠ 0 := mul_ne_zero (mul_ne_zero h_lt_hyp_1032 ha) (pow_ne_zero _ h_step_hyp_21172)
    apply mul_right_cancel₀ coeff_ne_zero_of_val_lem
    push_cast
    linear_combination (a * z i ^ (c + 1)) * hw - ((e + 1) * η * z i ^ (c + 1)) * hu - (z i * a) * h1 -
      ((e + 1) * z i * D i a) * h_ne_zero_hyp_1520
  have hu1 : O.valuation u = 1 := by
    by_contra coeff_ne_zero_of_val_lem
    have hlt' : O.valuation u < 1 := lt_of_le_of_ne h_step_hyp_3008 coeff_ne_zero_of_val_lem
    have he1 : O.valuation ((e : K) + 1) = 1 := by
      have := val_eq_lem_120 hq (q := ((e + 1 : ℕ) : ℚ)) (by positivity)
      simpa using this
    have hsum : O.valuation (((e : K) + 1) * u - w) < 1 :=
      Valuation.map_sub_lt _ (by rw [map_mul, he1, one_mul]; exact hlt') h_step_hyp_278
    rw [← coreArithmeticDef_2274, val_eq_lem_120 hq (by positivity)] at hsum
    exact lt_irrefl _ hsum
  rw [hu', map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 ha), map_mul] at hu1
  exact hu1.symm

private theorem val_eq_lem_376 (hS : ConvexMeasureNs2232) (hO : WittSubspaceNs1140) (hL : PolynomialRingsStruct372) (ht : IsTranscendenceBasis ℚ z)
    (hD : IsPolynomialRingsEqPred858 D z) (hA : IsMvpolyPolyEqPred2 O z i) (k : ℕ) : ∀ a : K, (∀ j ≤ k, (⇑(D i))^[j] a ∈ O) →
    a / z i ^ k ∉ O → ∃ j : ℕ, O.valuation a = O.valuation (z i) ^ j := by
  have h_val_hyp_132 : O.valuation (z i) ≠ 0 := (Valuation.ne_zero_iff _).2 (ht.1.ne_zero i)
  induction k with
  | zero => intro a ha hn; exact absurd (by simpa using ha 0 le_rfl) hn
  | succ k ih =>
    intro a ha hn
    have ha0 : a ∈ O := ha 0 (Nat.zero_le _)
    have coeff_ne_zero_of_val_lem : a ≠ 0 := by rintro rfl; exact hn (by simpa using zero_mem O)
    rcases lt_or_eq_of_le ((O.valuation_le_one_iff a).2 ha0) with hlt | heq
    · have hva := val_eq_lem_74 hS hO hL ht hD hA coeff_ne_zero_of_val_lem hlt
      have log_height_le_lem_26 : O.valuation (a / z i ^ (k + 1)) = O.valuation (D i a / z i ^ k) := by
        rw [map_div₀, map_div₀, map_pow, map_pow, hva, pow_succ, mul_comm (O.valuation (z i) ^ k),
          mul_div_mul_left _ _ h_val_hyp_132]
      obtain ⟨j, hj⟩ := ih (D i a)
        (fun j hj => by rw [← Function.iterate_succ_apply]; exact ha (j + 1) (by omega))
        (fun hm => hn ((O.valuation_le_one_iff _).1 (log_height_le_lem_26 ▸ (O.valuation_le_one_iff _).2 hm)))
      exact ⟨j + 1, by rw [hva, hj, pow_succ, mul_comm]⟩
    · exact ⟨0, by rw [heq, pow_zero]⟩

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_198 {N : ℕ} {y : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)} (hS : ConvexMeasureNs2232)
    (hF : PolynomialRingsNs76) (hO : WittSubspaceNs1140) (hL : PolynomialRingsStruct372) (hC : PolynomialRingsNs22) (ht : IsTranscendenceBasis ℚ z)
    (hD : IsPolynomialRingsEqPred858 D z) (hA : IsMvpolyPolyEqPred2 O z i) (hW : IsDerivMvpolyPolyNeZeroPred z y W)
    (hN : z i ^ N / mvpolyPolyDef_778 z y W.derivative ∈ O) (hy : ∀ k ≤ N + 1, (⇑(D i))^[k] y ∈ O) {a : K}
    (hlt : O.valuation a < 1) : a / z i ∈ O := by
  obtain ⟨h, hh⟩ := (hS K n z).2 ht a
  have h_mem_hyp_1278 : a ∈ O := (O.valuation_le_one_iff a).1 hlt.le
  obtain ⟨b, -, h_step_hyp_58386, hb1⟩ := hF K O n h z i a ht.1 (hA h) hh h_mem_hyp_1278
  obtain ⟨⟨hq, h_mem_hyp_2126⟩, h_step_hyp_30824, -⟩ := hA 0
  have h_step_hyp_21172 : z i ≠ 0 := ht.1.ne_zero i
  have h_val_hyp_132 : O.valuation (z i) ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_hyp_21172
  have h_deriv_ne_zero_hyp_6 : mvpolyPolyDef_778 z y W.derivative ≠ 0 := by obtain ⟨-, -, hd, -⟩ := hW; exact hd
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rintro rfl; simp at hb1
  have hβ := polynomial_rings_le_lem_1776 hq h_mem_hyp_2126 hD hy (hC K n z y W ht.1 hW (b * a) h_step_hyp_58386)
  have hd := polynomial_rings_le_lem_1776 hq h_mem_hyp_2126 hD hy (hC K n z y W ht.1 hW 1 isIntegral_one)
  rw [mul_one] at hd
  suffices hm : b * a / z i ∈ O by
    have h_le_hyp_12640 : b⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hb1, inv_one])
    have he : a / z i = b⁻¹ * (b * a / z i) := by field_simp
    rw [he]; exact mul_mem h_le_hyp_12640 hm
  by_contra hm
  have h1 : mvpolyPolyDef_778 z y W.derivative * (b * a) / z i ^ (N + 1) ∉ O := fun h' => hm (by
    have he : b * a / z i = (z i ^ N / mvpolyPolyDef_778 z y W.derivative) *
        (mvpolyPolyDef_778 z y W.derivative * (b * a) / z i ^ (N + 1)) := by field_simp; ring
    rw [he]; exact mul_mem hN h')
  have h2 : mvpolyPolyDef_778 z y W.derivative / z i ^ (N + 1) ∉ O := fun h' => by
    have he : (z i)⁻¹ = (z i ^ N / mvpolyPolyDef_778 z y W.derivative) * (mvpolyPolyDef_778 z y W.derivative / z i ^ (N + 1)) := by
      field_simp; ring
    have core_arithmetic_eq_lem_15176 := (O.valuation_le_one_iff _).2 (he ▸ mul_mem hN h')
    rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 h_step_hyp_21172)] at core_arithmetic_eq_lem_15176
    exact absurd h_step_hyp_30824 (not_lt.2 core_arithmetic_eq_lem_15176)
  obtain ⟨j, hj⟩ := val_eq_lem_376 hS hO hL ht hD hA (N + 1) _ hβ h1
  obtain ⟨j', hj'⟩ := val_eq_lem_376 hS hO hL ht hD hA (N + 1) _ hd h2
  rw [map_mul, hj', map_mul, hb1, one_mul] at hj
  apply hm
  rw [← O.valuation_le_one_iff, map_div₀, map_mul, hb1, one_mul, div_le_one₀ ((Valuation.pos_iff _).2 h_step_hyp_21172)]
  rcases le_or_gt j j' with h_step_hyp_38906 | h_step_hyp_38906
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h_step_hyp_38906
    rw [pow_add, mul_assoc] at hj
    have he : O.valuation (z i) ^ m * O.valuation a = 1 :=
      mul_left_cancel₀ (pow_ne_zero j h_val_hyp_132) (hj.trans (mul_one _).symm)
    have hl : O.valuation (z i) ^ m * O.valuation a < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le' h_step_hyp_30824.le)) hlt
    exact hl.ne he
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h_step_hyp_38906
    rw [pow_add, pow_add, mul_assoc] at hj
    rw [mul_left_cancel₀ (pow_ne_zero j' h_val_hyp_132) hj, pow_one]
    exact mul_le_of_le_one_left' (pow_le_one₀ zero_le' h_step_hyp_30824.le)

end PolynomialRingsNs2116

open PolynomialRingsNs2116 in
public theorem polynomial_rings_eq_lem_3114 : PolynomialRingsNs2116 := by
  intro hS hF hO hL hC K _ _ O n N z D i y W ht hD hA hW hN hy j x hx
  have diff_on_diff_exists_lem_8 := hL K O n z D i ht hD hA x
  have h_step_hyp_21172 : z i ≠ 0 := ht.1.ne_zero i
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  by_cases hji : j = i
  · rw [hji]
    obtain ⟨h1, h2⟩ := diff_on_diff_exists_lem_8.1
    replace h2 := h2 trivial
    simp only [Derivation.smul_apply, smul_eq_mul] at h1 h2
    have core_arithmetic_prop_lem_1342 : O.valuation (z i * D i x) < 1 := by
      rcases lt_or_eq_of_le ((O.valuation_le_one_iff x).2 hx) with hlt | heq
      · rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hx0)] at h1
        exact lt_of_le_of_lt h1 hlt
      · have := h2 heq
        rwa [map_div₀, heq, div_one] at this
    have he : D i x = z i * D i x / z i := by field_simp
    rw [he]
    exact polynomial_rings_mem_of_mvpoly_poly_lem_198 hS hF hO hL hC ht hD hA hW hN hy core_arithmetic_prop_lem_1342
  · obtain ⟨h1, -⟩ := diff_on_diff_exists_lem_8.2 j hji
    have he : D j x = x * (D j x / x) := by field_simp
    rw [he]
    exact mul_mem hx ((O.valuation_le_one_iff _).1 h1)

end Arithmetic2.DivisorialModels
