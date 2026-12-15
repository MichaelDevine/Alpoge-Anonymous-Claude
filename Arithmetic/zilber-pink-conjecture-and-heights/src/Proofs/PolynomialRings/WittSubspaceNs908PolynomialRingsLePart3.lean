import Proofs.WittSubspace.WittSubspaceNs908InfPlaceFinrank

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (polynomialRingsDef_220 polynomialRingsDef_772 polynomialRingsDef_600 ackermannBound polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 mvpolyPolySuppDef_14)

namespace PolynomialRingsNs1510

theorem polynomial_rings_le_lem_672 (n k : ℕ) : (polynomialRingsDef_772 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [polynomialRingsDef_772]

theorem artin_galois_le_lem_42 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    ackermannBound n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold ackermannBound
  rw [Nat.ceil_le, polynomial_rings_le_lem_672]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem polynomial_rings_le_lem_62 (k : ℕ) (hk : 1 ≤ k) : 0 < polynomialRingsDef_600 k ∧ polynomialRingsDef_600 k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold polynomialRingsDef_600
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem polynomial_rings_le_lem_1116 (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (polynomialRingsDef_772 n k : ℝ) ∧ 1 / (polynomialRingsDef_772 n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_dvd_hyp_98 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [polynomial_rings_le_lem_672]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) h_dvd_hyp_98⟩

theorem polynomial_rings_le_lem_1364 (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ polynomialRingsDef_1130 k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [polynomialRingsDef_1130, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem polynomial_rings_le_lem_1288 (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a / polynomialRingsDef_1130 k ∧ a / polynomialRingsDef_1130 k ≤ 1 / 4 := by
  have h4 := polynomial_rings_le_lem_1364 k hk
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem polynomial_rings_le_lem_708 (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ absDef_50 n k ∧ absDef_50 n k ≤ 1 / 4 := by
  have := polynomial_rings_le_lem_62 k hk
  have := polynomial_rings_le_lem_1116 n k hk
  exact polynomial_rings_le_lem_1288 k hk (by linarith) (by linarith)

theorem polynomial_rings_le_lem_1188 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * absDef_50 n k ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have val_fld_1100 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * absDef_50 n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold absDef_50 polynomialRingsDef_600 polynomialRingsDef_1130
    rw [polynomial_rings_le_lem_672]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e]
  have := polynomial_rings_le_lem_1288 k hk (a := 1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) (by positivity) (by linarith)
  simpa [polynomialRingsDef_1130] using this.2

theorem polynomial_rings_le_lem_464 {ι : Type} (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (τ : ι → ℝ) (l : ι)
    (h : τ l ≤ 1 / 4) : 0 ≤ (ackermannBound n k τ l : ℝ) * absDef_50 n k ∧ (ackermannBound n k τ l : ℝ) * absDef_50 n k ≤ 1 / 4 := by
  have ht := polynomial_rings_le_lem_708 n k hk
  have hκ : (ackermannBound n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast artin_galois_le_lem_42 n k τ l h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
  calc (ackermannBound n k τ l : ℝ) * absDef_50 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * absDef_50 n k :=
        mul_le_mul_of_nonneg_right hκ ht.1
    _ ≤ 1 / 4 := polynomial_rings_le_lem_1188 n k hk hnk

theorem mvpoly_poly_supp_eq_lem_12 {ι : Type} (w : ι → ℕ) (i : ι) : mvpolyPolySuppDef_14 w (X i : MvPolynomial ι ℤ) = w i := by
  simp [mvpolyPolySuppDef_14, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

end PolynomialRingsNs1510

open PolynomialRingsNs1510 in
theorem polynomial_rings_le_lem_182 : WittSubspaceStruct126 := by
  intro ι n s k τ u hn hnk hτ
  have hk : 1 ≤ k := by omega
  have ht := polynomial_rings_le_lem_708 n k hk
  have he := polynomial_rings_le_lem_62 k hk
  have hr := polynomial_rings_le_lem_1116 n k hk
  refine ⟨fun l => ⟨Nat.le_ceil _, artin_galois_le_lem_42 n k τ l (hτ l).2⟩, ?_, fun j => ?_⟩
  · intro l
    rcases l with l | (_ | ⟨⟨j, f⟩, a⟩)
    · exact polynomial_rings_le_lem_464 n k hk hnk τ l (hτ l).2
    · exact ht
    · fin_cases a <;> simp only [polynomialRingsDef_928, mvpolyPolyDef_390, mvpolyPolyDef_1040, mvpoly_poly_supp_eq_lem_12] <;> simp
      · exact inv_le_one_of_one_le₀ (by linarith [polynomial_rings_le_lem_1364 k hk])
      · simpa [one_div] using polynomial_rings_le_lem_464 n k hk hnk τ (u j) (hτ (u j)).2
      · simpa [one_div] using polynomial_rings_le_lem_1288 k hk (a := 1 / 4 + polynomialRingsDef_600 k) (by linarith) (by linarith)
      · simpa [one_div] using polynomial_rings_le_lem_1288 k hk (a := 1 / (polynomialRingsDef_772 n k : ℝ) + 2 * polynomialRingsDef_600 k) (by linarith) (by linarith)
  · simp [polynomialRingsDef_928, mvpolyPolyDef_390, polynomialRingsDef_220, mvpolyPolyDef_1040, mvpoly_poly_supp_eq_lem_12]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
