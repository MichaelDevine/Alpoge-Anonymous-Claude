import Proofs.PolynomialRings.TowerConstantsCardLePred94
import Proofs.CoreArithmetic.WittSubspaceNs908MvpolyPolySupp

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.TowerConstants
open E PlacedTensorLiouville MvPolynomial
open E.WittSubspaceNs908

theorem card_le_lem_770 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n) (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (PolynomialRingsStruct44 ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (PolynomialRingsStruct392 κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ polynomialRingsDef_150 k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have h_eq_hyp_7938 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have prop_fld_1970 : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have h_le_hyp_10346 : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have h_card_le_hyp_416 : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have h_le_hyp_2760 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [polynomialRingsDef_150, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem polynomial_rings_eq_lem_6306 : MvpolyPolyPrimeStruct8 :=
  matrix_linear_eq_lem_6004 (matrix_linear_le_lem_1684 matrix_linear_eq_lem_13122 witt_subspace_lt_lem_146 (witt_subspace_eq_lem_2166 matrix_linear_eq_lem_13122 witt_subspace_lt_lem_146 witt_subspace_eq_lem_314 witt_subspace_ne_zero_lem_238 witt_coeff_eq_lem_54 witt_subspace_eq_lem_2838)
    (witt_subspace_le_lem_314 matrix_linear_eq_lem_13122 witt_subspace_lt_lem_146 artin_galois_eq_lem_6574) witt_subspace_eq_lem_2772 artin_galois_eq_lem_6574 polynomial_rings_le_lem_332) witt_subspace_eq_lem_1574

theorem polynomial_rings_eq_lem_1614 : IsCoreArithmeticEqPred642 := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  show PolynomialRingsNs32 ι κ φ n s k (constantH (F (6 * a ^ 2)) k) (constantH (F (6 * a ^ 2)) k)
  set CoreArithmeticNs388 : ℕ → ℕ := F (6 * a ^ 2)
  have h_eq_hyp_7018 := hι.trans hak
  have h_eq_hyp_8836 := hκ.trans hak
  have h_eq_hyp_1516 := hφ.trans hak
  have hnk := hna.trans hak
  have hsk := hs.trans hak
  obtain ⟨hι', hκ', hφ', hn', hs', h_le_hyp_10006⟩ := card_le_lem_770 (κ := κ) hι hκ hφ hn hna hs hak
  obtain ⟨-, -, -, -, -, h_le_hyp_916, schemes_curves_mem_lem_272⟩ := core_arithmetic_le_lem_4802 ι κ φ n s k h_eq_hyp_7018 h_eq_hyp_8836 h_eq_hyp_1516 hn hnk hsk
  intro J z ρ u g τ γ M matrix_eq_zero_lem_168 hz hρ hu hM h_matrix_hyp_10
  have hH : ConstantTuple.IsMvpolyPolyPropPred182 s k (constantH CoreArithmeticNs388 k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by have := Nat.one_le_pow 8 k schemes_curves_mem_lem_272; omega)
  have matrix_linear_eq_lem_12664 : CoreArithmeticNs388 (polynomialRingsDef_150 k) + 1 ≤ constantH CoreArithmeticNs388 k := by
    unfold constantH polynomialRingsDef_150
    calc CoreArithmeticNs388 (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (CoreArithmeticNs388 (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA
      _ ≤ (10 ^ 4 * k ^ 8 * (CoreArithmeticNs388 (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJ' : (((10 ^ 4 * k ^ 8 * (CoreArithmeticNs388 (polynomialRingsDef_150 k) + 1)) ^ 2 : ℕ) : ℝ) ≤ J := matrix_eq_zero_lem_168
  have h_lt_hyp_600 : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le matrix_linear_eq_lem_12664) matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : ((CoreArithmeticNs388 (polynomialRingsDef_150 k) : ℕ) : ℝ) ≤ polynomialRingsDef_1130 k * J := by
    have h1 : ((CoreArithmeticNs388 (polynomialRingsDef_150 k) : ℕ) : ℝ) ≤ (constantH CoreArithmeticNs388 k : ℝ) := by exact_mod_cast (Nat.le_succ _).trans matrix_linear_eq_lem_12664
    have h2 : (1 : ℝ) ≤ polynomialRingsDef_1130 k := by exact_mod_cast (show 1 ≤ polynomialRingsDef_1130 k by unfold polynomialRingsDef_1130; omega)
    exact h1.trans (matrix_eq_zero_lem_168.trans (le_mul_of_one_le_left h_lt_hyp_600.le h2))
  obtain ⟨hτ', matrix_linear_eq_lem_8968, prop_fld_1538, h_step_hyp_8770⟩ :=
    core_arithmetic_eq_lem_17460 ι κ φ n s k h_eq_hyp_7018 h_eq_hyp_8836 h_eq_hyp_1516 hn hnk hsk (constantH CoreArithmeticNs388 k) J z ρ u g τ γ M h_lt_hyp_600 hH hM h_matrix_hyp_10
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, core_arithmetic_eq_lem_7230⟩ := hF (PolynomialRingsStruct44 ι φ s) (PolynomialRingsStruct392 κ φ s) φ n s (6 * a ^ 2) (polynomialRingsDef_150 k) hι' hκ' hφ' hn hn' hs'
    h_le_hyp_10006 (polynomialRingsDef_1130 k * J) (IsMvpolyPolyLtPred4 s) (fun j f => eval z (u j f)) g (mvpolyPolyDef_390 n k τ u) (polynomialRingsDef_592 k γ) (M' s z u M) h_lt_hyp_1466 hτ' matrix_linear_eq_lem_8968 prop_fld_1538 h_step_hyp_8770
  obtain ⟨hrel, h_step_hyp_11994⟩ := polynomial_rings_le_lem_1390 ι κ φ n s k h_eq_hyp_7018 h_eq_hyp_8836 h_eq_hyp_1516 hn hnk hsk (constantH CoreArithmeticNs388 k) (CoreArithmeticNs388 (polynomialRingsDef_150 k)) J z ρ
    u g τ γ q hJ' matrix_linear_eq_lem_12664 hH hq norm_le_lem_540
  obtain ⟨p, hp, h_step_hyp_3920, hkp, h_step_hyp_14332⟩ := core_arithmetic_eq_lem_7230 (y' n k q J z u) (e' n k q J τ z u) (mvpolyPolyAbsDef_80 n k τ ρ u)
    (polynomial_rings_le_lem_1622 ι κ φ n s k h_eq_hyp_7018 h_eq_hyp_8836 h_eq_hyp_1516 hn hnk hsk (constantH CoreArithmeticNs388 k) (CoreArithmeticNs388 (polynomialRingsDef_150 k)) J z ρ u g τ γ q hJ' matrix_linear_eq_lem_12664 hH hq norm_le_lem_540) hrel h_step_hyp_11994
  refine ⟨p, hp, fun hd => h_step_hyp_3920 (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans h_le_hyp_916 hkp, ?_⟩
  exact polynomial_rings_eq_lem_6306 ι κ φ n s k h_eq_hyp_7018 h_eq_hyp_8836 h_eq_hyp_1516 hn hnk hsk (constantH CoreArithmeticNs388 k) J z ρ u g τ γ q h_lt_hyp_600 hH p
    (fun h => h_step_hyp_3920 (Dvd.dvd.mul_right h _)) h_step_hyp_14332

end Arithmetic2.TowerConstants
