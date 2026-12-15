import Proofs.WittSubspace.WittSubspaceNs908SubmoduleAbsLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville MvPolynomial

theorem polynomial_rings_prop_lem_164 (hS : CardStruct148) (hP : PolynomialRingsNs398) (polynomial_rings_le_lem_1622 : MvpolyPolyPrimeStruct26) (h_step_hyp_15584 : MvpolyPolyPrimeStruct4) (hK : MvpolyPolyPrimeStruct8) (CoreArithmeticNs388 : ℕ → ℕ)
    (hQ : IsCardLePred8 CoreArithmeticNs388) : IsCardLePred14 (constantH CoreArithmeticNs388) := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J z ρ u g τ γ M matrix_eq_zero_lem_168 hz hρ hu hM h_matrix_hyp_10
  obtain ⟨hι', hκ', hφ', hn', hs', h_le_hyp_916, schemes_curves_mem_lem_272⟩ := hS ι κ φ n s k hι hκ hφ hn hnk hs
  have hH : ConstantTuple.IsMvpolyPolyPropPred182 s k (constantH CoreArithmeticNs388 k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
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
  obtain ⟨hτ', matrix_linear_eq_lem_8968, prop_fld_1538, h_step_hyp_8770⟩ := hP ι κ φ n s k hι hκ hφ hn hnk hs (constantH CoreArithmeticNs388 k) J z ρ u g τ γ M h_lt_hyp_600 hH hM h_matrix_hyp_10
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, core_arithmetic_eq_lem_7230⟩ := hQ (PolynomialRingsStruct44 ι φ s) (PolynomialRingsStruct392 κ φ s) φ n s (polynomialRingsDef_150 k) hι' hκ' hφ' hn hn' hs'
    (polynomialRingsDef_1130 k * J) (IsMvpolyPolyLtPred4 s) (fun j f => eval z (u j f)) g (mvpolyPolyDef_390 n k τ u) (polynomialRingsDef_592 k γ) (M' s z u M) h_lt_hyp_1466 hτ' matrix_linear_eq_lem_8968 prop_fld_1538 h_step_hyp_8770
  obtain ⟨hrel, h_step_hyp_11994⟩ := h_step_hyp_15584 ι κ φ n s k hι hκ hφ hn hnk hs (constantH CoreArithmeticNs388 k) (CoreArithmeticNs388 (polynomialRingsDef_150 k)) J z ρ u g τ γ q hJ' matrix_linear_eq_lem_12664 hH hq norm_le_lem_540
  obtain ⟨p, hp, h_step_hyp_3920, hkp, h_step_hyp_14332⟩ := core_arithmetic_eq_lem_7230 (y' n k q J z u) (e' n k q J τ z u) (mvpolyPolyAbsDef_80 n k τ ρ u)
    (polynomial_rings_le_lem_1622 ι κ φ n s k hι hκ hφ hn hnk hs (constantH CoreArithmeticNs388 k) (CoreArithmeticNs388 (polynomialRingsDef_150 k)) J z ρ u g τ γ q hJ' matrix_linear_eq_lem_12664 hH hq norm_le_lem_540) hrel h_step_hyp_11994
  refine ⟨p, hp, fun hd => h_step_hyp_3920 (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _), lt_trans h_le_hyp_916 hkp, ?_⟩
  exact hK ι κ φ n s k hι hκ hφ hn hnk hs (constantH CoreArithmeticNs388 k) J z ρ u g τ γ q h_lt_hyp_600 hH p
    (fun h => h_step_hyp_3920 (Dvd.dvd.mul_right h _)) h_step_hyp_14332

theorem polynomial_rings_eq_lem_7308 (hS : CardStruct148) (hP : PolynomialRingsNs398) (polynomial_rings_le_lem_1622 : MvpolyPolyPrimeStruct26) (h_step_hyp_15584 : MvpolyPolyPrimeStruct4) (hK : MvpolyPolyPrimeStruct8) : Arithmetic2.E.WittSubspaceNs908 :=
  fun CoreArithmeticNs388 hQ => polynomial_rings_prop_lem_164 hS hP polynomial_rings_le_lem_1622 h_step_hyp_15584 hK CoreArithmeticNs388 hQ

theorem polynomial_rings_prop_lem_1504 (hS : CardStruct148) (hP : PolynomialRingsNs398) (polynomial_rings_le_lem_1622 : MvpolyPolyPrimeStruct26) (h_step_hyp_15584 : MvpolyPolyPrimeStruct4) (hKc : MvpolyPolyPrimeStruct24) (witt_subspace_eq_lem_1574 : MvpolyPolyPrimeStruct50) (hKs : IsWittSubspaceEqPred1542) :
    Arithmetic2.E.WittSubspaceNs908 :=
  polynomial_rings_eq_lem_7308 hS hP polynomial_rings_le_lem_1622 h_step_hyp_15584 (hKs hKc witt_subspace_eq_lem_1574)

theorem polynomial_rings_prop_lem_1892 (hS : CardStruct148) (hP : PolynomialRingsNs398) (polynomial_rings_le_lem_1622 : MvpolyPolyPrimeStruct26) (h_step_hyp_15584 : MvpolyPolyPrimeStruct4) (h1 : WittSubspaceHomNs) (h2 : PrimeStruct134)
    (h3 : MvpolyPolyPrimeStruct48) (h4 : ValStruct60) (h5 : MvpolyPolyPrimeStruct54) (hBC : MvpolyPolyPrimeStruct) (h_det_le_hyp : MvpolyPolyCardStruct58) (hC : IsWittSubspaceEqPred1552)
    (witt_subspace_eq_lem_1574 : MvpolyPolyPrimeStruct50) (hKs : IsWittSubspaceEqPred1542) : Arithmetic2.E.WittSubspaceNs908 :=
  polynomial_rings_prop_lem_1504 hS hP polynomial_rings_le_lem_1622 h_step_hyp_15584 (hC h1 h2 h3 h4 h5 hBC h_det_le_hyp) witt_subspace_eq_lem_1574 hKs

theorem polynomial_rings_prop_lem_1106 (hS : CardStruct148) (hP : PolynomialRingsNs398) (polynomial_rings_le_lem_1622 : MvpolyPolyPrimeStruct26) (h_step_hyp_15584 : MvpolyPolyPrimeStruct4) (h1 : WittSubspaceHomNs) (h2 : PrimeStruct134) (hB : PrimeStruct24)
    (hW : IsWittPrimeSuppEqZeroPred) (h_step_hyp_37434 : WittMvpolyPolyStruct10) (h_step_hyp_3308 : MvpolyPolyPrimeStruct44) (hRT : IsWittSubspaceEqPred482) (hBC : MvpolyPolyPrimeStruct) (h_step_hyp_50318 : WittSubspaceNs268)
    (h5 : MvpolyPolyPrimeStruct54) (h_det_le_hyp : MvpolyPolyCardStruct58) (hC : IsWittSubspaceEqPred1552) (witt_subspace_eq_lem_1574 : MvpolyPolyPrimeStruct50) (hKs : IsWittSubspaceEqPred1542) : Arithmetic2.E.WittSubspaceNs908 :=
  polynomial_rings_prop_lem_1504 hS hP polynomial_rings_le_lem_1622 h_step_hyp_15584
    (hC h1 h2 (hRT h1 h2 hB hW h_step_hyp_37434 h_step_hyp_3308) (h_step_hyp_50318 h1 h2 hBC) h5 hBC h_det_le_hyp) witt_subspace_eq_lem_1574 hKs

end Arithmetic2.E.WittSubspaceNs908
