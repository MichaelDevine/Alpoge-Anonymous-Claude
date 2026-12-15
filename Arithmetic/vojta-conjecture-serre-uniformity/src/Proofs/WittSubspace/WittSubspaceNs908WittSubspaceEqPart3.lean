import Proofs.WittSubspace.WittSubspaceNs908FinrankExp
import Proofs.PolynomialRings.WittSubspaceNs908MvpolyPolyPrime
import Proofs.MatrixLinear.AllDegreesFormFieldSubmoduleExistsPred112
import Proofs.CoreArithmetic.WittSubspaceNs908CoreArithmeticLePart3

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 IsMvpolyPolyLtPred4 mvpolyPolyLogDef_4)

theorem witt_subspace_eq_lem_564 (h : InfPlaceStruct2) : InfPlaceStruct4 :=
  fun F _ _ a u hu => h F a u hu

theorem witt_subspace_prop_lem_14 (hT : FinrankLogStruct6) (hR : InfPlaceStruct2) (hP : PolynomialRingsNs398) (hV : IsInfPlacePrimeCardNeZeroPred) (h_step_hyp_27298 : MvpolyPolyPrimeStruct20)
    (h_step_hyp_26678 : MvpolyPolyTotDegStruct16) (hK : MvpolyPolyPrimeStruct8) (hU : IsPrimeCoprimeEqPred) : IsWittSubspaceEqPred1538 := by
  intro B hA F _ _ ι κ _ _ n s k J hι hκ hn hnk hs matrix_eq_zero_lem_168 z ρ u g τ γ M hz hρ hu prop_fld_1538 h_matrix_hyp_10
  classical
  obtain ⟨-, hmono, IsSumExistsPred28, -, -⟩ := hT F
  obtain ⟨hι', hκ', -, hn', hs', h_le_hyp_916, schemes_curves_mem_lem_272⟩ :=
    Arithmetic2.E.WittSubspaceNs908.core_arithmetic_le_lem_4802 ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have h_eq_hyp_8844 : B (polynomialRingsDef_150 k) + 1 ≤ E.constantH B k := by
    unfold E.constantH polynomialRingsDef_150
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h_lt_hyp_600 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le h_eq_hyp_8844) ((IsSumExistsPred28 _).trans matrix_eq_zero_lem_168)
  have mvpoly_poly_supp_mem_lem_114 : (1 : ℝ) ≤ polynomialRingsDef_1130 k := by exact_mod_cast (show 1 ≤ polynomialRingsDef_1130 k by unfold polynomialRingsDef_1130; omega)
  have hJ' : artinGaloisDef_10 (B (polynomialRingsDef_150 k)) F ≤ polynomialRingsDef_1130 k * J :=
    ((hmono _ _ (Nat.le_of_succ_le h_eq_hyp_8844)).trans matrix_eq_zero_lem_168).trans (le_mul_of_one_le_left h_lt_hyp_600.le mvpoly_poly_supp_mem_lem_114)
  obtain ⟨h_le_hyp_8702, hτ', matrix_linear_eq_lem_8968, h_ne_zero_hyp_1564, h_step_hyp_41052⟩ := hP F ι n s k hι hn hnk hs J z u g τ γ M h_lt_hyp_600 hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) prop_fld_1538 h_matrix_hyp_10
  obtain ⟨q, hq, norm_le_lem_540, core_arithmetic_eq_lem_7230⟩ := hA F (PolynomialRingsStruct44 ι Unit s) (PolynomialRingsStruct392 κ Unit s) n s (polynomialRingsDef_150 k) (polynomialRingsDef_1130 k * J) hι' hκ' hn hn' hs' hJ'
    (mvpolyPolyDef_1218 s) (fun j => z (u j)) g (polynomialRingsDef_928 n k τ u) (polynomialRingsDef_592 k γ) (absProdDef_2 s z u M) hτ'
    (fun j hj => ⟨(matrix_linear_eq_lem_8968 j hj).1, (matrix_linear_eq_lem_8968 j hj).2.2.1, (matrix_linear_eq_lem_8968 j hj).2.2.2.1, (matrix_linear_eq_lem_8968 j hj).2.2.2.2.1, (matrix_linear_eq_lem_8968 j hj).2.2.2.2.2.1⟩)
    h_ne_zero_hyp_1564 h_step_hyp_41052
  have hDiv := witt_subspace_eq_lem_564 hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + polynomialRingsDef_1234 q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + polynomialRingsDef_1234 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ finrankExpDef F * w (z (u j) : F) := by
    intro j hj w
    have h := (matrix_linear_eq_lem_8968 j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have h_finrank_le_hyp_52 : artinGaloisDef_10 ((10 ^ 4 * k ^ 8 * (B (polynomialRingsDef_150 k) + 1)) ^ 2) F ≤ J := matrix_eq_zero_lem_168
  obtain ⟨hadm, -⟩ := hV hT F ι n s k hι hn hnk hs (B (polynomialRingsDef_150 k)) J z u τ q c h_finrank_le_hyp_52 hz
    (fun j hj => ⟨(matrix_linear_eq_lem_8968 j hj).2.1, (hu j hj).2.1⟩) hq norm_le_lem_540 hc
  have h_eq_hyp_8288 : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨h_le_hyp_8702 l, (hz l).2⟩
  obtain ⟨hrel, h_step_hyp_11994⟩ := h_step_hyp_27298 F ι κ n s k hι hκ hn hnk hs (E.constantH B k) (B (polynomialRingsDef_150 k)) J z ρ u τ q c h_lt_hyp_600 h_eq_hyp_8844 h_eq_hyp_8288 hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, h_step_hyp_14332⟩ := core_arithmetic_eq_lem_7230 (absAbsDef_16 n k q J z u c) (mvpolyPolyDef_1270 n k q J τ z u)
    (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) ρ u) hadm hrel h_step_hyp_11994
  obtain ⟨artin_galois_le_lem_2710, h_eq_hyp_3954⟩ := hU p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p := fun l => (↑artin_galois_le_lem_2710⁻¹ : WittSubspaceNs46 p) ^ mvpolyPolyDef_1270 n k q J τ z u l * σ (absAbsDef_16 n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : WittSubspaceNs46 p) ^ mvpolyPolyDef_1270 n k q J τ z u l * z' l = σ (absAbsDef_16 n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← h_eq_hyp_3954, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have mvpoly_poly_coeff_eq_lem_106 := h_step_hyp_26678 F ι κ n s k τ ρ u (WittSubspaceNs46 p) σ h_eq_hyp_8288 (fun i => (hρ i).1.1)
  have hK2 : IsMvpolyPolyPropPred136 p n s (polynomialRingsDef_150 k) z' (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u)
      (mvpolyPolyDef_1218 s) g (polynomialRingsDef_928 n k τ u) (polynomialRingsDef_592 k γ) := by
    have e : (fun i => MvPolynomial.map σ (relativeLogHeight (s := s) n k τ (suppMvpolyPolyDef n k τ ρ) ρ u i)) =
        relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext mvpoly_poly_coeff_eq_lem_106.1
    rw [← e]
    exact h_step_hyp_14332 z' hz'
  have hmt : ((q : ℕ) : WittSubspaceNs46 p) ^ mvpolyPolyLogDef_4 n k q J * z' coreArithmeticDef_1746 = 1 := (hz' coreArithmeticDef_1746).trans (map_one σ)
  have h_mvpoly_poly_eq_hyp_2 := hK ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i)) (suppMvpolyPolyDef n k τ ρ) h_eq_hyp_8288
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (matrix_linear_eq_lem_8968 j hj).2.2.2.2.2.2⟩) mvpoly_poly_coeff_eq_lem_106.2 _ z' hmt hK2
  have matrix_linear_exists_lem_288 : (fun l => (((q : ℕ) : WittSubspaceNs46 p) ^ mvpolyPolyLogDef_4 n k q J) ^ ackermannBound n k τ l * z' (Sum.inl l)) = fun l => σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [matrix_linear_exists_lem_288] at h_mvpoly_poly_eq_hyp_2
  refine ⟨p, hp, σ, ?_, h_le_hyp_916.trans hkp, h_mvpoly_poly_eq_hyp_2⟩
  have e : σ (absProdDef_2 s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [absProdDef_2, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
