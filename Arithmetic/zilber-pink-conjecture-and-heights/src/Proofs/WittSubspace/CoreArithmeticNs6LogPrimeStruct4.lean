import Proofs.CoreArithmetic.WittSubspaceNs908PolynomialRingsEq
import Proofs.PolynomialRings.CoreArithmeticNs6PolynomialRings530
import Proofs.PolynomialRings.TowerConstantsCardLe770

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs6
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 IsMvpolyPolyLtPred4 mvpolyPolyLogDef_4)
open Arithmetic2.E.WittSubspaceNs908 (polynomialRingsDef_600)
open Module WittSubspaceNs908
variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open CoreArithmeticNs3384 in
theorem LogPrimeStruct4 : ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  artinGaloisDef_40 e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (polynomialRingsDef_1130 k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (polynomialRingsDef_150 k : ℝ) * (Q' + 1) * Real.log q ≤ polynomialRingsDef_1130 k * J ∧ Real.log q ≤ polynomialRingsDef_600 k * J ∧
    Q' * Real.log q ≤ polynomialRingsDef_1130 k * J ∧ Q' * Real.log (3 + finrankExpDef F) ≤ polynomialRingsDef_1130 k * J := by
  intro F _ _ k Q' q J hk matrix_eq_zero_lem_168 hq h_le_hyp_12064
  obtain ⟨h_le_hyp_4022, -, hB, hBc, -⟩ := polynomial_rings_le_of_finrank_log_lem e₀ F
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_2760 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ schemes_curves_mem_lem_272
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have h_step_hyp_42998 : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have polynomial_rings_lt_lem_106 : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have h_eq_hyp_1068 : a ^ 2 ≤ J := h_step_hyp_42998 ▸ (hB _).trans matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : 0 < J := by nlinarith
  have mvpoly_poly_supp_mem_lem_114 : ((polynomialRingsDef_1130 k : ℕ) : ℝ) = 4 * k := by simp [polynomialRingsDef_1130]
  have h_le_hyp_1824 : ((polynomialRingsDef_150 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [polynomialRingsDef_150]
  have h_step_hyp_7792 : (polynomialRingsDef_1130 k : ℝ) * J = 4 * k * J := by rw [mvpoly_poly_supp_mem_lem_114]
  have h_le_hyp_6646 : J ≤ (polynomialRingsDef_1130 k : ℝ) * J := by rw [h_step_hyp_7792]; nlinarith
  have h_eq_hyp_2772 : 4 * a ^ 2 ≤ (polynomialRingsDef_1130 k : ℝ) * J := by rw [h_step_hyp_7792]; nlinarith
  have polynomial_rings_eq_lem_774 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have h_eq_hyp_1326 := log_le_of_prime_lem_2 a ((polynomialRingsDef_1130 k : ℝ) * J) q (by nlinarith) h_eq_hyp_2772 hq h_le_hyp_12064
  have h_eq_hyp_4450 : (polynomialRingsDef_150 k : ℝ) * (Q' + 1) = a / 10 := by rw [h_le_hyp_1824, ha]; ring
  refine ⟨h_lt_hyp_1466, polynomial_rings_eq_lem_774, by rw [h_eq_hyp_4450]; exact h_eq_hyp_1326, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle polynomial_rings_eq_lem_774.le
        _ ≤ (polynomialRingsDef_1130 k : ℝ) * J := h_eq_hyp_1326
        _ = 4 * k * J := h_step_hyp_7792
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [polynomialRingsDef_600, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle polynomial_rings_eq_lem_774.le
      _ ≤ (polynomialRingsDef_1130 k : ℝ) * J := h_eq_hyp_1326
  · have hr := finrank_log_le_lem_18 F h_le_hyp_4022
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 he
    rw [h_step_hyp_42998, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have mvpoly_poly_tot_deg_le_lem_206 : 1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F ≤
        (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by nlinarith
    have h_step_hyp_51052 : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F := by linarith
    calc (Q' : ℝ) * Real.log (3 + finrankExpDef F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F)) :=
          mul_le_mul_of_nonneg_left hr h_ne_zero_hyp_604
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) :=
          mul_le_mul h_step_hyp_51052 mvpoly_poly_tot_deg_le_lem_206 hS (by positivity)
      _ ≤ artinGaloisDef_40 e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := matrix_eq_zero_lem_168
      _ ≤ (polynomialRingsDef_1130 k : ℝ) * J := h_le_hyp_6646

omit he in
private theorem witt_subspace_le_lem {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (matrix_eq_zero_lem_168 : 0 < J)
    (h : logHeightFinrankDef_2 x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ logHeightFinrankDef_2 x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 matrix_eq_zero_lem_168
  linarith

theorem InfPlacePrimeCardStruct : ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    artinGaloisDef_40 e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (polynomialRingsDef_1130 k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + polynomialRingsDef_1234 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ finrankExpDef F * w (z (u j) : F)) →
  (∀ l : PolynomialRingsStruct44 ι Unit s, mvpolyPolyDef_1270 n k q J τ z u l * Real.log q ≤ polynomialRingsDef_928 n k τ u l * (polynomialRingsDef_1130 k * J) ∧
    Q' * (logHeightFinrankDef_2 (absAbsDef_16 n k q J z u c l) - mvpolyPolyDef_1270 n k q J τ z u l * Real.log q) ≤ polynomialRingsDef_1130 k * J) ∧
  (polynomialRingsDef_150 k : ℝ) * (Q' + 1) * Real.log q ≤ polynomialRingsDef_1130 k * J := by
  intro F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c matrix_eq_zero_lem_168 hz h_step_hyp_48842 hq norm_le_lem_540 hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h_lt_hyp_1466, -, h_eq_hyp_322, h_le_hyp_15252, hQq, h_eq_hyp_6570⟩ := LogPrimeStruct4 he F k Q' q J hk matrix_eq_zero_lem_168 hq norm_le_lem_540
  have hz' : ∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, witt_subspace_le_lem h_lt_hyp_1466 (hz l).1, (hz l).2⟩
  have h_eq_hyp_4800 := core_arithmetic_le_lem_4952 F ι n s k hn hnk Q' J z u τ q c h_lt_hyp_1466 hq h_le_hyp_15252 hz'
  have h_eq_hyp_1992 := witt_subspace_le_lem_976 finrank_lt_lem_84 F ι n s k hn hnk Q' J z u τ q c h_lt_hyp_1466 hq h_le_hyp_15252 hQq hz' (fun j => (h_step_hyp_48842 j j.2).1)
  have h_eq_hyp_5260 := polynomial_rings_eq_lem_912 finrank_lt_lem_84 F ι n s k hn hnk Q' J z u τ q c h_lt_hyp_1466 hq h_le_hyp_15252 hQq h_eq_hyp_6570 hz' (fun j => h_step_hyp_48842 j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, h_eq_hyp_322⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact h_eq_hyp_4800.1 l
  · exact h_eq_hyp_4800.2
  · fin_cases a
    · exact h_eq_hyp_1992 j 0 (Or.inl rfl)
    · exact h_eq_hyp_1992 j 1 (Or.inr rfl)
    · exact h_eq_hyp_5260 j 2 (Or.inl rfl)
    · exact h_eq_hyp_5260 j 3 (Or.inr rfl)

theorem witt_subspace_eq_lem_1464 (hR : InfPlaceStruct2) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hA : IsPolynomialRingsPropPred16 (fun F _ _ ι κ _ _ => IsMvpolyPolyLogExistsPred4 F ι κ) e₀ n (6 * a ^ 2) B) :
    IsPolynomialRingsPropPred16 (fun F _ _ ι κ _ _ => IsNormLePred18 F ι κ) e₀ n a (E.constantH B) := by
  intro F _ _ ι κ _ _ s k J h_le_hyp_6602 h_step_hyp_23748 hsa hak matrix_eq_zero_lem_168 z ρ u g τ γ M hz hρ hu prop_fld_1538 h_matrix_hyp_10
  have hι := h_le_hyp_6602.trans hak
  have hκ := h_step_hyp_23748.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  obtain ⟨hι', hκ', -, -, hs', h_le_hyp_10006⟩ := TowerConstants.card_le_lem_770 (φ := Unit) h_le_hyp_6602 h_step_hyp_23748 (by simp only [Fintype.card_unit]; omega) hn hna hsa hak
  classical
  obtain ⟨-, hmono, IsSumExistsPred28, -, -⟩ := polynomial_rings_le_of_finrank_log_lem e₀ F
  obtain ⟨-, -, -, -, -, h_le_hyp_916, schemes_curves_mem_lem_272⟩ :=
    Arithmetic2.E.WittSubspaceNs908.core_arithmetic_le_lem_4802 ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have h_eq_hyp_8844 : B (polynomialRingsDef_150 k) + 1 ≤ E.constantH B k := by
    unfold E.constantH polynomialRingsDef_150
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h_lt_hyp_600 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le h_eq_hyp_8844) ((IsSumExistsPred28 _).trans matrix_eq_zero_lem_168)
  have mvpoly_poly_supp_mem_lem_114 : (1 : ℝ) ≤ polynomialRingsDef_1130 k := by exact_mod_cast (show 1 ≤ polynomialRingsDef_1130 k by unfold polynomialRingsDef_1130; omega)
  have hJ' : artinGaloisDef_40 e₀ (B (polynomialRingsDef_150 k)) F ≤ polynomialRingsDef_1130 k * J :=
    ((hmono _ _ (Nat.le_of_succ_le h_eq_hyp_8844)).trans matrix_eq_zero_lem_168).trans (le_mul_of_one_le_left h_lt_hyp_600.le mvpoly_poly_supp_mem_lem_114)
  obtain ⟨h_le_hyp_8702, hτ', matrix_linear_eq_lem_8968, h_ne_zero_hyp_1564, h_step_hyp_41052⟩ := core_arithmetic_eq_lem_17460 F ι n s k hι hn hnk hs J z u g τ γ M h_lt_hyp_600 hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) prop_fld_1538 h_matrix_hyp_10
  obtain ⟨q, hq, norm_le_lem_540, core_arithmetic_eq_lem_7230⟩ := hA F (PolynomialRingsStruct44 ι Unit s) (PolynomialRingsStruct392 κ Unit s) s (polynomialRingsDef_150 k) (polynomialRingsDef_1130 k * J) hι' hκ' hs' h_le_hyp_10006 hJ'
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
  have h_finrank_le_hyp_52 : artinGaloisDef_40 e₀ ((10 ^ 4 * k ^ 8 * (B (polynomialRingsDef_150 k) + 1)) ^ 2) F ≤ J := matrix_eq_zero_lem_168
  obtain ⟨hadm, -⟩ := InfPlacePrimeCardStruct he F ι n s k hι hn hnk hs (B (polynomialRingsDef_150 k)) J z u τ q c h_finrank_le_hyp_52 hz
    (fun j hj => ⟨(matrix_linear_eq_lem_8968 j hj).2.1, (hu j hj).2.1⟩) hq norm_le_lem_540 hc
  have h_eq_hyp_8288 : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨h_le_hyp_8702 l, (hz l).2⟩
  obtain ⟨hrel, h_step_hyp_11994⟩ := core_arithmetic_eq_lem_21646 F ι κ n s k hι hκ hn hnk hs (E.constantH B k) (B (polynomialRingsDef_150 k)) J z ρ u τ q c h_lt_hyp_600 h_eq_hyp_8844 h_eq_hyp_8288 hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, h_step_hyp_14332⟩ := core_arithmetic_eq_lem_7230 (absAbsDef_16 n k q J z u c) (mvpolyPolyDef_1270 n k q J τ z u)
    (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) ρ u) hadm hrel h_step_hyp_11994
  obtain ⟨artin_galois_le_lem_2710, h_eq_hyp_3954⟩ := witt_prime_coeff_eq_lem_2 p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p := fun l => (↑artin_galois_le_lem_2710⁻¹ : WittSubspaceNs46 p) ^ mvpolyPolyDef_1270 n k q J τ z u l * σ (absAbsDef_16 n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : WittSubspaceNs46 p) ^ mvpolyPolyDef_1270 n k q J τ z u l * z' l = σ (absAbsDef_16 n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← h_eq_hyp_3954, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have mvpoly_poly_coeff_eq_lem_106 := core_arithmetic_eq_lem_2988 F ι κ n s k τ ρ u (WittSubspaceNs46 p) σ h_eq_hyp_8288 (fun i => (hρ i).1.1)
  have hK2 : IsMvpolyPolyPropPred136 p n s (polynomialRingsDef_150 k) z' (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u)
      (mvpolyPolyDef_1218 s) g (polynomialRingsDef_928 n k τ u) (polynomialRingsDef_592 k γ) := by
    have e : (fun i => MvPolynomial.map σ (relativeLogHeight (s := s) n k τ (suppMvpolyPolyDef n k τ ρ) ρ u i)) =
        relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext mvpoly_poly_coeff_eq_lem_106.1
    rw [← e]
    exact h_step_hyp_14332 z' hz'
  have hmt : ((q : ℕ) : WittSubspaceNs46 p) ^ mvpolyPolyLogDef_4 n k q J * z' coreArithmeticDef_1746 = 1 := (hz' coreArithmeticDef_1746).trans (map_one σ)
  have h_mvpoly_poly_eq_hyp_2 := polynomial_rings_eq_lem_6306 ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i)) (suppMvpolyPolyDef n k τ ρ) h_eq_hyp_8288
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

end Arithmetic2.AllDegreesForm.CoreArithmeticNs6
