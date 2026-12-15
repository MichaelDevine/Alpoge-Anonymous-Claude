module
public import Proofs.PolynomialRings.PolynomialRingsNs14ArtinGalois40

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.PolynomialRingsNs14
open MvPolynomial Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open Fintype (card)

namespace PolynomialRingsNs706

theorem polynomial_rings_le_lem_1326 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem polynomial_rings_prop_lem_218 {ι : Type} {N N' m m' : ℕ} {J : ℝ} {y : ι → ℚ} (hN : N ≤ N') (hm : m ≤ m')
    (h : IsMvpolyPolyNeZeroPred36 N' m J y) : IsMvpolyPolyNeZeroPred36 N m' J y := by
  intro H hH hs
  refine h H hH ⟨hs.1.trans hN, fun b => ?_⟩
  have h0 : 0 ≤ Arithmetic2.artinGaloisDef (H.coeff b) := Real.log_nonneg (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) h0).trans (hs.2 b)

theorem log_le_of_exp_lem_2 {P X Y : ℕ} {J : ℝ} (hP : 0 < P) (hX : 2 ≤ X)
    (matrix_eq_zero_lem_168 : 4 * (P : ℝ) * Real.log X ≤ J) (hY : Y ≤ max X ⌈Real.exp (J / ((2 * P : ℕ) : ℝ))⌉₊) :
    (P : ℝ) * Real.log Y ≤ J := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hX2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_eq_hyp_7576 : 0 ≤ (P : ℝ) * Real.log X := mul_nonneg hP'.le (polynomial_rings_mem_of_mvpoly_poly_lem_170.le.trans hX2)
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  rcases Nat.eq_zero_or_pos Y with rfl | h_mem_hyp_2608
  · simpa using h_lt_hyp_1466
  have h_step_hyp_59806 : (0 : ℝ) < Y := by exact_mod_cast h_mem_hyp_2608
  rcases le_max_iff.1 hY with h | h
  · have h1 : Real.log Y ≤ Real.log X := Real.log_le_log h_step_hyp_59806 (by exact_mod_cast h)
    nlinarith [mul_le_mul_of_nonneg_left h1 hP'.le]
  · set t := J / ((2 * P : ℕ) : ℝ) with ht
    have matrix_linear_exists_lem_1318 : 0 ≤ t := div_nonneg h_lt_hyp_1466 (by positivity)
    have hE : (Y : ℝ) ≤ 2 * Real.exp t := by
      have h1 : (Y : ℝ) ≤ ⌈Real.exp t⌉₊ := by exact_mod_cast h
      have h2 := Nat.ceil_lt_add_one (Real.exp_pos t).le
      have h3 : 1 ≤ Real.exp t := Real.one_le_exp matrix_linear_exists_lem_1318
      linarith
    have diff_on_diff_exists_lem_8 : Real.log Y ≤ Real.log 2 + t := by
      calc Real.log Y ≤ Real.log (2 * Real.exp t) := Real.log_le_log h_step_hyp_59806 hE
        _ = Real.log 2 + t := by rw [Real.log_mul (by norm_num) (Real.exp_pos t).ne', Real.log_exp]
    have h_step_hyp_29500 : (P : ℝ) * t = J / 2 := by
      rw [ht]; push_cast; field_simp
    nlinarith [mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hP'.le, mul_le_mul_of_nonneg_left hX2 hP'.le]

theorem polynomial_rings_prop_lem_752 {σ τ : Type} [Fintype τ] (X L : ℕ) (p : σ → ℚ) (ω : τ → ℚ) :
    System X L p ω Finset.univ :=
  ⟨0, fun _ => ⟨by simp, by simp [mvpolyPolySuppDef_48]⟩,
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v core_arithmetic_eq_lem_15176 _ => funext fun l => core_arithmetic_eq_lem_15176 l (Finset.mem_univ l)⟩⟩

theorem matrix_linear_eq_lem_192 (h_step_hyp_55878 : CoreArithmeticNs24) (primeDef_116 : CoreArithmeticNs2638) (h_step_hyp_56674 : IsLogLePred86) {s : ℕ} {τ : Type} [Fintype τ]
    [DecidableEq τ] {a X L A m : ℕ} {J : ℝ} {p : Fin s → ℚ} {ω : τ → ℚ} (hs : s + card τ ≤ a)
    (hA : sumDef_256 a 3 ≤ A) (h_lt_hyp_154 : a ≤ L) (hL : 0 < L) (hX : 2 ≤ X)
    (matrix_eq_zero_lem_168 : ((m + 2) ^ size (A ^ (2 * card τ + 2) * L) : ℕ) * Real.log X ≤ J)
    (hp : IsMvpolyPolyNeZeroPred36 (size (A ^ (2 * card τ + 2) * L)) m J p) {i Y : ℕ} {U : Finset τ}
    (hU : U.card + i ≤ card τ) (hXY : X ≤ Y)
    (hY : Y ≤ max X ⌈Real.exp (J / ((2 * (artin_galois_eq_lem_56 a A L m (card τ) i + 2) ^
      size (A * (artinGaloisDef_40 a A L i + sumDef_256 a 1)) : ℕ) : ℝ))⌉₊)
    (h_step_hyp_20072 : System Y (artinGaloisDef_40 a A L i) p ω U) :
    (∃ (U : Finset τ) (X' L' m' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' + sumDef_256 a 1 ≤ A ^ (2 * card τ + 1) * L ∧
      System X' L' p ω U ∧ ((m' + 2) ^ size (A * (L' + sumDef_256 a 1)) : ℕ) * Real.log X' ≤ J ∧
      IsMvpolyPolyNeZeroPred36 (size (A * (L' + sumDef_256 a 1))) m' J (Sum.elim p (ω ∘ Subtype.val : U → ℚ))) ∨
    ∃ (U' : Finset τ) (Y' : ℕ), U'.card + (i + 1) ≤ card τ ∧ X ≤ Y' ∧
      Y' ≤ max X ⌈Real.exp (J / ((2 * (artin_galois_eq_lem_56 a A L m (card τ) (i + 1) + 2) ^
        size (A * (artinGaloisDef_40 a A L (i + 1) + sumDef_256 a 1)) : ℕ) : ℝ))⌉₊ ∧
      System Y' (artinGaloisDef_40 a A L (i + 1)) p ω U' := by
  have hi : i ≤ card τ := by omega
  have h_tendsto_hyp_12 : 0 < sumDef_256 a 3 := by unfold sumDef_256; positivity
  have hA1 : 0 < A := by omega
  obtain ⟨hr0, h_le_hyp_10594, h_step_hyp_51420, hrec⟩ := h_step_hyp_56674 a A L m (card τ) X J hA hL hX (by omega) matrix_eq_zero_lem_168 i hi
  obtain ⟨h_eq_hyp_4546, -, hli⟩ := primeDef_116 a A L i hA hL
  have h_diff_on_diff_hyp_36 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) h_diff_on_diff_hyp_36) matrix_eq_zero_lem_168
  have deriv_coeff_nat_deg_le_lem_6 : A ^ (2 * i + 1) * L ≤ A ^ (2 * card τ + 1) * L :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA1 (by omega))
  have hℓ : A * (artinGaloisDef_40 a A L i + sumDef_256 a 1) ≤ A ^ (2 * card τ + 2) * L :=
    calc A * (artinGaloisDef_40 a A L i + sumDef_256 a 1) ≤ A * (A ^ (2 * card τ + 1) * L) :=
          Nat.mul_le_mul_left _ (hli.trans deriv_coeff_nat_deg_le_lem_6)
      _ = A ^ (2 * card τ + 2) * L := by ring
  have h_le_hyp_12384 : artinGaloisDef_40 a A L i + sumDef_256 a 1 ≤ A * (artinGaloisDef_40 a A L i + sumDef_256 a 1) := Nat.le_mul_of_pos_left _ hA1
  by_cases hno : IsMvpolyPolyNeZeroPred36 (size (A * (artinGaloisDef_40 a A L i + sumDef_256 a 1))) (artin_galois_eq_lem_56 a A L m (card τ) i) J
      (Sum.elim p (ω ∘ Subtype.val : U → ℚ))
  · refine Or.inl ⟨U, Y, artinGaloisDef_40 a A L i, artin_galois_eq_lem_56 a A L m (card τ) i, hXY, h_eq_hyp_4546, hli.trans deriv_coeff_nat_deg_le_lem_6, h_step_hyp_20072, ?_, hno⟩
    have hP : 0 < (artin_galois_eq_lem_56 a A L m (card τ) i + 2) ^ size (A * (artinGaloisDef_40 a A L i + sumDef_256 a 1)) := by positivity
    exact PolynomialRingsNs706.log_le_of_exp_lem_2 hP hX h_step_hyp_51420 hY
  rcases h_step_hyp_55878 s τ a Y (artinGaloisDef_40 a A L i) (A * (artinGaloisDef_40 a A L i + sumDef_256 a 1)) (artin_galois_eq_lem_56 a A L m (card τ) i) J p ω U hs
      (by omega) (by omega) hr0 (hX.trans hXY) h_step_hyp_20072 hno with hd | ⟨j, hj, h_step_hyp_39478⟩
  · exact absurd (PolynomialRingsNs706.polynomial_rings_prop_lem_218 (PolynomialRingsNs706.polynomial_rings_le_lem_1326 hℓ) h_le_hyp_10594 hp) hd
  have hcard := Finset.card_erase_of_mem hj
  have hpos := Finset.card_pos.2 ⟨j, hj⟩
  have hr := hrec (by omega)
  set P := (artin_galois_eq_lem_56 a A L m (card τ) i + 2) ^ size (A * (artinGaloisDef_40 a A L i + sumDef_256 a 1)) with h_step_hyp_50862
  set Q := (artin_galois_eq_lem_56 a A L m (card τ) (i + 1) + 2) ^ size (A * (artinGaloisDef_40 a A L (i + 1) + sumDef_256 a 1)) with h_step_hyp_55996
  have hQP : 2 * Q ≤ 2 * P := by
    have : artin_galois_eq_lem_56 a A L m (card τ) i + 2 ≤ P :=
      Nat.le_self_pow (by unfold size; positivity) _
    omega
  have hQ : 0 < 2 * Q := by positivity
  have hmono : ⌈Real.exp (J / ((2 * P : ℕ) : ℝ))⌉₊ ≤ ⌈Real.exp (J / ((2 * Q : ℕ) : ℝ))⌉₊ :=
    Nat.ceil_mono (Real.exp_le_exp.2 (div_le_div_of_nonneg_left h_lt_hyp_1466 (by exact_mod_cast hQ)
      (by exact_mod_cast hQP)))
  refine Or.inr ⟨U.erase j, max Y ⌈Real.exp (J / (artin_galois_eq_lem_56 a A L m (card τ) i : ℝ))⌉₊, by omega,
    le_max_of_le_left hXY, ?_, h_step_hyp_39478⟩
  rw [hr]
  exact max_le (hY.trans (max_le_max le_rfl hmono)) (le_max_right _ _)

end PolynomialRingsNs706

theorem exp_card_exists_lem : PolynomialRingsNs706 := by
  intro h_step_hyp_55878 primeDef_116 h_step_hyp_56674 s τ _ _ a X L A m J p ω hs hA h_lt_hyp_154 hL hX matrix_eq_zero_lem_168 hp
  by_contra coeff_ne_zero_of_val_lem
  have key : ∀ i, ∃ (U : Finset τ) (Y : ℕ), U.card + i ≤ card τ ∧ X ≤ Y ∧
      Y ≤ max X ⌈Real.exp (J / ((2 * (artin_galois_eq_lem_56 a A L m (card τ) i + 2) ^
        size (A * (artinGaloisDef_40 a A L i + sumDef_256 a 1)) : ℕ) : ℝ))⌉₊ ∧ System Y (artinGaloisDef_40 a A L i) p ω U := by
    intro i
    induction i with
    | zero => exact ⟨Finset.univ, X, by simp, le_rfl, le_max_left _ _, PolynomialRingsNs706.polynomial_rings_prop_lem_752 X L p ω⟩
    | succ i ih =>
      obtain ⟨U, Y, hU, hXY, hY, h_step_hyp_20072⟩ := ih
      exact (PolynomialRingsNs706.matrix_linear_eq_lem_192 h_step_hyp_55878 primeDef_116 h_step_hyp_56674 hs hA h_lt_hyp_154 hL hX matrix_eq_zero_lem_168 hp hU hXY hY h_step_hyp_20072).resolve_left coeff_ne_zero_of_val_lem
  obtain ⟨U, Y, hU, -⟩ := key (card τ + 1)
  omega

end Arithmetic2.V.SharpForm.PolynomialRingsNs14
