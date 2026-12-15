import Proofs.WittSubspace.CoreArithmeticNs138Matrix532Part2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
open Polynomial NumberField IsDedekindDomain PolynomialRingsNs1930.AbelianHeightsNs338

namespace WittSubspaceNs618

theorem sum_eq_lem_660 {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) :
    polynomialRingsDef_630 t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * polynomialRingsDef_630 t (v b) f := by
  simp only [polynomialRingsDef_630, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem padic_norm_le_of_padic_val_prime_lem {q : ℕ} [Fact q.Prime] {r : ℚ} (h : 0 ≤ padicValRat q r) :
    padicNorm q r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero hr]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_le) (by omega)

theorem mvpoly_poly_le_of_matrix_prime_lem_2 {F ι : Type} [Field F] [NumberField F] {d s e : ℕ} {x₀ : F}
    {v : Matrix (Fin s) (Fin d) ℚ} {x : ι → ℚ} {V : Matrix (Fin s) ι ℚ} {q : ℕ} [Fact q.Prime]
    {C : Matrix (Fin s) (Fin s) ℚ} (hG : IsMatrixPropPred12 d s e x₀ v x V) (a : Fin s)
    (hC : IsIdealNormIdealMatrixExistsPred q x ((C * V) a)) :
    ∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      padicNorm q (polynomialRingsDef_630 (WittSubspaceNs940.coeffDef_90 d x₀) ((((q : ℚ) • C) * v) a) f) ≤ 1 := by
  intro f hf
  have artin_galois_le_lem_3434 : (((q : ℚ) • C) * v) a = fun l' => ∑ b, ((q : ℚ) * C a b) * v b l' := by
    funext l'
    simp [Matrix.mul_apply, Matrix.smul_apply]
  rw [artin_galois_le_lem_3434, sum_eq_lem_660]
  by_cases h0 : MvPolynomial.eval (WittSubspaceNs940.coeffDef_90 d x₀) f = 0
  · simp [polynomialRingsDef_630, h0]
  obtain ⟨l, -, hV⟩ := hG.2.2.2.2.2 f hf h0
  obtain ⟨c, hc, hl⟩ := hC
  have key : ∑ b, (q : ℚ) * C a b * polynomialRingsDef_630 (WittSubspaceNs940.coeffDef_90 d x₀) (v b) f =
      q * ((C * V) a l / x l - c * padicValRat q (x l)) + (q * c) * padicValRat q (x l) := by
    simp only [← hV, Matrix.mul_apply, Finset.sum_div]
    rw [mul_sub, Finset.mul_sum]
    ring_nf
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [key]
  refine padicNorm.nonarchimedean.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
  · have h1 := (padicNorm.padicNorm_p_lt_one_of_prime (p := q)).le
    have h2 := padic_norm_le_of_padic_val_prime_lem (hl l)
    nlinarith [padicNorm.nonneg (p := q) ((C * V) a l / x l - c * padicValRat q (x l))]
  · have h1 := padic_norm_le_of_padic_val_prime_lem hc
    have h2 := padicNorm.of_int (p := q) (padicValRat q (x l))
    nlinarith [padicNorm.nonneg (p := q) (q * c)]

theorem witt_subspace_eq_of_prime_spectrum_lem_4 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) {y z : L}
    (hy : y ≠ 0)
    (hz : z ≠ 0) : WittSubspaceNs940.wittSubspaceDef_478 w q (y * z) = WittSubspaceNs940.wittSubspaceDef_478 w q y +
        WittSubspaceNs940.wittSubspaceDef_478 w q z := by
  unfold WittSubspaceNs940.wittSubspaceDef_478 WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  push_cast
  ring

theorem abelian_heights_ne_zero_lem_384 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ}
    (hw : WittSubspaceNs940.LiesOver2 w q) :
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) ≠ 0 := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  have coeff_ne_zero_of_val_lem : w.valuation L (q : L) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have h := (WithZero.log_lt_log coeff_ne_zero_of_val_lem one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6
  omega

theorem witt_subspace_eq_of_prime_spectrum_lem_18 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ}
    (hw : WittSubspaceNs940.LiesOver2 w q) (s : ℕ) :
    WittSubspaceNs940.wittSubspaceDef_478 w q ((q : L) ^ s) = s := by
  have h : (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (abelian_heights_ne_zero_lem_384 hw)
  have hp : WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w ((q : L) ^ s) = s * WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) := by
    unfold WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6
    rw [map_pow, WithZero.log_pow]
    ring
  unfold WittSubspaceNs940.wittSubspaceDef_478
  rw [hp]
  push_cast
  field_simp

end WittSubspaceNs618

open WittSubspaceNs618 in
theorem prime_eq_lem_6 : WittSubspaceNs618 := by
  intro _ h_le_hyp_6800 h_step_hyp_36616 prop_fld_2140 F L ι _ _ _ _ d s e x₀ v x V ψ w q C hG hw prop_fld_1538 hC h_step_hyp_7594
  have : Fact q.Prime := ⟨hw.1⟩
  set K : ℝ := d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))
  set C' : Matrix (Fin s) (Fin s) ℚ := (q : ℚ) • C with hC'
  set N := matrixDef_532 x₀ ψ (C' * v) with hN
  obtain ⟨hd, hx0, hx1, -, h_step_hyp_44144, -⟩ := id hG
  have hq : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hD0 : (matrixDef_532 x₀ ψ (C * v)).det ≠ 0 := by
    rw [h_le_hyp_6800]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) prop_fld_1538
  have diff_det_eq_of_matrix_lem_6 : N.det = (q : L) ^ s * (matrixDef_532 x₀ ψ (C * v)).det := by
    rw [hN, h_le_hyp_6800, h_le_hyp_6800, hC', Matrix.det_smul, Fintype.card_fin]
    push_cast
    ring
  have hentry : ∀ a a', N a a' ≠ 0 →
      WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 w q) (ψ a' x₀) - K - 0 ≤
          WittSubspaceNs940.wittSubspaceDef_478 w q (N a a') := by
    intro a a' coeff_ne_zero_of_val_lem
    have h_step_hyp_49996 : AbelianHeightsNs338.MatrixLinearNs108 x₀ ((C' * v) a) ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by simp [hN, matrixDef_532, h0])
    have artin_galois_le_lem_3434 : (C' * v) a = fun l => ∑ b, C' a b * v b l := by
      funext l
      simp [Matrix.mul_apply]
    obtain ⟨γ, hγ⟩ := h_step_hyp_44144 (C' a)
    rw [← artin_galois_le_lem_3434] at hγ
    have hb := (h_step_hyp_36616 F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ h_step_hyp_49996
      (mvpoly_poly_le_of_matrix_prime_lem_2 hG a (h_step_hyp_7594 a))).1
    simpa [hN, matrixDef_532] using hb
  have h_eq_hyp_1326 := prop_fld_2140 L w q s N
      (fun a' => WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 w q) (ψ a' x₀) - K)
          (fun _ _ => 0) hw
    (fun _ _ => le_refl 0) hentry (by rw [diff_det_eq_of_matrix_lem_6]; exact mul_ne_zero (pow_ne_zero _ hq) hD0)
  rw [diff_det_eq_of_matrix_lem_6, witt_subspace_eq_of_prime_spectrum_lem_4 w q (pow_ne_zero _ hq) hD0, WittSubspaceNs618.witt_subspace_eq_of_prime_spectrum_lem_18 hw] at h_eq_hyp_1326
  simp only [Finset.sum_const_zero, sub_zero, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_eq_hyp_1326
  linarith

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
