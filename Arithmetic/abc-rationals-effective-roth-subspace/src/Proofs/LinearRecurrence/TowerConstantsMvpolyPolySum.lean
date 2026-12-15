import Proofs.PolynomialRings.TowerConstantsMvpolyPolyAbs
import Proofs.WittSubspace.CountingFieldsBoundsSchemesCurvesEq

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878 Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188

namespace LinearRecurrenceNs70

theorem mvpoly_poly_sum_eq_lem_38 {d : ℕ} {A : Type} [CommRing A] (y : Fin d → A) (lam : Fin d → ℤ) :
    MvPolynomial.aeval y (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ a,
        (lam a : A) * y a := by
  simp [map_sum]

theorem mvpoly_poly_eq_lem_1962 {σ A : Type} [Fintype σ] [CommRing A] (e v : σ → A) (k : ℤ)
    (f : MvPolynomial σ ℤ) :
    mvpolyPolyDerivDef_50 e v (MvPolynomial.C k * f) = (k : A) * mvpolyPolyDerivDef_50 e v f := by
  unfold mvpolyPolyDerivDef_50
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.aeval_C, algebraMap_int_eq, eq_intCast]
  ring

theorem mvpoly_poly_sum_eq_lem_24 {d : ℕ} {A : Type} [CommRing A] (y v : Fin d → A) (lam : Fin d → ℤ) :
    mvpolyPolyDerivDef_50 y v (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ a, (lam a : A) * v a := by
  rw [CountingFieldsBounds.MatrixLinearNs188.WittSubspaceNs662.sum_eq_of_mvpoly_poly_lem_90]
  simp only [mvpoly_poly_eq_lem_1962, CountingFieldsBounds.MatrixLinearNs188.WittSubspaceNs662.deriv_eq_lem_134]

theorem card_sum_mem_lem_14 {ι κ A : Type} [Fintype κ] [DecidableEq κ] [CommRing A] (s : Finset ι)
    (g : ι → κ)
    (f : κ → A) : ∑ b ∈ s, f (g b) = ∑ a, (((s.filter fun b => g b = a).card : ℤ) : A) * f a := by
  rw [← Finset.sum_fiberwise s g (fun b => f (g b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun b hb => by
      rw [(Finset.mem_filter.1 hb).2], Finset.sum_const, nsmul_eq_mul]
  push_cast
  rfl

theorem sum_eq_lem_80 {d : ℕ} {A : Type} [CommRing A] (a : Fin d) (y : Fin d → A) :
    ∑ b, ((if b = a then (1 : ℤ) else 0 : ℤ) : A) * y b = y a := by
  simp

end LinearRecurrenceNs70

open LinearRecurrenceNs70 in
theorem linear_recurrence_eq_lem_564 : LinearRecurrenceNs70 := by
  intro core_arithmetic_prop_of_prime_lem_8 matrix_linear_eq_lem_930 linear_recurrence_eq_lem_92 h_step_hyp_58024 B c d n m Φ π z ξ hnB hc diff_det_eq_of_matrix_lem_6 hz hd v core_arithmetic_eq_lem_15176
  set P := minpoly ℚ (z 0) with hP
  set K := (B * B).factorial with hK
  have h_lt_hyp_1470 : 0 < B := by omega
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < K := Nat.factorial_pos _
  have hc₁ : 1 < c := lt_of_le_of_lt (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero h_ideal_norm_ideal_lt_hyp_12.ne' (pow_ne_zero _ h_lt_hyp_1470.ne'))) hc
  have hcR : (1 : ℝ) < c := by exact_mod_cast hc₁
  have hint : IsIntegral ℤ (z 0) := hz.integral
  have h_step_hyp_29306 : IsIntegral ℚ (z 0) := hint.tower_top
  obtain ⟨F, _, _, τ, matrixDef_896, hinj, hsplit⟩ := linear_recurrence_eq_lem_92 (z 0) d h_step_hyp_29306 hd
  obtain ⟨zc, deriv_card_coeff_prop_lem⟩ : ∃ zc : Fin d → ℂ, zc = fun a => τ (matrixDef_896 a) := ⟨_, rfl⟩
  have h_step_hyp_52964 : ∀ a, zc a = τ (matrixDef_896 a) := fun a => by rw [deriv_card_coeff_prop_lem]
  have h_le_hyp_7496 : P.map (algebraMap ℚ ℂ) = ∏ a, (Polynomial.X - Polynomial.C (zc a)) := by
    have h_mem_hyp_4282 : τ.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [← h_mem_hyp_4282, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, h_step_hyp_52964]
  have h_mem_hyp_2118 : ∀ a, Polynomial.aeval (zc a) P = 0 := fun a => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_le_hyp_7496]
    exact CountingFieldsBounds.MatrixLinearNs188.WittSubspaceNs662.prod_iff_lem_6 zc a
  have h_ne_zero_hyp_748 : ∀ b, ∃ a, zc a = z b := fun b => by
    apply CountingFieldsBounds.MatrixLinearNs188.WittSubspaceNs662.witt_subspace_exists_of_poly_prod_lem
    rw [← h_le_hyp_7496, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (hz.conjugate (z b)).mpr ⟨b, rfl⟩
  choose io h_le_hyp_2316 using h_ne_zero_hyp_748
  have hcz : ∀ a, ∃ b, z b = zc a := fun a => (hz.conjugate (zc a)).mp (h_mem_hyp_2118 a)
  choose matrix_linear_eq_lem_8048 h_step_hyp_15650 using hcz
  have h_inj_hyp_226 : Function.Injective zc := by rw [deriv_card_coeff_prop_lem]; exact τ.injective.comp hinj
  have hdn : d ≤ n + 1 := by
    have : Function.Injective matrix_linear_eq_lem_8048 := fun a a' h => h_inj_hyp_226 (by rw [← h_step_hyp_15650, ← h_step_hyp_15650, h])
    simpa using Fintype.card_le_of_injective matrix_linear_eq_lem_8048 this
  have h_step_hyp_38314 : d ≤ B := by omega
  have hsep : P.Separable := (minpoly.irreducible h_step_hyp_29306).separable
  obtain ⟨R, hR⟩ := matrix_linear_eq_lem_930 d P v hsep
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℂ, β = fun a => Polynomial.aeval (zc a) R := ⟨_, rfl⟩
  have h_step_hyp_40400 : polyCoeffSumDef zc β = fun i => (v i : ℂ) := by rw [hβ]; exact hR ℂ zc h_le_hyp_7496
  have h_step_hyp_3858 : coeffDef_2 zc = fun i : Fin d => ((P.coeff i : ℚ) : ℂ) := by
    funext i
    simp only [coeffDef_2]
    rw [← h_le_hyp_7496, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h_step_hyp_40436 : coeffDef_2 matrixDef_896 = fun i : Fin d => ((P.coeff i : ℚ) : F) := by
    funext i
    simp only [coeffDef_2]
    rw [← hsplit, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h_step_hyp_26708 : ∀ b, β (io b) = Polynomial.aeval (z b) R := fun b => by simp only [hβ, h_le_hyp_2316]
  set w := NormedField.toAbsoluteValue ℂ with h_step_hyp_24272
  have hw : ∀ x : ℂ, w x = ‖x‖ := fun _ => rfl
  have h_eq_hyp_1204 : ArtinGaloisNs2378 w B (1 / B) := (core_arithmetic_prop_of_prime_lem_8 B h_lt_hyp_1470).1
  set Λ : ℝ := 1 / c with h_step_hyp_40176
  have hΛ : 0 ≤ Λ := by positivity
  have h_lt_hyp_614 : Λ < 1 := by rw [h_step_hyp_40176, div_lt_one (by linarith)]; exact hcR
  have h_eq_hyp_322 : ∀ i, w (mvpolyPolyDerivDef_50 (coeffDef_2 zc) (polyCoeffSumDef zc β) (ξ i)) ≤
      Λ * w (MvPolynomial.aeval (coeffDef_2 zc) (ξ i)) := by
    intro i
    obtain ⟨h₁, -⟩ := core_arithmetic_eq_lem_15176 i
    have e₁ : mvpolyPolyDerivDef_50 (fun i : Fin d => ((P.coeff i : ℚ) : ℂ))
        (fun i : Fin d => ((v i : ℚ) : ℂ)) (ξ i) = ((mvpolyPolyDerivDef_50 (fun i : Fin d => P.coeff i) v (ξ i) :
            ℚ) : ℂ) := CountingFieldsBounds.MatrixLinearNs188.WittSubspaceNs662.witt_subspace_eq_of_mvpoly_poly_lem_176 (Rat.castHom ℂ) _ v (ξ i)
    have e₂ : MvPolynomial.aeval (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) (ξ i) =
        ((MvPolynomial.aeval (fun i : Fin d => P.coeff i) (ξ i) : ℚ) : ℂ) :=
            CountingFieldsBounds.MatrixLinearNs188.WittSubspaceNs662.schemes_curves_eq_of_mvpoly_poly_lem (Rat.castHom ℂ) _ (ξ i)
    rw [h_step_hyp_3858, h_step_hyp_40400, e₁, e₂, hw, hw, CountingFieldsBounds.MatrixLinearNs188.WittSubspaceNs662.norm_abs_eq_zero_lem,
        CountingFieldsBounds.MatrixLinearNs188.WittSubspaceNs662.norm_abs_eq_zero_lem]
    have h₂ : ((c : ℚ) : ℝ) * |((mvpolyPolyDerivDef_50 (fun i : Fin d => P.coeff i) v (ξ i) : ℚ) : ℝ)| ≤
        |((MvPolynomial.aeval (fun i : Fin d => P.coeff i) (ξ i) : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
      exact_mod_cast h₁
    rw [h_step_hyp_40176, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    push_cast at h₂
    linarith
  have h_step_hyp_26934 : ∀ a', ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) = 0 := by
    intro a'
    set S := Finset.univ.filter (fun b => π b = a') with hS
    set lam : Fin d → ℤ := fun a => ((S.filter fun b => io b = a).card : ℤ) with h_step_hyp_52304
    have val_fld_4140 : ∀ a, (lam a).natAbs ≤ n + 1 := fun a => by
      simp only [h_step_hyp_52304, Int.natAbs_natCast]
      exact ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans (by simp)
    have zmodDef_48 : MvPolynomial.aeval zc (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = 0 := by
      rw [mvpoly_poly_sum_eq_lem_38, h_step_hyp_52304, ← card_sum_mem_lem_14 S io zc]
      simp only [h_le_hyp_2316]
      exact hz.fibre a'
    have matrix_linear_ne_zero_lem_686 : mvpolyPolyDerivDef_50 zc β (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ b ∈ S, β (io b) := by
      rw [mvpoly_poly_sum_eq_lem_24, h_step_hyp_52304, ← card_sum_mem_lem_14 S io β]
    by_contra coeff_ne_zero_of_val_lem
    rw [← matrix_linear_ne_zero_lem_686] at coeff_ne_zero_of_val_lem
    have h₁ := diff_det_eq_of_matrix_lem_6.2 lam val_fld_4140 ℂ w (1 / B) Λ zc β ((B : ℂ) ^ B / mvpolyPolyDerivDef_50 zc β
      (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a)) h_eq_hyp_1204 h_inj_hyp_226 hΛ h_eq_hyp_322
      (by rw [zmodDef_48, mul_zero, map_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ coeff_ne_zero_of_val_lem, hw, norm_pow, Complex.norm_natCast, ← mul_pow, one_div,
      inv_mul_cancel₀ (by exact_mod_cast h_lt_hyp_1470.ne'), one_pow] at h₁
    linarith
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hz.ne (by simpa using congrFun h 0)
  have mvpoly_poly_submodule_exists_lem_6 : ∀ a, ‖β a‖ ≤ (B : ℝ) ^ B * ‖z‖ * Λ := by
    intro a
    have val_fld_4140 : ∀ b, (if b = a then (1 : ℤ) else 0).natAbs ≤ n + 1 := fun b => by
      split_ifs <;> simp
    have hle : w ((‖z‖ : ℂ)⁻¹ * MvPolynomial.aeval zc
        (∑ b, MvPolynomial.C ((if b = a then (1 : ℤ) else 0)) * MvPolynomial.X b)) ≤ 1 := by
      rw [mvpoly_poly_sum_eq_lem_38, sum_eq_lem_80, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, ← h_step_hyp_15650 a, inv_mul_le_iff₀ hnz, mul_one]
      exact norm_le_pi_norm z (matrix_linear_eq_lem_8048 a)
    have h₁ := diff_det_eq_of_matrix_lem_6.2 (fun b => if b = a then (1 : ℤ) else 0) val_fld_4140 ℂ w
        (1 / B) Λ zc β _ h_eq_hyp_1204 h_inj_hyp_226 hΛ h_eq_hyp_322 hle
    rw [mvpoly_poly_sum_eq_lem_24, sum_eq_lem_80, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_norm, one_div, inv_pow] at h₁
    have hc : (0 : ℝ) < (B : ℝ) ^ B := by positivity
    calc ‖β a‖ = ((B : ℝ) ^ B * ‖z‖) * (((B : ℝ) ^ B)⁻¹ * (‖z‖⁻¹ * ‖β a‖)) := by field_simp
      _ ≤ ((B : ℝ) ^ B * ‖z‖) * Λ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  obtain ⟨a₀, ha₀⟩ : ∃ a, zc a = z 0 := ⟨io 0, h_le_hyp_2316 0⟩
  have h_step_hyp_23536 : ∀ b, IsIntegral ℤ (matrixDef_896 b) := by
    intro b
    have IsConvexMeasureExistsPred82 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine ⟨minpoly ℤ (z 0), minpoly.monic hint, ?_⟩
    have h₀ : Polynomial.eval (matrixDef_896 b) (P.map (algebraMap ℚ F)) = 0 := by
      rw [hsplit]; exact CountingFieldsBounds.MatrixLinearNs188.WittSubspaceNs662.prod_iff_lem_6 matrixDef_896 b
    rw [hP, IsConvexMeasureExistsPred82, Polynomial.map_map, Polynomial.eval_map] at h₀
    rwa [show (algebraMap ℚ F).comp (algebraMap ℤ ℚ) =
        algebraMap ℤ F from RingHom.ext_int _ _] at h₀
  have h_integral_hyp_2 : ArtinGaloisNs1054.IsPrimeDvdPred28 m (τ (matrixDef_896 a₀)) := by rw [← h_step_hyp_52964, ha₀]; exact hz.radical
  have h_le_hyp_12580 : IsSumMvpolyPolyExistsPred B 1 ξ := ⟨diff_det_eq_of_matrix_lem_6.1, fun lam hl => diff_det_eq_of_matrix_lem_6.2 lam fun a =>
      (hl a).trans (by omega)⟩
  have hI := h_step_hyp_58024 B d m F Φ τ matrixDef_896 R
      (fun i : Fin d => P.coeff i) v a₀ ξ h_step_hyp_38314 h_le_hyp_12580 hinj h_step_hyp_23536 h_integral_hyp_2 h_step_hyp_40436
    (hR F matrixDef_896 hsplit) fun i => (core_arithmetic_eq_lem_15176 i).2
  have zmodDef_324 : ∀ x : ℂ, Polynomial.aeval x (Polynomial.C (K : ℚ) * R) =
      (K : ℂ) * Polynomial.aeval x R := fun x => by simp
  have h_le_hyp_2146 : IsIntegral ℤ (Polynomial.aeval (z 0) (Polynomial.C (K : ℚ) * R)) := by
    have := hI.map τ.toIntAlgHom
    rw [zmodDef_324, ← ha₀, h_step_hyp_52964]
    convert this using 1
    show _ = τ (_ * _)
    rw [map_mul, map_natCast, CountingFieldsBounds.MatrixLinearNs188.WittSubspaceNs662.abelian_heights_eq_lem_2698]
  have h_step_hyp_41646 : ArtinGaloisNs1054.IsSumEqZeroPred14 π
      fun b => Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R) := by
    intro a'
    simp only [zmodDef_324, ← Finset.mul_sum, ← h_step_hyp_26708, h_step_hyp_26934 a', mul_zero]
  have h_step_hyp_62056 : ‖fun b => Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R)‖ < ‖z‖ := by
    have h_cont_hyp_248 : (K : ℝ) * (B : ℝ) ^ B < c := by exact_mod_cast hc
    refine (pi_norm_lt_iff hnz).mpr fun b => ?_
    calc ‖Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R)‖ = (K : ℝ) * ‖β (io b)‖ := by
          rw [zmodDef_324, norm_mul, Complex.norm_natCast, h_step_hyp_26708]
      _ ≤ (K : ℝ) * ((B : ℝ) ^ B * ‖z‖ * Λ) := mul_le_mul_of_nonneg_left (mvpoly_poly_submodule_exists_lem_6 _) (by positivity)
      _ = ((K : ℝ) * (B : ℝ) ^ B / c) * ‖z‖ := by rw [h_step_hyp_40176]; ring
      _ < 1 * ‖z‖ := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr h_cont_hyp_248) hnz
      _ = ‖z‖ := one_mul _
  have h₀ := hz.least _ h_le_hyp_2146 h_step_hyp_41646 h_step_hyp_62056
  rw [zmodDef_324, mul_eq_zero] at h₀
  have hR₀ : Polynomial.aeval (z 0) R = 0 :=
    h₀.resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hdvd : minpoly ℚ (z 0) ∣ R := minpoly.dvd ℚ (z 0) hR₀
  have hβ₀ : β = 0 := by
    funext a
    simp only [hβ, Pi.zero_apply]
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (h_mem_hyp_2118 a)
  funext i
  have := congrFun h_step_hyp_40400 i
  rw [hβ₀, CountingFieldsBounds.MatrixLinearNs188.WittSubspaceNs662.witt_subspace_eq_zero_lem_94, Pi.zero_apply] at this
  exact_mod_cast this.symm

end ExplicitBounds.CountingFieldsBounds.TowerConstants
