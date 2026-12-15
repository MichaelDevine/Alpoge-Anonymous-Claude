import Proofs.LinearRecurrence.MatrixLinearNs188Coeff2
import Proofs.CoreArithmetic.CoreArithmeticNs3170WittSubspaceLe

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878
namespace MatrixLinearNs188
open Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188
open Arithmetic2.V.EffectiveForm

namespace WittSubspaceNs662

theorem schemes_curves_eq_of_mvpoly_poly_lem {σ A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (e : σ → A)
    (f : MvPolynomial σ ℤ) : MvPolynomial.aeval (φ ∘ e) f = φ (MvPolynomial.aeval e f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem witt_subspace_eq_of_mvpoly_poly_lem_176 {σ A A' : Type} [Fintype σ] [CommRing A] [CommRing A']
    (φ : A →+* A') (e v : σ → A)
    (f : MvPolynomial σ ℤ) : mvpolyPolyDerivDef_50 (φ ∘ e) (φ ∘ v) f = φ (mvpolyPolyDerivDef_50 e v f) := by
  simp only [mvpolyPolyDerivDef_50, map_sum, map_mul, schemes_curves_eq_of_mvpoly_poly_lem, Function.comp_apply]

theorem deriv_eq_lem_134 {σ A : Type} [Fintype σ] [DecidableEq σ] [CommRing A] (e v : σ → A) (j : σ) :
    mvpolyPolyDerivDef_50 e v (MvPolynomial.X j) = v j := by
  unfold mvpolyPolyDerivDef_50
  rw [Finset.sum_eq_single j]
  · simp [MvPolynomial.pderiv_X]
  · intro i _ hi
    simp [MvPolynomial.pderiv_X, Pi.single_apply, Ne.symm hi]
  · simp

theorem sum_eq_of_mvpoly_poly_lem_90 {σ ι A : Type} [Fintype σ] [CommRing A] (e v : σ → A) (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : mvpolyPolyDerivDef_50 e v (∑ i ∈ s, f i) = ∑ i ∈ s, mvpolyPolyDerivDef_50 e v (f i) := by
  simp only [mvpolyPolyDerivDef_50, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem witt_subspace_prop_of_mvpoly_poly_lem_114 {σ : Type} [Fintype σ] {M M' : ℕ} {e v : σ → ℚ} {f : MvPolynomial σ ℤ}
    (h : IsPadicNormPrimeMvpolyLePred M e v f) (hM : M' ∣ M) : IsPadicNormPrimeMvpolyLePred M' e v f := by
  intro q hq
  have h₁ := h q hq
  have hn : 0 ≤ padicNorm q (MvPolynomial.aeval e f) := padicNorm.nonneg _
  have hq₁ : (1 : ℚ) ≤ q := by exact_mod_cast hq.one_lt.le
  by_cases hc : q ∣ M' ∨ padicNorm q (MvPolynomial.aeval e f) = 1
  · have hc' : q ∣ M ∨ padicNorm q (MvPolynomial.aeval e f) = 1 := hc.imp_left fun h' => h'.trans hM
    rw [if_pos hc]
    rwa [if_pos hc'] at h₁
  · rw [if_neg hc]
    split_ifs at h₁ <;> (try simp only [Nat.cast_one, mul_one] at h₁) <;> nlinarith

theorem abs_le_lem_1012 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    G (g + 2) ≤ G' g ∧ (G (g + 2)).factorial * G (g + 2) ^ G (g + 2) < G' g := by
  have h := hG.1
  have h₁ : G (g + 2) ≤ G^[2] g := h.abelian_heights_le_lem_2 (i := 1) (show g + 2 ≤ G^[1] g from h.witt_subspace_le_lem_236 g)
  have h₂ : (G (g + 2)).factorial * G (g + 2) ^ G (g + 2) ≤ G^[4] g :=
    h.tensor_liouville_le_lem_8 (h.core_arithmetic_le_lem_62 h₁) (h.artin_galois_le_of_nat_deg_lem h₁ h₁)
  have h₃ : G^[4] g < G^[4 + 1] g := by
    have := h.core_arithmetic_le_lem_36 (G^[4] g)
    rwa [← Function.iterate_succ_apply' G 4 g] at this
  have h₄ := hG.le (Nat.succ_le_of_lt h₃) (by norm_num)
  exact ⟨hG.le h₁ (by norm_num), by omega⟩

theorem witt_subspace_exists_of_poly_prod_lem {d : ℕ} {K : Type} [Field K] (c : Fin d → K) (x : K)
    (h : (∏ a, (Polynomial.X - Polynomial.C (c a))).eval x = 0) : ∃ a, c a = x := by
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨a, -, ha⟩ := h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at ha
  exact ⟨a, ha.symm⟩

theorem prod_iff_lem_6 {d : ℕ} {K : Type} [Field K] (c : Fin d → K) (a : Fin d) :
    (∏ b, (Polynomial.X - Polynomial.C (c b))).eval (c a) = 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)

theorem abelian_heights_eq_lem_2698 {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (τ : K →+* L) (x : K)
    (R : Polynomial ℚ) : τ (Polynomial.aeval x R) = Polynomial.aeval (τ x) R := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

theorem norm_abs_eq_zero_lem (q : ℚ) : ‖(q : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem witt_subspace_eq_zero_lem_94 {d : ℕ} {A : Type} [CommRing A] (z : Fin d → A) : MatrixLinearNs188.polyCoeffSumDef z 0 = 0 := by
  funext i
  simp [MatrixLinearNs188.polyCoeffSumDef]

end WittSubspaceNs662

open WittSubspaceNs662 in
theorem witt_subspace_eq_lem_1546 : MatrixLinearNs188.WittSubspaceNs662 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 core_arithmetic_prop_of_prime_lem_8 matrix_linear_eq_lem_930 linear_recurrence_eq_lem_92 G G' hG h_step_hyp_17026 h_step_hyp_58024 g n m π z hn hz
  set P := minpoly ℚ (z 0) with hP
  set d := P.natDegree with hd
  intro v core_arithmetic_eq_lem_15176
  set B := G (g + 2) with hB
  obtain ⟨h_eq_hyp_8844, h_lt_hyp_64⟩ := abs_le_lem_1012 hG g
  have h_lt_hyp_1470 : 0 < B := lt_of_lt_of_le (by omega) (hG.1.witt_subspace_le_lem_236 (g + 2))
  have h_lt_hyp_192 : (1 : ℝ) < G' g := by
    have : 1 < G' g := lt_of_lt_of_le (by have := hG.1.witt_subspace_le_lem_236 (g + 2); omega) h_eq_hyp_8844
    exact_mod_cast this
  have hint : IsIntegral ℤ (z 0) := hz.integral
  have h_step_hyp_29306 : IsIntegral ℚ (z 0) := hint.tower_top
  obtain ⟨F, _, _, τ, matrixDef_896, hinj, hsplit⟩ := linear_recurrence_eq_lem_92 (z 0) d h_step_hyp_29306 rfl
  obtain ⟨zc, deriv_card_coeff_prop_lem⟩ : ∃ zc : Fin d → ℂ, zc = fun a => τ (matrixDef_896 a) := ⟨_, rfl⟩
  have h_step_hyp_52964 : ∀ a, zc a = τ (matrixDef_896 a) := fun a => by rw [deriv_card_coeff_prop_lem]
  have h_le_hyp_7496 : P.map (algebraMap ℚ ℂ) = ∏ a, (Polynomial.X - Polynomial.C (zc a)) := by
    have h_mem_hyp_4282 : τ.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [← h_mem_hyp_4282, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, h_step_hyp_52964]
  have h_mem_hyp_2118 : ∀ a, Polynomial.aeval (zc a) P = 0 := fun a => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_le_hyp_7496]
    exact prod_iff_lem_6 zc a
  have h_ne_zero_hyp_748 : ∀ b, ∃ a, zc a = z b := fun b => by
    apply witt_subspace_exists_of_poly_prod_lem
    rw [← h_le_hyp_7496, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (hz.conjugate (z b)).mpr ⟨b, rfl⟩
  choose io h_le_hyp_2316 using h_ne_zero_hyp_748
  have hcz : ∀ a, ∃ b, z b = zc a := fun a => (hz.conjugate (zc a)).mp (h_mem_hyp_2118 a)
  choose matrix_linear_eq_lem_8048 h_step_hyp_15650 using hcz
  have h_inj_hyp_226 : Function.Injective zc := by rw [deriv_card_coeff_prop_lem]; exact τ.injective.comp hinj
  have hdn : d ≤ n + 1 := by
    have : Function.Injective matrix_linear_eq_lem_8048 := fun a a' h => h_inj_hyp_226 (by rw [← h_step_hyp_15650, ← h_step_hyp_15650, h])
    simpa using Fintype.card_le_of_injective matrix_linear_eq_lem_8048 this
  have matrix_linear_eq_lem_5466 : d ≤ g + 2 := by omega
  have hsep : P.Separable := (minpoly.irreducible h_step_hyp_29306).separable
  obtain ⟨R, hR⟩ := matrix_linear_eq_lem_930 d P v hsep
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℂ, β = fun a => Polynomial.aeval (zc a) R := ⟨_, rfl⟩
  have h_step_hyp_40400 : MatrixLinearNs188.polyCoeffSumDef zc β = fun i => (v i : ℂ) := by rw [hβ]; exact hR ℂ zc h_le_hyp_7496
  have h_step_hyp_3858 : MatrixLinearNs188.coeffDef_2 zc = fun i : Fin d => ((P.coeff i : ℚ) : ℂ) := by
    funext i
    simp only [MatrixLinearNs188.coeffDef_2]
    rw [← h_le_hyp_7496, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h_step_hyp_40436 : MatrixLinearNs188.coeffDef_2 matrixDef_896 = fun i : Fin d => ((P.coeff i : ℚ) : F) := by
    funext i
    simp only [MatrixLinearNs188.coeffDef_2]
    rw [← hsplit, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h_step_hyp_26708 : ∀ b, β (io b) = Polynomial.aeval (z b) R := fun b => by simp only [hβ, h_le_hyp_2316]
  set w := NormedField.toAbsoluteValue ℂ with h_step_hyp_24272
  have hw : ∀ x : ℂ, w x = ‖x‖ := fun _ => rfl
  have h_eq_hyp_1204 : MatrixLinearNs188.ArtinGaloisNs2378 w B (1 / B) := (core_arithmetic_prop_of_prime_lem_8 B h_lt_hyp_1470).1
  set Λ : ℝ := 1 / G' g with h_step_hyp_40176
  have hΛ : 0 ≤ Λ := by positivity
  have h_lt_hyp_614 : Λ < 1 := by rw [h_step_hyp_40176, div_lt_one (by linarith)]; exact h_lt_hyp_192
  have h_eq_hyp_322 : ∀ f, Bounded2 B f →
      w (mvpolyPolyDerivDef_50 (MatrixLinearNs188.coeffDef_2 zc) (MatrixLinearNs188.polyCoeffSumDef zc β) f) ≤ Λ * w
          (MvPolynomial.aeval (MatrixLinearNs188.coeffDef_2 zc) f) := by
    intro f hf
    have hf' : Bounded2 (G' g) f := (witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin d) B (G' g) f 0).1 h_eq_hyp_8844 hf
    obtain ⟨h₁, -⟩ := core_arithmetic_eq_lem_15176 f hf'
    have e₁ : mvpolyPolyDerivDef_50 (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) (fun i : Fin d => ((v i : ℚ) : ℂ)) f =
        ((mvpolyPolyDerivDef_50 (fun i : Fin d => P.coeff i) v f : ℚ) : ℂ) := witt_subspace_eq_of_mvpoly_poly_lem_176 (Rat.castHom ℂ) _ v f
    have e₂ : MvPolynomial.aeval (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) f =
        ((MvPolynomial.aeval (fun i : Fin d => P.coeff i) f : ℚ) : ℂ) :=
            schemes_curves_eq_of_mvpoly_poly_lem (Rat.castHom ℂ) _ f
    rw [h_step_hyp_3858, h_step_hyp_40400, e₁, e₂, hw, hw, norm_abs_eq_zero_lem, norm_abs_eq_zero_lem]
    have h₂ : ((G' g : ℚ) : ℝ) * |((mvpolyPolyDerivDef_50 (fun i : Fin d => P.coeff i) v f : ℚ) : ℝ)| ≤
        |((MvPolynomial.aeval (fun i : Fin d => P.coeff i) f : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
      exact_mod_cast h₁
    rw [h_step_hyp_40176, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    push_cast at h₂
    linarith
  have h_step_hyp_26934 : ∀ a', ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) = 0 := by
    intro a'
    have hs : (Finset.univ.filter (fun b => π b = a')).card ≤ n + 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hx₁ := ((witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin (n + 1)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.univ.filter (fun b => π b = a')) (fun b => MvPolynomial.X (io b))
      (fun b _ => (witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin (n + 1)) 1 1 0 0).2.2.1 (io b))).1
    have hx : Bounded2 (g + 2) (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X
        (R := ℤ) (io b)) :=
      (witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin d) _ _ _ 0).1 (by omega) hx₁
    have zmodDef_48 : MvPolynomial.aeval zc
        (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X (R := ℤ) (io b)) = 0 := by
      simp only [map_sum, MvPolynomial.aeval_X, h_le_hyp_2316]
      exact hz.fibre a'
    have matrix_linear_ne_zero_lem_686 : mvpolyPolyDerivDef_50 zc β (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X
        (R := ℤ) (io b)) =
        ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) := by
      simp only [sum_eq_of_mvpoly_poly_lem_90, deriv_eq_lem_134]
    by_contra coeff_ne_zero_of_val_lem
    rw [← matrix_linear_ne_zero_lem_686] at coeff_ne_zero_of_val_lem
    have h₁ := h_step_hyp_17026 (g + 2) d ℂ w (1 / B) Λ zc β _ ((B : ℂ) ^ B / mvpolyPolyDerivDef_50 zc β
      (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X (R := ℤ) (io b))) matrix_linear_eq_lem_5466 hx
          h_eq_hyp_1204 h_inj_hyp_226 hΛ h_eq_hyp_322
      (by rw [zmodDef_48, mul_zero, map_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ coeff_ne_zero_of_val_lem, hw, norm_pow, Complex.norm_natCast, ← mul_pow, one_div,
      inv_mul_cancel₀ (by exact_mod_cast h_lt_hyp_1470.ne'), one_pow] at h₁
    linarith
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hz.ne (by simpa using congrFun h 0)
  have mvpoly_poly_submodule_exists_lem_6 : ∀ a, ‖β a‖ ≤ (B : ℝ) ^ B * ‖z‖ * Λ := by
    intro a
    have hX : Bounded2 (g + 2) (MvPolynomial.X a : MvPolynomial (Fin d) ℤ) :=
      (witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin d) 1 (g + 2) (MvPolynomial.X a) 0).1 (by omega)
          ((witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin d) 1 1 0 0).2.2.1 a)
    have hle : w ((‖z‖ : ℂ)⁻¹ * MvPolynomial.aeval zc (MvPolynomial.X (R := ℤ) a)) ≤ 1 := by
      rw [MvPolynomial.aeval_X, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_norm, ← h_step_hyp_15650 a,
        inv_mul_le_iff₀ hnz, mul_one]
      exact norm_le_pi_norm z (matrix_linear_eq_lem_8048 a)
    have h₁ := h_step_hyp_17026 (g + 2) d ℂ w (1 / B) Λ zc β _ _ matrix_linear_eq_lem_5466 hX h_eq_hyp_1204 h_inj_hyp_226 hΛ h_eq_hyp_322 hle
    rw [deriv_eq_lem_134, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, one_div,
        inv_pow] at h₁
    have hc : (0 : ℝ) < (B : ℝ) ^ B := by positivity
    calc ‖β a‖ = ((B : ℝ) ^ B * ‖z‖) * (((B : ℝ) ^ B)⁻¹ * (‖z‖⁻¹ * ‖β a‖)) := by field_simp
      _ ≤ ((B : ℝ) ^ B * ‖z‖) * Λ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  obtain ⟨a₀, ha₀⟩ : ∃ a, zc a = z 0 := ⟨io 0, h_le_hyp_2316 0⟩
  have h_step_hyp_23536 : ∀ b, IsIntegral ℤ (matrixDef_896 b) := by
    intro b
    have IsConvexMeasureExistsPred82 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine ⟨minpoly ℤ (z 0), minpoly.monic hint, ?_⟩
    have h₀ : Polynomial.eval (matrixDef_896 b) (P.map (algebraMap ℚ F)) = 0 := by
      rw [hsplit]; exact prod_iff_lem_6 matrixDef_896 b
    rw [hP, IsConvexMeasureExistsPred82, Polynomial.map_map, Polynomial.eval_map] at h₀
    rwa [show (algebraMap ℚ F).comp
        (algebraMap ℤ ℚ) = algebraMap ℤ F from RingHom.ext_int _ _] at h₀
  have h_integral_hyp_2 : ArtinGaloisNs1054.IsPrimeDvdPred28 m (τ (matrixDef_896 a₀)) := by rw [← h_step_hyp_52964, ha₀]; exact hz.radical
  have h_step_hyp_10612 : ∀ f, Bounded2 B f → IsPadicNormPrimeMvpolyLePred (m * B.factorial)
      (fun i : Fin d => P.coeff i) v f := fun f hf =>
    witt_subspace_prop_of_mvpoly_poly_lem_114 (core_arithmetic_eq_lem_15176 f ((witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin d) _ _ f 0).1 h_eq_hyp_8844 hf)).2
      (mul_dvd_mul_left m (Nat.factorial_dvd_factorial h_eq_hyp_8844))
  have hI := h_step_hyp_58024 (g + 2) d m F τ matrixDef_896 R
      (fun i : Fin d => P.coeff i) v a₀ matrix_linear_eq_lem_5466 hinj h_step_hyp_23536 h_integral_hyp_2 h_step_hyp_40436
    (hR F matrixDef_896 hsplit) h_step_hyp_10612
  have zmodDef_324 : ∀ x : ℂ, Polynomial.aeval x (Polynomial.C (B.factorial : ℚ) * R) =
      (B.factorial : ℂ) * Polynomial.aeval x R := fun x => by simp
  have h_le_hyp_2146 : IsIntegral ℤ (Polynomial.aeval (z 0) (Polynomial.C (B.factorial : ℚ) * R)) := by
    have := hI.map τ.toIntAlgHom
    rw [zmodDef_324, ← ha₀, h_step_hyp_52964]
    convert this using 1
    show _ = τ (_ * _)
    rw [map_mul, map_natCast, abelian_heights_eq_lem_2698]
  have h_step_hyp_41646 : ArtinGaloisNs1054.IsSumEqZeroPred14 π fun b => Polynomial.aeval (z b)
      (Polynomial.C (B.factorial : ℚ) * R) := by
    intro a'
    simp only [zmodDef_324, ← Finset.mul_sum, ← h_step_hyp_26708, h_step_hyp_26934 a', mul_zero]
  have h_step_hyp_62056 : ‖fun b => Polynomial.aeval (z b) (Polynomial.C (B.factorial : ℚ) * R)‖ < ‖z‖ := by
    have h_cont_hyp_248 : (B.factorial : ℝ) * (B : ℝ) ^ B < G' g := by exact_mod_cast h_lt_hyp_64
    refine (pi_norm_lt_iff hnz).mpr fun b => ?_
    calc ‖Polynomial.aeval (z b) (Polynomial.C (B.factorial : ℚ) * R)‖ =
          (B.factorial : ℝ) * ‖β (io b)‖ := by
          rw [zmodDef_324, norm_mul, Complex.norm_natCast, h_step_hyp_26708]
      _ ≤ (B.factorial : ℝ) * ((B : ℝ) ^ B * ‖z‖ * Λ) :=
          mul_le_mul_of_nonneg_left (mvpoly_poly_submodule_exists_lem_6 _) (by positivity)
      _ = ((B.factorial : ℝ) * (B : ℝ) ^ B / G' g) * ‖z‖ := by rw [h_step_hyp_40176]; ring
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
  rw [hβ₀, witt_subspace_eq_zero_lem_94, Pi.zero_apply] at this
  exact_mod_cast this.symm

end ExplicitBounds.CountingFieldsBounds.MatrixLinearNs188
