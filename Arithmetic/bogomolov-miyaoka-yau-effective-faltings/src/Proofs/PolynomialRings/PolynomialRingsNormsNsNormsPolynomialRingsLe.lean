import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3098CoreArithmeticLe
import Proofs.PolynomialRings.PolynomialRingsNs2196CoeffEqZero
import Proofs.MatrixLinear.BaseChangeMatrixLinear54

noncomputable section

open MvPolynomial Arithmetic2.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.PolynomialRingsNormsNs
open PolynomialRingsNs50
open HahnSeries (single)

variable {g : ℕ}

section Norms

variable {A : Type} [CommRing A]

private theorem polynomial_rings_le_lem_532 (k m : ℕ) : ex^[k] (ex^[m] g) = ex^[k + m] g :=
  (Function.iterate_add_apply ex k m g).symm

private theorem polynomial_rings_le_lem_1198 {k k' : ℕ} (h : k ≤ k') : ex^[k] g ≤ ex^[k'] g :=
  CoreArithmeticNs3098.mono_le_lem_126 g h

private theorem abs_le_lem_1504 {k : ℕ} (hk : 2 ≤ k) : 4 * g + 2 ≤ ex^[k] g ∧ (4 * g + 2) ^ 2 ≤ ex^[k] g ∧
    6 ≤ ex^[k] g := by
  have h_dvd_hyp_98 := CoreArithmeticNs3098.abs_le_lem_1806 g hk
  have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h2 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 ≤ (4 * g + 2) ^ 2 := by nlinarith
  omega

private theorem polynomial_rings_le_lem_1518 {c x : ℕ} (hc : c ≤ x + 2) : c * x ≤ ex x := by
  unfold ex
  calc c * x ≤ (x + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hc (by omega)
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem abs_le_lem_386 (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (k : ℕ) : ν (k : A) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    calc ν ((k : A) + 1) ≤ ν (k : A) + ν 1 := map_add_le_add ν _ _
      _ ≤ k + 1 := by linarith

private theorem polynomial_rings_lt_lem_82 {C : CoreArithmeticNs2430 A g} (hC : C.CoreArithmeticModelNs) {a : ℕ} (ha : a < g) :
    Nat.nth (· ∉ C.card_le_of_prime_lem_16) a < 2 * g := by
  apply Nat.nth_lt_of_lt_count
  rw [Nat.count_eq_card_filter_range]
  have hsub : C.card_le_of_prime_lem_16 ⊆ Finset.range (2 * g) := fun i hi => Finset.mem_range.2 (hC.range i hi).2
  have hf : (Finset.range (2 * g)).filter (· ∉ C.card_le_of_prime_lem_16) = Finset.range (2 * g) \ C.card_le_of_prime_lem_16 := by
    ext i; simp
  rw [hf, Finset.card_sdiff_of_subset hsub, Finset.card_range, hC.card]
  omega

private theorem polynomial_rings_le_lem_138 (val_fld_5762 : IsLogExpLePred10) (val_fld_5050 : PolynomialRingsStruct398) (ν : RingSeminorm A) (hν : ν 1 ≤ 1)
    (hg : 0 < g) {C : CoreArithmeticNs2430 A g} {t : A} (ht : (small g : A) * t = 1) (h_le_hyp_4662 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, AbelianHeightsNs314 ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : IsCoeffEqZeroPred6 1 Φ) (h_step_hyp_26326 : Φ (C.polynomial_rings_eq_lem_74 b) = single (-(2 * g : ℕ) : ℤ) 1) :
    ∀ j ≤ 4 * g + 1, AbelianHeightsNs314 ν (ex^[100 * g + 47] g) (Φ (C.f j)) := by
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := val_fld_5762 A ν hν
  obtain ⟨s, hs⟩ : ∃ s, s = ex^[100 * g + 40] g := ⟨_, rfl⟩
  have h_lt_hyp_2168 : 6 ≤ s := hs ▸ (abs_le_lem_1504 (by omega)).2.2
  have h_le_hyp_6688 : 4 * g + 2 ≤ s := hs ▸ (abs_le_lem_1504 (by omega)).1
  have hmono : ∀ y : A⸨X⸩, ∀ k k' : ℕ, AbelianHeightsNs314 ν k y → k ≤ k' → AbelianHeightsNs314 ν k' y := fun y k k' h hk =>
    (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 k y h).1 k' hk
  have hf' : ∀ j ≤ 4 * g + 1, AbelianHeightsNs314 ν s (C.f j) := fun j hj =>
    hmono _ _ _ (hf j) (by rw [hs]; exact polynomial_rings_le_lem_1198 (k := 20 * (g + j + 1)) (k' := 100 * g + 40) (by omega))
  have two_le : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ 2 ^ k := fun k hk => by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have h_abs_hyp_36 : ∀ h ∈ (Finset.univ : Finset (Fin (2 * g))), AbelianHeightsNs314 ν (2 * s) (b h • C.f h) := fun h _ =>
    (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 s _ (hf' h (by omega))).2.2.2.1 _ ((hb h).trans (two_le s (by omega)))
  have hsum := witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.1 (Fin (2 * g)) Finset.univ (fun h => b h • C.f h) (2 * s)
    (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (show 2 * g ≤ s by omega).trans ((Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))))
    h_abs_hyp_36
  have matrix_eq_lem_224 : AbelianHeightsNs314 ν (ex^[100 * g + 41] g) (C.polynomial_rings_eq_lem_74 b) := by
    have h2 := witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.1 (Fin 2) Finset.univ ![C.f (2 * g), ∑ h, b h • C.f h] (2 * (2 * s))
      (by simp; exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (fun i _ => by
        fin_cases i
        · exact hmono _ _ _ (hf' (2 * g) (by omega)) (by omega)
        · exact hsum)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    refine hmono _ _ _ h2 ?_
    rw [Function.iterate_succ_apply', ← hs]
    calc 2 * (2 * (2 * s)) = 8 * s := by ring
      _ ≤ ex s := polynomial_rings_le_lem_1518 (by omega)
  have hdvd : 2 * g ∣ small g := by
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : small g = ((4 * g + 2) ^ 4).factorial := rfl
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560]
    exact Nat.dvd_factorial (by omega) ((show 2 * g ≤ 4 * g + 2 by omega).trans (Nat.le_self_pow (by norm_num) _))
  obtain ⟨k, hk⟩ : ∃ k, k = small g / (2 * g) := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_17526 : ((2 * g : ℕ) : A) * ((k : A) * t) = 1 := by
    rw [← mul_assoc, ← Nat.cast_mul, hk, Nat.mul_div_cancel' hdvd, ht]
  have det_eq_lem_132 := abs_le_lem_1504 (g := g) (k := 100 * g + 41) (by omega)
  have h_le_hyp_12066 : ν ((k : A) * t) ≤ 2 ^ ex^[100 * g + 41] g := by
    have h_step_hyp_47216 := CoreArithmeticNs3098.core_arithmetic_le_lem_4204 g (k := 2) le_rfl
    have hkle : k ≤ small g := hk ▸ Nat.div_le_self _ _
    calc ν ((k : A) * t) ≤ ν (k : A) * ν t := map_mul_le_mul ν _ _
      _ ≤ (k : ℝ) * 2 := mul_le_mul (abs_le_lem_386 ν hν k) h_le_hyp_4662 (apply_nonneg ν t) (by positivity)
      _ ≤ (2 ^ ex^[2] g : ℕ) := by
        have : k * 2 ≤ 2 ^ ex^[2] g := by omega
        exact_mod_cast this
      _ ≤ 2 ^ ex^[100 * g + 41] g := by
        push_cast
        exact pow_le_pow_right₀ (by norm_num) (polynomial_rings_le_lem_1198 (by omega))
  intro j hj
  have polynomial_rings_eq_lem_5442 : s ≤ ex^[100 * g + 41] g := by
    rw [hs]; exact polynomial_rings_le_lem_1198 (k := 100 * g + 40) (k' := 100 * g + 41) (by omega)
  have hz : AbelianHeightsNs314 ν (ex^[100 * g + 41] g) (C.f j) := hmono _ _ _ (hf' j hj) polynomial_rings_eq_lem_5442
  have := val_fld_5050 A ν (2 * g) (ex^[100 * g + 41] g) ((k : A) * t) (C.polynomial_rings_eq_lem_74 b) (C.f j) Φ (by omega) (by omega)
    core_arithmetic_eq_lem_17526 hν h_le_hyp_12066 hΦ h_step_hyp_26326 matrix_eq_lem_224 hz
  rwa [polynomial_rings_le_lem_532, show 6 + (100 * g + 41) = 100 * g + 47 by ring] at this

theorem polynomial_rings_prop_lem_972 (val_fld_5762 : IsLogExpLePred10) (val_fld_5050 : PolynomialRingsStruct398)
    (val_fld_4088 : PolynomialRingsStruct420) (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (hg : 0 < g) {C C' : CoreArithmeticNs2430 A g}
    (hC : C.CoreArithmeticModelNs) (hC' : C'.CoreArithmeticModelNs) {t : A} (ht : (small g : A) * t = 1) (h_le_hyp_4662 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, AbelianHeightsNs314 ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : IsCoeffEqZeroPred6 1 Φ) (h_step_hyp_26326 : Φ (C.polynomial_rings_eq_lem_74 b) = single (-(2 * g : ℕ) : ℤ) 1)
    (hiso : C.MatrixLinearNs62 C' 1 Φ) {w : A} (hw : C.mvpolyPolyMatrixDef_90 Φ C'.card_le_of_prime_lem_16 * w = 1) (h_le_hyp_6246 : ν w ≤ 2) :
    ν C'.matrix_linear_eq_lem_128 ≤ 2 ^ ex^[109 * g + 68] g ∧
      ∀ j ≤ 4 * g + 1, ∀ n ≤ ((4 * g + 2) ^ 2 : ℤ), ν ((C'.f j).coeff n) ≤ 2 ^ ex^[109 * g + 68] g := by
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := val_fld_5762 A ν hν
  have h_coeff_eq_hyp_20 := polynomial_rings_le_lem_138 val_fld_5762 val_fld_5050 ν hν hg ht h_le_hyp_4662 b hb hf hΦ h_step_hyp_26326
  have hs := abs_le_lem_1504 (g := g) (k := 100 * g + 47) (by omega)
  have h_le_hyp_10844 : ν w ≤ 2 ^ ex^[100 * g + 47] g :=
    h_le_hyp_6246.trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ ex^[100 * g + 47] g))
  obtain ⟨h_step_hyp_41464, h_step_hyp_5298⟩ := val_fld_4088 A ν g (ex^[100 * g + 47] g) w C C' Φ hν (by omega) hC hC' hiso hw h_le_hyp_10844 h_coeff_eq_hyp_20
  rw [polynomial_rings_le_lem_532] at h_step_hyp_41464 h_step_hyp_5298
  refine ⟨h_step_hyp_5298.trans (pow_le_pow_right₀ (by norm_num) (polynomial_rings_le_lem_1198 (by omega))), fun j hj n hn => ?_⟩
  have h_step_hyp_24042 := abs_le_lem_1504 (g := g) (k := 9 * (g + 1) + (100 * g + 47)) (by omega)
  have hn' : n ≤ ((ex^[9 * (g + 1) + (100 * g + 47)] g : ℕ) : ℤ) :=
    hn.trans (by exact_mod_cast h_step_hyp_24042.2.1)
  have := (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 _ _ (h_step_hyp_41464 j hj)).2.2.2.2.2 n hn'
  refine this.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [← Function.iterate_succ_apply' ex]
  exact polynomial_rings_le_lem_1198 (by omega)

theorem polynomial_rings_le_lem_1312 (val_fld_5762 : IsLogExpLePred10) (val_fld_5050 : PolynomialRingsStruct398)
    (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (hg : 0 < g) {C : CoreArithmeticNs2430 A g}
    (hC : C.CoreArithmeticModelNs) {t : A} (ht : (small g : A) * t = 1) (h_le_hyp_4662 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, AbelianHeightsNs314 ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : IsCoeffEqZeroPred6 1 Φ) (h_step_hyp_26326 : Φ (C.polynomial_rings_eq_lem_74 b) = single (-(2 * g : ℕ) : ℤ) 1)
    (S : Finset ℕ) : ν (C.mvpolyPolyMatrixDef_90 Φ S) ≤ 2 ^ ex^[109 * g + 68] g := by
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := val_fld_5762 A ν hν
  have h_coeff_eq_hyp_20 := polynomial_rings_le_lem_138 val_fld_5762 val_fld_5050 ν hν hg ht h_le_hyp_4662 b hb hf hΦ h_step_hyp_26326
  have hs := abs_le_lem_1504 (g := g) (k := 100 * g + 48) (by omega)
  have hentry : ∀ a c : Fin g, ν ((Φ (C.f (Nat.nth (· ∉ C.card_le_of_prime_lem_16) a))).coeff (-(Nat.nth (· ∉ S) c : ℤ))) ≤
      2 ^ ex^[100 * g + 48] g := by
    intro a c
    have hlt := polynomial_rings_lt_lem_82 hC a.2
    have := (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 (ex^[100 * g + 47] g) _ (h_coeff_eq_hyp_20 (Nat.nth (· ∉ C.card_le_of_prime_lem_16) a) (by omega))).2.2.2.2.2 (-(Nat.nth (· ∉ S) c : ℤ))
      (by omega)
    rwa [← Function.iterate_succ_apply' ex] at this
  have diff_det_eq_of_matrix_lem_6 := (witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2 (Fin g) _ (ex^[100 * g + 48] g) (by rw [Fintype.card_fin]; omega) hentry).1
  unfold CoreArithmeticNs2430.mvpolyPolyMatrixDef_90
  refine diff_det_eq_of_matrix_lem_6.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [← Function.iterate_succ_apply' ex]
  exact polynomial_rings_le_lem_1198 (by omega)

end Norms

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.PolynomialRingsNormsNs
