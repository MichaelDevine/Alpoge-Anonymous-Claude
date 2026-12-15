import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2
import Proofs.PolynomialRings.PolynomialRingsNs1388AbsLe178
import Proofs.CoreArithmetic.CoreArithmeticNs3098CoreArithmeticLe
import Proofs.PolynomialRings.PolynomialRingsBoundedNsBoundedSuppCoeffMem
import Proofs.PolynomialRings.PolynomialRingsNs230MvpolyPolyEq
import Proofs.PolynomialRings.PolynomialRingsNs2196CoeffEqZero
import Proofs.MatrixLinear.BaseChangeMatrixLinear54

noncomputable section

open MvPolynomial Arithmetic2.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
open Genus Genus.PolynomialRingsNs50 Genus.CoreArithmeticNs46
open HahnSeries (single)

variable {g : ℕ}

section Maps

variable {A A' : Type} [CommRing A] [CommRing A']

private theorem polynomial_rings_eq_lem_6636 (C : CoreArithmeticNs2430 A g) (ρ : A →+* A') {a : ℕ} (b : Fin a → A) :
    (C.map ρ).polynomial_rings_eq_lem_74 (ρ ∘ b) = (C.polynomial_rings_eq_lem_74 b).map ρ := by
  ext n
  simp [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, CoreArithmeticNs2430.map, HahnSeries.coeff_sum, HahnSeries.coeff_smul, map_sum]

private theorem combinatorics_graph_mem_lem_160 (core_arithmetic_eq_lem_24118 : WittSubspaceNs56) (ρ : A →+* A') {a : ℕ} (ha : 0 < a) (hu : IsUnit (a : A))
    {y : A⸨X⸩} (hy : CoreArithmeticEchelonNs2 a y) {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : IsCoeffEqZeroPred6 1 Φ)
    (h_step_hyp_26326 : Φ y = single (-(a : ℤ)) 1) {Ψ : A'⸨X⸩ ≃ₐ[A'] A'⸨X⸩} (hΨ : IsCoeffEqZeroPred6 1 Ψ)
    (h_step_hyp_7876 : Ψ (y.map ρ) = single (-(a : ℤ)) 1) : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ := by
  obtain ⟨Φ', h_step_hyp_48670, hcomm⟩ := (((core_arithmetic_eq_lem_24118.val_fld_4804 A).2 1).2 Φ hΦ).2.2.1 A' ρ
  rw [map_one] at h_step_hyp_48670
  have h_step_hyp_18768 : CoreArithmeticEchelonNs2 a (y.map ρ) :=
    ⟨by simp [HahnSeries.map_coeff, hy.1], fun n hn => by simp [HahnSeries.map_coeff, hy.2 n hn]⟩
  have hu' : IsUnit (a : A') := by simpa using hu.map ρ
  have h1 : Φ' (y.map ρ) = single (-(a : ℤ)) 1 := by
    rw [hcomm, h_step_hyp_26326, BaseChange.deriv_coeff_lt_lem_10, map_one]
  have := (core_arithmetic_eq_lem_24118.root A' a (y.map ρ) ha hu' h_step_hyp_18768).unique ⟨hΨ, h_step_hyp_7876⟩ ⟨h_step_hyp_48670, h1⟩
  intro z
  rw [this, hcomm]

private theorem matrix_linear_dvd_lem_58 (hg : 0 < g) {t : A} (ht : (small g : A) * t = 1) :
    IsUnit ((2 * g : ℕ) : A) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (4 * g + 2))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < 2 * g) hle
  have hu : IsUnit ((small g : ℕ) : A) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  rw [small, hk, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_864 {κ V R : Type} [CommRing R] (γ : κ → A) (e : κ → V) (v : V → R)
    (φ : A →+* R) (h : ∀ k, φ (γ k) = v (e k)) (Q : MvPolynomial κ ℤ) :
    aeval v (rename e Q) = φ (aeval γ Q) := by
  rw [aeval_rename]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, h]

end Maps

private theorem combinatorics_graph_le_lem_2138 (g : ℕ) :
    small g ^ (ex^[20 * (5 * g + 2) + 8] g * (ex^[20 * (5 * g + 2) + 8] g + 1) + 1) ≤ 2 ^ IsPolynomialRingsEqPred900 g ∧
      (ex^[20 * (5 * g + 2) + 8] g * (ex^[20 * (5 * g + 2) + 8] g + 1) + 1) * (small g + 1) ≤ IsPolynomialRingsEqPred900 g := by
  set s := ex^[20 * (5 * g + 2) + 8] g with hs
  set A := ex s with hA
  have sq : ∀ n : ℕ, (n + 2) ^ 2 ≤ ex n := fun n => by
    unfold ex
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hB : s * (s + 1) + 1 ≤ A := by
    have := sq s
    nlinarith
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : small g ≤ A := by
    refine (PolynomialRingsNs1388.polynomial_rings_le_lem_704 g).trans ?_
    have : ex^[3] g ≤ ex^[20 * (5 * g + 2) + 9] g := PolynomialRingsNs1388.abs_le_of_mono_lem_2 (by omega) g
    rwa [show 20 * (5 * g + 2) + 9 = 1 + (20 * (5 * g + 2) + 8) by omega, Function.iterate_add_apply] at this
  have h_step_hyp_46682 : ex A < IsPolynomialRingsEqPred900 g := by
    have e : ex A = ex^[20 * (5 * g + 2) + 10] g := by
      rw [hA, hs, show 20 * (5 * g + 2) + 10 = 20 * (5 * g + 2) + 8 + 1 + 1 by omega,
        Function.iterate_succ_apply' ex (20 * (5 * g + 2) + 8 + 1) g, Function.iterate_succ_apply' ex (20 * (5 * g + 2) + 8) g]
    rw [e]
    exact CoreArithmeticNs3098.core_arithmetic_le_lem_2582 (by omega)
  constructor
  · calc small g ^ (s * (s + 1) + 1) ≤ A ^ A :=
          (Nat.pow_le_pow_left polynomial_rings_eq_of_mvpoly_poly_lem_560 _).trans (Nat.pow_le_pow_right (by have := sq s; nlinarith) hB)
      _ ≤ (A + 2) ^ (A + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ = ex A := rfl
      _ ≤ IsPolynomialRingsEqPred900 g := h_step_hyp_46682.le
      _ ≤ 2 ^ IsPolynomialRingsEqPred900 g := Nat.lt_two_pow_self.le
  · calc (s * (s + 1) + 1) * (small g + 1) ≤ A * (A + 1) := Nat.mul_le_mul hB (by omega)
      _ ≤ (A + 2) ^ 2 := by nlinarith
      _ ≤ ex A := sq A
      _ ≤ IsPolynomialRingsEqPred900 g := h_step_hyp_46682.le

theorem matrix_exists_lem_274 : IsCoreArithmeticEqPred906 := by
  intro core_arithmetic_eq_lem_11594 g N S co hg hS matrix_linear_eq_lem_10524 hrange
  obtain ⟨U, _, t, MatrixLinearNs2538, ht, h_eq_hyp_7768, h_step_hyp_44862, hsurj, huniv, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := core_arithmetic_eq_lem_11594.polynomial_rings_mem_of_has_deriv_deriv_lem g N S co hg hS hrange
  have core_arithmetic_eq_lem_24118 := core_arithmetic_eq_lem_11594.cells.core_arithmetic_eq_lem_24118
  let ιB : U →+* MvPolynomial (Fin (2 * g)) U := MvPolynomial.C
  let CoreArithmeticNs2008 := MatrixLinearNs2538.map ιB
  have hCB : CoreArithmeticNs2008.CoreArithmeticModelNs := BaseChange.artin_galois_prop_lem_444 ιB h_eq_hyp_7768
  have h_step_hyp_23630 : (small g : MvPolynomial (Fin (2 * g)) U) * ιB t = 1 := by
    rw [← map_natCast ιB, ← map_mul, ht, map_one]
  have h_step_hyp_7624 : CoreArithmeticEchelonNs2 (2 * g) (CoreArithmeticNs2008.polynomial_rings_eq_lem_74 (X : Fin (2 * g) → MvPolynomial (Fin (2 * g)) U)) :=
    PolynomialRingsNs2196.polynomial_rings_prop_lem_1166 hCB le_rfl _
  obtain ⟨h_step_hyp_53814, ⟨h_ne_zero_hyp_230, h_step_hyp_8622⟩, -⟩ := core_arithmetic_eq_lem_24118.root _ (2 * g) (CoreArithmeticNs2008.polynomial_rings_eq_lem_74 X) (by omega) (matrix_linear_dvd_lem_58 hg h_step_hyp_23630) h_step_hyp_7624
  let γ₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → MvPolynomial (Fin (2 * g)) U :=
    Sum.elim (fun p => ιB (MatrixLinearNs2538.combinatorics_graph_eq_of_finrank_lem co p)) (Sum.elim X fun _ => ιB t)
  have h_surj_hyp_80 : Function.Surjective (aeval γ₀ : MvPolynomial _ ℤ → MvPolynomial (Fin (2 * g)) U) := by
    refine PolynomialRingsNs230.mvpoly_poly_surj_prop_lem_2 γ₀
      (Sum.elim (fun o : Option (Fin N) => o.elim (Sum.inr (Sum.inr 0)) Sum.inl) fun h => Sum.inr (Sum.inl h)) ?_
      (PolynomialRingsNs230.mvpoly_poly_surj_prop_lem_4 (W := Fin (2 * g)) hsurj)
    funext x
    rcases x with (_ | p) | h <;> rfl
  obtain ⟨h_step_hyp_23374, h_lt_hyp_968, h_step_hyp_46566, h_step_hyp_58830⟩ := core_arithmetic_eq_lem_11594.norm.1 _ _ γ₀ h_surj_hyp_80
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := (PolynomialRingsNs1388.polynomial_rings_prop_lem_1946 core_arithmetic_eq_lem_11594.IsMvpolyPolyCardExistsPred10 core_arithmetic_eq_lem_11594.root MatrixLinearNs2538 hg h_eq_hyp_7768 t ht co supp_coeff_le_of_mvpoly_poly_lem_80 ιB X h_step_hyp_23374 h_step_hyp_53814 h_lt_hyp_968
    (h_step_hyp_46566 (Sum.inr (Sum.inr 0))) (fun p => h_step_hyp_46566 (Sum.inl p)) (fun h => h_step_hyp_46566 (Sum.inr (Sum.inl h))) h_ne_zero_hyp_230 h_step_hyp_8622 S).1
  set s := ex^[20 * (5 * g + 2) + 8] g with hs
  set B := s * (s + 1) + 1 with h_step_hyp_21066
  have hP : ∀ l j : ℕ, ∃ P : MvPolynomial (Fin N ⊕ Fin (2 * g) ⊕ Fin 1) ℤ, Bounded2 B P ∧
      (l ≤ 4 * g + 1 → aeval γ₀ P = (h_step_hyp_53814 (CoreArithmeticNs2008.f l)).coeff (-(j : ℤ))) := by
    intro l j
    by_cases hl : l ≤ 4 * g + 1
    · have hB := witt_subspace_prop_of_mvpoly_poly_lem_138 l hl
      by_cases hj : j ≤ s
      · obtain ⟨P, hPb, hPe⟩ := h_step_hyp_58830 ((h_step_hyp_53814 (CoreArithmeticNs2008.f l)).coeff (-(j : ℤ))) (s * (s + 1)) (by
          have h2 := hB.2 (s - j)
          rw [show ((s - j : ℕ) : ℤ) - s = -(j : ℤ) by omega] at h2
          exact h2.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))))
        exact ⟨P, hPb, fun _ => hPe⟩
      · refine ⟨0, PolynomialRingsBoundedNs.mvpoly_poly_le_lem_90 _, fun _ => ?_⟩
        rw [map_zero, hB.1 _ (by omega)]
    · exact ⟨0, PolynomialRingsBoundedNs.mvpoly_poly_le_lem_90 _, fun h => absurd h hl⟩
  choose P hPb hPe using hP
  let e : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Option (Fin N ⊕ Fin (2 * g)) :=
    Sum.elim (fun p => some (Sum.inl p)) (Sum.elim (fun h => some (Sum.inr h)) fun _ => none)
  have he : Function.Injective e := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e] at hh ⊢
    · exact hh
    · exact hh
    · exact Subsingleton.elim i i'
  choose T h_le_hyp_12414 hT using fun l j =>
    core_arithmetic_eq_lem_11594.norm.2 (Fin N ⊕ Fin (2 * g)) (small g) B (rename e (P l j)) (PolynomialRingsBoundedNs.polynomial_rings_prop_of_mvpoly_poly_lem_1020 he (hPb l j))
  obtain ⟨deriv_coeff_nat_deg_le_lem_6, hsize⟩ := combinatorics_graph_le_lem_2138 g
  refine ⟨B, T, deriv_coeff_nat_deg_le_lem_6, fun l j => PolynomialRingsBoundedNs.witt_subspace_prop_of_mvpoly_poly_lem_190 hsize (h_le_hyp_12414 l j), ?_⟩
  intro L R _ _ _ ρ C b Φ hC hΦ h_step_hyp_26326 l hl j
  obtain ⟨h_step_hyp_35444, -, h_le_hyp_2696, h_mem_hyp_1704⟩ := hC
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (small g : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  obtain ⟨ρ₀, rfl⟩ := huniv L C polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_35444 h_le_hyp_2696 h_mem_hyp_1704
  let κ : MvPolynomial (Fin (2 * g)) U →+* R := eval₂Hom (ρ.comp ρ₀) b
  have h_step_hyp_26200 : κ ∘ X = b := funext fun h => eval₂Hom_X' _ _ h
  have h_step_hyp_8326 : ∀ x, κ (ιB x) = ρ (ρ₀ x) := fun x => eval₂Hom_C _ _ x
  have h_witt_eq_hyp_4 : CoreArithmeticNs2008.map κ = (MatrixLinearNs2538.map ρ₀).map ρ := by
    show CoreArithmeticNs2430.mk _ _ = CoreArithmeticNs2430.mk _ _
    congr 1
    funext i
    ext n
    simp [CoreArithmeticNs2008, CoreArithmeticNs2430.map, HahnSeries.map_coeff, h_step_hyp_8326]
  have matrix_eq_lem_224 : (CoreArithmeticNs2008.polynomial_rings_eq_lem_74 X).map κ = ((MatrixLinearNs2538.map ρ₀).map ρ).polynomial_rings_eq_lem_74 b := by
    rw [← polynomial_rings_eq_lem_6636 CoreArithmeticNs2008 κ X, h_step_hyp_26200, h_witt_eq_hyp_4]
  have hcomm := combinatorics_graph_mem_lem_160 core_arithmetic_eq_lem_24118 κ (by omega) (matrix_linear_dvd_lem_58 hg h_step_hyp_23630) h_step_hyp_7624 h_ne_zero_hyp_230 h_step_hyp_8622 hΦ (by rw [matrix_eq_lem_224]; exact h_step_hyp_26326)
  have hf : ((MatrixLinearNs2538.map ρ₀).map ρ).f l = (CoreArithmeticNs2008.f l).map κ := by rw [← h_witt_eq_hyp_4]; rfl
  have h_norm_le_hyp_128 : (small g : R) * ρ (ρ₀ t) = 1 := by
    rw [← map_natCast ρ, ← map_natCast ρ₀, ← map_mul, ← map_mul, ht, map_one, map_one]
  rw [hT l j R _ _ h_norm_le_hyp_128, hf, hcomm, HahnSeries.map_coeff, ← hPe l j hl]
  congr 1
  refine polynomial_rings_eq_of_mvpoly_poly_lem_864 γ₀ e _ κ ?_ (P l j)
  rintro (p | h | i)
  · exact h_step_hyp_8326 _
  · exact eval₂Hom_X' _ _ h
  · exact h_step_hyp_8326 _

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
