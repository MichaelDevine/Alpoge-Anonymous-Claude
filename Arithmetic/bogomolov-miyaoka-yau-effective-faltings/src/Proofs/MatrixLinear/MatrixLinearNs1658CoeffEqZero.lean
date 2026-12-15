import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.MatrixLinearNs1658

variable {R : Type} [CommRing R] {g : ℕ}

theorem coeff_eq_zero_lem_110 {C : CoreArithmeticNs2430 R g} (hE : C.PolynomialRingsNs34) (j : ℕ) {m : ℤ} (hm : m < -(j : ℤ)) :
    (C.f j).coeff m = 0 := by
  have := hE j (m + j) (by omega)
  simpa [CoreArithmeticNs2430.c] using this

theorem combinatorics_graph_eq_lem_5658 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (hE : C.PolynomialRingsNs34) {j : ℕ} (hj : j ∉ C.card_le_of_prime_lem_16) :
    CoreArithmeticEchelonNs2 j (C.f j) :=
  ⟨by simpa using hC.mvpoly_poly_submodule_exists_lem_28 j hj j hj, fun _ hm => coeff_eq_zero_lem_110 hE j hm⟩

theorem coeff_eq_zero_lem_108 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 1 Φ) {n : ℤ} {y : R⸨X⸩}
    (hy : ∀ m < n, y.coeff m = 0) : (∀ m < n, (Φ y).coeff m = 0) ∧ (Φ y).coeff n = y.coeff n := by
  obtain ⟨h1, h2⟩ := hΦ n y hy
  exact ⟨h1, by simpa using h2⟩

private theorem matrix_linear_eq_lem_4638 (C : CoreArithmeticNs2430 R g) : (Set.ofPred (· ∉ C.card_le_of_prime_lem_16)).Infinite := by
  have : Set.ofPred (· ∉ C.card_le_of_prime_lem_16) = ((C.card_le_of_prime_lem_16 : Set ℕ))ᶜ := rfl
  rw [this]
  exact C.card_le_of_prime_lem_16.finite_toSet.infinite_compl

theorem matrix_linear_prop_lem_2098 {C : CoreArithmeticNs2430 R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hC : C.CoreArithmeticModelNs) (hE : C.PolynomialRingsNs34) (hΦ : IsCoeffEqZeroPred6 1 Φ) :
    IsUnit (C.mvpolyPolyMatrixDef_90 Φ C.card_le_of_prime_lem_16) := by
  have hinf := matrix_linear_eq_lem_4638 C
  have hmono := Nat.nth_strictMono hinf
  have hmem := Nat.nth_mem_of_infinite hinf
  unfold CoreArithmeticNs2430.mvpolyPolyMatrixDef_90
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Finset.prod_eq_one fun a _ => ?_]
    · exact isUnit_one
    simp only [Matrix.of_apply]
    have hm := combinatorics_graph_eq_lem_5658 hC hE (hmem a)
    rw [(coeff_eq_zero_lem_108 hΦ hm.2).2, hm.1]
  · intro a b hab
    have hab' : a < b := OrderDual.toDual_lt_toDual.mp hab
    simp only [Matrix.of_apply]
    have hm := combinatorics_graph_eq_lem_5658 hC hE (hmem a)
    have := hmono (Fin.lt_def.mp hab')
    exact (coeff_eq_zero_lem_108 hΦ hm.2).1 _ (by omega)

theorem matrix_linear_exists_lem_1262 (hS : WittSubspaceNs56) {C : CoreArithmeticNs2430 R g} (hg : 0 < g) (h_step_hyp_47216 : IsUnit (small g : R))
    (hC : C.CoreArithmeticModelNs) (hE : C.PolynomialRingsNs34) (b : Fin (2 * g) → R) (hb : ∀ h : Fin (2 * g), h.1 ∈ C.card_le_of_prime_lem_16 → b h = 0) :
    ∃ C', C.IsWittSubspaceExistsPred278 C.card_le_of_prime_lem_16 b C' := by
  have h2g : 2 * g ∉ C.card_le_of_prime_lem_16 := fun h => by have := (hC.range _ h).2; omega
  have hunit : IsUnit ((2 * g : ℕ) : R) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) h_step_hyp_47216
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hsum : ∀ m ≤ -((2 * g : ℕ) : ℤ), (∑ h, b h • C.f h).coeff m = 0 := by
    intro m hm'
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [HahnSeries.coeff_smul, coeff_eq_zero_lem_110 hE h (by have := h.isLt; omega), smul_zero]
  have hm := combinatorics_graph_eq_lem_5658 hC hE h2g
  have h_step_hyp_18768 : CoreArithmeticEchelonNs2 (2 * g) (C.polynomial_rings_eq_lem_74 b) := by
    refine ⟨?_, fun m hm' => ?_⟩
    · simp only [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, HahnSeries.coeff_add, hsum _ le_rfl, hm.1, add_zero]
    · simp only [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, HahnSeries.coeff_add, hsum _ hm'.le, hm.2 m hm', add_zero]
  obtain ⟨Φ, ⟨hΦ, h_step_hyp_26326⟩, -⟩ := hS.root R (2 * g) (C.polynomial_rings_eq_lem_74 b) (by omega) hunit h_step_hyp_18768
  have hcell : IsCardLePred18 g C.card_le_of_prime_lem_16 := ⟨hC.card, hC.range⟩
  obtain ⟨C', hC', h_step_hyp_30238, hiso⟩ := (hS.move R g C 1 Φ C.card_le_of_prime_lem_16 hC hΦ hcell).mp (matrix_linear_prop_lem_2098 hC hE hΦ)
  exact ⟨C', hb, hC', h_step_hyp_30238, Φ, hiso, h_step_hyp_26326⟩

private theorem coeff_sum_eq_zero_lem_30 {F : ℕ → R⸨X⸩} {m : ℤ} (h : ∀ l, (F l).coeff m = 0) :
    (∑ᶠ l, F l).coeff m = 0 := by
  by_cases hf : (Function.support F).Finite
  · rw [finsum_eq_sum F hf, HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun l _ => h l
  · rw [finsum_of_infinite_support hf]
    rfl

theorem matrix_linear_prop_lem_336 (hS : WittSubspaceNs56) {C C' : CoreArithmeticNs2430 R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hC : C.CoreArithmeticModelNs) (hE : C.PolynomialRingsNs34)
    (hC' : C'.CoreArithmeticModelNs) (h_step_hyp_30238 : C'.card_le_of_prime_lem_16 = C.card_le_of_prime_lem_16) (hΦ : C.MatrixLinearNs62 C' 1 Φ) : C'.PolynomialRingsNs34 := by
  intro j w hw
  by_cases hj : j ∈ C'.card_le_of_prime_lem_16
  · simp [CoreArithmeticNs2430.c, hC'.zero j hj]
  have hmem : C'.f j ∈ C'.ring := Algebra.subset_adjoin ⟨j, rfl⟩
  rw [← hΦ.2] at hmem
  obtain ⟨z, hz, hzf⟩ := Subalgebra.mem_map.mp hmem
  have h_step_hyp_6922 : Φ z = C'.f j := hzf
  have matrix_linear_eq_lem_5150 := ((hS.val_fld_5560 R g C hC).1 z).mp hz
  have step : ∀ k : ℕ, j < k → (∀ m < -(k : ℤ), z.coeff m = 0) → z.coeff (-(k : ℤ)) = 0 := by
    intro k hjk hQ
    by_cases hk : k ∈ C.card_le_of_prime_lem_16
    · rw [matrix_linear_eq_lem_5150]
      refine coeff_sum_eq_zero_lem_30 fun l => ?_
      rw [HahnSeries.coeff_smul]
      rcases lt_trichotomy l k with hlk | rfl | hlk
      · rw [coeff_eq_zero_lem_110 hE l (by omega), smul_zero]
      · rw [hC.zero l hk, HahnSeries.coeff_zero, smul_zero]
      · rw [hQ _ (by omega), zero_smul]
    · have h1 := (coeff_eq_zero_lem_108 hΦ.1 hQ).2
      have hkj : k ≠ j := by omega
      rw [h_step_hyp_6922, hC'.mvpoly_poly_submodule_exists_lem_28 j hj k (by rwa [h_step_hyp_30238])] at h1
      simp only [hkj, ↓reduceIte] at h1
      exact h1.symm
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ m < -(K : ℤ), z.coeff m = 0 :=
    ⟨(-z.order).toNat, fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩
  have down : ∀ d k : ℕ, j ≤ k → K ≤ k + d → ∀ m < -(k : ℤ), z.coeff m = 0 := by
    intro d
    induction d with
    | zero => intro k _ hk m hm; exact hK m (by omega)
    | succ d ih =>
      intro k hjk hk m hm
      have hQ := ih (k + 1) (by omega) (by omega)
      by_cases hm' : m < -((k + 1 : ℕ) : ℤ)
      · exact hQ m hm'
      · have : m = -((k + 1 : ℕ) : ℤ) := by omega
        rw [this]
        exact step (k + 1) (by omega) hQ
  have key := down K j le_rfl (by omega)
  show (C'.f j).coeff (w - j) = 0
  rw [← h_step_hyp_6922]
  exact (coeff_eq_zero_lem_108 hΦ.1 key).1 _ (by omega)

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.MatrixLinearNs1658
