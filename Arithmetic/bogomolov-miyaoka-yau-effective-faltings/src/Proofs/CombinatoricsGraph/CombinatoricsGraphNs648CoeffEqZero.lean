import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56
import Proofs.CoreArithmetic.CoreArithmeticNs934CoeffEqZero
import Proofs.MatrixLinear.MatrixLinearNs1658CoeffEqZero

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.CombinatoricsGraphNs648

variable {R : Type} [CommRing R] {g : ℕ}

private theorem coeff_eq_zero_lem_108 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 1 Φ) (k : ℤ) (y : R⸨X⸩)
    (hy : ∀ m < k, y.coeff m = 0) : (∀ m < k, (Φ y).coeff m = 0) ∧ (Φ y).coeff k = y.coeff k := by
  obtain ⟨h1, h2⟩ := hΦ k y hy
  exact ⟨h1, by simpa using h2⟩

private theorem coeff_eq_zero_lem_74 {C : CoreArithmeticNs2430 R g} (hE : C.PolynomialRingsNs34) (j : ℕ) (m : ℤ) (hm : m < -(j : ℤ)) :
    (C.f j).coeff m = 0 := by
  have := hE j (m + j) (by omega)
  simpa [CoreArithmeticNs2430.c] using this

private theorem witt_subspace_eq_of_prime_lem_34 {k : ℕ} (h_step_hyp_47216 : IsUnit (small g : R)) (hk : 0 < k) (hle : k ≤ (4 * g + 2) ^ 4) :
    IsUnit (k : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hk hle)) h_step_hyp_47216

theorem combinatorics_graph_lt_lem_660 (hS : WittSubspaceNs56) {D D' : CoreArithmeticNs2430 R g} (hg : 0 < g) (h_step_hyp_47216 : IsUnit (small g : R))
    (hD : D.CoreArithmeticModelNs) (hE : D.PolynomialRingsNs34) (h2g : D.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) (n : ℕ) (hn : 1 ≤ n)
    (β : Fin (2 * g) → R) (hβ : ∀ h : Fin (2 * g), 2 * g - h.1 < n → β h = 0)
    (hD' : D.IsWittSubspaceExistsPred278 D.card_le_of_prime_lem_16 β D') (h : Fin (2 * g)) (hh : h.1 ∉ D.card_le_of_prime_lem_16) :
    (2 * g - h.1 < n → D'.coeff_tot_deg_le_of_abs_lem h.1 = D.coeff_tot_deg_le_of_abs_lem h.1) ∧
      (2 * g - h.1 = n → (2 * g : ℕ) * D'.coeff_tot_deg_le_of_abs_lem h.1 = (2 * g : ℕ) * D.coeff_tot_deg_le_of_abs_lem h.1 - (D.top + n : ℕ) * β h) := by
  obtain ⟨h_step_hyp_4586, h_mem_hyp_2736, h_step_hyp_30238, Φ, ⟨hΦ, h_eq_hyp_6194⟩, matrix_eq_lem_224⟩ := hD'
  have h_val_hyp_278 : IsUnit ((2 * g : ℕ) : R) :=
    witt_subspace_eq_of_prime_lem_34 h_step_hyp_47216 (by omega) (le_trans (by omega) (Nat.le_self_pow (by norm_num) _))
  have h_eq_hyp_322 : ∀ m : ℤ, (Φ (single (-(2 * g : ℕ) : ℤ) 1) - single (-(2 * g : ℕ) : ℤ) 1).coeff m =
      -∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff m := by
    intro m
    have := congrArg (fun y : R⸨X⸩ => y.coeff m) matrix_eq_lem_224
    simp only [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, map_add, map_sum, core_arithmetic_eq_lem_21502, h2g, HahnSeries.coeff_add, HahnSeries.coeff_sum,
      HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [HahnSeries.coeff_sub]
    linear_combination this
  have h_mem_hyp_1406 : ∀ h' : Fin (2 * g), ∀ m < -(h'.1 : ℤ), (Φ (D.f h')).coeff m = 0 :=
    fun h' m hm => (coeff_eq_zero_lem_108 hΦ (-(h'.1 : ℤ)) _ (coeff_eq_zero_lem_74 hE h'.1)).1 m hm
  have hy : ∀ m < -((2 * g : ℕ) : ℤ), (single (-((2 * g : ℕ) : ℤ)) (1 : R)).coeff m = 0 :=
    fun m hm => HahnSeries.coeff_single_of_ne (by omega)

  set s : R⸨X⸩ := single 1 1 with h_step_hyp_21154
  have core_arithmetic_exists_lem_630 : ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ m' : ℤ, m' < (m : ℤ) + 1 → (Φ s - s).coeff m' = 0 := by
    intro m hm1 hmn
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro m' hm'
      obtain ⟨h1, h2⟩ := coeff_eq_zero_lem_108 hΦ 1 s (fun m hm => HahnSeries.coeff_single_of_ne (by omega))
      rw [HahnSeries.coeff_sub]
      rcases lt_or_eq_of_le (show m' ≤ 1 by omega) with hlt | rfl
      · rw [h1 m' hlt, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
      · rw [h2, sub_self]
    | succ m hm1 ih =>
      have ih' := ih (by omega)
      intro m' hm'
      rcases lt_or_eq_of_le (show m' ≤ (m : ℤ) + 1 by omega) with hlt | rfl
      · exact ih' m' hlt
      have hc := (CoreArithmeticNs934.coeff_eq_zero_lem_148 Φ hΦ m (by exact_mod_cast hm1) ih' _ _ hy).2
      rw [h_eq_hyp_322, HahnSeries.coeff_single_same, mul_one] at hc
      have hsum : ∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff (-((2 * g : ℕ) : ℤ) + m) = 0 := by
        refine Finset.sum_eq_zero fun h' _ => ?_
        by_cases hb : β h' = 0
        · rw [hb, zero_mul]
        · have : ¬ 2 * g - h'.1 < n := fun hlt => hb (hβ h' hlt)
          rw [h_mem_hyp_1406 h' _ (by have := h'.2; omega), mul_zero]
      rw [hsum, neg_zero] at hc
      have ha : (Φ s).coeff ((m : ℤ) + 1) = 0 := by
        have h0 : ((2 * g : ℕ) : R) * (Φ s).coeff ((m : ℤ) + 1) = 0 := by
          have := hc.symm
          rw [← h_step_hyp_21154] at this
          push_cast at this ⊢
          linear_combination -this
        exact (h_val_hyp_278.mul_right_eq_zero).mp h0
      rw [HahnSeries.coeff_sub, ha, HahnSeries.coeff_single_of_ne (by omega), sub_zero]

  have h_mem_hyp_3346 := core_arithmetic_exists_lem_630 n hn le_rfl
  have htop : D.top ∈ D.card_le_of_prime_lem_16 := by
    have coeff_ne_zero_of_val_lem : D.card_le_of_prime_lem_16.Nonempty := Finset.card_pos.mp (by rw [hD.card]; exact hg)
    obtain ⟨i, hi, h_step_hyp_58492⟩ := Finset.exists_mem_eq_sup D.card_le_of_prime_lem_16 coeff_ne_zero_of_val_lem id
    unfold CoreArithmeticNs2430.top
    rw [h_step_hyp_58492]
    exact hi
  have hle : ∀ i ∈ D.card_le_of_prime_lem_16, i ≤ D.top := fun i hi => Finset.le_sup (f := id) hi
  have h_mem_hyp_2526 : D'.top = D.top := by unfold CoreArithmeticNs2430.top; rw [h_step_hyp_30238]
  have h_log_height_hyp := h.2
  set J := D.top + 2 * g - h.1 with h_step_hyp_5574
  have h_step_hyp_62398 : J ∉ D.card_le_of_prime_lem_16 := fun matrix_eq_zero_lem_168 => by have := hle J matrix_eq_zero_lem_168; omega
  have h_exp_le_hyp_114 : D'.PolynomialRingsNs34 := MatrixLinearNs1658.matrix_linear_prop_lem_336 hS hD hE h_mem_hyp_2736 h_step_hyp_30238 ⟨hΦ, h_eq_hyp_6194⟩
  have h_step_hyp_44930 : Φ (D.f J) ∈ D'.ring := by
    rw [← h_eq_hyp_6194]
    exact Subalgebra.mem_map.mpr ⟨D.f J, Algebra.subset_adjoin ⟨J, rfl⟩, rfl⟩
  have h_step_hyp_26212 : (D.f J).coeff (-(J : ℤ)) = 1 := by
    have := hD.mvpoly_poly_submodule_exists_lem_28 J h_step_hyp_62398 J h_step_hyp_62398
    simpa using this
  obtain ⟨h_step_hyp_34938, h_step_hyp_2166⟩ := coeff_eq_zero_lem_108 hΦ (-(J : ℤ)) (D.f J) (coeff_eq_zero_lem_74 hE J)
  rw [h_step_hyp_26212] at h_step_hyp_2166
  have hδ := CoreArithmeticNs934.coeff_eq_zero_lem_148 Φ hΦ n (by exact_mod_cast hn) h_mem_hyp_3346 (-(J : ℤ)) (D.f J) (coeff_eq_zero_lem_74 hE J)
  simp only [← h_step_hyp_21154] at hδ
  have matrix_linear_eq_lem_5150 : 2 * g - h.1 ≤ n → (Φ (D.f J)).coeff (-(D.top : ℤ)) = D'.coeff_tot_deg_le_of_abs_lem h.1 := by
    intro hw
    have hb := ((hS.val_fld_5560 R g D' h_mem_hyp_2736).1 (Φ (D.f J))).mp h_step_hyp_44930
    have hsupp : Function.support (fun l : ℕ => (Φ (D.f J)).coeff (-(l : ℤ)) • D'.f l) ⊆
        ↑(Finset.range (J + 1)) := by
      intro l hl
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hc
      apply hl
      simp only
      rw [h_step_hyp_34938 _ (by omega), zero_smul]
    rw [finsum_eq_sum_of_support_subset _ hsupp] at hb
    have hc := congrArg (fun y : R⸨X⸩ => y.coeff (-(D.top : ℤ))) hb
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at hc
    rw [hc, Finset.sum_eq_single J]
    · rw [h_step_hyp_2166, one_mul]
      simp only [CoreArithmeticNs2430.coeff_tot_deg_le_of_abs_lem, h_mem_hyp_2526]
      rfl
    · intro l hl h_le_hyp_4776
      have h_le_hyp_8448 : l < J := by simp only [Finset.mem_range] at hl; omega
      by_cases hlg : l ∈ D.card_le_of_prime_lem_16
      · rw [h_mem_hyp_2736.zero l (h_step_hyp_30238 ▸ hlg), HahnSeries.coeff_zero, mul_zero]
      by_cases hlt : l < D.top
      · rw [coeff_eq_zero_lem_74 h_exp_le_hyp_114 l _ (by omega), mul_zero]
      have hlt' : D.top < l := by
        rcases lt_or_eq_of_le (not_lt.mp hlt) with h' | h'
        · exact h'
        · exact absurd (h' ▸ htop) hlg
      have h1 : (Φ (D.f J)).coeff (-(l : ℤ)) = (D.f J).coeff (-(l : ℤ)) := by
        have := hδ.1 (-(l : ℤ)) (by omega)
        rw [HahnSeries.coeff_sub] at this
        exact sub_eq_zero.mp this
      rw [h1, hD.mvpoly_poly_submodule_exists_lem_28 J h_step_hyp_62398 l hlg]
      simp [show l ≠ J by omega]
    · intro h_step_hyp_31638
      simp at h_step_hyp_31638
  have h_coeff_eq_hyp_10 : (Φ (D.f J)).coeff (-(D.top : ℤ)) = D.coeff_tot_deg_le_of_abs_lem h.1 + (Φ (D.f J) - D.f J).coeff (-(D.top : ℤ)) := by
    rw [HahnSeries.coeff_sub, CoreArithmeticNs2430.coeff_tot_deg_le_of_abs_lem]
    ring
  refine ⟨fun hlt => ?_, fun heq => ?_⟩
  · rw [← matrix_linear_eq_lem_5150 (by omega), h_coeff_eq_hyp_10, hδ.1 _ (by omega), add_zero]
  have ha : ((2 * g : ℕ) : R) * (Φ s).coeff ((n : ℤ) + 1) = β h := by
    have hc := (CoreArithmeticNs934.coeff_eq_zero_lem_148 Φ hΦ n (by exact_mod_cast hn) h_mem_hyp_3346 _ _ hy).2
    rw [h_eq_hyp_322, HahnSeries.coeff_single_same, mul_one] at hc
    have hsum : ∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff (-((2 * g : ℕ) : ℤ) + n) = β h := by
      rw [Finset.sum_eq_single h]
      · have he : -((2 * g : ℕ) : ℤ) + n = -(h.1 : ℤ) := by omega
        rw [he, (coeff_eq_zero_lem_108 hΦ _ _ (coeff_eq_zero_lem_74 hE h.1)).2,         hD.mvpoly_poly_submodule_exists_lem_28 h.1 hh h.1 hh]
        simp
      · intro h' _ coeff_ne_zero_of_val_lem
        by_cases hb : β h' = 0
        · rw [hb, zero_mul]
        · have : ¬ 2 * g - h'.1 < n := fun hlt => hb (hβ h' hlt)
          have hne' : h'.1 ≠ h.1 := fun e => coeff_ne_zero_of_val_lem (Fin.ext e)
          have := h'.2
          rw [h_mem_hyp_1406 h' _ (by omega), mul_zero]
      · intro habs
        exact absurd (Finset.mem_univ h) habs
    rw [hsum, ← h_step_hyp_21154] at hc
    push_cast at hc ⊢
    linear_combination hc
  have h_exists_hyp_54 : J = D.top + n := by omega
  rw [← matrix_linear_eq_lem_5150 (by omega), h_coeff_eq_hyp_10, show -(D.top : ℤ) = -(J : ℤ) + (n : ℤ) by omega, hδ.2, h_step_hyp_26212, ← ha, h_exists_hyp_54]
  push_cast
  ring

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.CombinatoricsGraphNs648
