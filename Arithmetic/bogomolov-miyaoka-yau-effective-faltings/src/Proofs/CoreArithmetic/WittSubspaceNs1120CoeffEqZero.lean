import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs46SuppCoeffAbs

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
open Genus Genus.PolynomialRingsNs50.ConvexMeasureNs1032.MatrixLinearNs1716.MatrixLinearNs46

variable {R : Type} [CommRing R] {g : ℕ}

private theorem coeff_eq_zero_lem_136 (y : R⸨X⸩) : ∃ N : ℕ, ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0 := by
  obtain ⟨N, hN⟩ := (supp_coeff_abs_ne_zero_lem y).bddAbove
  refine ⟨N + 1, fun l hl => ?_⟩
  by_contra h
  have := hN h
  omega

private theorem sum_eq_lem_1842 (p : ℕ → R) {y : R⸨X⸩} {N : ℕ} (h : ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0) :
    value_2 p y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) * p l := by
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h'
  exact hl (by simp [h l (not_lt.mp h')])

private def coreArithmeticDef_616 (p : ℕ → R) : R⸨X⸩ →ₗ[R] R where
  toFun := value_2 p
  map_add' y z := by
    obtain ⟨M, hM⟩ := coeff_eq_zero_lem_136 y
    obtain ⟨N, hN⟩ := coeff_eq_zero_lem_136 z
    rw [sum_eq_lem_1842 p (N := M + N) fun l hl => by
        rw [HahnSeries.coeff_add, hM l (by omega), hN l (by omega), add_zero],
      sum_eq_lem_1842 p (N := M + N) fun l hl => hM l (by omega),
      sum_eq_lem_1842 p (N := M + N) fun l hl => hN l (by omega), ← Finset.sum_add_distrib]
    simp [add_mul]
  map_smul' r y := by
    obtain ⟨N, hN⟩ := coeff_eq_zero_lem_136 y
    rw [sum_eq_lem_1842 p (N := N) fun l hl => by rw [HahnSeries.coeff_smul, hN l hl, smul_zero],
      sum_eq_lem_1842 p hN, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    simp [mul_assoc]

private theorem schemes_curves_eq_lem_556 (p : ℕ → R) (y z : R⸨X⸩) : value_2 p (y + z) = value_2 p y + value_2 p z :=
  (coreArithmeticDef_616 p).map_add y z

private theorem sum_mem_lem_790 (p : ℕ → R) (s : Finset ℕ) (c : ℕ → R) (y : ℕ → R⸨X⸩) :
    value_2 p (∑ l ∈ s, c l • y l) = ∑ l ∈ s, c l * value_2 p (y l) := by
  show coreArithmeticDef_616 p _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => (coreArithmeticDef_616 p).map_smul (c l) (y l)

private theorem coeff_sum_mem_lem_88 (p : ℕ → R) {j : ℕ} {y : R⸨X⸩} (hy : CoreArithmeticEchelonNs2 j y) :
    value_2 p y = ∑ l ∈ Finset.range j, y.coeff (-(l : ℤ)) * p l + p j := by
  rw [sum_eq_lem_1842 p (N := j + 1) fun l hl => hy.2 _ (by omega), Finset.sum_range_succ, hy.1, one_mul]

private theorem core_arithmetic_eq_lem_25182 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {p : ℕ → R} (hp : ∀ j ∈ C.card_le_of_prime_lem_16, p j = 0) (a : ℕ) :
    value_2 p (C.f a) = p a := by
  by_cases ha : a ∈ C.card_le_of_prime_lem_16
  · rw [hC.zero a ha, hp a ha]
    simp [value_2]
  · refine (finsum_eq_single _ a fun l hl => ?_).trans ?_
    · by_cases hlg : l ∈ C.card_le_of_prime_lem_16
      · rw [hp l hlg, mul_zero]
      · rw [hC.mvpoly_poly_submodule_exists_lem_28 a ha l hlg]
        simp [hl]
    · rw [hC.mvpoly_poly_submodule_exists_lem_28 a ha a ha]
      simp

private theorem coeff_sum_mem_lem_50 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {y : R⸨X⸩} (hy : y ∈ C.ring) {N : ℕ}
    (h : ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0) : y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • C.f l := by
  refine ((ideal_prime_iff_of_fin_place_lem_2 C hC y).mp hy).trans (finsum_eq_sum_of_support_subset _ fun l hl => ?_)
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h'
  exact hl (by simp [h l (not_lt.mp h')])

private theorem combinatorics_graph_le_lem_320 (C : CoreArithmeticNs2430 R g) (a : ℕ) : C.f a ∈ C.ring := Algebra.subset_adjoin ⟨a, rfl⟩

private theorem core_arithmetic_eq_lem_24594 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {p : ℕ → R}
    (hs : ∀ k, value_2 p (C.f (2 * g) * C.f k) = p (2 * g) * value_2 p (C.f k)) {y : R⸨X⸩} (hy : y ∈ C.ring) :
    value_2 p (C.f (2 * g) * y) = p (2 * g) * value_2 p y := by
  obtain ⟨N, hN⟩ := coeff_eq_zero_lem_136 y
  have hy' := coeff_sum_mem_lem_50 hC hy hN
  calc value_2 p (C.f (2 * g) * y)
      = value_2 p (∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • (C.f (2 * g) * C.f l)) := by
        conv_lhs => rw [hy']
        simp only [Finset.mul_sum, ← HahnSeries.C_mul_eq_smul]
        exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
    _ = p (2 * g) * value_2 p y := by
        conv_rhs => rw [hy']
        rw [sum_mem_lem_790, sum_mem_lem_790, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hs]; ring

private theorem core_arithmetic_prop_lem_2580 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {j : ℕ} (hj : 4 * g ≤ j) :
    CoreArithmeticEchelonNs2 j (C.f (2 * g) * C.f (j - 2 * g)) := by
  have := core_arithmetic_prop_lem_2280 (combinatorics_graph_eq_lem_5658 C hC le_rfl) (combinatorics_graph_eq_lem_5658 C hC (j := j - 2 * g) (by omega))
  rwa [show 2 * g + (j - 2 * g) = j by omega] at this

private theorem coeff_sum_iff_lem (hg : 0 < g) {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (p : ℕ → R) :
    IsWittSubspacePropPred52 C p ↔ p 0 = 1 ∧ (∀ j ∈ C.card_le_of_prime_lem_16, p j = 0) ∧ (∀ j > 4 * g + 1, p j = p (2 * g) * p (j - 2 * g) -
      ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) * p l) ∧
    ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1, p a * p b = value_2 p (C.f a * C.f b) := by
  constructor
  · rintro ⟨h0, val_fld_2332, hmul⟩
    refine ⟨h0, val_fld_2332, fun j hj => ?_, fun a _ b _ => hmul a b⟩
    rw [hmul, coeff_sum_mem_lem_88 p (core_arithmetic_prop_lem_2580 hC (by omega))]
    ring
  · rintro ⟨h0, val_fld_2332, hrec, hmul⟩
    refine ⟨h0, val_fld_2332, ?_⟩
    have hs : ∀ k, value_2 p (C.f (2 * g) * C.f k) = p (2 * g) * value_2 p (C.f k) := fun k => by
      rw [core_arithmetic_eq_lem_25182 hC val_fld_2332 k]
      by_cases hk : k ≤ 4 * g + 1
      · exact (hmul _ (by omega) _ hk).symm
      · have hm := core_arithmetic_prop_lem_2580 hC (j := 2 * g + k) (by omega)
        have hr := hrec (2 * g + k) (by omega)
        rw [show 2 * g + k - 2 * g = k by omega] at hm hr
        rw [coeff_sum_mem_lem_88 p hm, hr]
        ring
    have key : ∀ n a b, a + b < n → value_2 p (C.f a * C.f b) = p a * p b := by
      intro n
      induction n with
      | zero => intro a b h; omega
      | succ n ih =>
        have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ a b, a + b < n + 1 → 4 * g + 1 < a → value_2 p (C.f a * C.f b) = p a * p b := by
          intro a b hab ha
          obtain ⟨r, hr⟩ : ∃ r, r = C.f a - C.f (2 * g) * C.f (a - 2 * g) := ⟨_, rfl⟩
          have h_le_hyp_14552 := combinatorics_graph_eq_lem_5658 C hC (j := a) (by omega)
          have h_abs_le_hyp_60 := core_arithmetic_prop_lem_2580 hC (j := a) (by omega)
          have hrN : ∀ l, a ≤ l → r.coeff (-(l : ℤ)) = 0 := by
            intro l hl
            rcases hl.lt_or_eq with hl | rfl
            · rw [hr, HahnSeries.coeff_sub, h_le_hyp_14552.2 _ (by omega), h_abs_le_hyp_60.2 _ (by omega), sub_zero]
            · rw [hr, HahnSeries.coeff_sub, h_le_hyp_14552.1, h_abs_le_hyp_60.1, sub_self]
          have hrmem : r ∈ C.ring := hr ▸ sub_mem (combinatorics_graph_le_lem_320 C a) (mul_mem (combinatorics_graph_le_lem_320 C _) (combinatorics_graph_le_lem_320 C _))
          have matrix_eq_lem_2288 : C.f a = C.f (2 * g) * C.f (a - 2 * g) +
              ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) • C.f l := by
            rw [← coeff_sum_mem_lem_50 hC hrmem hrN, hr]
            ring
          have hpa : p a = p (2 * g) * p (a - 2 * g) + ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) * p l := by
            rw [← core_arithmetic_eq_lem_25182 hC val_fld_2332 a, matrix_eq_lem_2288, schemes_curves_eq_lem_556, hs, sum_mem_lem_790, core_arithmetic_eq_lem_25182 hC val_fld_2332]
            exact congrArg _ (Finset.sum_congr rfl fun l _ => by rw [core_arithmetic_eq_lem_25182 hC val_fld_2332])
          have mvpoly_poly_tot_deg_le_lem_206 : C.f a * C.f b = C.f (2 * g) * (C.f (a - 2 * g) * C.f b) +
              ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) • (C.f l * C.f b) := by
            rw [matrix_eq_lem_2288, add_mul, Finset.sum_mul, mul_assoc]
            simp only [← HahnSeries.C_mul_eq_smul, mul_assoc]
          rw [mvpoly_poly_tot_deg_le_lem_206, schemes_curves_eq_lem_556, core_arithmetic_eq_lem_24594 hC hs (mul_mem (combinatorics_graph_le_lem_320 C _) (combinatorics_graph_le_lem_320 C _)),
            ih _ _ (by omega), sum_mem_lem_790, hpa, add_mul, Finset.sum_mul]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun l hl => by
              rw [ih _ _ (by simp at hl; omega)]
              ring
        intro a b hab
        by_cases ha : 4 * g + 1 < a
        · exact matrix_linear_mem_of_mvpoly_poly_lem_134 a b hab ha
        by_cases hb : 4 * g + 1 < b
        · rw [mul_comm, matrix_linear_mem_of_mvpoly_poly_lem_134 b a (by omega) hb, mul_comm]
        · exact (hmul a (by omega) b (by omega)).symm
    exact fun a b => (key (a + b + 1) a b (by omega)).symm

private theorem core_arithmetic_eq_lem_24016 (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (x : R⸨X⸩) : Φ (r • x) = r • Φ x := by
  have hC : (HahnSeries.C r : R⸨X⸩) = algebraMap R R⸨X⸩ r := by simp [HahnSeries.algebraMap_apply']
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul, hC, AlgEquiv.commutes]

private theorem core_arithmetic_eq_lem_876 {C C₀ : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (hC₀ : C₀.CoreArithmeticModelNs) {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C₀.MatrixLinearNs62 C μ Φ) {p p' : ℕ → R} (val_fld_2332 : ∀ j ∈ C.card_le_of_prime_lem_16, p j = 0 ∧ p' j = 0)
    (zmodDef_48 : ∀ l ≤ 4 * g + 1, value_2 p (Φ (C₀.f l)) = value_2 p' (Φ (C₀.f l))) {j : ℕ} (hj : j ≤ 4 * g + 1) :
    p j = p' j := by
  by_cases h_mem_hyp_4124 : j ∈ C.card_le_of_prime_lem_16
  · rw [(val_fld_2332 j h_mem_hyp_4124).1, (val_fld_2332 j h_mem_hyp_4124).2]
  have h_step_hyp_20038 : C.f j ∈ C₀.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := hiso.2 ▸ combinatorics_graph_le_lem_320 C j
  obtain ⟨y, hy, h_step_hyp_59288⟩ := Subalgebra.mem_map.mp h_step_hyp_20038
  replace h_step_hyp_59288 : Φ y = C.f j := h_step_hyp_59288
  have hbound : ∀ l, 4 * g + 1 < l → (C.f j).coeff (-(l : ℤ)) = 0 := fun l hl => by
    have hl' : l ∉ C.card_le_of_prime_lem_16 := fun h => by have := (hC.range l h).2; omega
    rw [hC.mvpoly_poly_submodule_exists_lem_28 j h_mem_hyp_4124 l hl']
    simp only [show l ≠ j by omega, ↓reduceIte]
  have h_le_hyp_5110 : ∀ l, 4 * g + 2 ≤ l → y.coeff (-(l : ℤ)) = 0 := by
    intro l hl
    by_contra coeff_ne_zero_of_val_lem
    have hy0 : y ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by rw [h, HahnSeries.coeff_zero])
    have h_step_hyp_30152 : y.order ≤ -(l : ℤ) := HahnSeries.order_le_of_coeff_ne_zero coeff_ne_zero_of_val_lem
    have hch := hiso.1 y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    have hne' : (C.f j).coeff y.order ≠ 0 := by
      rw [← h_step_hyp_59288, hch.2]
      exact (Units.mul_right_eq_zero _).not.mpr (HahnSeries.coeff_order_eq_zero.not.mpr hy0)
    have hm : (((-y.order).toNat : ℕ) : ℤ) = -y.order := Int.toNat_of_nonneg (by omega)
    apply hne'
    have := hbound (-y.order).toNat (by omega)
    rwa [hm, neg_neg] at this
  have h_step_hyp_27552 : C.f j = ∑ l ∈ Finset.range (4 * g + 2), y.coeff (-(l : ℤ)) • Φ (C₀.f l) := by
    calc C.f j = Φ y := h_step_hyp_59288.symm
      _ = Φ (∑ l ∈ Finset.range (4 * g + 2), y.coeff (-(l : ℤ)) • C₀.f l) :=
          congrArg Φ (coeff_sum_mem_lem_50 hC₀ hy h_le_hyp_5110)
      _ = _ := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun l _ => core_arithmetic_eq_lem_24016 Φ _ _
  rw [← core_arithmetic_eq_lem_25182 hC (fun i hi => (val_fld_2332 i hi).1) j, ← core_arithmetic_eq_lem_25182 hC (fun i hi => (val_fld_2332 i hi).2) j, h_step_hyp_27552,
    sum_mem_lem_790, sum_mem_lem_790]
  exact Finset.sum_congr rfl fun l hl => by rw [zmodDef_48 l (by simp at hl; omega)]

theorem polynomial_rings_lt_lem_56 : IsCoreArithmeticEqPred2040 := fun _ _ _ _ _ _ hg hC =>
  ⟨coeff_sum_iff_lem hg hC _, fun _ _ _ _ hC₀ hiso val_fld_2332 zmodDef_48 _ hj => core_arithmetic_eq_lem_876 hC hC₀ hiso val_fld_2332 zmodDef_48 hj⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
