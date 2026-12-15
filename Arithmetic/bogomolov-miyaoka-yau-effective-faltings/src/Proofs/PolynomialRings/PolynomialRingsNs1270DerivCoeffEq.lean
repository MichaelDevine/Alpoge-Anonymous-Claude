import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.PolynomialRings.PolynomialRingsNs2074DerivCoeffEq
import Proofs.PolynomialRings.PolynomialRingsNs2068PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs742PolynomialRings844
import Proofs.PolynomialRings.PolynomialRingsNs1348ArtinGaloisMem

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries
open HahnSeries (single)


namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs1270
open Genus PolynomialRingsNs742

variable {R : Type} [CommRing R]

private lemma deriv_coeff_eq_lem (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]

private lemma deriv_mem_lem_16 {f : R⸨X⸩} (hf : f ∈ polynomialRingsDef_844 R) :
    LaurentSeries.derivative R f ∈ polynomialRingsDef_844 R := by
  rw [coeff_iff_lem_48] at hf ⊢
  intro n hn
  rw [deriv_coeff_eq_lem]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [hf _ h, mul_zero]
  · rw [h, Int.cast_zero, zero_mul]

private lemma coeff_eq_lem_14 {a b : R⸨X⸩} (ha : a ∈ polynomialRingsDef_844 R) (hb : b ∈ polynomialRingsDef_844 R) :
    (a * b).coeff 1 = a.coeff 1 * b.coeff 0 + a.coeff 0 * b.coeff 1 := by
  have h := congrArg (fun f : R⸨X⸩ => f.coeff 0)
    (ConvexMeasureNs1032.PolynomialRingsNs634.PolynomialRingsNs2074.deriv_eq_lem_4 a b)
  simp only [HahnSeries.coeff_add] at h
  rw [coeff_eq_lem_278 (deriv_mem_lem_16 ha) hb, coeff_eq_lem_278 ha (deriv_mem_lem_16 hb),
    deriv_coeff_eq_lem, deriv_coeff_eq_lem, deriv_coeff_eq_lem] at h
  simpa using h

private lemma polynomial_rings_eq_lem_1018 {A : Type} [CommRing A] (a b : Fin 3 → A) (l : Fin 3) :
    (a ⨯₃ b) l = a (l + 1) * b (l + 2) - a (l + 2) * b (l + 1) := by
  fin_cases l <;> simp [cross_apply]

private lemma matrix_linear_eq_of_mvpoly_poly_lem_186 {A : Type} [CommRing A] [Algebra R A] {σ : Type}
    {P : MvPolynomial σ R} {n : ℕ} (hP : P.IsHomogeneous n) (u : A) (v : σ → A) :
    aeval (fun j => u * v j) P = u ^ n * aeval v P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 := hP (mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ j ∈ d.support, d j = n := by
    rw [← IsPolyCoeffNatDegLePred6, Finsupp.weight_apply, Finsupp.sum]
    simp
  rw [this]
  ring

private lemma deriv_coeff_eq_lem_12 {G : PolynomialRingsNs232 R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩}
    (h : IsDerivCoeffEqZeroPred G x X ρ) (l : Fin 3) :
    x (l + 1) * (X (l + 2)).coeff 1 - x (l + 2) * (X (l + 1)).coeff 1 =
      ρ.coeff 0 * aeval x (pderiv l G) := by
  have hX : ∀ j, X j ∈ polynomialRingsDef_844 R := fun j => coeff_iff_lem_48.2 (h.2.1 j).2
  have hρ : ρ ∈ polynomialRingsDef_844 R := coeff_iff_lem_48.2 h.2.2.1
  have h1 := congrArg (fun f : R⸨X⸩ => f.coeff 0) (congrFun h.2.2.2.2 l)
  simp only [polynomial_rings_eq_lem_1018, Pi.smul_apply, smul_eq_mul, deriv_sum_eq_lem_42, HahnSeries.coeff_sub] at h1
  rw [coeff_eq_lem_278 (hX _) (deriv_mem_lem_16 (hX _)),
    coeff_eq_lem_278 (hX _) (deriv_mem_lem_16 (hX _)),
    coeff_eq_lem_278 hρ (polynomial_rings_mem_of_mvpoly_poly_lem_236 _ _ hX), coeff_eq_of_mvpoly_poly_lem_214 _ _ hX,
    deriv_coeff_eq_lem, deriv_coeff_eq_lem] at h1
  have hx : (fun j => (X j).coeff 0) = x := funext fun j => (h.2.1 j).1
  rw [hx, (h.2.1 _).1, (h.2.1 _).1] at h1
  rw [show aeval x (pderiv l G) = eval x (pderiv l G) from rfl]
  simpa using h1

private lemma deriv_coeff_eq_zero_lem_20 (hR : IsField R) {δ : ℕ} {G : PolynomialRingsNs232 R} (hG : G.IsHomogeneous δ)
    {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩} (h : IsDerivCoeffEqZeroPred G x X ρ) (i : Fin 3) (hi : x i ≠ 0) :
    ∃ Y : Fin 3 → R⸨X⸩, (∀ j, Y j ∈ polynomialRingsDef_844 R ∧ (Y j).coeff 0 = x j) ∧
      Y i = algebraMap R R⸨X⸩ (x i) ∧ aeval Y G = 0 ∧ lin_indep_eq_lem Y = lin_indep_eq_lem X ∧
      ∀ l, x (l + 1) * (Y (l + 2)).coeff 1 - x (l + 2) * (Y (l + 1)).coeff 1 =
        ρ.coeff 0 * aeval x (pderiv l G) := by
  let _ : Field R := hR.toField
  have hX : ∀ j, X j ∈ polynomialRingsDef_844 R := fun j => coeff_iff_lem_48.2 (h.2.1 j).2
  obtain ⟨z, hz, h_eq_hyp_8498⟩ := polynomial_rings_exists_of_coeff_lem (hX i)
    (by rw [(h.2.1 i).1]; exact isUnit_iff_ne_zero.2 hi)
  have hc : ∀ a : R, (algebraMap R R⸨X⸩ a).coeff 0 = a := fun a => by
    rw [matrix_linear_le_lem_1900]; simp
  have hxz : x i * z.coeff 0 = 1 := by
    have := congrArg (fun f : R⸨X⸩ => f.coeff 0) h_eq_hyp_8498
    simp only [coeff_eq_lem_278 (hX i) hz, (h.2.1 i).1] at this
    simpa using this
  set u := algebraMap R R⸨X⸩ (x i) * z with h_step_hyp_27284
  have hu : u ∈ polynomialRingsDef_844 R := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hz
  have hu0 : u.coeff 0 = 1 := by
    rw [h_step_hyp_27284, coeff_eq_lem_278 (Subalgebra.algebraMap_mem _ _) hz, hc, hxz]
  have huX : ∀ j, (u * X j).coeff 0 = (X j).coeff 0 := fun j => by
    rw [coeff_eq_lem_278 hu (hX j), hu0, one_mul]
  have hunit : IsUnit u := by
    refine IsUnit.of_mul_eq_one (X i * algebraMap R R⸨X⸩ (x i)⁻¹) ?_
    calc u * (X i * algebraMap R R⸨X⸩ (x i)⁻¹)
        = algebraMap R R⸨X⸩ (x i * (x i)⁻¹) * (X i * z) := by rw [h_step_hyp_27284, map_mul]; ring
      _ = 1 := by rw [mul_inv_cancel₀ hi, map_one, h_eq_hyp_8498, one_mul]
  refine ⟨fun j => u * X j, fun j => ⟨Subalgebra.mul_mem _ hu (hX j), by rw [huX, (h.2.1 j).1]⟩,
    ?_, ?_, PolynomialRingsNs2068.polynomial_rings_eq_of_coeff_lem_2 X u hunit huX, fun l => ?_⟩
  · simp only [h_step_hyp_27284]
    rw [mul_assoc, mul_comm z, h_eq_hyp_8498, mul_one]
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_186 hG, h.1, mul_zero]
  · simp only
    rw [coeff_eq_lem_14 hu (hX _), coeff_eq_lem_14 hu (hX _), hu0, (h.2.1 _).1, (h.2.1 _).1,
      ← deriv_coeff_eq_lem_12 h l]
    ring

private lemma polynomial_rings_prop_of_coeff_lem_4 (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) {G : PolynomialRingsNs232 R} {x : Fin 3 → R}
    {Y Y' : Fin 3 → R⸨X⸩} {i j k : Fin 3} (hl : ∀ l, l = i ∨ l = j ∨ l = k) (hjk : j ≠ k)
    (hik : i ≠ k) (hY : ∀ l, Y l ∈ polynomialRingsDef_844 R ∧ (Y l).coeff 0 = x l)
    (hY' : ∀ l, Y' l ∈ polynomialRingsDef_844 R ∧ (Y' l).coeff 0 = x l)
    (h_le_hyp_6506 : Y i = algebraMap R R⸨X⸩ (x i)) (h_step_hyp_2528 : Y' i = algebraMap R R⸨X⸩ (x i))
    (h_step_hyp_57130 : aeval Y G = 0) (h_step_hyp_50200 : aeval Y' G = 0) (hj : IsUnit ((Y j).coeff 1))
    (hj' : IsUnit ((Y' j).coeff 1)) (hk : IsUnit (aeval x (pderiv k G))) :
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), IsCoeffEqZeroPred6 μ Φ ∧ (fun l => Φ (Y l)) = Y' := by
  have hc : ∀ (a : R) (n : ℤ), (algebraMap R R⸨X⸩ a).coeff n = if n = 0 then a else 0 := by
    intro a n
    rw [matrix_linear_le_lem_1900, HahnSeries.coeff_single]
    split_ifs <;> simp_all
  have param : ∀ Z : Fin 3 → R⸨X⸩, (∀ l, Z l ∈ polynomialRingsDef_844 R ∧ (Z l).coeff 0 = x l) →
      IsUnit ((Z j).coeff 1) → ∃ (μ : Rˣ) (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), IsCoeffEqZeroPred6 μ Ψ ∧
        Ψ (single 1 1) = Z j - algebraMap R R⸨X⸩ (x j) := by
    intro Z IsConvexMeasureExistsPred82 h_mem_hyp_1468
    obtain ⟨Ψ, ⟨hΨ, h_eventually_hyp_60⟩, -⟩ := cells.core_arithmetic_eq_lem_24118.val_fld_1160 R h_mem_hyp_1468.unit (Z j - algebraMap R R⸨X⸩ (x j))
      (by rw [HahnSeries.coeff_sub, hc]; simp) (fun n hn => by
        rw [HahnSeries.coeff_sub, hc]
        rcases lt_or_eq_of_le (show n ≤ 0 by omega) with h | rfl
        · rw [coeff_iff_lem_48.1 (IsConvexMeasureExistsPred82 j).1 n h]; simp [h.ne]
        · rw [(IsConvexMeasureExistsPred82 j).2]; simp)
    exact ⟨_, Ψ, hΨ, h_eventually_hyp_60⟩
  obtain ⟨μ, Ψ, hΨ, h_eventually_hyp_60⟩ := param Y hY hj
  obtain ⟨μ', h_step_hyp_19362, h_le_hyp_12496, h_step_hyp_23858⟩ := param Y' hY' hj'
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := cells.core_arithmetic_eq_lem_24118.val_fld_4804 R
  have hsymm := ((witt_subspace_eq_of_mvpoly_poly_lem_350.2 μ).2 Ψ hΨ).1
  have hΦ := ((witt_subspace_eq_of_mvpoly_poly_lem_350.2 μ⁻¹).2 Ψ.symm hsymm).2.1 μ' h_step_hyp_19362 h_le_hyp_12496
  set Φ := Ψ.symm.trans h_step_hyp_19362 with h_step_hyp_55298
  have h_step_hyp_4078 : ∀ a : R, Φ (algebraMap R R⸨X⸩ a) = algebraMap R R⸨X⸩ a := fun a => Φ.commutes a
  have h_step_hyp_45188 : Φ (Y j) = Y' j := by
    have e : Y j = (Y j - algebraMap R R⸨X⸩ (x j)) + algebraMap R R⸨X⸩ (x j) := by ring
    rw [e, map_add, h_step_hyp_4078, ← h_eventually_hyp_60, h_step_hyp_55298, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, h_step_hyp_23858]
    ring
  have h_inj_hyp_114 : Φ (Y i) = Y' i := by rw [h_le_hyp_6506, h_step_hyp_4078, h_step_hyp_2528]
  have h_step_hyp_56906 : ∀ l, Φ (Y l) ∈ polynomialRingsDef_844 R ∧ (Φ (Y l)).coeff 0 = x l := fun l => by
    have := hΦ 0 (Y l) (coeff_iff_lem_48.1 (hY l).1)
    refine ⟨coeff_iff_lem_48.2 this.1, ?_⟩
    rw [this.2, zpow_zero, Units.val_one, one_mul, (hY l).2]
  refine ⟨_, Φ, hΦ, PolynomialRingsNs1348.matrix_linear_eq_of_mvpoly_poly_lem_240 G _ Y' k (fun l => (h_step_hyp_56906 l).1)
    (fun l => (hY' l).1) (fun l hl' => ?_) (by rw [(h_step_hyp_56906 k).2, (hY' k).2]) ?_ h_step_hyp_50200 ?_⟩
  · rcases hl l with rfl | rfl | rfl
    · exact h_inj_hyp_114
    · exact h_step_hyp_45188
    · exact absurd rfl hl'
  · have := comp_aeval_apply (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (f := Y) G
    rw [h_step_hyp_57130, map_zero] at this
    exact this.symm
  · rw [coeff_eq_of_mvpoly_poly_lem_214 _ _ (fun l => (h_step_hyp_56906 l).1)]
    have : (fun l => (Φ (Y l)).coeff 0) = x := funext fun l => (h_step_hyp_56906 l).2
    rw [this]
    exact hk

private lemma polynomial_rings_eq_lem_5916 (i : Fin 3) :
    i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
  fin_cases i <;> decide

private lemma polynomial_rings_ne_lem_38 (i : Fin 3) :
    (∀ l, l = i ∨ l = i + 1 ∨ l = i + 2) ∧ i + 1 ≠ i + 2 ∧ i ≠ i + 2 ∧ i ≠ i + 1 := by
  fin_cases i <;> decide

theorem polynomial_rings_exists_lem_810 (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) (hR : IsField R) {δ : ℕ} {G : PolynomialRingsNs232 R}
    (hG : G.IsHomogeneous δ) {x : Fin 3 → R} {X X' : Fin 3 → R⸨X⸩} {ρ ρ' : R⸨X⸩}
    (hX : IsDerivCoeffEqZeroPred G x X ρ) (hX' : IsDerivCoeffEqZeroPred G x X' ρ') (hx : x ≠ 0) (hg : deriv_sum_eq_lem_42 G x ≠ 0) :
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), IsCoeffEqZeroPred6 μ Φ ∧
      (lin_indep_eq_lem X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = lin_indep_eq_lem X' := by
  let _ : Field R := hR.toField
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨Y, hY, h_le_hyp_6506, h_step_hyp_57130, h_step_hyp_62518, h_exists_hyp_348⟩ := deriv_coeff_eq_zero_lem_20 hR hG hX i hi
  obtain ⟨Y', hY', h_step_hyp_2528, h_step_hyp_50200, h_step_hyp_14532, h_step_hyp_33172⟩ := deriv_coeff_eq_zero_lem_20 hR hG hX' i hi
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := polynomial_rings_eq_lem_5916 i
  obtain ⟨hl, h12, h_ne_hyp_266, matrix_linear_le_lem_662⟩ := polynomial_rings_ne_lem_38 i
  suffices ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), IsCoeffEqZeroPred6 μ Φ ∧ (fun l => Φ (Y l)) = Y' by
    obtain ⟨μ, Φ, hΦ, h_step_hyp_30696⟩ := this
    have mvpoly_poly_coeff_eq_lem_106 := PolynomialRingsNs2068.polynomial_rings_eq_of_coeff_lem_8 Y Φ (fun l => by
      have := hΦ 0 (Y l) (coeff_iff_lem_48.1 (hY l).1)
      rw [this.2, zpow_zero, Units.val_one, one_mul])
    refine ⟨μ, Φ, hΦ, ?_⟩
    rw [← h_step_hyp_62518, mvpoly_poly_coeff_eq_lem_106, ← h_step_hyp_14532]
    exact congrArg lin_indep_eq_lem h_step_hyp_30696
  have rel : ∀ (Z : Fin 3 → R⸨X⸩) (r : R), Z i = algebraMap R R⸨X⸩ (x i) →
      (∀ l, x (l + 1) * (Z (l + 2)).coeff 1 - x (l + 2) * (Z (l + 1)).coeff 1 =
        r * aeval x (pderiv l G)) →
      -(x i * (Z (i + 2)).coeff 1) = r * aeval x (pderiv (i + 1) G) ∧
        x i * (Z (i + 1)).coeff 1 = r * aeval x (pderiv (i + 2) G) ∧
        r * (x i * aeval x (pderiv i G) + x (i + 1) * aeval x (pderiv (i + 1) G) +
          x (i + 2) * aeval x (pderiv (i + 2) G)) = 0 := by
    intro Z r IsConvexMeasureExistsPred82 hZc
    have hci : (Z i).coeff 1 = 0 := by rw [IsConvexMeasureExistsPred82, matrix_linear_le_lem_1900]; simp
    have a := hZc (i + 1)
    have b := hZc (i + 2)
    have c := hZc i
    rw [e1, e2, hci] at a
    rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, hci] at b
    refine ⟨by linear_combination a, by linear_combination b, ?_⟩
    linear_combination (-x i) * c + (-x (i + 1)) * a + (-x (i + 2)) * b
  have h_lt_hyp_894 : ρ.coeff 0 ≠ 0 := hX.2.2.2.1.ne_zero
  have h_lt_hyp_1078 : ρ'.coeff 0 ≠ 0 := hX'.2.2.2.1.ne_zero
  obtain ⟨a, b, d⟩ := rel Y _ h_le_hyp_6506 h_exists_hyp_348
  obtain ⟨a', b', -⟩ := rel Y' _ h_step_hyp_2528 h_step_hyp_33172
  have h_eq_hyp_2950 := (mul_eq_zero.1 d).resolve_left h_lt_hyp_894
  by_cases h2 : aeval x (pderiv (i + 2) G) = 0
  · have h1 : aeval x (pderiv (i + 1) G) ≠ 0 := by
      intro h1
      apply hg
      have h0 : aeval x (pderiv i G) = 0 := by
        rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero] at h_eq_hyp_2950
        exact (mul_eq_zero.1 h_eq_hyp_2950).resolve_left hi
      funext l
      rcases hl l with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    refine polynomial_rings_prop_of_coeff_lem_4 cells (i := i) (j := i + 2) (k := i + 1)
      (fun l => by rcases hl l with h | h | h <;> simp [h]) h12.symm matrix_linear_le_lem_662 hY hY' h_le_hyp_6506 h_step_hyp_2528 h_step_hyp_57130 h_step_hyp_50200
      (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 h1)
    · rw [hc, mul_zero, neg_zero] at a
      exact mul_ne_zero h_lt_hyp_894 h1 a.symm
    · rw [hc, mul_zero, neg_zero] at a'
      exact mul_ne_zero h_lt_hyp_1078 h1 a'.symm
  · refine polynomial_rings_prop_of_coeff_lem_4 cells (i := i) (j := i + 1) (k := i + 2) hl h12 h_ne_hyp_266 hY hY' h_le_hyp_6506 h_step_hyp_2528
      h_step_hyp_57130 h_step_hyp_50200 (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 fun hc => ?_)
      (isUnit_iff_ne_zero.2 h2)
    · rw [hc, mul_zero] at b
      exact mul_ne_zero h_lt_hyp_894 h2 b.symm
    · rw [hc, mul_zero] at b'
      exact mul_ne_zero h_lt_hyp_1078 h2 b'.symm

end Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs1270
