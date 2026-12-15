import Proofs.PolynomialRings.PolynomialRingsNs2074DerivCoeffEq
import Proofs.PolynomialRings.PolynomialRingsNs2068PolynomialRingsEq

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs1736
open Genus

variable {R : Type} [CommRing R]

private lemma deriv_coeff_eq_lem (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]

private lemma coeff_eq_zero_lem_116 {x y : R⸨X⸩} (hx : ∀ m < 0, x.coeff m = 0)
    (hy : ∀ m < 0, y.coeff m = 0) : ∀ m < 0, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun mvpolyPolyAbsDef_78 hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : mvpolyPolyAbsDef_78.1 < 0
  · rw [hx _ h, zero_mul]
  · rw [hy mvpolyPolyAbsDef_78.2 (by omega), mul_zero]

private lemma coeff_eq_lem_460 {x y : R⸨X⸩} (hx : ∀ m < 0, x.coeff m = 0)
    (hy : ∀ m < 0, y.coeff m = 0) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single ((0 : ℤ), (0 : ℤ))]
  · intro mvpolyPolyAbsDef_78 hij coeff_ne_zero_of_val_lem
    rw [Finset.mem_antidiagonal] at hij
    by_cases h : mvpolyPolyAbsDef_78.1 < 0
    · rw [hx _ h, zero_mul]
    · by_cases h' : mvpolyPolyAbsDef_78.2 < 0
      · rw [hy _ h', mul_zero]
      · exact absurd (Prod.ext (by omega) (by omega)) coeff_ne_zero_of_val_lem
  · intro h
    by_cases hx0 : x.coeff 0 = 0
    · rw [hx0, zero_mul]
    by_cases hy0 : y.coeff 0 = 0
    · rw [hy0, mul_zero]
    exact absurd (Finset.mem_antidiagonal.mpr (by simp [hx0, hy0])) h

private def IsTensorLiouvilleEqPred8 {R' : Type} [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map φ
  map_one' := by
    ext n
    rw [HahnSeries.map_coeff]
    by_cases hn : n = 0 <;> simp [hn, HahnSeries.coeff_one]
  map_mul' x y := by
    have e : ∀ z : R⸨X⸩, z.map φ = z.map (φ : R →ₙ+* R') := fun z => by ext; rfl
    rw [e (x * y), e x, e y]
    exact HahnSeries.map_mul _
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private lemma coeff_eq_lem_434 {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) (n : ℤ) :
    (IsTensorLiouvilleEqPred8 φ y).coeff n = φ (y.coeff n) := rfl

private lemma polynomial_rings_eq_lem_456 {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    y.map φ = IsTensorLiouvilleEqPred8 φ y := rfl

private lemma deriv_eq_lem_104 {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    LaurentSeries.derivative R' (IsTensorLiouvilleEqPred8 φ y) = IsTensorLiouvilleEqPred8 φ (LaurentSeries.derivative R y) := by
  ext n
  rw [deriv_coeff_eq_lem, coeff_eq_lem_434, coeff_eq_lem_434, deriv_coeff_eq_lem, map_mul, map_intCast]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_956 {R' : Type} [CommRing R'] (φ : R →+* R') {σ : Type}
    (v : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    aeval (fun i => IsTensorLiouvilleEqPred8 φ (v i)) (map φ P) = IsTensorLiouvilleEqPred8 φ (aeval v P) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  ext r n
  rw [RingHom.comp_apply, RingHom.comp_apply, coeff_eq_lem_434, Genus.matrix_linear_le_lem_1900,
    Genus.matrix_linear_le_lem_1900, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem polynomial_rings_eq_lem_5144 {G : PolynomialRingsNs232 R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩} (h : IsDerivCoeffEqZeroPred G x X ρ)
    (R' : Type) [CommRing R'] (φ : R →+* R') :
    IsDerivCoeffEqZeroPred (map φ G) (φ ∘ x) (fun i => (X i).map φ) (ρ.map φ) := by
  obtain ⟨h0, hc, hρ, hu, h_step_hyp_10702⟩ := h
  have e : ∀ y : R⸨X⸩, y.map φ = IsTensorLiouvilleEqPred8 φ y := polynomial_rings_eq_lem_456 φ
  refine ⟨?_, fun i => ⟨by simp [(hc i).1], fun n hn => by simp [(hc i).2 n hn]⟩,
    fun n hn => by simp [hρ n hn], by simpa using hu.map φ, ?_⟩
  · simp only [e]
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_956, h0, map_zero]
  · have hg : ∀ j, deriv_sum_eq_lem_42 (map φ G) (fun i => IsTensorLiouvilleEqPred8 φ (X i)) j = IsTensorLiouvilleEqPred8 φ (deriv_sum_eq_lem_42 G X j) := by
      intro j
      simp only [deriv_sum_eq_lem_42, pderiv_map]
      exact polynomial_rings_eq_of_mvpoly_poly_lem_956 φ X _
    have hd : ∀ i, LaurentSeries.derivative R' (IsTensorLiouvilleEqPred8 φ (X i)) =
        IsTensorLiouvilleEqPred8 φ (LaurentSeries.derivative R (X i)) := fun i => deriv_eq_lem_104 φ (X i)
    simp only [e]
    funext j
    have hj := congrArg (IsTensorLiouvilleEqPred8 φ) (congrFun h_step_hyp_10702 j)
    fin_cases j <;> simpa [cross_apply, hg, hd, map_sub, map_mul] using hj

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1016 {σ : Type} (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (v : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    Φ (aeval v P) = aeval (fun i => Φ (v i)) P := by
  rw [aeval_def, aeval_def, ← AlgHom.coe_toRingHom, eval₂_comp_left]
  congr 1
  ext r
  simp

theorem coeff_exists_lem_64 {G : PolynomialRingsNs232 R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩}
    (h : IsDerivCoeffEqZeroPred G x X ρ) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 μ Φ) :
    (lin_indep_eq_lem X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = lin_indep_eq_lem (Φ ∘ X) ∧
      ∃ ρ', IsDerivCoeffEqZeroPred G x (Φ ∘ X) ρ' ∧ ρ'.coeff 0 = μ * ρ.coeff 0 := by
  obtain ⟨h0, hc, hρ, hu, h_step_hyp_10702⟩ := h
  have h_step_hyp_7622 : ∀ y : R⸨X⸩, (∀ m < 0, y.coeff m = 0) →
      (∀ m < 0, (Φ y).coeff m = 0) ∧ (Φ y).coeff 0 = y.coeff 0 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hΦ 0 y hy
    exact ⟨h1, by rw [h2]; simp⟩
  refine ⟨PolynomialRingsNs2068.polynomial_rings_eq_of_coeff_lem_8 X Φ fun i => (h_step_hyp_7622 _ (hc i).2).2, ?_⟩
  set t := Φ (single 1 1) with ht
  have core_arithmetic_eq_lem_1284 := hΦ 1 (single 1 1) (fun m hm => by rw [HahnSeries.coeff_single_of_ne (by omega)])
  have hdt : ∀ m < 0, (LaurentSeries.derivative R t).coeff m = 0 := fun m hm => by
    rw [deriv_coeff_eq_lem, core_arithmetic_eq_lem_1284.1 (m + 1) (by omega), mul_zero]
  have h_deriv_coeff_eq_hyp : (LaurentSeries.derivative R t).coeff 0 = μ := by
    rw [deriv_coeff_eq_lem, zero_add, core_arithmetic_eq_lem_1284.2]
    simp
  obtain ⟨h_le_hyp_10326, h_le_hyp_5268⟩ := h_step_hyp_7622 ρ hρ
  have zmodDef_48 : (Φ ρ * LaurentSeries.derivative R t).coeff 0 = μ * ρ.coeff 0 := by
    rw [coeff_eq_lem_460 h_le_hyp_10326 hdt, h_le_hyp_5268, h_deriv_coeff_eq_hyp, mul_comm]
  have hg : ∀ j, deriv_sum_eq_lem_42 G (Φ ∘ X) j = Φ (deriv_sum_eq_lem_42 G X j) := fun j => by
    simp only [deriv_sum_eq_lem_42]
    exact (polynomial_rings_eq_of_mvpoly_poly_lem_1016 (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) X _).symm
  have hd : ∀ i, LaurentSeries.derivative R (Φ (X i)) =
      Φ (LaurentSeries.derivative R (X i)) * LaurentSeries.derivative R t := fun i =>
    Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.PolynomialRingsNs634.PolynomialRingsNs2074.deriv_eq_lem_236 hΦ (X i)
  refine ⟨Φ ρ * LaurentSeries.derivative R t, ⟨?_, fun i => ⟨?_, ?_⟩,
    coeff_eq_zero_lem_116 h_le_hyp_10326 hdt, ?_, ?_⟩, zmodDef_48⟩
  · have := polynomial_rings_eq_of_mvpoly_poly_lem_1016 (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) X G
    rw [h0, map_zero] at this
    exact this.symm
  · exact (h_step_hyp_7622 _ (hc i).2).2.trans (hc i).1
  · exact (h_step_hyp_7622 _ (hc i).2).1
  · rw [zmodDef_48]
    exact μ.isUnit.mul hu
  · funext j
    have hj := congrArg Φ (congrFun h_step_hyp_10702 j)
    fin_cases j <;>
    · simp only [cross_apply, Pi.smul_apply, smul_eq_mul, hg, hd, Function.comp_apply] at hj ⊢
      simp only [map_sub, map_mul, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue] at hj ⊢
      linear_combination LaurentSeries.derivative R t * hj

end Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs1736
