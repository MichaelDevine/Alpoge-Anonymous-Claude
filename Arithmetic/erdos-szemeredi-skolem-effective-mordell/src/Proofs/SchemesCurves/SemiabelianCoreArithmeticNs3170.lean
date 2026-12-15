import Proofs.SchemesCurves.SemiabelianMvpolyPolyFinrank

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace SchemesCurvesNs312

variable {F : Type} [Field F]

def CoreArithmeticNs3170 (O : ValuationSubring F) (u c : F) : Prop := u ≠ 0 ∧ c ≠ 0 ∧ u * c⁻¹ ∈ O

theorem fail {O : ValuationSubring F} {u c : F} (hu : u ≠ 0) (h : ¬ CoreArithmeticNs3170 O u c) :
    ∃ p : O, p ∈ IsLocalRing.maximalIdeal O ∧ c = u * p := by
  by_cases hc : c = 0
  · exact ⟨0, Ideal.zero_mem _, by simp [hc]⟩
  have hn : u * c⁻¹ ∉ O := fun h' => h ⟨hu, hc, h'⟩
  have hm : (u * c⁻¹)⁻¹ ∈ O.nonunits := O.inv_mem_nonunits_iff.mpr (Or.inr hn)
  obtain ⟨ha, hmax⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp hm
  refine ⟨_, hmax, ?_⟩
  show c = u * (u * c⁻¹)⁻¹
  field_simp

theorem schemes_curves_eq_lem_42 (O : ValuationSubring F) (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n : O)) : F) = OfNat.ofNat n :=
  rfl

theorem ideal_ne_zero_lem_18 {O : ValuationSubring F} : (1 : O) ∉ IsLocalRing.maximalIdeal O :=
  fun h => (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp h)) isUnit_one

theorem mvpoly_poly_exists_of_ideal_prime_lem (O : ValuationSubring F) (t : ℕ) (x y : F)
    (hc : y ^ 2 + x * y = x ^ 3 + 4 * t * x ^ 2 + t * x) (hη : 2 * y + x ≠ 0) :
    CoreArithmeticNs3170 O x (2 * y + x) ∨ CoreArithmeticNs3170 O y (3 * x ^ 2 + 8 * t * x + t - y) ∨
      CoreArithmeticNs3170 O (2 * y + x) (2 * (3 * x ^ 2 + 8 * t * x + t - y) + (2 * y + x)) ∨
      CoreArithmeticNs3170 O (3 * x ^ 2 + 8 * t * x + t - y)
        ((6 * x + 8 * t) * (2 * y + x) - (3 * x ^ 2 + 8 * t * x + t - y)) := by
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := hno
  have h_ideal_prime_eq_hyp : (1 : O) ∉ IsLocalRing.maximalIdeal O := ideal_ne_zero_lem_18
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hη
    have h2 : y ^ 2 = 0 := by linear_combination hc
    have : y = 0 := pow_eq_zero_iff two_ne_zero |>.mp h2
    simp [this]
  obtain ⟨p1, hp1, e1⟩ := fail hx0 n1
  by_cases h_eq_hyp_5250 : x ∈ O
  · have h_mem_hyp_2612 : y ∈ O := by
      by_contra h_mem_hyp_2612
      have hr : y⁻¹ ∈ O.nonunits := O.inv_mem_nonunits_iff.mpr (Or.inr h_mem_hyp_2612)
      obtain ⟨h_mem_hyp_3644, hrm⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp hr
      have hy0 : y ≠ 0 := by rintro rfl; exact h_mem_hyp_2612 O.zero_mem
      have hyr : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0
      have e : (1 : O) = ⟨y⁻¹, h_mem_hyp_3644⟩ * (-⟨x, h_eq_hyp_5250⟩ + (⟨x, h_eq_hyp_5250⟩ ^ 3 + 4 * t * ⟨x, h_eq_hyp_5250⟩ ^ 2
          + t * ⟨x, h_eq_hyp_5250⟩) * ⟨y⁻¹, h_mem_hyp_3644⟩) := by
        apply Subtype.ext
        push_cast [schemes_curves_eq_lem_42]
        linear_combination (y⁻¹ ^ 2) * hc - (y * y⁻¹ + 1 + x * y⁻¹) * hyr
      exact h_ideal_prime_eq_hyp (by rw [e]; exact Ideal.mul_mem_right _ _ hrm)
    have hy0 : y ≠ 0 := by
      rintro rfl
      have h1 : (p1 : F) = 1 := by
        have : x * 1 = x * p1 := by linear_combination e1
        exact (mul_left_cancel₀ hx0 this).symm
      exact h_ideal_prime_eq_hyp (by rw [show (1 : O) = p1 from Subtype.ext (by simp [h1])]; exact hp1)
    obtain ⟨p2, hp2, e2⟩ := fail hy0 polynomial_rings_not_lem_24
    have h_ne_zero_hyp_416 : 3 * x ^ 2 + 8 * t * x + t - y ≠ 0 := by
      intro h0
      exact convexMeasureDef_106 ⟨hη, by rw [h0]; simpa using hη, by rw [h0]; simp [hη]⟩
    obtain ⟨core_arithmetic_ne_zero_lem_70, hp3, matrix_linear_eq_lem_9940⟩ := fail hη convexMeasureDef_106
    obtain ⟨matrix_linear_le_lem_512, h_le_hyp_6776, matrix_linear_eq_lem_662⟩ := fail h_ne_zero_hyp_416 polynomial_rings_le_lem_1608
    have hD : (12 * x + 16 * t + 1 : F) = core_arithmetic_ne_zero_lem_70 - matrix_linear_le_lem_512 + core_arithmetic_ne_zero_lem_70 * matrix_linear_le_lem_512 := by
      have h0 : (2 * y + x) * (12 * x + 16 * t + 1 - core_arithmetic_ne_zero_lem_70 + matrix_linear_le_lem_512 - core_arithmetic_ne_zero_lem_70 * matrix_linear_le_lem_512) = 0 := by
        linear_combination (1 + (matrix_linear_le_lem_512 : F)) * matrix_linear_eq_lem_9940 + 2 * matrix_linear_eq_lem_662
      have := (mul_eq_zero.mp h0).resolve_left hη
      linear_combination this
    set m := IsLocalRing.maximalIdeal O with hm
    have h_eq_hyp_8532 : (12 * (⟨x, h_eq_hyp_5250⟩ : O) + 16 * t + 1) ∈ m := by
      have : (12 * (⟨x, h_eq_hyp_5250⟩ : O) + 16 * t + 1) = core_arithmetic_ne_zero_lem_70 - matrix_linear_le_lem_512 + core_arithmetic_ne_zero_lem_70 * matrix_linear_le_lem_512 :=
        Subtype.ext (by push_cast [schemes_curves_eq_lem_42]; exact hD)
      rw [this]
      exact m.add_mem (m.sub_mem hp3 h_le_hyp_6776) (m.mul_mem_left _ h_le_hyp_6776)
    have hgm : (6 * (⟨x, h_eq_hyp_5250⟩ : O) ^ 2 + 16 * t * ⟨x, h_eq_hyp_5250⟩ + ⟨x, h_eq_hyp_5250⟩ + 2 * t) ∈ m := by
      have : (6 * (⟨x, h_eq_hyp_5250⟩ : O) ^ 2 + 16 * t * ⟨x, h_eq_hyp_5250⟩ + ⟨x, h_eq_hyp_5250⟩ + 2 * t)
          = 2 * ((⟨y, h_mem_hyp_2612⟩ : O) * p2) + ⟨x, h_eq_hyp_5250⟩ * p1 :=
        Subtype.ext (by push_cast [schemes_curves_eq_lem_42]; linear_combination 2 * e2 + e1)
      rw [this]
      exact m.add_mem (m.mul_mem_left _ (m.mul_mem_left _ hp2)) (m.mul_mem_left _ hp1)
    have mvpoly_poly_tot_deg_le_lem_206 : (⟨x, h_eq_hyp_5250⟩ : O) * (4 * ⟨x, h_eq_hyp_5250⟩ + 1) * (⟨x, h_eq_hyp_5250⟩ + 4 * t) ∈ m := by
      have : (⟨x, h_eq_hyp_5250⟩ : O) * (4 * ⟨x, h_eq_hyp_5250⟩ + 1) * (⟨x, h_eq_hyp_5250⟩ + 4 * t)
          = ((⟨x, h_eq_hyp_5250⟩ : O) * p1) * ((⟨x, h_eq_hyp_5250⟩ : O) * p1) :=
        Subtype.ext (by
          push_cast [schemes_curves_eq_lem_42]
          linear_combination -4 * hc + (2 * y + x + x * p1) * e1)
      rw [this]
      exact m.mul_mem_right _ (m.mul_mem_left _ hp1)
    have hpr : m.IsPrime := (IsLocalRing.maximalIdeal.isMaximal O).isPrime
    generalize (⟨x, h_eq_hyp_5250⟩ : O) = X at h_eq_hyp_8532 hgm mvpoly_poly_tot_deg_le_lem_206
    generalize ((t : ℕ) : O) = T at h_eq_hyp_8532 hgm mvpoly_poly_tot_deg_le_lem_206
    rcases hpr.mem_or_mem mvpoly_poly_tot_deg_le_lem_206 with h | h
    · rcases hpr.mem_or_mem h with h | h
      · apply h_ideal_prime_eq_hyp
        rw [show (1 : O) = (12 * X + 16 * T + 1) - 8 * (6 * X ^ 2 + 16 * T * X + X + 2 * T)
            + X * (48 * X + 128 * T - 4) by ring]
        exact m.add_mem (m.sub_mem h_eq_hyp_8532 (m.mul_mem_left _ hgm)) (m.mul_mem_right _ h)
      · apply h_ideal_prime_eq_hyp
        rw [show (1 : O) = (4 * X + 1) + 2 * X * (16 * (6 * X ^ 2 + 16 * T * X + X + 2 * T)
            - (4 * X + 1) * (6 * (4 * X + 1) + 64 * T - 8) + 2 * (12 * X + 16 * T + 1)
            - 6 * (4 * X + 1)) by ring]
        exact m.add_mem h (m.mul_mem_left _ (m.sub_mem (m.add_mem (m.sub_mem
          (m.mul_mem_left _ hgm) (m.mul_mem_right _ h)) (m.mul_mem_left _ h_eq_hyp_8532))
          (m.mul_mem_left _ h)))
    · apply h_ideal_prime_eq_hyp
      rw [show (1 : O) = ((12 * X + 16 * T + 1) - 12 * (X + 4 * T))
          * ((12 * X + 16 * T + 1) - 12 * (X + 4 * T))
          - 32 * ((6 * X ^ 2 + 16 * T * X + X + 2 * T)
            - (X + 4 * T) * (6 * (X + 4 * T) - 32 * T + 1)) by ring]
      exact m.sub_mem (m.mul_mem_right _ (m.sub_mem h_eq_hyp_8532 (m.mul_mem_left _ h)))
        (m.mul_mem_left _ (m.sub_mem hgm (m.mul_mem_right _ h)))
  · have hs : x⁻¹ ∈ O.nonunits := O.inv_mem_nonunits_iff.mpr (Or.inr h_eq_hyp_5250)
    obtain ⟨h_eq_hyp_2826, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp hs
    have hxs : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    have hy0 : y ≠ 0 := by
      rintro rfl
      have hc0 : (0 : F) = x ^ 3 + 4 * t * x ^ 2 + t * x := by linear_combination hc
      have e : (1 : O) = ⟨x⁻¹, h_eq_hyp_2826⟩ * (-4 * t - t * ⟨x⁻¹, h_eq_hyp_2826⟩) := by
        apply Subtype.ext
        push_cast [schemes_curves_eq_lem_42]
        linear_combination (-(x⁻¹) ^ 3) * hc0 + (-4 * x⁻¹ ^ 2 * t * x - x⁻¹ ^ 2 * t
          - x⁻¹ ^ 2 * x ^ 2 - 4 * x⁻¹ * t - x⁻¹ * x - 1) * hxs
      exact h_ideal_prime_eq_hyp (by rw [e]; exact Ideal.mul_mem_right _ _ polynomial_rings_eq_of_mvpoly_poly_lem_560)
    obtain ⟨q, hq, e2⟩ := fail hy0 polynomial_rings_not_lem_24
    have h1 : x ^ 2 * ((p1 : F) ^ 2 - 1) = 4 * x ^ 3 + 16 * t * x ^ 2 + 4 * t * x := by
      linear_combination (-(2 * y + x + x * p1)) * e1 + 4 * hc
    have h2 : 4 * x = (p1 : F) ^ 2 - 1 - 16 * t - 4 * t * x⁻¹ := by
      linear_combination (-(x⁻¹) ^ 2) * h1 + ((p1 : F) ^ 2 * x⁻¹ * x + p1 ^ 2
        - 16 * x⁻¹ * t * x - 4 * x⁻¹ * t - 4 * x⁻¹ * x ^ 2 - x⁻¹ * x - 16 * t - 4 * x - 1) * hxs
    have h3 : 6 * x + 16 * t + 2 * t * x⁻¹ = ((p1 : F) - 1) * (1 + q) := by
      linear_combination 2 * x⁻¹ * e2 + x⁻¹ * (1 + (q : F)) * e1
        + ((p1 : F) * q + p1 - q - 16 * t - 6 * x - 1) * hxs
    have h4 : (1 : F) = x⁻¹ * (-8 * t - 4 * t * ((p1 : F) ^ 2 - 1 - 16 * t - 4 * t * x⁻¹))
        + p1 * (3 * p1 - 2 - 2 * q) + q * 2 := by
      linear_combination (3 - 4 * t * x⁻¹) * h2 - 2 * h3 + 16 * t * hxs
    have e : (1 : O) = ⟨x⁻¹, h_eq_hyp_2826⟩ * (-8 * t - 4 * t * (p1 ^ 2 - 1 - 16 * t - 4 * t * ⟨x⁻¹, h_eq_hyp_2826⟩))
        + p1 * (3 * p1 - 2 - 2 * q) + q * 2 := by
      apply Subtype.ext
      push_cast [schemes_curves_eq_lem_42]
      linear_combination h4
    set m := IsLocalRing.maximalIdeal O
    exact h_ideal_prime_eq_hyp (by
      rw [e]
      exact m.add_mem (m.add_mem (m.mul_mem_right _ polynomial_rings_eq_of_mvpoly_poly_lem_560) (m.mul_mem_right _ hp1))
        (m.mul_mem_right _ hq))

theorem schemes_curves_eq_lem_3900 (K : Type) [Field K] [Algebra K F] (t : ℕ) (x y : F)
    (hc : y ^ 2 + x * y = x ^ 3 + 4 * t * x ^ 2 + t * x) :
    (2 * y + x) • D K F y = (3 * x ^ 2 + 8 * t * x + t - y) • D K F x := by
  have h := congrArg (D K F) hc
  have h4 : D K F (4 : F) = 0 := by simpa using (D K F).map_natCast 4
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_natCast, h4,
    smul_zero, add_zero] at h
  linear_combination (norm := module) h

theorem schemes_curves_eq_lem_846 (K : Type) [Field K] [Algebra K F] (O : ValuationSubring F) (u c : F)
    (ω : KaehlerDifferential K F) (hg : CoreArithmeticNs3170 O u c) (hd : D K F u = c • ω) :
    ∃ a ∈ O, ∃ v : Fˣ, ω = a • (v : F)⁻¹ • D K F v := by
  obtain ⟨hu, hc, hO⟩ := hg
  refine ⟨u * c⁻¹, hO, Units.mk0 u hu, ?_⟩
  rw [Units.val_mk0, hd, smul_smul, smul_smul]
  rw [show u * c⁻¹ * u⁻¹ * c = 1 by field_simp, one_smul]

end SchemesCurvesNs312

theorem SchemesCurvesNs312 : SchemesCurvesStruct224 := by
  intro K F _ _ _ O t x y hc
  unfold IsMvpolyPolyFinrankExistsPred92 at hc
  by_cases hη : 2 * y + x = 0
  · exact ⟨0, O.zero_mem, 1, by simp [hη]⟩
  have h2 : D K F (2 : F) = 0 := by simpa using (D K F).map_natCast 2
  have h3 : D K F (3 : F) = 0 := by simpa using (D K F).map_natCast 3
  have h_dvd_hyp_98 : D K F (8 : F) = 0 := by simpa using (D K F).map_natCast 8
  set ω := (2 * y + x)⁻¹ • D K F x with hω
  have hdx : D K F x = (2 * y + x) • ω := by
    rw [hω, smul_smul, mul_inv_cancel₀ hη, one_smul]
  have hdy : D K F y = (3 * x ^ 2 + 8 * t * x + t - y) • ω := by
    have hr := Arithmetic2.AbelianHeights.Semiabelian.SchemesCurvesNs312.schemes_curves_eq_lem_3900 K t x y hc
    calc D K F y = (2 * y + x)⁻¹ • ((2 * y + x) • D K F y) := by
          rw [smul_smul, inv_mul_cancel₀ hη, one_smul]
      _ = (3 * x ^ 2 + 8 * t * x + t - y) • ω := by
          rw [hr, hω, smul_smul, smul_smul, mul_comm]
  have h_norm_le_hyp_158 : D K F (2 * y + x) = (2 * (3 * x ^ 2 + 8 * t * x + t - y) + (2 * y + x)) • ω := by
    simp only [map_add, Derivation.leibniz, h2, smul_zero, add_zero]
    rw [hdy, hdx]
    module
  have h_step_hyp_42754 : D K F (3 * x ^ 2 + 8 * t * x + t - y)
      = ((6 * x + 8 * t) * (2 * y + x) - (3 * x ^ 2 + 8 * t * x + t - y)) • ω := by
    simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
      Derivation.map_natCast, h3, h_dvd_hyp_98, smul_zero, add_zero]
    rw [hdy, hdx]
    module
  rcases Arithmetic2.AbelianHeights.Semiabelian.SchemesCurvesNs312.mvpoly_poly_exists_of_ideal_prime_lem O t x y hc hη with h | h | h | h
  · exact Arithmetic2.AbelianHeights.Semiabelian.SchemesCurvesNs312.schemes_curves_eq_lem_846 K O _ _ ω h hdx
  · exact Arithmetic2.AbelianHeights.Semiabelian.SchemesCurvesNs312.schemes_curves_eq_lem_846 K O _ _ ω h hdy
  · exact Arithmetic2.AbelianHeights.Semiabelian.SchemesCurvesNs312.schemes_curves_eq_lem_846 K O _ _ ω h h_norm_le_hyp_158
  · exact Arithmetic2.AbelianHeights.Semiabelian.SchemesCurvesNs312.schemes_curves_eq_lem_846 K O _ _ ω h h_step_hyp_42754

end Arithmetic2.AbelianHeights.Semiabelian
