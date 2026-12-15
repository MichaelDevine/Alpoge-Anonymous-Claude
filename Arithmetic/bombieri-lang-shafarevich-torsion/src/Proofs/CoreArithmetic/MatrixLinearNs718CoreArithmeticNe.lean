import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.CoreArithmetic.SchemesCurvesNs286CoreArithmeticPred12
import Proofs.SchemesCurves.TAbsIff32
import Proofs.CoreArithmetic.MatrixLinearNs718SumEq
import Proofs.PolynomialRings.HPolynomialRingsEq

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K.MatrixLinearNs718

variable {g r : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

theorem core_arithmetic_ne_zero_lem_694 (t : ℂ) (k : ℤ) : ex t ^ k = ex (k * t) := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

theorem core_arithmetic_eq_lem_7560 {σ : RingAut ℂ} {n : ℕ} (z : n ≠ 0) {k k' : ℤ} (h : σ (ex (k / n)) = ex (k' / n))
    {t : ℚ} {s : ℤ} (e : n * t = s) : σ (ex (k * t : ℚ)) = ex (k' * t : ℚ) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have e' : (t : ℂ) = s / n := by
    rw [eq_div_iff n0, mul_comm]
    exact_mod_cast e
  have := congrArg (· ^ s) h
  simp only [← map_zpow₀, core_arithmetic_ne_zero_lem_694] at this
  push_cast
  rw [e', mul_div_left_comm, this, mul_div_left_comm]

theorem core_arithmetic_ne_zero_lem_248 (σ : RingAut ℂ) {n : ℕ} (z : n ≠ 0) : ∃ k : ℤ, σ (ex ((1 : ℤ) / n)) = ex (k / n) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have := NeZero.mk (mul_ne_zero two_ne_zero z)
  have p : IsPrimitiveRoot (ex ((1 : ℤ) / n)) (2 * n) := by
    convert Complex.isPrimitiveRoot_exp _ (mul_ne_zero two_ne_zero z) using 1
    rw [ex]
    congr 1
    push_cast
    field_simp
  obtain ⟨i, -, e⟩ := p.eq_pow_of_pow_eq_one (ξ := σ (ex ((1 : ℤ) / n))) (by
    rw [← map_pow, p.pow_eq_one, map_one])
  refine ⟨i, ?_⟩
  rw [← e, ← zpow_natCast, core_arithmetic_ne_zero_lem_694]
  congr 1
  push_cast
  ring

theorem core_arithmetic_eq_lem_13304 {n : ℕ} (z : n ≠ 0) {k : ℤ} (h : ex (k / n) = ex (1 / n)) :
    ∃ t : ℤ, k = 1 + (2 * n : ℕ) * t := by
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 z
  have n1 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  obtain ⟨t, e⟩ := complex_analytic_eq_lem_458 (r := (k - 1) / (2 * n)) (mul_right_cancel₀ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 (1 / n)) (by
    rw [← PolynomialRingsNs1402.artin_galois_eq_lem_10166, one_mul, ← h]
    congr 1
    push_cast
    field_simp
    ring))
  refine ⟨t, Int.cast_injective (α := ℝ) ?_⟩
  push_cast
  rw [← e]
  field_simp
  ring

theorem core_arithmetic_eq_lem_21606 (z : r ≠ 0) (s : MatrixLinearNs1282 Ω) (s' : MatrixLinearNs1282 Ω') {σ : RingAut ℂ} {k : ℤ} {c c' : ℂ}
    (h : σ (ex (k / (r ^ 2 : ℕ))) = ex ((1 : ℤ) / (r ^ 2 : ℕ)))
    (e : ∀ b : MatrixLinearNs1568 (Fin g) r, CoreArithmeticNs1748 Ω' (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b)) = c' * σ (CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (IsHasSumEqPred k (polynomialRingsDef_1072 b))) / c))
    {a : PolynomialRingsStruct384 (Fin g)} (ha : r • a ∈ MatrixLinearNs2444 _) : CoreArithmeticNs1748 Ω' (linear_recurrence_eq_of_computable_lem a) = c' * σ (CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (IsHasSumEqPred k a)) / c) := by
  obtain ⟨b, hb⟩ := core_arithmetic_mem_lem_696 z ha
  obtain ⟨l, rfl⟩ : ∃ l, a = polynomialRingsDef_1072 b + l := ⟨a - polynomialRingsDef_1072 b, by abel⟩
  rw [add_sub_cancel_left] at hb
  have p := (polynomial_rings_eq_lem_4538 s one_ne_zero).convex_measure_exists_lem_240 (IsHasSumEqPred k (polynomialRingsDef_1072 b)) _ (core_arithmetic_mem_lem_1172 k hb)
  have p' := (polynomial_rings_eq_lem_4538 s' one_ne_zero).convex_measure_exists_lem_240 (polynomialRingsDef_1072 b) _ hb
  beta_reduce at p p'
  obtain ⟨x, hx⟩ := core_arithmetic_eq_lem_10292 (n := r) (core_arithmetic_ne_zero_lem_546 z b) (nsmul_mem hb r)
  obtain ⟨-, y, -, hy⟩ := CoreArithmeticNs2794.core_arithmetic_eq_lem_23332 hb hb
  have := core_arithmetic_eq_lem_7560 (pow_ne_zero 2 z) h (t := l.1 ⬝ᵥ l.2 + IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) l) (s := r ^ 2 * y + x) (by
    push_cast
    rw [← hx, hy]
    ring)
  rw [map_add, p, p', e, mul_div_assoc, map_mul, core_arithmetic_exists_lem_130, show (IsHasSumEqPred k l).1 ⬝ᵥ (IsHasSumEqPred k l).2 =
    k * l.1 ⬝ᵥ l.2 by simp [IsHasSumEqPred], ← mul_add, this, Int.cast_one, one_mul, mul_left_comm]

theorem matrix_computable_ne_zero_lem (H : ∃ D : ℕ → ℕ, ∀ (g r : ℕ) (e : ℂ →+* ℂ) (ζ : ℂ),
    e ζ = ex (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : MatrixLinearNs1568 (Fin g) r → ℂ, CoreArithmeticNs1482 (y · ≠ 0) →
      ComplexAnalyticNs60 ζ (D (g + r)) ⊤ y → CoreArithmeticNs418 e y) :
    ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (σ : RingAut ℂ), MatrixLinearNs1282 Ω → c ≠ 0 →
    σ (ex (1 / R g ^ 2)) = ex (1 / R g ^ 2) →
    (∀ b : MatrixLinearNs1568 (Fin g) (R g), σ (CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b)) / c) = CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b)) / c) → ∀ N : ℕ, N ≠ 0 →
      ∃ U, SchemesCurvesNs286.IsCoreArithmeticPropPred12 (fun t : ℚ => ex t) (fun a => CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a) / c) σ N U ∧
        ∀ l ∈ PolynomialRingsNs410.MatrixLinearNs2444 (Fin g), ∃ l' ∈ PolynomialRingsNs410.MatrixLinearNs2444 (Fin g), U l = l + 32 • l' := by
  obtain ⟨D, H⟩ := H
  obtain ⟨Φ, ⟨c₁, -, c₃⟩, tor⟩ := PolynomialRingsNs922.H.polynomial_rings_prop_lem_1320
  refine ⟨fun g => 32 * Φ g, Primrec.nat_mul.to_comp.comp (Computable.const 32) c₁, fun g => ?_⟩
  have MatrixLinearNs1918 : 32 * Φ g ≠ 0 := by have := c₃ g; omega
  refine ⟨MatrixLinearNs1918, ⟨4 * Φ g, by ring⟩, fun Ω c σ s c0 h₁ h₂ N MatrixLinearNs996 => ?_⟩
  replace tor := fun Ω' s' => tor g _ (Fin g) Ω' Ω (by simp) MatrixLinearNs1918 (dvd_mul_left _ _) s' s
  beta_reduce at h₁ h₂
  generalize Φ g = f at *
  obtain ⟨R, hR⟩ : ∃ R, R = 32 * f := ⟨_, rfl⟩
  rw [← hR] at MatrixLinearNs1918 h₁ h₂ tor
  have abelianHeightsDef_526 : R * N ≠ 0 := mul_ne_zero MatrixLinearNs1918 MatrixLinearNs996
  have up : ∀ {m n : ℕ} {a : PolynomialRingsStruct384 (Fin g)}, m ∣ n → m • a ∈ MatrixLinearNs2444 _ → n • a ∈ MatrixLinearNs2444 _ := fun ⟨x, hx⟩ ha => by
    rw [hx, mul_comm, mul_smul]
    exact nsmul_mem ha _
  obtain ⟨k, hk⟩ := core_arithmetic_ne_zero_lem_248 σ (pow_ne_zero 2 abelianHeightsDef_526)
  obtain ⟨k', hk'⟩ := core_arithmetic_ne_zero_lem_248 σ.symm (pow_ne_zero 2 abelianHeightsDef_526)
  rw [RingEquiv.symm_apply_eq, eq_comm] at hk'
  have q0 : (R : ℚ) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs1918
  have witt_subspace_eq_lem_336 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996
  obtain ⟨t, ht⟩ := core_arithmetic_eq_lem_13304 (pow_ne_zero 2 MatrixLinearNs1918) (k := k) (by
    have := core_arithmetic_eq_lem_7560 (pow_ne_zero 2 abelianHeightsDef_526) hk (t := 1 / R ^ 2) (s := N ^ 2) (by push_cast; field_simp)
    push_cast at this ⊢
    rw [one_mul, h₁, mul_one_div] at this
    exact this.symm)
  obtain ⟨t', ht'⟩ := core_arithmetic_eq_lem_13304 (pow_ne_zero 2 MatrixLinearNs1918) (k := k') (by
    have := core_arithmetic_eq_lem_7560 (pow_ne_zero 2 abelianHeightsDef_526) hk' (t := 1 / R ^ 2) (s := N ^ 2) (by push_cast; field_simp)
    push_cast at this ⊢
    rw [one_mul, mul_one_div] at this
    exact σ.injective (this.trans h₁.symm))
  obtain ⟨t'', ht''⟩ := core_arithmetic_eq_lem_13304 (pow_ne_zero 2 abelianHeightsDef_526) (k := k' * k) (by
    have := core_arithmetic_eq_lem_7560 (pow_ne_zero 2 abelianHeightsDef_526) hk (t := k' / (R * N) ^ 2) (s := k') (by push_cast; field_simp)
    push_cast at this hk' ⊢
    rw [one_mul, hk'] at this
    rw [this]
    congr 1
    ring)
  obtain ⟨c', Ω', h_ne_zero_hyp_170, s', e⟩ := H g (R * N) σ (ex (k' / (R * N : ℕ) ^ 2)) (by simpa using hk')
    ⟨4 * f * N, by rw [hR]; ring⟩ abelianHeightsDef_526 _ (fun b => (core_arithmetic_ne_zero_lem_532 ⟨16 * f * N, by rw [hR]; ring⟩ abelianHeightsDef_526 s (k := k')
      (t := R ^ 2 * t') (by rw [ht']; push_cast; ring) b).imp fun b' m => ⟨m.1, div_ne_zero m.2 c0⟩)
    (core_arithmetic_eq_of_matrix_lem_508 abelianHeightsDef_526 s k' c _)
  replace e := fun a => core_arithmetic_eq_lem_21606 abelianHeightsDef_526 s s' hk' e (a := a)
  have d1 : ∀ a : PolynomialRingsStruct384 (Fin g), IsHasSumEqPred 1 a = a := fun a => by simp [IsHasSumEqPred]
  have e₁ : ∀ a, R • a ∈ MatrixLinearNs2444 _ → CoreArithmeticNs1748 Ω' (linear_recurrence_eq_of_computable_lem a) = c' / c * CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a) := fun a ha => by
    have := core_arithmetic_eq_lem_21606 MatrixLinearNs1918 s s (σ := σ) (k := 1) (c := c) (c' := c) (by simpa using h₁)
      (fun b => by rw [d1, h₂, mul_div_cancel₀ _ c0]) ha
    rw [d1] at this
    rw [e a (up (dvd_mul_right _ _) ha), SchemesCurvesNs286.T.schemes_curves_eq_lem_2934 s MatrixLinearNs1918 (fun _ => core_arithmetic_mem_lem_392 ht') ha]
    nth_rw 2 [this]
    field_simp
  obtain ⟨T, u, matrixLinearDef_666, one⟩ := tor Ω' s' fun b => ⟨c' / c, funext fun b' => by
    have : ((2 : ℕ) : ℝ) • IsConvexMeasureExistsPred2 b + IsConvexMeasureExistsPred2 b' = linear_recurrence_eq_of_computable_lem (2 • polynomialRingsDef_1072 b + polynomialRingsDef_1072 b') := by
      ext i <;> simp [linear_recurrence_eq_of_computable_lem, IsConvexMeasureExistsPred2, polynomialRingsDef_1072]
    simp only [CoreArithmeticNs1168.K.suppCoeffDef, mvpoly_poly_eq_lem_4, this, Pi.smul_apply, smul_eq_mul]
    rw [e₁, mul_left_comm]
    rw [smul_add, smul_comm]
    exact add_mem (nsmul_mem (core_arithmetic_ne_zero_lem_546 MatrixLinearNs1918 b) 2) (up ⟨16 * f, by rw [hR]; ring⟩ (core_arithmetic_ne_zero_lem_546 two_ne_zero b'))⟩
  obtain ⟨d, d0, hd, -⟩ := s'.matrix_linear_exists_of_matrix_lem_30 s T u matrixLinearDef_666.convex_measure_exists_lem_240 matrixLinearDef_666.sym fun l => (one l).elim fun l' x =>
    ⟨(16 * f : ℤ) • l', by rw [x, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, smul_smul, hR]; congr 2; push_cast; ring⟩
  obtain ⟨U, v₁, v₂⟩ := SchemesCurvesNs286.T.schemes_curves_mem_lem_298 (U := T) fun x hx => by
    obtain ⟨l, rfl⟩ := SchemesCurvesNs286.T.abs_iff_lem_32.1 hx
    exact SchemesCurvesNs286.T.abs_iff_lem_32.2 (by simpa using matrixLinearDef_666.int l)
  have v₃ : ∀ l ∈ MatrixLinearNs2444 _, ∃ l' ∈ MatrixLinearNs2444 _, U l = l + 32 • l' := fun l hl => by
    obtain ⟨x, hx⟩ := CoreArithmeticNs2794.core_arithmetic_iff_lem_564.1 hl
    obtain ⟨y, hy⟩ := one x
    refine ⟨_, CoreArithmeticNs2794.polynomial_rings_iff_lem_140.2 ⟨(f : ℤ) • y, rfl⟩, CoreArithmeticNs2794.inj_eq_lem_52 ?_⟩
    rw [v₁, hx, hy, ← hx, hR]
    ext i <;> simp [linear_recurrence_eq_of_computable_lem, polynomial_rings_ne_zero_of_matrix_abs_lem] <;> ring
  obtain ⟨a₀, a₁, a₂⟩ := core_arithmetic_exists_lem_856 s 0
  rw [zero_add] at a₂
  have supp_coeff_eq_lem_16 : d * c' = c := by
    have := SchemesCurvesNs286.T.schemes_curves_eq_lem_2934 s two_ne_zero (U := U) (fun a ha => by
      obtain ⟨l, l₁, l₂⟩ := v₃ _ ha
      rw [map_nsmul] at l₂
      convert nsmul_mem l₁ 4 using 1
      linear_combination (norm := module) (8 : ℚ)⁻¹ • l₂) a₁
    rw [v₁, hd, e₁ _ (up ⟨16 * f, by rw [hR]; ring⟩ a₁), ← mul_assoc, mul_eq_right₀ a₂] at this
    field_simp at this
    exact this
  have h_step_hyp_5202 : ∀ a b : PolynomialRingsStruct384 (Fin g), sym (linear_recurrence_eq_of_computable_lem a) (linear_recurrence_eq_of_computable_lem b) = (IsMatrixSumEqPred2 a b : ℚ) := fun a b => by
    simp [sym, IsMatrixSumEqPred2, linear_recurrence_eq_of_computable_lem, dotProduct]
  refine ⟨U ∘ₗ IsHasSumEqPred k, ⟨fun l hl => v₂ _ (core_arithmetic_mem_lem_1172 k hl), fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun l hl => ?_⟩
  · have ha' := up (dvd_mul_left N R) ha
    have := e (IsHasSumEqPred k a) (by rw [← map_nsmul]; exact core_arithmetic_mem_lem_1172 k ha')
    rw [show IsHasSumEqPred k' (IsHasSumEqPred k a) = IsHasSumEqPred (k' * k) a by simp [IsHasSumEqPred, smul_smul, mul_comm],
      SchemesCurvesNs286.T.schemes_curves_eq_lem_2934 s abelianHeightsDef_526 (fun _ => core_arithmetic_mem_lem_392 ht'') ha'] at this
    beta_reduce
    rw [LinearMap.comp_apply, v₁, hd, this, ← mul_assoc, supp_coeff_eq_lem_16, mul_div_cancel_left₀ _ c0]
  · obtain ⟨x, hx⟩ := core_arithmetic_eq_lem_10292 ha hb
    have := core_arithmetic_eq_lem_7560 (pow_ne_zero 2 abelianHeightsDef_526) hk (t := IsMatrixSumEqPred2 a b) (s := R ^ 2 * x) (by
      push_cast
      rw [← hx]
      ring)
    rw [Int.cast_one, one_mul, ← core_arithmetic_exists_lem_130] at this
    refine this.trans (congrArg (fun t : ℚ => ex t) (Rat.cast_injective (α := ℝ) ?_))
    rw [← h_step_hyp_5202, ← h_step_hyp_5202, LinearMap.comp_apply, LinearMap.comp_apply, v₁, v₁, matrixLinearDef_666.sym]
  · obtain ⟨x, x₁, x₂⟩ := v₃ _ (core_arithmetic_mem_lem_1172 k hl)
    have := core_arithmetic_mem_lem_392 (k := k) (n := 32) (t := 2 * R * f * t) (a := (32 : ℚ)⁻¹ • l)
      (by rw [ht, hR]; push_cast; ring) (by convert hl using 1; module)
    refine ⟨_, add_mem x₁ this, ?_⟩
    rw [LinearMap.comp_apply, x₂, map_smul]
    module

end CoreArithmeticNs1650.K.MatrixLinearNs718

end
