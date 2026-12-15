module
public import Proofs.CoreArithmetic.CurveReductionAbsLt340
public import Proofs.ArtinGalois.CurveReductionCombinatoricsGraphLe

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {k K : Type} [Field k] [Field K] [Algebra k K] {b : CoreArithmeticNs1012 s k} {η : s.CoreArithmeticStruct60} {x y : K}
  {sc : CoreArithmeticStruct444 s.σ.g → k}

namespace CoreArithmeticNs1012

theorem val_ne_zero_lem_52 (b : CoreArithmeticNs1012 s k) (sc : CoreArithmeticStruct444 s.σ.g → k) (η : s.CoreArithmeticStruct60) (x : K) :
    (b.matrixDef_10 sc η).artinGaloisDef_50 x = aeval x (b.mvpolyPolyDef_630 η) := rfl

theorem artin_galois_eq_lem_2244 : (b.matrixDef_10 sc η).value_2 x y (.inr true) =
    algebraMap k K (sc (.inr true)) * aevalAeval x y (b.derivAbsDef_16 η) := by
  simp [ArtinGaloisNs1328.value_2, matrixDef_10, ArtinGaloisNs502.coreArithmeticDef_1188]

theorem deriv_eq_lem_410 : (b.matrixDef_10 sc η).value_2 x y (.inr false) = algebraMap k K (sc (.inr false)) * y := by
  simp [ArtinGaloisNs1328.value_2, matrixDef_10, ArtinGaloisNs502.coreArithmeticDef_1188]

theorem deriv_eq_lem_634 (D : Derivation k K K) : D (aeval x (b.mvpolyPolyDef_630 η)) =
    algebraMap k K (b.coreArithmeticDef_2306 η) * aeval x (derivative (b.coreArithmeticDef_1302 η)) * D x := by
  rw [Derivation.map_aeval, mvpolyPolyDef_630, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
    derivative_C, sub_zero, map_mul, aeval_C, smul_eq_mul]

theorem witt_subspace_eq_of_fin_place_lem_36 (h : CoreArithmeticNs2576.MatrixLinearNs118 b.branch b.core) {q : CoreArithmeticNs2110 (Fin s.β.r)} (hq : q.2.2.1 ≠ q.2.2.2) :
    b.artin_galois_eq_lem_56 q = WittSubspaceNs32.wittSubspaceDef_328 b.value_2 q := by
  have hi := h.inverse _ _ hq
  have coeff_ne_zero_of_val_lem : b.value_2 q.2.2.1 - b.value_2 q.2.2.2 ≠ 0 := left_ne_zero_of_mul_eq_one hi
  rw [artin_galois_eq_lem_56, WittSubspaceNs32.wittSubspaceDef_328, eq_div_iff coeff_ne_zero_of_val_lem, mul_assoc, mul_comm (b.branch _), value_2, value_2, hi, mul_one]

theorem artin_galois_eq_lem_8998 (h : CoreArithmeticNs2576.MatrixLinearNs118 b.branch b.core) (v : CoreArithmeticStruct4 (Fin s.β.r)) :
    coreArithmeticDef_1456 b.artin_galois_eq_lem_56 v = coreArithmeticDef_1456 (WittSubspaceNs32.wittSubspaceDef_328 b.value_2) v := by
  obtain ⟨⟨T, i, j⟩, hij, h_mem_hyp_4128, h_step_hyp_26426⟩ := v
  simp only [coreArithmeticDef_1456, WittSubspaceNs32.mvpolyPolyCoeffDef_46, WittSubspaceNs32.wittSubspaceDef_452]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs with hl
  · rw [witt_subspace_eq_of_fin_place_lem_36 h (Ne.symm hij)]
  · rw [witt_subspace_eq_of_fin_place_lem_36 h (q := (j, i, l, i)) fun e => hl (by rw [show l = i from e]; exact h_mem_hyp_4128)]

theorem artin_galois_eq_lem_7404 (h : CoreArithmeticNs2576.MatrixLinearNs118 b.branch b.core) (v : CoreArithmeticStruct4 (Fin s.β.r)) (x : K) :
    aeval x (b.mvpolyPolyDef_630 (.inr v)) = (aeval x (CoreArithmeticNs2576.coeffSumDef_10 b.branch) - algebraMap k K (b.value_2 v.1.2.1)) /
      algebraMap k K (b.value_2 v.1.2.2 - b.value_2 v.1.2.1) := by
  have hi := h.inverse _ _ (Ne.symm v.2.1)
  have coeff_ne_zero_of_val_lem : b.value_2 v.1.2.2 - b.value_2 v.1.2.1 ≠ 0 := left_ne_zero_of_mul_eq_one hi
  rw [eq_div_iff ((_root_.map_ne_zero _).2 coeff_ne_zero_of_val_lem), mvpolyPolyDef_630, map_mul, aeval_C, map_sub, aeval_C]
  simp only [coreArithmeticDef_2306, polynomial_rings_prop_lem_22, coreArithmeticDef_1302, Sum.elim_inr]
  rw [mul_comm, ← mul_assoc, ← map_mul, value_2, value_2, hi, map_one, one_mul]

theorem artin_galois_eq_lem_4824 (v : CoreArithmeticStruct4 (Fin s.β.r)) (x y : K) :
    aevalAeval x y (b.derivAbsDef_16 (.inr v)) = aeval (aeval x (b.mvpolyPolyDef_630 (.inr v))) (coreArithmeticDef_1456 b.artin_galois_eq_lem_56 v) := by
  rw [derivAbsDef_16, aevalAeval_C, aeval_comp]

private theorem ArtinGaloisNs2492.convex_measure_ne_zero_of_norm_lem (hb : b.ArtinGaloisNs2492) : b.denom η ≠ 0 := by
  intro h0
  have h1 := hb.nonzero η
  rw [CoreArithmeticNs3932, h0, mul_zero, coeff_zero] at h1
  exact zero_ne_one h1

variable (hb : b.ArtinGaloisNs2492) (hxy : ArtinGaloisNs1122 x y (b.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η)))
  (hG : aevalAeval x y (derivative (b.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η))) ≠ 0)
include hb hxy

theorem ArtinGaloisNs2492.artin_galois_prop_lem_116 : Transcendental k (aeval x (b.mvpolyPolyDef_630 η)) :=
  (core_arithmetic_prop_lem_1332 hb.branch (fun _ => 0) η).artin_galois_prop_lem_116 (s.abs_lt_lem_340 η) hxy

theorem ArtinGaloisNs2492.artin_galois_ne_zero_lem_618 : aeval (aeval x (b.mvpolyPolyDef_630 η)) (b.denom η) ≠ 0 := fun h0 =>
  hb.convex_measure_ne_zero_of_norm_lem (transcendental_iff.1 (hb.artin_galois_prop_lem_116 hxy) _ h0)

theorem ArtinGaloisNs2492.conjecture_proved_entry {t : CoreArithmeticNs704 (CoreArithmeticStruct444 s.σ.g) s.coreArithmeticDef_822 k}
    (ht : t.CoreArithmeticNs294 (b.matrixDef_10 sc η) s.σ.coreArithmeticDef_362 (s.coreArithmeticDef_238 η)) :
    t.MatrixLinearNs622 (aeval x (b.mvpolyPolyDef_630 η)) ((b.matrixDef_10 sc η).value_2 x y) :=
  ((CoreArithmeticNs704.artin_galois_iff_lem_852 (core_arithmetic_prop_lem_1332 hb.branch sc η) (by have := WittSubspaceNs8.polynomial_rings_le_lem_472 s.σ; omega)
    (s.abs_lt_lem_340 η) hxy (hb.convex_measure_ne_zero_of_norm_lem)).1 ht).2

private theorem ArtinGaloisNs2492.deriv_eq_lem_734 :
    aevalAeval x y (b.mvpolyPolyMvpolyDef_354 η) * (aevalAeval x y (derivative (b.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η))) ^ s.σ.coreArithmeticDef_362 *
      aeval x (derivative (b.coreArithmeticDef_1302 η))) = algebraMap k K (b.finrankExpDef η) * aevalAeval x y (b.derivAbsDef_16 η) *
        aeval (aeval x (b.mvpolyPolyDef_630 η)) (b.denom η) := by
  have h := map_dvd (aevalAeval x y) (hb.mvpolyPolyMvpolyDef_354 η)
  rw [hxy.aeval_eq_zero, zero_dvd_iff, map_sub, sub_eq_zero] at h
  simpa only [map_mul, map_pow, aevalAeval_C, aeval_C, aeval_comp] using h

include hG

theorem ArtinGaloisNs2492.deriv_abs_ne_zero_lem : aevalAeval x y (b.derivAbsDef_16 η) ≠ 0 := by
  rcases η with c | v
  · show aevalAeval x y (derivative (b.mvpolyPolyDef_636 c) ^ s.σ.coreArithmeticDef_362) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ hG
  · rw [artin_galois_eq_lem_4824]
    refine fun h0 => ?_
    have hp := transcendental_iff.1 (hb.artin_galois_prop_lem_116 hxy) _ h0
    simp only [coreArithmeticDef_1456, WittSubspaceNs32.mvpolyPolyCoeffDef_46, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at hp
    obtain ⟨l, hl⟩ := hp
    unfold WittSubspaceNs32.wittSubspaceDef_452 at hl
    split_ifs at hl
    · exact X_sub_C_ne_zero _ hl
    · have := congrArg (coeff · 0) hl
      simp at this

theorem ArtinGaloisNs2492.artin_galois_ne_zero_lem_42 {D : Derivation k K K} (hD : D x ≠ 0) :
    D (aeval x (b.mvpolyPolyDef_630 η)) ≠ 0 := by
  have hunit : b.finrankExpDef η * b.coreArithmeticDef_2306 η = 1 := (core_arithmetic_prop_lem_1332 hb.branch (fun _ => 0) η).unit
  have hρ : b.finrankExpDef η ≠ 0 := left_ne_zero_of_mul_eq_one hunit
  have h_integrable_hyp_104 : b.coreArithmeticDef_2306 η ≠ 0 := right_ne_zero_of_mul_eq_one hunit
  have hr : aevalAeval x y (b.mvpolyPolyMvpolyDef_354 η) * (aevalAeval x y (derivative (b.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η))) ^
      s.σ.coreArithmeticDef_362 * aeval x (derivative (b.coreArithmeticDef_1302 η))) ≠ 0 := by
    rw [hb.deriv_eq_lem_734 hxy]
    exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hρ) (hb.deriv_abs_ne_zero_lem hxy hG))
      (hb.artin_galois_ne_zero_lem_618 hxy)
  rw [deriv_eq_lem_634]
  exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 h_integrable_hyp_104) (right_ne_zero_of_mul (right_ne_zero_of_mul hr))) hD

theorem ArtinGaloisNs2492.artin_galois_eq_of_deriv_lem_4 (D : Derivation k K K) (i : CoreArithmeticStruct508 s.σ.g) {h : K}
    (hh : aevalAeval x y (b.coreArithmeticDef_472 (s.coreArithmeticDef_2152 η) (s.basis i)) * D x ^ i.1.1 =
      h * aevalAeval x y (derivative (b.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η))) ^ (i.1.1 * s.σ.coreArithmeticDef_362)) :
    (b.matrixDef_10 sc η).value_2 x y (.inl i) * D (aeval x (b.mvpolyPolyDef_630 η)) ^ i.1.1 =
      algebraMap k K (sc (.inl i)) * h * aevalAeval x y (b.derivAbsDef_16 η) ^ i.1.1 := by
  have hunit : b.finrankExpDef η * b.coreArithmeticDef_2306 η = 1 := (core_arithmetic_prop_lem_1332 hb.branch (fun _ => 0) η).unit
  have h_le_hyp_4568 := hb.artin_galois_ne_zero_lem_618 hxy (η := η)
  have he := hb.deriv_eq_lem_734 hxy
  set complexAnalyticDef_62 := aeval (aeval x (b.mvpolyPolyDef_630 η)) (b.denom η)
  set CoreArithmeticNs1036 := aevalAeval x y (derivative (b.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η)))
  set cof := aevalAeval x y (b.mvpolyPolyMvpolyDef_354 η)
  set P := aeval x (derivative (b.coreArithmeticDef_1302 η))
  set μ := aevalAeval x y (b.derivAbsDef_16 η)
  have key : CoreArithmeticNs1036 ^ s.σ.coreArithmeticDef_362 * (cof * algebraMap k K (b.coreArithmeticDef_2306 η) * P / complexAnalyticDef_62) = μ := by
    rw [← mul_div_assoc, div_eq_iff h_le_hyp_4568]
    calc CoreArithmeticNs1036 ^ s.σ.coreArithmeticDef_362 * (cof * algebraMap k K (b.coreArithmeticDef_2306 η) * P)
        = algebraMap k K (b.coreArithmeticDef_2306 η) * (cof * (CoreArithmeticNs1036 ^ s.σ.coreArithmeticDef_362 * P)) := by ring
      _ = algebraMap k K (b.finrankExpDef η * b.coreArithmeticDef_2306 η) * μ * complexAnalyticDef_62 := by rw [he, map_mul]; ring
      _ = μ * complexAnalyticDef_62 := by rw [hunit, map_one, one_mul]
  have core_arithmetic_eq_lem_15176 : (b.matrixDef_10 sc η).value_2 x y (.inl i) =
      algebraMap k K (sc (.inl i)) * aevalAeval x y (b.coreArithmeticDef_472 (s.coreArithmeticDef_2152 η) (s.basis i)) * cof ^ i.1.1 /
        complexAnalyticDef_62 ^ i.1.1 := by
    rw [ArtinGaloisNs1328.value_2, val_ne_zero_lem_52]
    simp [matrixDef_10, ArtinGaloisNs502.coreArithmeticDef_1188, complexAnalyticDef_62, cof, mul_assoc]
  rw [core_arithmetic_eq_lem_15176, deriv_eq_lem_634, ← key]
  calc algebraMap k K (sc (.inl i)) * aevalAeval x y (b.coreArithmeticDef_472 (s.coreArithmeticDef_2152 η) (s.basis i)) * cof ^ i.1.1 /
        complexAnalyticDef_62 ^ i.1.1 * (algebraMap k K (b.coreArithmeticDef_2306 η) * P * D x) ^ i.1.1
      = algebraMap k K (sc (.inl i)) * (aevalAeval x y (b.coreArithmeticDef_472 (s.coreArithmeticDef_2152 η) (s.basis i)) * D x ^ i.1.1) *
          (cof * algebraMap k K (b.coreArithmeticDef_2306 η) * P / complexAnalyticDef_62) ^ i.1.1 := by ring
    _ = _ := by rw [hh, mul_comm (i.1.1 : ℕ), pow_mul]; ring

end CoreArithmeticNs1012

end Arithmetic2.CurveReduction
