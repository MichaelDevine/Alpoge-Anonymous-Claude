module
public import Proofs.CoreArithmetic.MatrixLinearNs760MatrixCoeff10
public import Proofs.MatrixLinear.MatrixLinearNs760HelpersMatrixLinearNe
public import Proofs.MatrixLinear.MatrixLinearPolyNs2PolyMatrixCoeffEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure366Part2

@[expose] public section

open Polynomial MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.MatrixLinearNs760.ConvexMeasureNs1838
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.MatrixLinearNs760

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {F G : K[X]} {𝔟 : MatrixLinearNs1896 M}

theorem convex_measure_eq_lem_6864 (A : ℝ≥0) (x : M.F) {a : ℝ} (h₁ : -(A : ℝ) < a) (h₂ : a ≤ A) :
    (x.convex_measure_le_lem_8 A).step a = x.step a := by
  show (if a ≤ -(A : ℝ) then ⊤ else if a ≤ (A : ℝ) then x.step a else ⊥) = x.step a
  rw [if_neg (not_le.2 h₁), if_pos h₂]

theorem det_ne_zero_lem_130 : (matrixDef_26 ((0 : K) : OnePoint K)).det ≠ 0 := by
  have h : matrixDef_26 ((0 : K) : OnePoint K) = !![1, -0; 0, 1] := rfl
  rw [h, Matrix.det_fin_two_of]
  simp

theorem abelian_heights_le_of_prime_spectrum_val_lem (hFG : IsCoprime F G) (hδ : 1 ≤ natDegDef_16 F G)
    (hψ : coeffDef_78 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) :
    1 ≤ valPrimeSpectrumDef_6 ((0 : K) : OnePoint K) (natDegDef_16 F G) (convexMeasureDef_430 (coeffDef_78 F G ((0 : K) : OnePoint K)) F G) := by
  have h_ne_zero_hyp_1506 : G ≠ 0 := by
    rintro rfl
    have hu : IsUnit F := isCoprime_zero_right.1 hFG
    have h0 : natDegDef_16 F 0 = 0 := by simp [natDegDef_16, natDegree_eq_zero_of_isUnit hu]
    omega
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : G.eval 0 = 0 := by
    have h := hψ
    change artin_galois_eq_lem_56 (F.eval 0) (G.eval 0) = ((0 : K) : OnePoint K) at h
    unfold artin_galois_eq_lem_56 at h
    split_ifs at h with h0
    · exact absurd h (OnePoint.infty_ne_coe 0)
    · rcases div_eq_zero_iff.1 (OnePoint.coe_injective h) with h1 | h1
      · exact h1
      · exact absurd h1 h0
  rw [hψ]
  change 1 ≤ rootMultiplicity (0 : K) (G - C 0 * F)
  rw [map_zero, zero_mul, sub_zero]
  exact Polynomial.rootMultiplicity_pos'.2 ⟨h_ne_zero_hyp_1506, witt_subspace_prop_of_mvpoly_poly_lem_138⟩

def monoDef_20 (𝔟 : MatrixLinearNs1896 M) (z : M.F) (n : ℕ) (φ : ℝ) : ℝ :=
  𝔟.convex_measure_le_lem_46 (matrixDef_26 ((0 : K) : OnePoint K)) ((convexMeasureDef_366 z φ).convex_measure_le_lem_8 (n : ℝ≥0))

theorem coprime_mono_le_lem (𝔟 : MatrixLinearNs1896 M) (z : M.F) (n : ℕ) : Monotone (monoDef_20 𝔟 z n) := by
  intro φ φ' hφ
  refine MatrixLinearNs1896.convex_measure_eq_zero_lem_886 𝔟 det_ne_zero_lem_130 fun a => convex_measure_le_lem_2558 (fun b => ?_) _ a
  rw [convex_measure_eq_lem_932, convex_measure_eq_lem_932]
  exact z.anti (by linarith)

theorem convex_measure_le_of_coprime_sum_lem (hFG : IsCoprime F G) (hδ : 1 ≤ natDegDef_16 F G) (h_eq_hyp_258 : 𝔟.ConvexMeasureNs128)
    (hψ : coeffDef_78 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) {e : ℕ}
    (he : valPrimeSpectrumDef_6 ((0 : K) : OnePoint K) (natDegDef_16 F G) (convexMeasureDef_430 (coeffDef_78 F G ((0 : K) : OnePoint K)) F G) = e)
    (he1 : 1 ≤ e) (z : M.F) (n : ℕ) (θ : ℝ) :
    ∑ r : Fin e, monoDef_20 𝔟 z n ((((r : ℕ) : ℝ) + θ) / e) ≤
      monoDef_20 (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟) ((e : ℝ≥0) • z) (e * n) θ := by
  have hg := (det_ne_zero_lem_130 : (matrixDef_26 ((0 : K) : OnePoint K)).det ≠ 0)
  have heR : (0 : ℝ) < e := by exact_mod_cast he1
  have he0 : (e : ℝ≥0) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  have hL := MatrixLinearPolyNs2.matrix_linear_prop_of_coprime_sum_lem (𝔟 := 𝔟) hFG hδ hψ he n
    (fun r : Fin e => (convexMeasureDef_366 z ((((r : ℕ) : ℝ) + θ) / e)).convex_measure_le_lem_8 (n : ℝ≥0))
    ((convexMeasureDef_366 ((e : ℝ≥0) • z) θ).convex_measure_le_lem_8 ((e * n : ℕ) : ℝ≥0)) (by
      intro j hj r k hk hjk
      beta_reduce
      have hj' : (j : ℝ) < 2 * n := by exact_mod_cast hj
      have hk' : (k : ℝ) < 2 * ((e * n : ℕ) : ℝ) := by exact_mod_cast hk
      have h_lt_hyp_428 : (e : ℝ) * j + ((r : ℕ) : ℝ) ≤ k := by exact_mod_cast hjk
      have h1 : ((convexMeasureDef_366 z ((((r : ℕ) : ℝ) + θ) / e)).convex_measure_le_lem_8 (n : ℝ≥0)).step ((n : ℝ) - j) ≤
          z.step ((n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e) := by
        rw [convex_measure_eq_lem_6864 (n : ℝ≥0) (convexMeasureDef_366 z ((((r : ℕ) : ℝ) + θ) / e))
          (by push_cast; linarith) (by push_cast; linarith), convex_measure_eq_lem_932]
        exact z.anti (by linarith [Int.le_ceil ((n : ℝ) - j)])
      have h2 : z.step ((((e * n : ℕ) : ℝ) - k - θ) / e) ≤
          ((convexMeasureDef_366 ((e : ℝ≥0) • z) θ).convex_measure_le_lem_8 ((e * n : ℕ) : ℝ≥0)).step (((e * n : ℕ) : ℝ) - k) := by
        rw [convex_measure_eq_lem_6864 ((e * n : ℕ) : ℝ≥0) (convexMeasureDef_366 ((e : ℝ≥0) • z) θ)
          (by push_cast at hk' ⊢; linarith) (by push_cast; linarith), convex_measure_eq_lem_932]
        have hc : ⌈((e * n : ℕ) : ℝ) - (k : ℝ)⌉ = ((e * n : ℕ) : ℤ) - k := by
          rw [show ((e * n : ℕ) : ℝ) - (k : ℝ) = ((((e * n : ℕ) : ℤ) - k : ℤ) : ℝ) by push_cast <;> ring,
            Int.ceil_intCast]
        rw [hc, FilteredRingGrading.convex_measure_eq_lem_7182 he0]
        apply le_of_eq
        congr 1
        push_cast <;> ring
      have h3 : (((e * n : ℕ) : ℝ) - k - θ) / e ≤ (n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e := by
        have hd : (n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e - (((e * n : ℕ) : ℝ) - k - θ) / e =
            ((k : ℝ) - e * j - ((r : ℕ) : ℝ)) / e := by
          push_cast
          field_simp
          ring
        have h0 : 0 ≤ ((k : ℝ) - e * j - ((r : ℕ) : ℝ)) / e := div_nonneg (by linarith) heR.le
        linarith
      exact h1.trans ((z.anti h3).trans h2))
  unfold monoDef_20
  rw [MatrixLinearNs1896.convex_measure_eq_lem_4134 _ hg (convex_measure_iff_lem_168 _ θ (e * n)),
    Finset.sum_congr rfl fun r _ => MatrixLinearNs1896.convex_measure_eq_lem_4134 𝔟 hg (convex_measure_iff_lem_168 z _ n)]
  simp only [MatrixLinearNs1896.matrixDef_630]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    matrix_linear_eq_of_coprime_lem_6 hFG hδ h_eq_hyp_258]
  have h4 : (e : ℝ) * ((n : ℝ) * 𝔟.artinGaloisDef_56) = ((e * n : ℕ) : ℝ) * 𝔟.artinGaloisDef_56 := by push_cast; ring
  linarith

theorem integral_prop_of_mono_sum_lem {f : ℝ → ℝ} (hf : Monotone f) {e : ℕ} (he1 : 1 ≤ e) :
    (e : ℝ) * ∫ φ in (0 : ℝ)..1, f φ = ∑ r : Fin e, ∫ θ in (0 : ℝ)..1, f ((((r : ℕ) : ℝ) + θ) / e) := by
  have heR : (e : ℝ) ≠ 0 := by positivity
  have hr : ∀ r : ℕ, ∫ θ in (0 : ℝ)..1, f (((r : ℝ) + θ) / e) =
      (e : ℝ) * ∫ φ in ((r : ℝ) / e)..(((r + 1 : ℕ) : ℝ) / e), f φ := by
    intro r
    simp_rw [add_div]
    rw [intervalIntegral.integral_comp_add_div f heR, smul_eq_mul, zero_div, add_zero,
      show ((r : ℝ) / e + 1 / e) = ((r + 1 : ℕ) : ℝ) / e by push_cast; ring]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun k : ℕ => (k : ℝ) / e) (n := e) (fun k _ => hf.intervalIntegrable)
  simp only [Nat.cast_zero, zero_div, div_self heR] at hsum
  rw [← hsum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun r : ℕ => (e : ℝ) * ∫ φ in ((r : ℝ) / e)..(((r + 1 : ℕ) : ℝ) / e), f φ)]
  exact Finset.sum_congr rfl fun r _ => (hr r).symm

theorem convex_measure_le_of_coprime_lem (hFG : IsCoprime F G) (hδ : 1 ≤ natDegDef_16 F G) (h_eq_hyp_258 : 𝔟.ConvexMeasureNs128)
    (hψ : coeffDef_78 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) (z : M.F) :
    (valPrimeSpectrumDef_6 ((0 : K) : OnePoint K) (natDegDef_16 F G) (convexMeasureDef_430 (coeffDef_78 F G ((0 : K) : OnePoint K)) F G) : ℝ) * 𝔟.convex_measure_le_lem_46 (matrixDef_26 (coeffDef_78 F G ((0 : K) : OnePoint K))) z ≤
      (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).convex_measure_le_lem_46 (matrixDef_26 ((0 : K) : OnePoint K)) ((valPrimeSpectrumDef_6 ((0 : K) : OnePoint K) (natDegDef_16 F G) (convexMeasureDef_430 (coeffDef_78 F G ((0 : K) : OnePoint K)) F G) : ℝ≥0) • z) := by
  have he1 := abelian_heights_le_of_prime_spectrum_val_lem hFG hδ hψ
  obtain ⟨e, he⟩ : ∃ e, valPrimeSpectrumDef_6 ((0 : K) : OnePoint K) (natDegDef_16 F G)
      (convexMeasureDef_430 (coeffDef_78 F G ((0 : K) : OnePoint K)) F G) = e := ⟨_, rfl⟩
  rw [he] at he1 ⊢
  rw [hψ]
  have hg := (det_ne_zero_lem_130 : (matrixDef_26 ((0 : K) : OnePoint K)).det ≠ 0)
  have hint : ∀ n : ℕ, (e : ℝ) * 𝔟.convex_measure_le_lem_46 (matrixDef_26 ((0 : K) : OnePoint K)) (z.convex_measure_le_lem_8 (n : ℝ≥0)) ≤
      (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).convex_measure_le_lem_46 (matrixDef_26 ((0 : K) : OnePoint K))
        (((e : ℝ≥0) • z).convex_measure_le_lem_8 ((e * n : ℕ) : ℝ≥0)) := by
    intro n
    rw [MatrixLinearNs1896.integral_eq_lem_36 𝔟 hg z n, MatrixLinearNs1896.integral_eq_lem_36 _ hg _ (e * n)]
    have hmono : ∀ r : Fin e, Monotone fun θ : ℝ => monoDef_20 𝔟 z n ((((r : ℕ) : ℝ) + θ) / e) := by
      intro r a b hab
      apply coprime_mono_le_lem
      gcongr
    show (e : ℝ) * ∫ θ in (0 : ℝ)..1, monoDef_20 𝔟 z n θ ≤
      ∫ θ in (0 : ℝ)..1, monoDef_20 (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟) ((e : ℝ≥0) • z) (e * n) θ
    rw [integral_prop_of_mono_sum_lem (coprime_mono_le_lem 𝔟 z n) he1,
      ← intervalIntegral.integral_finset_sum fun r _ => (hmono r).intervalIntegrable]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Monotone.intervalIntegrable fun a b hab => Finset.sum_le_sum fun r _ => hmono r hab)
      (coprime_mono_le_lem _ _ _).intervalIntegrable fun θ _ => ?_
    exact convex_measure_le_of_coprime_sum_lem hFG hδ h_eq_hyp_258 hψ he he1 z n θ
  have h_tendsto_hyp_38 := (MatrixLinearNs1896.tendsto_eq_lem_314 𝔟 hg z).const_mul (e : ℝ)
  have h_tendsto_hyp_84 := (MatrixLinearNs1896.tendsto_eq_lem_314 (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟) hg ((e : ℝ≥0) • z)).comp
    (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n he1) tendsto_id)
  exact le_of_tendsto_of_tendsto' h_tendsto_hyp_38 h_tendsto_hyp_84 hint

end ArtinDedekindLSeries.MatrixLinearNs760.ConvexMeasureNs1838
