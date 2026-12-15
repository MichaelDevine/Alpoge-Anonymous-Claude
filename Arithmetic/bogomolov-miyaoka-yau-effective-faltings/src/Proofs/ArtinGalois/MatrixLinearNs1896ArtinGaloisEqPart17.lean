import Proofs.ArtinGalois.MatrixLinearNs1896ContainsSpecialLinear
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem artin_galois_eq_lem_9630 : IsCoreArithmeticEqPred3038 := by
  intro hO hS L Ω K _ _ _ _ _ t x ht hx B hB P h_eq_hyp_7050 hfP
  have := hx.closed
  obtain ⟨⟨o, -⟩, -⟩ := hO 1
  let e := Pi.basisFun K (Fin 1)
  let G : Finset (Fin 1 → K) := Finset.univ.biUnion fun i => (1 : Finset K).image (· • e i)
  have hch : Chain2 L Ω o G e (fun _ => core_arithmetic_eq_lem_154 K (1 : Finset K)) :=
    artin_galois_eq_lem_6624 (L := L) (Ω := Ω) o e (fun _ => 1) (fun _ => artin_galois_eq_lem_6482)
  have hs1 : CombinatoricsGraphNs772 L Ω (core_arithmetic_eq_lem_154 K (1 : Finset K)) 0 := fun V _ => by rw [artin_galois_eq_lem_4722, artin_galois_eq_lem_4268]
  have h1 : ∀ E, B (core_arithmetic_eq_lem_154 K (1 : Finset K)) E = 0 := fun E => by
    rw [hB.symm, PolynomialRingsChainNs4.right hB hs1.matrix_linear_prop_of_mvpoly_poly_lem_16 E, map_zero]
  set N := core_arithmetic_eq_lem_154 K (1 : Finset K) + P with hN
  have hfN : B (convex_measure_eq_lem_120 K t) N = B (convex_measure_eq_lem_120 K t) P := by
    rw [hN, map_add, hB.symm (convex_measure_eq_lem_120 K t), h1, zero_add]
  have hNN : B N N = B P P := by
    rw [hN, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h1, h1, hB.symm P, h1]; ring
  have hmono : ∀ m : ℕ, mono (fun _ : Fin 1 => N) (Finsupp.single 0 m) = (m : ℚ) • N := fun m => by
    simp [mono]
  obtain ⟨C, hC⟩ := hS L Ω K t x ht hx B hB (Fin 1 → K) (Fin 1) o G e _ hch ⟨0⟩ P
  obtain ⟨m, hm⟩ := exists_nat_gt (|C| / B (convex_measure_eq_lem_120 K t) P + 2 * |C| / B P P + 1)
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 ≤ |C| / B (convex_measure_eq_lem_120 K t) P := div_nonneg (abs_nonneg _) hfP.le
    have : 0 ≤ 2 * |C| / B P P := div_nonneg (by positivity) h_eq_hyp_7050.le
    linarith
  have h_le_hyp_14552 : |C| < m * B (convex_measure_eq_lem_120 K t) P := by
    have : |C| / B (convex_measure_eq_lem_120 K t) P < m := by
      have : 0 ≤ 2 * |C| / B P P := div_nonneg (by positivity) h_eq_hyp_7050.le
      linarith
    rwa [div_lt_iff₀ hfP] at this
  have h_abs_le_hyp_60 : 2 * |C| < m * B P P := by
    have : 2 * |C| / B P P < m := by
      have : 0 ≤ |C| / B (convex_measure_eq_lem_120 K t) P := div_nonneg (abs_nonneg _) hfP.le
      linarith
    rwa [div_lt_iff₀ h_eq_hyp_7050] at this
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : IsMvpolyPolyFinrankExistsPred102 o m {Finsupp.single (0 : Fin 1) m} := by
    intro α hα
    rw [Finset.mem_singleton] at hα
    subst hα
    refine ⟨by simp, fun β hβ _ => ?_⟩
    rw [Finset.mem_singleton]
    refine Finsupp.ext fun i => ?_
    rw [Fin.fin_one_eq_zero i]
    simpa [Fin.sum_univ_one] using hβ
  have hmo : ∀ α ∈ ({Finsupp.single (0 : Fin 1) m} : Finset (Fin 1 →₀ ℕ)),
      mono (fun i => core_arithmetic_eq_lem_154 K (1 : Finset K) + P) α = (m : ℚ) • N := by
    intro α hα
    rw [Finset.mem_singleton] at hα
    subst hα
    exact hmono m
  obtain ⟨φ, hφ, hsym⟩ := hC m _ polynomial_rings_le_of_mvpoly_poly_lem_152 (fun α hα => by
      rw [hmo α hα, map_smul, Rat.smul_def, hfN]
      have := le_abs_self C
      push_cast
      nlinarith [abs_nonneg C]) (by
      rw [Finset.sum_congr rfl fun α hα => by rw [hmo α hα], Finset.sum_singleton, Finset.card_singleton]
      simp only [map_smul, LinearMap.smul_apply, Rat.smul_def, hNN]
      have := le_abs_self C
      push_cast
      nlinarith [abs_nonneg C])
  have hG : (G : Set (Fin 1 → K)) = {e 0} := by
    ext w
    simp [G]
  have h_closed_hyp_32 : (matrix_linear_prop_of_mvpoly_poly_lem_16 e '' (G : Set (Fin 1 → K))) ^ m = {X 0 ^ m} := by
    rw [hG, Set.image_singleton, Set.singleton_pow]
    simp [matrix_linear_prop_of_mvpoly_poly_lem_16, e]
  have mvpoly_poly_submodule_exists_lem_6 := submodule_mem_lem_4 (hsym ⊤ artin_galois_eq_lem_1272)
  rw [h_closed_hyp_32, Submodule.mem_span_singleton] at mvpoly_poly_submodule_exists_lem_6
  obtain ⟨a, ha⟩ := mvpoly_poly_submodule_exists_lem_6
  have ha0 : a ≠ 0 := by rintro rfl; exact hφ (by rw [← ha, zero_smul])
  have matrix_linear_eq_lem_10524 : φ.coeff (Finsupp.single 0 m) = a := by
    rw [← ha, coeff_smul, X_pow_eq_monomial, coeff_monomial, if_pos rfl, smul_eq_mul, mul_one]
  have hE : EffectiveForm L Ω ((m : ℚ) • P) := by
    refine val_ne_zero_lem_58.mpr ⟨a, ha0, fun V hV => ?_⟩
    have h2 := polynomial_rings_iff_lem_6 (lcoeff K (Finsupp.single (0 : Fin 1) m)) (hsym V hV)
    rw [h_closed_hyp_32, Set.image_singleton] at h2
    have h3 : lcoeff K (Finsupp.single (0 : Fin 1) m) (X 0 ^ m) = 1 := by
      rw [lcoeff_apply, X_pow_eq_monomial, coeff_monomial, if_pos rfl]
    rw [h3] at h2
    have h4 := val_le_lem (S := {1}) (γ' := 1) (fun s hs => by rw [Set.mem_singleton_iff.mp hs, map_one]) h2
    rwa [lcoeff_apply, matrix_linear_eq_lem_10524, mul_one] at h4
  have hm0 : (m : ℚ) ≠ 0 := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this.ne'
  have := artin_galois_eq_lem_7022 (q := 1 / (m : ℚ)) (by positivity) hE
  rwa [smul_smul, one_div, inv_mul_cancel₀ hm0, one_smul] at this

end Arithmetic2.Parshin.MatrixLinearNs1896
