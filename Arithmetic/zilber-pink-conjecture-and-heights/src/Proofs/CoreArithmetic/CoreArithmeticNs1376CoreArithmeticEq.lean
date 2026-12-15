import Proofs.LinearRecurrence.CoreArithmeticNs1376LinearRecurrenceDvd
import Proofs.ArtinGalois.CoreArithmeticInjNsArtinGaloisEq

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs1376
open Matrix Complex MatrixLinearNs2372.PolynomialRingsNs244
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108

theorem core_arithmetic_eq_lem_14768 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (matrix_linear_le_lem_378 : IsArtinGaloisLtPred84) (aut : F.IsArtinGaloisExistsPred448) (sys : IsCoreArithmeticLtPred76) : IsPrimeValExistsPred18 := by
  rintro g M lv c₀ τ k 𝔥 N₀ v l a₁ O z π ⟨hτ, fd, h_step_hyp_41874, rk⟩ n0 a p lp lt v1 h_step_hyp_20790 h_eq_hyp_8246 h_val_lt_hyp_20 IsMatrixLinearLePred76 coeffDef_70 la
  obtain ⟨𝒯, ⟨M0, d, -⟩, -⟩ := lv.2.1
  have : NumberField k := ⟨⟩
  have convexMeasureDef_642 := lp.pos
  have : NeZero l := ⟨convexMeasureDef_642.ne'⟩
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 d; omega)
  obtain ⟨S, H⟩ := artin_galois_prop_lem_422 sys convexMeasureDef_642 hτ n0
  rw [← Nat.cast_mul] at v1
  have polynomial_rings_eq_lem_1228 := core_arithmetic_eq_of_matrix_lem_328 O (Dvd.intro_left M rfl) v1
  have v2 : O.valuation 2 = 1 := core_arithmetic_eq_of_matrix_lem_328 O (a := 2) ((Dvd.dvd.trans (by norm_num) d).mul_right l) v1
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π convexMeasureDef_642
  have t0 : t ≠ 0 := by rintro rfl; exact h_eq_hyp_8246 (zero_pow convexMeasureDef_642.ne')
  have ta := (CoreArithmeticInjNs.artin_galois_exists_lem_354 k h_step_hyp_20790).of_pow convexMeasureDef_642
  obtain ⟨q, q0, polynomialRingsDef_1212⟩ := CoreArithmeticInjNs.val_ne_zero_lem_76 O (CoreArithmeticInjNs.artin_galois_exists_lem_354 k h_step_hyp_20790) h_eq_hyp_8246 h_val_lt_hyp_20
  rw [map_pow] at h_val_lt_hyp_20 IsMatrixLinearLePred76 coeffDef_70
  have witt_subspace_prop_lem_328 : O.valuation t < 1 := (pow_lt_one_iff_of_nonneg zero_le' convexMeasureDef_642.ne').1 h_val_lt_hyp_20
  obtain ⟨σ, fx, polynomial_rings_eq_lem_5384, ne⟩ := CoreArithmeticInjNs.polynomial_rings_eq_zero_of_inj_lem_4 k (CoreArithmeticInjNs.artin_galois_eq_lem_3544 aut) O q0 polynomialRingsDef_1212 ta fun b hb e =>
    (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 t0)) witt_subspace_prop_lem_328 lp.one_lt).not_ge (e ▸ IsMatrixLinearLePred76 b hb (e ▸ witt_subspace_prop_lem_328))
  have pr := artin_galois_eq_lem_9808 convexMeasureDef_642
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ t / t) (by
    rw [div_pow, ← map_pow, fx _ h_step_hyp_20790, div_self h_eq_hyp_8246])
  have hi1 : ex (1 / l) ^ i ≠ 1 := fun e => ne ((div_eq_one_iff_eq t0).1 (hi ▸ e))
  obtain ⟨u, mk, matrix_linear_eq_lem_2250, κ, hκ⟩ := artin_galois_eq_lem_6502 g M lv σ c₀ τ hτ τ hτ n0 (fx _ h_step_hyp_41874) fun c => fx _ (rk c₀ c)
  have contDef_4 : 0 < 32 * l ^ 2 := by positivity
  have h_coprime_hyp_6 : TensorLiouvilleNs68 32 (u 32) 1 := by
    have : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 lv.1
    exact polynomial_rings_dvd_lem_58 (mk.core_arithmetic_ne_zero_lem_468 _ _ (by omega) this) (matrix_linear_eq_lem_9064 this matrix_linear_eq_lem_2250)
  have cm := linear_recurrence_eq_lem_282 (mk.core_arithmetic_ne_zero_lem_468 (2 * l * l) _ contDef_4 ⟨16, by ring⟩) (matrix_linear_le_lem_378 g σ τ u 𝔥 N₀ v mk
    (.inl (polynomial_rings_dvd_lem_58 (mk.core_arithmetic_ne_zero_lem_468 4 32 (by norm_num) (by norm_num)) (matrix_linear_eq_lem_9064 (by norm_num) h_coprime_hyp_6))) a p _ (by positivity))
  replace h_coprime_hyp_6 := polynomial_rings_dvd_lem_58 (polynomial_rings_eq_lem_6244 (mk.core_arithmetic_ne_zero_lem_468 _ _ contDef_4 (Dvd.intro _ rfl))) h_coprime_hyp_6
  have IsMatrixSumEqPred2 : PolynomialRingsNs2078 (32 * l ^ 2) (u (32 * l ^ 2)) := by
    obtain ⟨m, h1, h2⟩ := mk.mul _ contDef_4
    have p1 := artin_galois_eq_lem_9808 contDef_4
    rw [core_arithmetic_eq_of_val_lem_6 polynomial_rings_eq_lem_5384 (by
      rw [show ((32 * l ^ 2 : ℕ) : ℂ) = 2 ^ 5 * l ^ 2 by push_cast; ring, map_mul, map_pow, map_pow, v2, polynomial_rings_eq_lem_1228]
      simp) p1.pow_eq_one, div_eq_mul_one_div (m : ℂ), CoreArithmeticInjNs.artin_galois_ne_zero_lem_124] at h1
    obtain ⟨c, hc⟩ := (p1.zpow_eq_one_iff_dvd (m - 1)).1 (by
      rw [zpow_sub_one₀ (torus_fourier_ne_zero_lem_4 _), ← h1, mul_inv_cancel₀ (torus_fourier_ne_zero_lem_4 _)])
    exact polynomial_rings_dvd_lem_58 h2 (CoreArithmeticInjNs.matrix_eq_lem_1104.2 ⟨c • J (Fin g) ℤ, by rw [smul_smul, ← hc, sub_smul, one_smul]; abel⟩)
  replace hκ := hκ l _ contDef_4 dvd_rfl
  generalize u (32 * l ^ 2) = h at *
  obtain ⟨h', -, core_arithmetic_le_lem_2850⟩ := linear_recurrence_exists_lem_16 (K := l) (matrix_linear_eq_lem_9064 ⟨32 * l, by ring⟩ IsMatrixSumEqPred2)
  obtain ⟨m, lm, hm⟩ := linear_recurrence_dvd_of_matrix_prime_lem lp (by simp; omega) (IsUnit.of_mul_eq_one _ core_arithmetic_le_lem_2850)
  obtain ⟨N, hN⟩ := CoreArithmeticInjNs.matrix_eq_lem_1104.1 (CoreArithmeticInjNs.artin_galois_prop_lem_2160 lo (A := h ^ (m * l * (8 * M ^ 2)))
    (by rw [matrix_eq_lem_1104] at h_coprime_hyp_6 ⊢; rw [map_pow, h_coprime_hyp_6, map_one, one_pow]) (polynomial_rings_eq_lem_5264 _ _)
    (by rw [matrix_eq_lem_1104, map_pow, pow_mul, hm, one_pow, map_one]))
  have coreArithmeticDef_782 : h ^ (m * l * (8 * M ^ 2)) = 1 + (2 * l : ℤ) • (16 : ℤ) • N := by rw [hN]; push_cast; module
  have combinatoricsGraphDef_494 : PolynomialRingsNs2078 (2 * l * l) h := matrix_linear_eq_lem_9064 ⟨16, by ring⟩ IsMatrixSumEqPred2
  have it : ∀ n x, σ^[n] (subsetEqualIndicator l c₀ τ x) = (ex (1 / (8 * M ^ 2)) ^ κ) ^ n * subsetEqualIndicator l c₀ τ (h ^ n *ᵥ x) := fun n x => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_pow, fx _ h_step_hyp_41874, hκ, mulVec_mulVec, ← pow_succ',
        ← mul_assoc, ← pow_succ]
  have matrix_linear_mem_lem_1776 : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    exact_mod_cast (artin_galois_eq_lem_9808 (show 0 < 8 * M ^ 2 by positivity)).pow_eq_one
  refine ⟨(16 : ℤ) • N, (i * (m * (8 * M ^ 2)) * a₁ : ℕ), fun e => ?_,
    linear_recurrence_prop_lem_156 convexMeasureDef_642 (coreArithmeticDef_782 ▸ abs_eq_lem_894 combinatoricsGraphDef_494 _) (coreArithmeticDef_782 ▸ linear_recurrence_eq_lem_892 combinatoricsGraphDef_494 cm _), fun b η D j ⟨CoreArithmeticNs646, core_arithmetic_eq_lem_15176⟩ => ?_⟩
  · have MvpolyPolyCardStruct14 : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd M0 e; omega
    have h_dvd_hyp_108 : ¬ l ∣ 8 := fun e => MvpolyPolyCardStruct14 (e.trans (Dvd.dvd.trans (by norm_num) lv.1))
    exact lp.not_dvd_mul (lp.not_dvd_mul   (fun e => hi1 ((pr.pow_eq_one_iff_dvd i).2 e))
      (lp.not_dvd_mul lm (lp.not_dvd_mul   h_dvd_hyp_108 fun e => MvpolyPolyCardStruct14 (lp.dvd_of_dvd_pow e)))) la (Int.natCast_dvd_natCast.1 e)
  · rw [coeffDef_70, ← pow_mul, ← pow_mul] at core_arithmetic_eq_lem_15176
    obtain ⟨c, s, hs, e⟩ := core_arithmetic_prop_of_prime_lem_8 (q := coreArithmeticDef_62 (((16 : ℤ) • N) *ᵥ b) b) (n := m * l * (8 * M ^ 2)) polynomial_rings_eq_lem_5384 lp polynomial_rings_eq_lem_1228 t0 ta
      (core_arithmetic_prop_lem_298 M0 d convexMeasureDef_642 S (fun c => CoreArithmeticInjNs.artin_galois_exists_lem_354 k (rk c₀ c)) _) pr.pow_eq_one hi1
      (by rw [hi, div_mul_cancel₀ _ t0]) (by
        have e1 : ∀ x, h ^ (m * l * (8 * M ^ 2)) *ᵥ x = x + (4 * (2 * l) : ℤ) • (4 : ℤ) • N *ᵥ x := fun x => by
          rw [coreArithmeticDef_782, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec]; module
        rw [it, pow_right_comm, pow_mul', matrix_linear_mem_lem_1776, one_pow, one_pow, one_mul, e1, CoreArithmeticInjNs.core_arithmetic_eq_lem_23608 S, ← CoreArithmeticInjNs.artin_galois_ne_zero_lem_366 convexMeasureDef_642.ne']
        congr 1
        refine CoreArithmeticInjNs.matrix_linear_eq_lem_12598 S (8 * coreArithmeticDef_62 (N *ᵥ b) η + 8 * coreArithmeticDef_62 (N *ᵥ η) b + 4 * l * coreArithmeticDef_62 (N *ᵥ η) η) ?_
        simp only [smul_mulVec, mulVec_add, mulVec_smul, CoreArithmeticInjNs.matrix_linear_eq_lem_7984, CoreArithmeticInjNs.matrix_linear_eq_lem_2212, CoreArithmeticInjNs.matrix_linear_eq_lem_5892, CoreArithmeticInjNs.matrix_linear_eq_lem_10496]
        ring) CoreArithmeticNs646 core_arithmetic_eq_lem_15176
    exact ⟨c, s, hs, by rw [← e]; push_cast; ring⟩

end MatrixLinearNs2372.CoreArithmeticNs1376
