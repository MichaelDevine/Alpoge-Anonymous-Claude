import Proofs.MatrixLinear.MatrixLinearNs1854MatrixLinearExists
import Proofs.CombinatoricsGraph.TMatrixAbsLe
import Proofs.MatrixLinear.MatrixLinearNs790CardAbsEq
import Proofs.CoreArithmetic.MatrixLinearNs790CoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart10
import Proofs.CoreArithmetic.MatrixLinearNs1854CoreArithmetic3652

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem finrank_exists_lem_56 (matrix_linear_eq_lem_266 : CombinatoricsGraphNs1000) (finrank_eq_lem_10 : MatrixLinearNs756) : CoreArithmeticNs1418.IsAbelianHeightsLePred10 := by
  intro g M R₀ hR hκ hM h_lt_hyp_276 norm_le_lem_740 lt ht
  have key : ∀ r : ℕ, ∃ b : ℕ, b ≤ CoreArithmeticNs1418.absDef_436 (99 * r) R₀ ∧ ∀ (τ : ArtinGaloisNs1088 g) k, ArtinGaloisNs846 M k τ → Module.finrank ℚ (submoduleDef_14 τ) < r →
      ∃ N, CoreArithmeticNs2664 τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, matrix_linear_eq_lem_13958⟩ : ∃ a, a = ((1 + R₀ + 1 + 1 + 1) * R₀ +
        (R₀ + (1 + (R₀ + 1 + 1) * R₀ + 1 + 1) * b + 1 + 1 + 1) * R₀) := ⟨_, rfl⟩
      have hb := matrix_linear_le_of_log_lem_6 a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, CoreArithmeticNs1418.core_arithmetic_le_lem_3878 hR (by
        rw [matrix_linear_eq_lem_13958]; have := CoreArithmeticNs1418.core_arithmetic_le_lem_5336 (99 * r) R₀; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14), fun τ k hk hr => ?_⟩
      clear β
      have e := (matrix_linear_eq_lem_266 g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, polynomial_rings_exists_of_coeff_lem_6, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := norm_le_lem_740 τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((matrix_linear_le_lem_414 (by positivity)
          (matrix_linear_le_lem_944 p2 (matrix_linear_le_lem_944 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((matrix_linear_eq_lem_266 g τ hk.1).2.2.2.2 𝔫 polynomial_rings_exists_of_coeff_lem_6 nm nn) nm n0 nd
        obtain ⟨N₁, c1, mvpoly_poly_eq_lem_1986⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (R₀ + 1 + 1) * R₀) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ R₀ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (matrix_linear_le_lem_414 (by positivity) (matrix_linear_le_lem_944 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast mvpoly_poly_eq_lem_1986).trans
          (matrix_linear_le_lem_414 (by positivity) (matrix_linear_le_lem_944 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ R₀ by exact_mod_cast hN').trans ((matrix_linear_le_lem_414 (by positivity)
          (matrix_linear_le_lem_944 p2 (matrix_linear_le_lem_944 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (Module.finrank ℚ (AbelianHeightsNs14 g ℚ) + 1)
  replace β := β.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_2260 (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (by
    simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)))
  have β' : (8 * M ^ 2 + 2) ^ b ≤ CoreArithmeticNs1418.E 3 R₀ := CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) hR (by have := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 h_lt_hyp_276; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)
  intro d τ hτ hd
  obtain ⟨d0, k, hk, IsHasSumEqPred⟩ := finrank_eq_lem_10.1 g M d τ hM hτ hd
  obtain ⟨N, ⟨𝔥, a, D⟩, hN⟩ := key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (submoduleDef_14 τ).toSubmodule))
  refine ⟨𝔥, N, a.1, (matrix_linear_eq_lem_266 g τ hτ).2.1 𝔥 a, D,
    hN.trans (le_trans ?_ (Nat.mul_le_mul β' (Nat.pow_le_pow_right d0 (CoreArithmeticNs1418.up β))))⟩
  clear β β'
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem matrix_linear_exists_lem_1280 (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_3346 : PolynomialRingsNs1912) (abs_lt_lem_182 : IsArtinGaloisMemPred32) (d2 : MatrixLinearNs90) (d0 : MatrixLinearNs790.CoreArithmeticNs646) (d3 : MatrixLinearNs790.MatrixLinearNs238) (matrix_linear_eq_lem_8308 : MatrixLinearNs790.MatrixCardAbsStruct2)
    (polynomial_rings_le_lem_1128 : IsArtinGaloisMemPred24) (c2 : MatrixLinearNs790.MatrixStruct112) (g2 : MatrixLinearNs68) (coreArithmeticDef_2204 : ArtinGaloisNs2546) (artin_galois_eq_lem_10278 : ArtinGaloisNs678) (artin_galois_eq_lem_1364 : CoreArithmeticNs1418.IsFinrankAbsLePred4) (matrix_linear_eq_lem_266 : CombinatoricsGraphNs1000) (matrix_linear_eq_lem_11610 : IsCoreArithmeticExistsPred64) {g M R₀ : ℕ}
    (G : CoreArithmeticNs1418.CoreArithmeticNs3170 g M R₀) : ∃ e, e ≤ CoreArithmeticNs1418.E 15 R₀ ∧ CoreArithmeticNs1418.PolynomialRingsNs2324 g M e := by
  obtain ⟨hR, hκ⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_2772 G
  obtain ⟨c, -, -, mvpoly_poly_eq_lem_1066, c0, hcR, B, red, -⟩ := CoreArithmeticNs1418.exp_norm_sum_exists_lem G
  have hM := G.polynomial_rings_prop_lem_952.1
  have g1 := matrix_linear_exists_lem_1412 polynomial_rings_le_lem_1128 abs_lt_lem_182 c2 hM G.polynomial_rings_prop_lem_952.2.1 B G.galois_mem_lem_4
  generalize IsCoreArithmeticIffPred24 g M = 𝒯 at B
  replace artin_galois_eq_lem_1364 := artin_galois_eq_lem_1364 g M R₀ G
  rw [← mvpoly_poly_eq_lem_1066] at artin_galois_eq_lem_1364
  obtain ⟨m, rfl⟩ := G.polynomial_rings_prop_lem_952.2.1
  obtain ⟨C, polynomialRingsDef_244⟩ : ∃ C : ℝ, C = CoreArithmeticNs1418.E 4 R₀ := ⟨_, rfl⟩
  obtain ⟨n, h_le_hyp_11092, hn⟩ : ∃ n : ℕ, n ≤ CoreArithmeticNs1418.E 5 R₀ ∧ |C| + (g + Fintype.card (artinGaloisDef_1040 g)) < 2 ^ n := ⟨_, le_rfl,
    CoreArithmeticNs1418.card_le_lem_830 (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 4) hR (by rw [polynomialRingsDef_244]; have := le_refl (CoreArithmeticNs1418.E 4 R₀); have := CoreArithmeticNs1418.up (k := 4) (CoreArithmeticNs1418.card_abs_le_lem_14 hR hκ); have := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 4 hκ; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))⟩
  rw [← polynomialRingsDef_244] at artin_galois_eq_lem_1364
  obtain ⟨κ, h_le_hyp_1686, matrix_linear_eq_lem_11610⟩ := matrix_linear_eq_lem_11610 g c c0 R₀ hR hκ hcR
  obtain ⟨a, h_card_le_hyp_254, matrix_linear_eq_lem_8308⟩ := matrix_linear_eq_lem_8308 (artinGaloisDef_1040 g) _ (hR.E 1) (CoreArithmeticNs1418.card_abs_le_lem_14 hR hκ)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_card_le_hyp_254
  suffices h : ∀ (τ : ArtinGaloisNs1088 g) k η, CombinatoricsGraphNs10 c τ → ArtinGaloisNs846 (4 * m) k τ → PolynomialRingsNs56 (4 * m) k τ η → ∃ N, CoreArithmeticNs2664 τ N ∧
      (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ (((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ) by
    refine ⟨((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ, CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 14) hR (by have := CoreArithmeticNs1418.up (k := 14) h_le_hyp_11092; have := CoreArithmeticNs1418.up (k := 14) h_card_le_hyp_254; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14),
      fun τ k η hk hh => ?_⟩
    obtain ⟨γ, hγ⟩ := red τ hk.1
    have t := (artin_galois_eq_lem_10278 g γ τ).2 _ c 𝒯 k B hM hk
    obtain ⟨N, cN, hN⟩ := h _ k η hγ t.1 (t.2 η hh)
    exact ⟨N, matrix_linear_eq_lem_4446 sqrtNormIntegralDef γ hk.1 ▸ (artin_galois_eq_lem_10278 g γ⁻¹ _).1 N cN, hN⟩
  clear h_le_hyp_11092 h_le_hyp_1686 h_card_le_hyp_254 polynomialRingsDef_244 mvpoly_poly_eq_lem_1066 hcR hκ hR G
  intro τ k η hr hk hh
  have matrix_eq_zero_lem_168 := artin_galois_eq_lem_1364 τ k η hr hk hh
  obtain ⟨val_fld_3528, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (matrix_linear_eq_lem_266 g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (core_arithmetic_le_lem_6338 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (abs_lt_lem_182 g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := matrix_linear_ne_zero_lem_140 m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-artinGaloisDef_132 τ) _ s s0).2.1 g (d2 g τ hk.1)) hI val_fld_3528 (fun c => by
    have : (s • IsArtinGaloisLePred46 τ) (MatrixLinearNs790.det_eq_lem_278 c) = s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [matrix_linear_eq_zero_of_mvpoly_poly_lem_124, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [MatrixLinearNs790.det_eq_lem_278]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have h_finrank_le_hyp_128 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := matrix_linear_eq_lem_8308 _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (abs_lt_lem_182 g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (matrix_eq_zero_lem_168 i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((val_fld_3346 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-artinGaloisDef_132 τ) _ _ t0).2.2 _ _ ((d0 _ _ (-artinGaloisDef_132 τ) _ s s0).2.2 _ _ fun σ hσ N MatrixLinearNs996 => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have val_iff_lem_160 : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (coreArithmeticDef_2204 g σ τ u N mk MatrixLinearNs996).1, fun ψ h i j => val_iff_lem_160.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((coreArithmeticDef_2204 g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => val_iff_lem_160.trans (h.2 i j)⟩))
  obtain ⟨N', cN, hN'⟩ := matrix_linear_eq_lem_11610 𝔩 τ N _ hr hl hN bN S
  refine ⟨N', cN, hN'.trans ?_⟩
  have p2 : 2 ≤ Module.finrank ℚ k + η + 2 := by linarith
  have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have combinatorics_graph_eq_lem_5482 : η ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have polynomialRingsDef_452 : (Module.finrank ℚ k + 1) * η + 1 ≤ (Module.finrank ℚ k + η + 2) ^ 2 := by nlinarith
  generalize Module.finrank ℚ k + η + 2 = p at p2 pd combinatorics_graph_eq_lem_5482 polynomialRingsDef_452 ⊢
  have p1 : 2 ≤ p ^ 1 := by simpa
  have suppCoeffSumDef_2 : (2 : ℝ) ^ n ≤ p ^ n := pow_le_pow_left₀ (by norm_num) p2 n
  have matrixLinearDef_936 : (0 : ℝ) ≤ g + Fintype.card (artinGaloisDef_1040 g) := by positivity
  refine matrix_linear_le_lem_414 (by positivity) (matrix_linear_le_lem_944 p2 (matrix_linear_le_lem_414 (by positivity) (matrix_linear_le_lem_944 p2 (matrix_linear_le_lem_944 p2
    (matrix_linear_le_lem_944 p2 pd ?_) ?_) p1) _) p1) _
  · rw [add_assoc]
    exact matrix_linear_le_lem_944 p2 combinatorics_graph_eq_lem_5482 (by linarith [abs_nonneg C])
  · rw [pow_add]
    exact mul_le_mul (by linarith) polynomialRingsDef_452 x0 (by positivity)

theorem matrix_linear_exists_lem_240 (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_3436 : MatrixLinearNs2856) (val_fld_5530 : ArtinGaloisNs2432) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) (inj_eq_lem_382 : CoreArithmeticNs1418.IsAbelianHeightsLePred70) (abs_lt_lem_182 : IsArtinGaloisMemPred32) (polynomial_rings_le_lem_1128 : IsArtinGaloisMemPred24)
    (c2 : MatrixLinearNs790.MatrixStruct112) (matrix_linear_ne_zero_lem_38 : MatrixLinearNs790.SubmoduleMatrixCardStruct14) (artin_galois_eq_lem_10278 : ArtinGaloisNs678) (artin_galois_eq_lem_4184 : IsCoreArithmeticExistsPred248) (t1 : PolynomialRingsNs120) (t2 : MatrixLinearNs352) (matrix_linear_le_lem_2088 : IsCardAbsExistsPred16) (matrix_linear_lt_lem_352 : IsFinrankCardExistsPred16) (matrix_linear_eq_lem_12402 : PolynomialRingsNs16) {g M R₀ : ℕ}
    (G : CoreArithmeticNs1418.CoreArithmeticNs3170 g M R₀) : ∃ e, e ≤ CoreArithmeticNs1418.E 16 R₀ ∧ CoreArithmeticNs1418.MatrixLinearNs514 g M e := by
  obtain ⟨hR, hκ⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_2772 G
  obtain ⟨c, -, -, mvpoly_poly_eq_lem_1066, c0, hcR, B, red, -⟩ := CoreArithmeticNs1418.exp_norm_sum_exists_lem G
  have hM := G.polynomial_rings_prop_lem_952.1
  have g1 := matrix_linear_exists_lem_1412 polynomial_rings_le_lem_1128 abs_lt_lem_182 c2 hM G.polynomial_rings_prop_lem_952.2.1 B G.galois_mem_lem_4
  generalize IsCoreArithmeticIffPred24 g M = 𝒯 at B
  obtain ⟨C, A, h_le_hyp_11092, hA, inj_eq_lem_382⟩ : ∃ (C : ℝ) (A : ℕ), A ≤ CoreArithmeticNs1418.E 12 R₀ ∧ C ≤ A ∧ CoreArithmeticNs1418.MatrixLinearNs1524 g c C :=
    ⟨_, _, le_rfl, le_rfl, inj_eq_lem_382 g c R₀ hR hκ c0 hcR⟩
  obtain ⟨κ, h_le_hyp_1686, matrix_linear_le_lem_2088⟩ := matrix_linear_le_lem_2088 g c c0 R₀ hR hκ hcR
  obtain ⟨C₄, h_card_le_hyp_254, matrix_linear_lt_lem_352⟩ := matrix_linear_lt_lem_352 g M c 𝒯 B hM R₀ hR G.le.1 G.le.2
  obtain ⟨κ', h_finrank_hyp_72, matrix_linear_prop_lem_1706⟩ := T.combinatorics_graph_exists_lem_446 sqrtNormIntegralDef core_arithmetic_le_lem_2090 val_fld_3436 val_fld_5530 complex_analytic_eq_lem_634 matrix_linear_ne_zero_lem_38 artin_galois_eq_lem_10278 artin_galois_eq_lem_4184 c0 red hR hκ hcR
  refine ⟨C₄ + (Fintype.card (artinGaloisDef_1040 g) ^ 6 * A ^ 2 + 4 + 1) * κ + κ', CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 15) hR (by have := CoreArithmeticNs1418.up (k := 15) h_le_hyp_11092; have := CoreArithmeticNs1418.up (k := 15) h_card_le_hyp_254; have := CoreArithmeticNs1418.up (k := 15) h_finrank_hyp_72; have := CoreArithmeticNs1418.up (k := 15) (CoreArithmeticNs1418.card_abs_le_lem_14 hR hκ); repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14),
    fun τ₀ k h_step_hyp_17132 X hk₀ h_lt_hyp_1476 h_le_hyp_12506 prop_fld_266 h_step_hyp_37660 => ?_⟩
  clear h_le_hyp_11092 h_le_hyp_1686 h_card_le_hyp_254 h_finrank_hyp_72 mvpoly_poly_eq_lem_1066 hcR hκ hR G
  obtain ⟨γ, hr⟩ := red τ₀ hk₀.1
  have hk := ((artin_galois_eq_lem_10278 g γ τ₀).2 M c 𝒯 k B hM hk₀).1
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := complex_analytic_eq_lem_634 g _ ((sqrtNormIntegralDef g).2.1 γ).1
  obtain ⟨𝔫, val_lt_lem_128⟩ := e1 h_step_hyp_17132
  have cm := (e2 τ₀ hk₀.1).1
  have convexMeasureDef_126 := ((matrix_linear_eq_lem_9940 _ _ val_lt_lem_128).2.2 τ₀ hk₀.1).2.1 h_lt_hyp_1476
  have de := (matrix_linear_eq_lem_9940 _ _ val_lt_lem_128).2.1 γ rfl X h_step_hyp_37660
  have polynomial_rings_iff_lem_218 := (matrix_linear_eq_lem_9940 _ _ cm).1
  have fn := (matrix_linear_eq_lem_9940 _ _ val_lt_lem_128).1
  rw [← (sqrtNormIntegralDef g).1] at cm convexMeasureDef_126 polynomial_rings_iff_lem_218
  have back := fun N h => matrix_linear_eq_lem_4446 sqrtNormIntegralDef γ hk₀.1 ▸ (artin_galois_eq_lem_10278 g γ⁻¹ (arithmeticAction γ.1 τ₀)).1 N h
  have core_arithmetic_iff_lem_206 : combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 γ⁻¹.1 = 1 := mul_eq_one_comm.1 (matrix_mem_lem_264 γ)
  have le : 𝔫 ≤ submoduleDef_14 (arithmeticAction γ.1 τ₀) := fun Y hY => by
    have e : combinatoricsGraphDef_32 γ.1 * (combinatoricsGraphDef_32 γ⁻¹.1 * Y * combinatoricsGraphDef_32 γ.1) * (combinatoricsGraphDef_32 γ.1)⁻¹ = Y := by
      rw [inv_eq_right_inv core_arithmetic_iff_lem_206, ← mul_assoc, ← mul_assoc, core_arithmetic_iff_lem_206, one_mul, mul_assoc, core_arithmetic_iff_lem_206, mul_one]
    exact e ▸ (cm _).1 (h_le_hyp_12506 ((val_lt_lem_128 _).2 (e.symm ▸ hY)))
  have ne : 𝔫 ≠ ⊥ := by
    rintro rfl
    refine prop_fld_266 (LieSubalgebra.toSubmodule_injective (Submodule.finrank_eq_zero.1 (fn.symm.trans ?_)))
    exact finrank_bot ℚ (AbelianHeightsNs14 g ℚ)
  generalize arithmeticAction γ.1 τ₀ = τ at *
  obtain ⟨v, core_arithmetic_eq_lem_15176, coreArithmeticDef_584⟩ := inj_eq_lem_382 𝔫 τ X hr convexMeasureDef_126.1 de
  obtain ⟨τ₁, w, core_arithmetic_eq_lem_13896⟩ := t1 g 𝔫 τ X _ convexMeasureDef_126.1 de.1 (coreArithmeticDef_584 _).1 (coreArithmeticDef_584 _).2
  obtain ⟨S, cS, hS⟩ := matrix_linear_le_lem_2088 τ X (Fintype.card (artinGaloisDef_1040 g) ^ 6 * (A * X ^ 2) ^ 2) hr
  have tr := card_abs_le_lem_86 v (b := A * X ^ 2) fun p q => by
    exact_mod_cast (core_arithmetic_eq_lem_15176 p q).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := matrix_linear_lt_lem_352 τ₁ k S hk.2.1 hk.2.2.1 fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk hσ
    obtain ⟨h_step_hyp_35684, t', τ', u', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := t2 g σ τ τ₁ u 𝔫 _ X mk convexMeasureDef_126 de w core_arithmetic_eq_lem_13896
    obtain ⟨δ, hδ⟩ := red τ' polynomial_rings_le_lem_1128.tgt
    exact ⟨τ', u', δ, polynomial_rings_le_lem_1128, hS h_step_hyp_35684 t' τ' δ a1 a2 a3 polynomial_rings_le_lem_1056 (by rw [polynomial_rings_exists_lem_148]; exact_mod_cast tr) hδ⟩
  refine ⟨τ₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ ((card_le_of_matrix_lem_2 cS).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))), polynomial_rings_iff_lem_218 ▸ Submodule.finrank_lt_finrank_of_lt
      (s := (submoduleDef_14 τ₁).toSubmodule) (t := (submoduleDef_14 τ).toSubmodule) (matrix_linear_eq_lem_12402 g 𝔫 _ τ τ₁ convexMeasureDef_126 le ne w core_arithmetic_eq_lem_13896), fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := matrix_linear_prop_lem_1706 𝔫 τ τ₁ X N₁ convexMeasureDef_126.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

theorem matrix_linear_eq_lem_5726 : CoreArithmeticNs1418.IsFinrankAbsLePred4 := matrix_linear_eq_lem_10822 (core_arithmetic_prop_lem_3652.val_fld_2760 core_arithmetic_prop_lem_3652.val_fld_5610)

theorem matrix_linear_eq_lem_6040 : MatrixLinearNs790.SubmoduleMatrixCardStruct14 := MatrixLinearNs790.Z.matrix_linear_eq_lem_838 core_arithmetic_prop_lem_3652.hR1

theorem matrix_linear_eq_lem_12960 (f : Frame) : CoreArithmeticNs1418.IsAbelianHeightsLePred10 := finrank_exists_lem_56 (core_arithmetic_prop_lem_3652.val_fld_4214 f.val_fld_5668 f.val_fld_4420 f.val_fld_1586 f.val_fld_2330 f.val_fld_5750 f.val_fld_4048 f.val_fld_4274) core_arithmetic_prop_lem_3652.val_fld_5206

theorem matrix_linear_eq_lem_9222 (f : Frame) (idealNormIdealDiscrDef_2 : CoreArithmeticNs1418.MatrixDetCoprimeStruct2) : CoreArithmeticNs1418.IsAbelianHeightsEqPred1150 := fun g M R₀ G => by
  have h := core_arithmetic_prop_lem_3652
  have c2 := h.val_fld_4204 h.hA1
  have d := h.val_fld_3866 f.val_fld_5668 f.val_fld_4032 (h.hD1 f.val_fld_5668)
  have inj_eq_lem_382 := matrix_linear_eq_lem_13904 f.val_fld_5668 f.val_fld_2330
  have artin_galois_eq_lem_10278 := h.val_fld_2790 f.hL2 f.val_fld_5648
  have artin_galois_eq_lem_4184 := matrix_linear_exists_lem_66 f.val_fld_2330 inj_eq_lem_382
  have matrix_linear_eq_lem_266 := h.val_fld_4214 f.val_fld_5668 f.val_fld_4420 f.val_fld_1586 f.val_fld_2330 f.val_fld_5750 f.val_fld_4048 f.val_fld_4274
  have P := MatrixLinearNs790.core_arithmetic_eq_lem_11908 h.hA1 (h.val_fld_1540 h.hA1 (h.val_fld_2980 h.hA2) (h.val_fld_2448 h.hB1 h.val_fld_2436 h.val_fld_5392 h.val_fld_3474) h.val_fld_5610 c2
    (h.val_fld_6038 h.val_fld_5594 c2) h.val_fld_5548) (h.val_fld_4990 h.hA1 (h.val_fld_918 h.val_fld_5760)) (h.val_fld_3622 h.hA1)
  obtain ⟨a, a1, a2⟩ := matrix_linear_exists_lem_1280 f.hL2 f.val_fld_2330 f.val_fld_4048 d h.val_fld_5152 (h.hD0 h.hA1) h.val_fld_3162
    (MatrixLinearNs790.matrix_linear_eq_lem_7108 h.val_fld_5594 MatrixLinearNs790.Z.matrix_linear_eq_lem_3956 matrix_linear_eq_lem_6040 idealNormIdealDiscrDef_2 (h.val_fld_1674 h.val_fld_802 h.hR1) (MatrixLinearNs790.matrix_linear_eq_lem_6758 P h.val_fld_802) (MatrixLinearNs790.matrix_linear_eq_lem_10460 h.val_fld_802 h.hR1)) f.val_fld_3190 c2
    (h.val_fld_4718 f.val_fld_5668 f.val_fld_5600 h.hF0) (h.val_fld_4290 f.val_fld_4048 f.val_fld_5780 d) artin_galois_eq_lem_10278 matrix_linear_eq_lem_5726 matrix_linear_eq_lem_266 (T.combinatorics_graph_eq_lem_3276 f.val_fld_1586 f.val_fld_4274 d matrix_linear_eq_lem_6040 artin_galois_eq_lem_4184 matrix_linear_eq_lem_266) G
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_exists_lem_240 f.hL2 f.val_fld_1586 f.val_fld_5750 f.val_fld_4274 f.val_fld_5648 inj_eq_lem_382 d f.val_fld_3190 c2 matrix_linear_eq_lem_6040 artin_galois_eq_lem_10278 artin_galois_eq_lem_4184
    (h.val_fld_5822 f.val_fld_5668 f.val_fld_4420 f.val_fld_2330 f.val_fld_2546 f.val_fld_3896 f.val_fld_4714 f.val_fld_5750)
    (h.val_fld_6406 f.hL2 f.val_fld_4420 f.val_fld_2330 f.val_fld_4048 f.val_fld_5648 f.val_fld_5600 f.val_fld_5780 (h.hK0 h.hR1) h.hK1)
    (T.combinatorics_graph_prop_lem_350 f.val_fld_5668 f.hL2 f.val_fld_4420 f.val_fld_1586 f.val_fld_2330 f.val_fld_5750 f.val_fld_4048 f.val_fld_5648 inj_eq_lem_382 d matrix_linear_eq_lem_6040 artin_galois_eq_lem_4184 (T.combinatorics_graph_eq_lem_1656 f.val_fld_5668 f.hL2 f.val_fld_2330 f.val_fld_3972)
      (h.val_fld_3382 f.val_fld_5668 f.val_fld_4420 f.val_fld_1586 f.val_fld_5750 f.val_fld_4274)) (T.combinatorics_graph_lt_lem_716 f.hL2 d (h.val_fld_1424 h.val_fld_5610)) (h.val_fld_5458 f.val_fld_5668 f.val_fld_1586 f.val_fld_4048) G
  replace a1 := CoreArithmeticNs1418.up (k := 30) a1
  replace mvpoly_poly_eq_lem_1986 := CoreArithmeticNs1418.up (k := 30) mvpoly_poly_eq_lem_1986
  generalize CoreArithmeticNs1418.E 30 R₀ = e at a1 mvpoly_poly_eq_lem_1986 ⊢
  refine ⟨fun τ k η h1 h2 => (a2 τ k η h1 h2).imp fun N hN => ⟨hN.1, hN.2.trans (pow_le_pow_right₀
    (by linarith [h2.1, (Module.finrank ℚ k).cast_nonneg (α := ℝ)]) a1)⟩,
    fun τ k 𝔫 X h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨τ₁, k₁, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩ := polynomial_rings_eq_lem_4406 τ k 𝔫 X h1 h2 h3 h4 h5
    exact ⟨τ₁, k₁, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) mvpoly_poly_eq_lem_1986)), core_arithmetic_le_lem_3670, fun N₁ h =>
      (core_arithmetic_le_lem_3792 N₁ h).imp fun N hN => ⟨hN.1, hN.2.trans (Nat.pow_le_pow_right (by omega) mvpoly_poly_eq_lem_1986)⟩⟩

theorem matrix_linear_eq_lem_7676 (f : Frame) (matrix_linear_exists_lem_470 : N.IsAbelianHeightsExistsPred208) : IsCoreArithmeticExistsPred216 := fun g R₀ hR hκ => by
  have := N.abelian_heights_lt_lem_88 g
  obtain ⟨κ, β, H⟩ := T.combinatorics_graph_exists_lem_446 f.hL2 f.val_fld_1586 f.val_fld_5750 f.val_fld_4274 f.val_fld_5648 matrix_linear_eq_lem_6040 (core_arithmetic_prop_lem_3652.val_fld_2790 f.hL2 f.val_fld_5648)
    (matrix_linear_exists_lem_66 f.val_fld_2330 (matrix_linear_eq_lem_13904 f.val_fld_5668 f.val_fld_2330)) (c := 1 / N.zmodZmodDef g) (by positivity)
    (fun τ h => ((matrix_linear_exists_lem_470 g).1 τ h).imp fun _ => (matrix_linear_exists_lem_470 g).2 _) (hR.E 1) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hκ) (by
      rw [one_div, inv_inv, N.zmodZmodDef]; exact Nat.cast_le.2 (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (by repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at β
  exact ⟨κ, CoreArithmeticNs1418.up β, H⟩

end MatrixLinearNs2372.MatrixLinearNs1854
