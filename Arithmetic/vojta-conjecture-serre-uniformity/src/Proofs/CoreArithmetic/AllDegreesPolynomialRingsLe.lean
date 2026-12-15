import Proofs.PolynomialRings.AllDegreesPolynomialRingsMvpoly
import Proofs.WittSubspace.AllDegreesCoeffNatDeg
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticEqPart22
import Proofs.ArtinGalois.PlaneModelArtinGaloisEqPart3

namespace Arithmetic2.IntegralPoints.AllDegrees
open AllDegreesForm PlaneModel
open D (polynomialRingsDef_192 polynomial_rings_ne_zero_lem_12 MatrixLinearNs1090)

theorem polynomial_rings_le_lem_1042 {a N s : ℕ} (hs : a + N + 2 = s) (h : 16 ≤ s) : polynomialRingsDef_192 a N ≤ s ^ 8 ∧ coeffNatDegSumDef_2 a N + 1 ≤ s ^ 15 ∧
    abelianHeightsDef_626 a N + 1 ≤ s ^ 10 ∧ mvpolyPolyInjDef_10 a N + coreArithmeticDef_2440 a N + 1 ≤ s ^ 25 := by
  have ha : a ≤ s := by omega
  have hN : N + 1 ≤ s := by omega
  have hN' : N ≤ s := by omega
  have up : ∀ {i j : ℕ}, i ≤ j → s ^ i ≤ s ^ j := Nat.pow_le_pow_right (by omega)
  have one : ∀ i j, i + 1 = j → 16 * s ^ i ≤ s ^ j := fun i j e => by
    rw [← e, pow_succ']; exact Nat.mul_le_mul_right _ h
  have p0 : ∀ i, 1 ≤ s ^ i := fun i => Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : polynomialRingsDef_192 a N ≤ 8 * s * s ^ 2 * (s * s + 2) + 2 * s * s + 100 * s ^ 2 * s ^ 4 + 5 := by
      unfold polynomialRingsDef_192 polynomial_rings_ne_zero_lem_12 MatrixLinearNs1090
      gcongr
      omega
    have e : 8 * s * s ^ 2 * (s * s + 2) + 2 * s * s + 100 * s ^ 2 * s ^ 4 + 5 =
      8 * s ^ 5 + 16 * s ^ 3 + 2 * s ^ 2 + 100 * s ^ 6 + 5 := by ring
    have := @up 5 6 (by omega); have := @up 3 6 (by omega); have := @up 2 6 (by omega)
    have := one 6 7 rfl; have := one 7 8 rfl; have := p0 6
    omega
  · have h1 : coeffNatDegSumDef_2 a N ≤ (2 * s ^ 2 * (s * s + s) + 1) * (64 * s ^ 8) := by
      unfold coeffNatDegSumDef_2 coreArithmeticDef_1018
      rw [hs, add_assoc (a * N)]
      gcongr
    have e : (2 * s ^ 2 * (s * s + s) + 1) * (64 * s ^ 8) = 128 * s ^ 12 + 128 * s ^ 11 + 64 * s ^ 8 := by ring
    have := @up 11 12 (by omega); have := @up 8 12 (by omega)
    have := one 12 13 rfl; have := one 13 14 rfl; have := one 14 15 rfl; have := p0 12
    omega
  · unfold abelianHeightsDef_626
    rw [hs]
    have := one 8 9 rfl; have := one 9 10 rfl; have := p0 8
    omega
  · unfold mvpolyPolyInjDef_10 coreArithmeticDef_2712 coreArithmeticDef_444 coreArithmeticDef_2440
    rw [hs]
    have := @up 16 24 (by omega); have := one 24 25 rfl; have := p0 24
    omega

theorem polynomial_rings_le_lem_68 {δ N B g : ℕ} (hδ : 2 ≤ δ) (hN : N ≤ δ) (hB : B ≤ polynomialRingsDef_192 (28 * δ ^ 9) N ^ g) :
    polynomialRingsDef_430 coeffNatDegSumDef_2 abelianHeightsDef_626 mvpolyPolyInjDef_10 coreArithmeticDef_2440 (fun _ => B) (28 * δ ^ 9) N ≤ δ ^ (14 * (59 + 8 * g)) := by
  have h_eq_hyp_32 : 2 ^ 8 * δ ≤ δ ^ 9 := by rw [pow_succ δ 8]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hδ 8)
  have h_step_hyp_27294 : 2 ^ 5 * δ ^ 9 ≤ δ ^ 14 := by
    rw [show δ ^ 14 = δ ^ 5 * δ ^ 9 by ring]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hδ 5)
  obtain ⟨s, hs⟩ : ∃ s, 28 * δ ^ 9 + N + 2 = s := ⟨_, rfl⟩
  have h_norm_lt_hyp_22 : 16 ≤ s := by omega
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := polynomial_rings_le_lem_1042 hs h_norm_lt_hyp_22
  have combinatoricsGraphDef_290 : B + 1 ≤ 2 * (s ^ 8) ^ g := by
    have := hB.trans (Nat.pow_le_pow_left c1 g)
    have : 1 ≤ (s ^ 8) ^ g := Nat.one_le_pow _ _ (by positivity)
    omega
  calc _ ≤ 8 * s ^ 8 * s ^ 15 * s ^ 10 * s ^ 25 * (2 * (s ^ 8) ^ g) := by unfold polynomialRingsDef_430; gcongr
    _ = 16 * s ^ (58 + 8 * g) := by ring
    _ ≤ s * s ^ (58 + 8 * g) := Nat.mul_le_mul_right _ h_norm_lt_hyp_22
    _ = s ^ (59 + 8 * g) := by ring
    _ ≤ (δ ^ 14) ^ (59 + 8 * g) := Nat.pow_le_pow_left (by omega) _
    _ = _ := (pow_mul _ _ _).symm

theorem core_arithmetic_le_lem_1868 {x H T D t h C : ℝ} {e e' : ℕ} (hx : 2 ≤ x) (hH : 0 ≤ H) (hT : 1 ≤ T) (hC₀ : 0 ≤ C) (hC : C ≤ x ^ e)
    (he : e + 434 ≤ e') (hD : D ≤ (x + 2) ^ 210 * (H + T)) (ht : t ≤ C * (D + T))
    (hh : h ≤ (x + 2) ^ 6 * (H + 1 + t)) : h ≤ x ^ e' * (H + T) := by
  have h1 : 1 ≤ x := by linarith
  have h2 : x + 2 ≤ x ^ 2 := by nlinarith
  have a1 := pow_le_pow_left₀ (by linarith) h2 210
  have a2 := pow_le_pow_left₀ (by linarith) h2 6
  have a3 : 1 ≤ (x ^ 2) ^ 210 := one_le_pow₀ (one_le_pow₀ h1)
  have polynomial_rings_le_lem_1128 : 1 ≤ x ^ e := one_le_pow₀ h1
  have polynomial_rings_le_lem_1056 : x ^ (e + 434) = x ^ 2 * ((x ^ 2) ^ 6 * (x ^ e * (x ^ 2) ^ 210)) := by ring
  have polynomial_rings_exists_lem_148 : 0 ≤ (x + 2) ^ 6 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 he) (by linarith))
  rw [polynomial_rings_le_lem_1056]
  generalize (x ^ 2) ^ 210 = c at *
  generalize (x + 2) ^ 210 = c' at *
  generalize (x ^ 2) ^ 6 = a at *
  generalize (x + 2) ^ 6 = a' at *
  generalize x ^ e = y at *
  have matrix_linear_eq_lem_4104 : H + T ≤ c * (H + T) := le_mul_of_one_le_left (by linarith) a3
  have mvpoly_poly_eq_lem_1986 : D + T ≤ 2 * (c * (H + T)) := by linarith [mul_le_mul_of_nonneg_right a1 (show 0 ≤ H + T by linarith)]
  have polynomial_rings_eq_lem_4406 : t ≤ y * (2 * (c * (H + T))) :=
    ht.trans ((mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 hC₀).trans (mul_le_mul_of_nonneg_right hC (by linarith)))
  have polynomial_rings_eq_lem_3516 : c * (H + T) ≤ y * (c * (H + T)) := le_mul_of_one_le_left (by linarith) polynomial_rings_le_lem_1128
  have polynomial_rings_exists_lem_690 : h ≤ a * (3 * (y * (c * (H + T)))) :=
    hh.trans ((mul_le_mul_of_nonneg_left (by linarith) polynomial_rings_exists_lem_148).trans (mul_le_mul_of_nonneg_right a2 (by linarith)))
  have core_arithmetic_le_lem_4402 := mul_le_mul_of_nonneg_right (show 3 ≤ x ^ 2 by linarith)
    (show 0 ≤ a * (y * (c * (H + T))) from mul_nonneg (by linarith) (by linarith))
  linarith

theorem core_arithmetic_le_lem_6780 {g g' : ℕ} (h : 14 + g = g') : 14 * (59 + 8 * 2 ^ g) + 434 ≤ 2 ^ g' := by
  have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  rw [← h, pow_add]
  omega

theorem core_arithmetic_eq_lem_21830 (hC : MvpolyPolyCoeffStruct10) : Mordell := by
  intro δ K _ _ i G H IsPolyCoeffNatDegLePred6 h_step_hyp_34514 hH P hP j
  obtain ⟨N, hN, G', α, β, lam, h_step_hyp_17138, h_step_hyp_60666, h_mem_hyp_2430⟩ := combinatorics_graph_eq_lem_4942 abelian_heights_eq_lem_688 artin_galois_eq_lem_5300
    (artin_galois_eq_lem_6078 artin_galois_eq_lem_6956 core_arithmetic_eq_lem_10388 (poly_exists_lem_20 core_arithmetic_eq_lem_10388) artin_galois_eq_lem_5300 mvpolyPolyMvpolyDef_170) artin_galois_eq_lem_1656
    mvpolyPolyDerivDef_4 polynomial_rings_eq_lem_5766 δ K i G H IsPolyCoeffNatDegLePred6 h_step_hyp_34514 hH
  obtain ⟨B, hB, h_eq_hyp_5490⟩ := hC _ (D.polynomial_rings_le_lem_272 (28 * δ ^ 9) N)
  have hδ : 2 ≤ δ := h_step_hyp_17138.N2.trans hN
  have hx : (2 : ℝ) ≤ δ := by exact_mod_cast hδ
  have h_ne_zero_hyp_280 : 0 ≤ H := (D.ConvexMeasureNs2232.log_height_finrank_log_exists_lem _).trans (hH 0)
  have hT := finrank_le_lem_206.trans (finrank_log_le_lem_4 K)
  have hfe : ((δ : ℝ) + 2) ^ 210 * (H + finrankLogDef_14 K) ≤ ((δ : ℝ) + 2) ^ 210 * (H + fieldTerm K) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (finrank_log_le_lem_4 K))
      (pow_nonneg (add_nonneg (Nat.cast_nonneg δ) zero_le_two) _)
  have hb := (Nat.cast_le (α := ℝ)).2 (polynomial_rings_le_lem_68 hδ hN hB)
  have he : 14 * (59 + 8 * 2 ^ 406) + 434 ≤ 2 ^ 420 := core_arithmetic_le_lem_6780 rfl
  clear hB
  generalize 14 * (59 + 8 * 2 ^ 406) = e at hb he
  generalize 2 ^ 420 = e' at he ⊢
  rw [Nat.cast_pow] at hb
  rcases h_mem_hyp_2430 P hP j with h | ⟨s, t, hst, h⟩
  · exact core_arithmetic_le_lem_1868 (C := 1) (t := AbcStatement.ht (P j)) hx h_ne_zero_hyp_280 hT zero_le_one (one_le_pow₀ (by linarith)) he (h.trans hfe)
      (by linarith) (le_trans (by linarith) (le_mul_of_one_le_left
        (by linarith [D.ConvexMeasureNs2232.log_height_finrank_log_exists_lem (P j)]) (one_le_pow₀ (by linarith))))
  · exact core_arithmetic_le_lem_1868 hx h_ne_zero_hyp_280 hT (Nat.cast_nonneg _) hb he (h_step_hyp_60666.trans hfe)
      (sum_eq_of_inj_zmod_lem witt_subspace_eq_lem_2868 schemes_curves_prop_lem_1360 polynomial_rings_eq_lem_6522 polynomial_rings_le_lem_1400 D.core_arithmetic_eq_lem_774 (h_eq_hyp_5490 K) h_step_hyp_17138 hst) h

end Arithmetic2.IntegralPoints.AllDegrees
