import Proofs.CoreArithmetic.ArtinGaloisNs896CoreArithmeticNs1144
import Proofs.ArtinGalois.ArtinGaloisNs1758ArtinGaloisExists

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.ArtinGaloisNs1758
open Matrix NumberField Module L CoreArithmeticNs2568.CombinatoricsGraphNs184 B Filter Topology
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs CoreArithmeticNs24)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124 IsDiscrFinrankLogExistsPred14 IsMatrixLinearEqPred740)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open PolynomialRingsNs606.R (val_le_lem_136 inf_place_exp_le_lem_6 submodule_le_of_witt_mvpoly_lem submodule_le_lem_38 artin_galois_iff_lem_156 matrix_linear_mem_lem_540 submodule_le_lem_132 submodule_matrix_mem_lem_24 matrix_linear_eq_lem_10968 matrix_eq_lem_1334)
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 polynomialRingsDef_1212)
open PureShimura.LT (matrixLinearDef_828 matrix_linear_eq_lem_13454 matrix_linear_eq_lem_12662)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open scoped IntermediateField
theorem artin_galois_prop_lem_1206 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {S : WittSubspaceNs1120} (h_step_hyp_24102 : IsDiscrFinrankEqPred) (mk : IsPrimeEqPred10) (polynomialRingsDef_452 : CoreArithmeticNs2568.IsFinrankLogPrimeExistsPred) (matrix_linear_eq_lem_13264 : ArtinGaloisNs678.N.ArtinDedekindLSeries S) {mm : ℕ} {D U₀ D' h_step_hyp_51246} (supp_coeff_eq_lem_2 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_966 S D c)
    (mf' : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_966 S D' c) (artin_galois_eq_lem_918 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_1220 S D D' c) (linear_recurrence_prop_lem_128 : ∃ N ≤ submoduleAbsDef_18, ∃ ζ, PureShimuraBounds.PolynomialRingsNs410 submoduleAbsDef_18 ζ ∧ ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_918 S D U₀ c N ζ)
    (h_exists_hyp_156 : ∃ N ≤ submoduleAbsDef_18, ∃ ζ, PureShimuraBounds.PolynomialRingsNs410 submoduleAbsDef_18 ζ ∧ ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_918 S D' h_step_hyp_51246 c N ζ) {f n₀ : ℕ} (_ : n₀ ≤ submoduleAbsDef_18)
    (artin_galois_eq_lem_8370 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_116 S D U₀ mm c n₀) (artin_galois_exists_lem_598 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_114 S D mm f c) (out : PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_1948 S D D' mm 1) : ∃ c ≤ PureShimuraBounds.A 70 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_370 S D D' U₀ h_step_hyp_51246 f c := by
  obtain ⟨a, _, n0, abs_exists_lem_148⟩ := artin_galois_eq_lem_8370
  obtain ⟨N₀, MatrixLinearNs996, val_iff_lem_160, c, _, h⟩ := artin_galois_prop_lem_50 abs_lt_lem_418 h_step_hyp_24102 mk polynomialRingsDef_452 supp_coeff_eq_lem_2 mf' artin_galois_eq_lem_918 linear_recurrence_prop_lem_128 h_exists_hyp_156 (a := 1 * a + (1 + 1 + 1) + 1) (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418) ‹_› n0
  obtain ⟨_, st⟩ := matrix_linear_eq_lem_13264 D
  obtain ⟨b, _, supp_coeff_eq_lem_16⟩ := artin_galois_exists_lem_598
  obtain ⟨o, _, core_arithmetic_prop_lem_698⟩ : ∃ o ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_1948 S D D' mm o := ⟨1, le_trans (by decide) abs_lt_lem_418, out⟩
  obtain ⟨g, hg⟩ : ∃ g, g = c + (1 + c + 1) * a + 1 := ⟨_, rfl⟩
  have : g ≤ PureShimuraBounds.A 46 submoduleAbsDef_18 := hg.trans_le (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  obtain ⟨e₀, _, de⟩ := PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (i := 60) (E.abs_exists_lem_132 (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 51) abs_lt_lem_418) (c := (1 + (g + 1) + 1) * b) (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418))
  constructor
  constructor
  swap
  intro y hy y' hy' k η U U' t B β e e' ψ i q i' q' gp ex _ absDef_436 lo F _ r IsArtinGaloisExistsPred252 abelianHeightsDef_526
  obtain ⟨r₁, k₁, r1, matrix_linear_le_of_matrix_lem_2, f1, matrix_linear_le_lem_842, u, pl⟩ := abs_exists_lem_148 y hy k η U t B i q gp
  obtain ⟨k', R, R', l, j, core_arithmetic_eq_lem_18448⟩ := h y hy y' hy' k η k₁ r₁ i q i' q' f1 u
  have val_fld_3528 := q.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have constantZero : (0 : ℝ) ≤ B := B.cast_nonneg
  have l1 := Real.log_natCast_nonneg r
  have sqrtNormIntegralDef : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hY : finrank ℚ k + η + B + 2 + Real.log |(discr F : ℝ)| + Real.log r = Y
  have WittSubspaceNs1126 : 2 ≤ Y := by linarith
  have abs_sum_eq_lem_10 : ∀ N, ∀ τ ∈ K R N₀ ⊓ K R' N₀, ArtinGaloisNs678.N.ArtinGaloisNs950 R U t e F N τ → ∃ (p : ℕ) (v : ArtinGaloisNs2550 p) (d E : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ∃ x w 𝔱 δ₀,
      v.σ = σ ∧ ¬ p ∣ r ∧ CoreArithmeticNs1144 mm (S.C D) y U t v E x w 𝔱 δ₀ ∧ SchemesCurvesStruct258 D.L e (measurableDef_2 e 𝔱) F ∧ R'.MatrixLinearNs2216 σ p d ∧
        (p + (E + d) : ℝ) ≤ (Y + N) ^ g := fun N τ m cl => by
    have n : (0 : ℝ) ≤ N := N.cast_nonneg
    have Z : 2 ≤ Y + N := by linarith
    have X : finrank ℚ k + η + B + 2 ≤ (Y + N) ^ 1 := submoduleAbsDef_2 (by linarith)
    obtain ⟨p, v, d, d', σ, G, cp, e, polynomial_rings_exists_of_coeff_lem_6, cn, n1, polynomial_rings_not_lem_24, bp⟩ := core_arithmetic_eq_lem_18448 N (r₁ * (r * N)) (Y + N) τ m cl.1 (mul_pos r1 (mul_pos abelianHeightsDef_526 cl.1))
      (dvd_mul_right _ _) (by linarith) ((le_trans (by exact_mod_cast matrix_linear_le_lem_842) (linear_recurrence_le_lem_46 Z (linear_recurrence_le_lem_88 Z a) (submoduleAbsDef_2 (a := finrank ℚ k) (by linarith)))).trans
        (pow_le_pow_right₀ (one_le_two.trans Z) (by omega))) (by linarith) (log_le_lem_130 Z r1 (mul_pos abelianHeightsDef_526 cl.1) (matrix_linear_le_of_matrix_lem_2.trans (card_ne_zero_lem_44 X a))
          (log_le_lem_130 Z abelianHeightsDef_526 cl.1 (submoduleAbsDef_2 (by linarith)) (submoduleAbsDef_2 ((Real.log_le_self n).trans (by linarith)))))
    obtain ⟨E, x, w, 𝔱, δ₀, core_arithmetic_ne_zero_lem_632, card_ne_zero_lem_14⟩ := pl k' R p v σ d l cp e (mt (·.mul_right _) polynomial_rings_exists_of_coeff_lem_6) (core_arithmetic_ne_lem_180 val_iff_lem_160 G.1) n1
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    exact ⟨p, v, d', E, σ, G, x, w, 𝔱, δ₀, e, fun a => polynomial_rings_exists_of_coeff_lem_6 ((a.mul_right _).mul_left _), core_arithmetic_ne_zero_lem_632,
      cl.2 p v σ E x w 𝔱 δ₀ e (fun a => polynomial_rings_exists_of_coeff_lem_6 ((a.mul_left _).mul_left _)) cn core_arithmetic_ne_zero_lem_632.core_arithmetic_eq_lem_15082, polynomial_rings_not_lem_24, le_trans (by linarith)
        (hg ▸ abs_le_lem_986 Z bp (card_ne_zero_lem_14.trans (card_ne_zero_lem_44 (abs_le_lem_986 Z X ((le_add_of_nonneg_right (by positivity)).trans bp)) a)))⟩
  obtain ⟨N, ⟨τ, m, cl⟩, bN⟩ := de (fun N => ∃ τ ∈ K R N₀ ⊓ K R' N₀, ArtinGaloisNs678.N.ArtinGaloisNs950 R U t e F N τ) Y WittSubspaceNs1126 (st k' y R U t B j gp e F _ absDef_436.fac.1
    inferInstance (Subgroup.index_inf_ne_zero (linear_recurrence_ne_zero_lem_38 R MatrixLinearNs996).1 (linear_recurrence_ne_zero_lem_38 R' MatrixLinearNs996).1)) fun N ⟨τ, m, cl⟩ => by
    obtain ⟨p, v, d, E, σ, G, x, w, 𝔱, δ₀, ev, -, core_arithmetic_ne_zero_lem_632, matrixLinearDef_580, -, bp⟩ := abs_sum_eq_lem_10 N τ m cl
    obtain ⟨N', h_mem_hyp_4370, bN⟩ := supp_coeff_eq_lem_16 k' y R U t B j gp e F p v σ E x w 𝔱 δ₀ absDef_436.fac.1 IsArtinGaloisExistsPred252 ev core_arithmetic_ne_zero_lem_632 matrixLinearDef_580
    have n : (1 : ℝ) ≤ N := by exact_mod_cast cl.1
    have core_arithmetic_le_lem_1308 := Real.log_natCast_nonneg N
    have core_arithmetic_le_lem_2090 := Nat.cast_add (R := ℝ) p E ▸ Real.log_natCast_nonneg (p + E)
    have Z : 2 ≤ Y + Real.log N := by linarith
    have p0 := v.hp.1.pos
    have core_arithmetic_le_lem_6338 : Real.log (Y + N) ≤ Y + Real.log N := (Real.log_le_log (by linarith) (by nlinarith : _ ≤ (Y + 1) * N)).trans (by
      rw [Real.log_mul (by linarith) (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Y + 1)])
    have core_arithmetic_le_lem_4034 := (Real.log_le_log (by positivity) ((add_le_add_right (le_add_of_nonneg_right d.cast_nonneg) _).trans bp)).trans_eq (Real.log_pow _ _)
    exact ⟨N', ⟨σ, G, h_mem_hyp_4370⟩, bN.trans (card_ne_zero_lem_44 (le_trans (by linarith) (abs_le_lem_986 Z (submoduleAbsDef_2 le_rfl)
      (core_arithmetic_le_lem_4034.trans (linear_recurrence_le_lem_46 Z (linear_recurrence_le_lem_88 Z g) (submoduleAbsDef_2 core_arithmetic_le_lem_6338) (Real.log_nonneg (by linarith)))))) b)⟩
  obtain ⟨p, v, d, E, σ, -, x, w, 𝔱, δ₀, ev, polynomial_rings_exists_of_coeff_lem_6, core_arithmetic_ne_zero_lem_632, matrixLinearDef_580, polynomial_rings_not_lem_24, bp⟩ := abs_sum_eq_lem_10 N τ m cl
  have := i.2.1
  have := sum_exists_of_lin_indep_lem k
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ((h_step_hyp_24102 k).1.trans_ne finrank_pos.ne') σ.1
  replace bp := bp.trans (card_ne_zero_lem_44 (abs_le_lem_986 WittSubspaceNs1126 (submoduleAbsDef_2 le_rfl) bN) g)
  refine ⟨p, v, (E + d) ^ o, minpoly ℚ δ₀, polynomial_rings_exists_of_coeff_lem_6, ?_, core_arithmetic_prop_lem_698 k' y R U t B j gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ₀ ex absDef_436 ev core_arithmetic_ne_zero_lem_632 matrixLinearDef_580 polynomial_rings_not_lem_24 m0
    fun l _ z => ?_⟩
  · push_cast
    exact abs_le_lem_986 WittSubspaceNs1126 ((le_add_of_nonneg_right (by positivity)).trans bp) (card_ne_zero_lem_44 ((le_add_of_nonneg_left p.cast_nonneg).trans bp) o)
  obtain ⟨⟨γ, a⟩, γ', a'⟩ := And.intro (R.ex (σ ^ (m * z))) (R'.ex (σ ^ (m * z)))
  rw [← map_pow, ← map_pow]
  exact artin_galois_mem_of_prime_lem_24 (polynomial_rings_eq_lem_24 R a) (polynomial_rings_eq_lem_24 R' a') (lo _ γ γ' (linear_recurrence_iff_lem_16.1 (by rw [pow_mul]; exact pow_mem hm z)) a a')
  exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
end PureShimura.ArtinGaloisNs896.ArtinGaloisNs1758
