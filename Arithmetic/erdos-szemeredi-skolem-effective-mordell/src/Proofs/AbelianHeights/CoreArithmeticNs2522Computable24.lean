import Proofs.CoreArithmetic.ArtinGaloisNs2628FinrankNeZero
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.CoreArithmeticNs2796SchemesCurvesExistsPart2
import Proofs.ArtinGalois.CoreArithmeticNs2796SumExists54
import Proofs.AbelianHeights.CoreArithmeticNs2522CoreArithmeticNs1806

namespace CoreArithmeticNs2522

open ArtinGaloisNs2628 NumberField Module Real ArtinGaloisNs790 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 CoreArithmeticNs3620

def computableDef_24 (n : ℕ) : ℕ := IsFinrankNeZeroPred n + towerConst (IsFinrankNeZeroPred n)

theorem computable_eq_lem_78 : Computable computableDef_24 := by
  have hc : Computable IsFinrankNeZeroPred := by
    unfold IsFinrankNeZeroPred
    fun_prop
  exact Primrec.nat_add.to_comp.comp hc (computable_eq_lem_782.comp hc)

theorem CoreArithmeticNs1016.le {g M n B : ℕ} {C : ℕ → ℕ} (h : CoreArithmeticNs1016 g M C) (hB : ∀ k ≤ computableDef_24 n, C k ≤ B) {L : AlgClosureLoc10}
    [NumberField L] (y : WittSubspaceNs800 g M L) (deg : finrank ℚ L ≤ IsFinrankNeZeroPred n) {s : ℝ} {a : ℤ} (hs : 0 ≤ s)
    (matrix_linear_eq_lem_10600 : log |(discr L : ℝ)| ≤ towerConst (IsFinrankNeZeroPred n) * (s + log |(a : ℝ)| + 1)) :
    Height.logHeight y.y ≤ (computableDef_24 n * B : ℕ) * (s + log |(a : ℝ)| + 1) := by
  have hD (a : ℤ) : 0 ≤ log |(a : ℝ)| := log_abs (a : ℝ) ▸ log_intCast_nonneg a
  have h1 : (1 : ℝ) ≤ IsFinrankNeZeroPred n := Nat.one_le_cast.2 (finrank_pos.trans_le deg)
  rw [Nat.cast_mul, mul_comm _ (B : ℝ), mul_assoc, computableDef_24, Nat.cast_add]
  exact (h L y).trans (mul_le_mul (Nat.cast_le.2 (hB _ (deg.trans le_self_add)))
    (by nlinarith [mul_nonneg (IsFinrankNeZeroPred n).cast_nonneg (add_nonneg hs (hD a))]) (add_nonneg zero_le_one (hD _))
    B.cast_nonneg)

theorem abelian_heights_exists_lem_2 : ConvexMeasureNs1498 := by
  refine ⟨_, computable_eq_lem_78, ?_⟩
  rintro _ M d B C hM h_dvd_hyp_98 h hB K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* ℂ, e.comp (algebraMap K AlgebraicNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  obtain ⟨_, _, X, ρ, k⟩ := schemes_curves_exists_lem_18 (g := SchemesCurvesGaloisNs4.dim A) (IsNormLePred22 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_le_hyp_1426, h_le_hyp_2404, h_step_hyp_12990⟩ := factor_zeros_in_closed_ball (n := Fin (8 * SchemesCurvesGaloisNs4.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ := artin_galois_prop_of_matrix_lem_14 k z.sg z₂ z₃ h_le_hyp_2404 h_le_hyp_1426 h_step_hyp_12990 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, matrix_linear_eq_lem_10600⟩ := core_arithmetic_prop_of_finrank_matrix_lem (n := SchemesCurvesGaloisNs4.dim A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) h_dvd_hyp_98 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by positivity) matrix_linear_eq_lem_10600⟩

theorem abelian_heights_eq_lem_1450 : IsComputableExistsPred118 := by
  refine ⟨_, computable_eq_lem_78, ?_⟩
  rintro _ M d m B C hM h_dvd_hyp_98 hm h hB K _ A S σ U t u Ω N hK rfl good x h_step_hyp_61992 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := schemes_curves_prop_of_matrix_lem_2 (A := IsNormLePred22 A) (g := SchemesCurvesGaloisNs4.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_hyp_61992 hN hm ker exp
  obtain ⟨L, _, y, e, deg, matrix_linear_eq_lem_10600⟩ := core_arithmetic_prop_of_finrank_matrix_lem (n := SchemesCurvesGaloisNs4.dim A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) h_dvd_hyp_98 good (b.subsetEqualIndicator hm q) (by omega) hm (by omega) fun _ => b.mvpoly_poly_le_of_submodule_lem hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) matrix_linear_eq_lem_10600⟩

end CoreArithmeticNs2522
