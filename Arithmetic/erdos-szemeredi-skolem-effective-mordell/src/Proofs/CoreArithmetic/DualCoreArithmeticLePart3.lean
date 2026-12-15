import Proofs.AbelianHeights.DualMatrixSumIff
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart2
import Proofs.CoreArithmetic.ArtinGaloisNs2628FinrankNeZero
import Proofs.SchemesCurves.CoreArithmeticNs2796SchemesCurvesExists
import Proofs.CoreArithmetic.CoreArithmeticNs2796SchemesCurvesEq
import Proofs.ArtinGalois.ArtinGaloisNs2628PrimeSpectrumIdeal

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open ArtinGaloisNs790 SchemesCurvesNs36 CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 NumberField Module Height ArtinGaloisNs2628 CoreArithmeticNs2522

namespace CoreArithmeticNs1910

theorem core_arithmetic_le_lem_6426 {G ε h D x w c c' d : ℝ} (hd : 1 ≤ d) (hG : 0 ≤ G) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hw : 0 ≤ w) (hc : 0 ≤ c) (hcc : c ≤ c') (h₁ : 2 * h ≤ (G + ε) * D + c) (h₂ : D / d ≤ x + w) :
    2 * h / d ≤ (G + ε) * x + ((G + 1) * w + c') := by
  have e₁ : 2 * h / d ≤ (G + ε) * (D / d) + c / d := by
    rw [mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right h₁ (by linarith)
  have e₂ : (G + ε) * (D / d) ≤ (G + ε) * (x + w) := mul_le_mul_of_nonneg_left h₂ (by linarith)
  have e₃ : c / d ≤ c := div_le_self hc hd
  have e₄ : (G + ε) * w ≤ (G + 1) * w := mul_le_mul_of_nonneg_right (by linarith) hw
  rw [mul_add] at e₂
  linarith

theorem schemes_curves_prop_lem_608 {g R : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} {H H' : ℝ} (h : IsLogHeightFinrankExistsPred6 W R H) (le : H ≤ H') :
    IsLogHeightFinrankExistsPred6 W R H' := fun L _ _ i y hy => (h L i y hy).trans le

end CoreArithmeticNs1910

open CoreArithmeticNs1910 in
theorem core_arithmetic_eq_lem_16662 : CoreArithmeticNs1910 := by
  intro h_step_hyp_15638 h_step_hyp_16870 hAlg h_step_hyp_37278 h_step_hyp_26678 h_step_hyp_44188 M₁ R C hC hθ hR n K _ A
  let B : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom
  letI := e.toAlgebra
  obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  obtain ⟨M, _, X, π, abs_lt_lem_418⟩ := schemes_curves_exists_lem_18 (g := A.dim) (IsNormLePred22 B) hε rfl
  obtain ⟨W, φ, l, z, lift, wittSubspaceDef_454⟩ := h_step_hyp_16870 K M (IsNormLePred22 B) e ε A.dim X π abs_lt_lem_418
  obtain ⟨m, u, m0, threeSiteGhzOrWittVar, ker⟩ := h_step_hyp_37278 K M A ε A.dim X π abs_lt_lem_418
  obtain ⟨c, θ, finrankDef_12, -⟩ := z.schemes_curves_eq_lem_2
  obtain ⟨T, hT⟩ := h_step_hyp_26678 A.dim l X.Ω W π.ker φ u.ker X.finrankDef_12.sg z.sg z.iso z.combinatorics_graph_eq_lem_462 wittSubspaceDef_454
    (fun w hw => threeSiteGhzOrWittVar.low w hw) ker
  have h_step_hyp_34312 : SchemesCurvesNs270 W := hAlg _ W c ε θ finrankDef_12
  refine ⟨e.toAlgebra, X.Ω, m, u, W, T, m0, hAlg _ X.Ω X.c ε X.θ X.finrankDef_12, h_step_hyp_34312, threeSiteGhzOrWittVar, hT, fun S good => ?_⟩
  obtain ⟨MatrixLinearNs1918, h_dvd_hyp_98, log_height_le_lem_26⟩ := hR A.dim n
  have h_step_hyp_51882 : SchemesCurvesGaloisNs4.dim B = A.dim := rfl
  obtain ⟨L, _, y, rfl, deg, le, polynomial_rings_eq_zero_of_inj_lem_4⟩ := core_arithmetic_prop_of_finrank_matrix_lem_2 (A := B)
    (n := A.dim + R A.dim n + finrank ℚ K) (S := S) (Nat.le_add_left _ _) (by omega) MatrixLinearNs1918.ne' (by omega) h_dvd_hyp_98
    (fun w hw γ ⟨F, h⟩ k Q nd => good w hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
      ⟨F.p, F.prime, F.e, F.above, fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ k Q
        fun c => nd ((Int.cast_natCast (R := 𝓞 K) k).symm ▸ c :)) z (by omega) one_ne_zero (by omega)
    fun γ a b => lift γ ⟨b, a⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176, -⟩ := y.log_height_exists_lem_2 MatrixLinearNs1918.ne'
  have h₁ := (hθ (8 * A.dim) n).2 (R A.dim n) MatrixLinearNs1918 log_height_le_lem_26 y.Ω y.absDef_314 _ y.i v core_arithmetic_eq_lem_15176
  have h₂ := ideal_norm_ideal_le_of_finrank_lem K L _ S le deg polynomial_rings_eq_zero_of_inj_lem_4
  have coeff_ne_zero_of_val_lem : matrixDef_668 (R A.dim n) y.Ω ≠ 0 := fun h0 =>
    (h_step_hyp_15638 (8 * A.dim) (R A.dim n) MatrixLinearNs1918 y.Ω (even_iff_two_dvd.2 (dvd_trans (by norm_num) h_dvd_hyp_98)) h_step_hyp_34312).1 0 h0
  refine schemes_curves_prop_lem_608 (h_step_hyp_44188 _ _ y.Ω _ y.i v coeff_ne_zero_of_val_lem core_arithmetic_eq_lem_15176) ?_
  have hd : (1 : ℝ) ≤ finrank ℚ L := Nat.one_le_cast.2 finrank_pos
  have prop_fld_2190 := hC (show 8 * A.dim + n + R A.dim n + finrank ℚ L ≤
    8 * A.dim + n + R A.dim n + IsFinrankNeZeroPred (A.dim + R A.dim n + finrank ℚ K) by omega)
  have e₈ : ((8 * A.dim : ℕ) : ℝ) / 2 = 4 * A.dim := by push_cast; ring
  simp only [e₈] at h₁
  have key := core_arithmetic_le_lem_6426 hd (by positivity) (by positivity)
    (div_le_self zero_le_one (le_add_of_nonneg_left n.cast_nonneg)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_le.2 prop_fld_2190) h₁ h₂
  exact key.trans_eq (by simp only [abelianHeightsDef_84]; push_cast; ring)

end Arithmetic2.AbelianHeights.Dual
