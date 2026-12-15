import Proofs.AbelianHeights.CoreArithmeticNs3868Log30
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart19

namespace CoreArithmeticNs2522

open ArtinGaloisNs2628 NumberField Module Real ArtinGaloisNs790 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 CoreArithmeticNs3620 Arithmetic2.AbelianHeights

theorem core_arithmetic_eq_lem_25384 :
    Arithmetic2.AbelianHeights.CoreArithmeticNs3868.IsPrimeSpectrumFinrankExistsPred4 fun g M d => IsFinrankNeZeroPred (g + M + d) := by
  intro g M hM h_dvd_hyp_98 d
  beta_reduce
  rintro K _ B S σ U t u hK rfl good x
  let A : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K := ⟨B.toOver, B.grp, B.proper, B.integral⟩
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
  obtain ⟨L, _, y, rfl, deg, le, fix⟩ := core_arithmetic_prop_of_finrank_matrix_lem_2 (A := A) (n := SchemesCurvesGaloisNs4.dim A + M + d) (S := S)
    (hK.trans (by omega)) (by omega) hM.ne' (by omega) h_dvd_hyp_98 (fun w hw γ ⟨F, h⟩ n Q nd =>
      good w hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2) ⟨F.p, F.prime, F.e, F.above,
        fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ n Q
        fun c => nd ((Int.cast_natCast (R := 𝓞 K) n).symm ▸ c :)) z (by omega) one_ne_zero (by omega)
    fun γ a b => z₁ γ ⟨b, a⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176, -⟩ := y.log_height_exists_lem_2 hM.ne'
  refine ⟨L, ‹_›, y.i, y.Ω, v, N, P, le, y.absDef_314, core_arithmetic_eq_lem_15176, deg, ⟨p₁, p₂, p₃⟩, fun w hw nd γ hγ ⟨p, _, ι, a, h⟩ => ?_⟩
  simpa using fix w hw (fun c => nd (Int.cast_natCast (R := 𝓞 K) _ ▸ c)) ⟨γ.toRingEquiv, fun z m => hγ ⟨z, m⟩⟩
    ⟨⟨p, ι, a⟩, fun z q => (congrArg (‖ι <| γ z - ·‖) (pow_one z)).trans_lt (h z q)⟩


end CoreArithmeticNs2522

