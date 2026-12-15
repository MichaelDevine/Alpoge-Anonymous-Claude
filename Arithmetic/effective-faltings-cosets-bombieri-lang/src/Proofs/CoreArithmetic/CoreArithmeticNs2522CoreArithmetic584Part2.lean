import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticNe
import Proofs.ArtinGalois.AbelianHeightsNs338SumExists298

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
    ExplicitBounds.ArtinGaloisNs2628
namespace CoreArithmeticNs2522

open NumberField Module

variable {g M d m B : ℕ} {C : ℕ → ℕ}

theorem CoreArithmeticNs1016.core_arithmetic_prop_lem_584 (h : CoreArithmeticNs1016 (8 * g) M C) (hM : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M)
    (hB : ∀ n ≤ computableDef_24 (g + M + d), C n ≤ B) :
    CoreArithmeticNs1806 g M d (computableDef_24 (g + M + d)) (computableDef_24 (g + M + d) * B) := by
  rintro K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : artinGaloisDef_782 →+* ℂ, e.comp (algebraMap K artinGaloisDef_782) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ artinGaloisDef_782 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K artinGaloisDef_782 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : artinGaloisDef_782 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := ArtinGaloisNs1422.matrix_linear_eq_lem_8518 e
  obtain ⟨_, _, X, ρ, k⟩ :=
    AbelianHeightsNs338.schemes_curves_exists_lem_258 (g := schemesCurvesDef_674 A) (AbelianHeightsNs338.matrixDef_248 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_le_hyp_1426, h_le_hyp_2404, h_step_hyp_12990⟩ :=
    AbelianHeightsNs338.matrix_iff_lem_132 (n := Fin (8 * schemesCurvesDef_674 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ :=
    AbelianHeightsNs338.artin_galois_prop_of_matrix_lem_24 k z.sg z₂ z₃ h_le_hyp_2404 h_le_hyp_1426 h_step_hyp_12990 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, matrix_linear_eq_lem_10600⟩ :=
    core_arithmetic_prop_of_finrank_matrix_lem_4 (n := schemesCurvesDef_674 A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) h_dvd_hyp_98 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by
    positivity) matrix_linear_eq_lem_10600⟩

theorem CoreArithmeticNs1016.core_arithmetic_prop_lem_2596 (h : CoreArithmeticNs1016 g M C) (hM : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M) (hm : m ≠ 0)
    (hB : ∀ n ≤ computableDef_24 (g + M + d + m), C n ≤ B) :
    IsFinrankMatrixLePred2 g M d m (computableDef_24 (g + M + d + m)) (computableDef_24 (g + M + d + m) * B) := by
  rintro K _ A S σ U t u Ω N hK rfl good x h_step_hyp_61992 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ :=
    AbelianHeightsNs338.schemes_curves_prop_of_matrix_lem_4 (A := AbelianHeightsNs338.matrixDef_248 A) (g := schemesCurvesDef_674 A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_hyp_61992 hN hm ker exp
  obtain ⟨L, _, y, e, deg, matrix_linear_eq_lem_10600⟩ :=
    core_arithmetic_prop_of_finrank_matrix_lem_4 (n := schemesCurvesDef_674 A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) h_dvd_hyp_98 good (b.artin_galois_eq_lem_5934 hm q) (by omega) hm (by
      omega) fun _ => b.artin_galois_eq_lem_5018 hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) matrix_linear_eq_lem_10600⟩

attribute [local irreducible] Computable computableDef_24 coreArithmeticDef_2866 coreArithmeticDef_1824 in
theorem computable_prop_lem_130 {e : ℕ → ℕ} {C : ℕ → ℕ →
    ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable (coreArithmeticDef_1784 e C) := by
  have hM := computable_eq_lem_532 he
  have hP : Computable fun x : ℕ × ℕ => computableDef_24 x.2 := computable_eq_lem_78.comp .snd
  have hB : Computable₂ (coreArithmeticDef_2552 e C) :=
    LinearRecurrenceNatNs4.computable_eq_lem_1048 hP (LinearRecurrenceNatNs4.computable_eq_lem_1212 hP
    (LinearRecurrenceNatNs4.computable_eq_lem_356 (LinearRecurrenceNatNs4.computable_eq_lem_338
    (LinearRecurrenceNatNs4.computable_eq_lem_790 (Computable.succ.comp hP)) (h := fun x n =>
      coreArithmeticDef_2866 e C x.1 n)
      ((computable_eq_lem_626 he hC).comp (Computable.fst.comp .fst) .snd))))
  exact LinearRecurrenceNatNs4.computable_eq_lem_1048 (hB.comp (by fun_prop) (by fun_prop)) (hB.comp .fst (by
    fun_prop))

end CoreArithmeticNs2522
