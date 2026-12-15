import Proofs.AbelianHeights.ArtinGaloisNs1736AbelianHeights818
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic1824

namespace CoreArithmeticNs2522

open ArtinGaloisNs2628 NumberField Module ArtinGaloisNs790 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 CoreArithmeticNs3620

variable {g M d m B : ℕ} {C : ℕ → ℕ}

theorem CoreArithmeticNs1016.core_arithmetic_prop_lem_584 (h : CoreArithmeticNs1016 (8 * g) M C) (hM : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M)
    (hB : ∀ n ≤ computableDef_24 (g + M + d), C n ≤ B) :
    CoreArithmeticNs1806 g M d (computableDef_24 (g + M + d)) (computableDef_24 (g + M + d) * B) := by
  rintro K _ A S σ U t u hK rfl good x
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

theorem CoreArithmeticNs1016.core_arithmetic_prop_lem_2596 (h : CoreArithmeticNs1016 g M C) (hM : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M) (hm : m ≠ 0)
    (hB : ∀ n ≤ computableDef_24 (g + M + d + m), C n ≤ B) :
    IsFinrankMatrixLePred2 g M d m (computableDef_24 (g + M + d + m)) (computableDef_24 (g + M + d + m) * B) := by
  rintro K _ A S σ U t u Ω N hK rfl good x h_step_hyp_61992 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := schemes_curves_prop_of_matrix_lem_2 (A := IsNormLePred22 A) (g := SchemesCurvesGaloisNs4.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_hyp_61992 hN hm ker exp
  obtain ⟨L, _, y, e, deg, matrix_linear_eq_lem_10600⟩ := core_arithmetic_prop_of_finrank_matrix_lem (n := SchemesCurvesGaloisNs4.dim A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) h_dvd_hyp_98 good (b.subsetEqualIndicator hm q) (by omega) hm (by omega) fun _ => b.mvpoly_poly_le_of_submodule_lem hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) matrix_linear_eq_lem_10600⟩

def coreArithmeticDef_2552 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  computableDef_24 n + computableDef_24 n * ((List.range (computableDef_24 n + 1)).map (coreArithmeticDef_2866 e C g)).sum

def coreArithmeticDef_1784 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  coreArithmeticDef_2552 e C (8 * x.1) (x.1 + coreArithmeticDef_1824 e (8 * x.1) + x.2.1) +
    coreArithmeticDef_2552 e C x.1 (x.1 + coreArithmeticDef_1824 e x.1 + x.2.1 + x.2.2)

theorem core_arithmetic_prop_lem_3458 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : WittSubspaceNs424.PolynomialRingsNs780 e C) :
    ArtinGaloisNs1736.PolynomialRingsNs100 (coreArithmeticDef_1784 e C) :=
  have h := computable_eq_lem_168 h
  ArtinGaloisNs1736.abelian_heights_eq_lem_2838
    (fun g => ⟨_, (h _).1, (h _).2.1, fun _ _ => (h (8 * g)).2.2.core_arithmetic_prop_lem_584 (h _).1 (h _).2.1 fun _ => sum_le_lem_488 _⟩)
    fun g => ⟨_, (h g).1, (h g).2.1, fun _ _ hk => (h g).2.2.core_arithmetic_prop_lem_2596 (h g).1 (h g).2.1 hk fun _ => sum_le_lem_488 _⟩

attribute [local irreducible] Computable computableDef_24 coreArithmeticDef_2866 coreArithmeticDef_1824 in
theorem computable_prop_lem_130 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable (coreArithmeticDef_1784 e C) := by
  have hM := computable_eq_lem_532 he
  have hP : Computable fun x : ℕ × ℕ => computableDef_24 x.2 := computable_eq_lem_78.comp .snd
  have hB : Computable₂ (coreArithmeticDef_2552 e C) := LinearRecurrenceNs142.LinearRecurrenceNatNs8.add hP (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul hP (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_1308 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map
    (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_14 (Computable.succ.comp hP)) (h := fun x n => coreArithmeticDef_2866 e C x.1 n)
      ((computable_eq_lem_626 he hC).comp (Computable.fst.comp .fst) .snd))))
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (hB.comp (by fun_prop) (by fun_prop)) (hB.comp .fst (by fun_prop))

end CoreArithmeticNs2522
