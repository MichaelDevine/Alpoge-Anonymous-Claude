import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.ArtinGalois.ProjectiveVarietiesMono

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial NumberField Module
open SmoothHypersurfaces (PolynomialRingsNs56 PolynomialRingsNs10)
open SmoothHypersurfaces.EffectiveForm (IsMvpolyPolyCardExistsPred10)

theorem polynomial_rings_eq_lem_1590 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsComputableMonoExistsPred → IsMatrixCoeffExistsPred2 → IsDiscrFinrankCoeffExistsPred6 → IsFinrankCoeffExistsPred10 → IsDiscrFinrankAbsExistsPred8 → IsDiscrFinrankComputableExistsPred12 := by
  rintro o e cm ⟨h_step_hyp_58272, linear_recurrence_eq_lem_844, h4⟩ ⟨G₂, linear_recurrence_eq_lem_500, h2⟩ ⟨G₃, linear_recurrence_eq_lem_320, h3⟩ ⟨G₁, linear_recurrence_eq_lem_486, h1⟩
  have coreArithmeticDef_2492 := o.matrixSumMatrixDef_20
  obtain ⟨g₁, linear_recurrence_eq_lem_372, mvpolyPolyDef_182, le⟩ := cm G₁ linear_recurrence_eq_lem_486
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.val_fld_2690 _ _).2 a b).1
  have matrix_exists_lem_38 : Computable fun σ => h_step_hyp_58272 σ + g₁ σ + G₃ σ + G₂ σ + σ + 2 := ad (ad (ad (ad (ad linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372) linear_recurrence_eq_lem_320) linear_recurrence_eq_lem_500) Computable.id) (Computable.const 2)
  refine ⟨G₁, linear_recurrence_eq_lem_486, _, ((e.val_fld_2690 _ _).2 matrix_exists_lem_38 matrix_exists_lem_38).2.1, ?_⟩
  intro σ s N n d a b K _ _ F hσ ha hF hb M H hM H1 hG ge
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have sqrtNormIntegralDef : |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H :=
    (le_mul_of_one_le_left (abs_nonneg _) a1).trans (le_mul_of_one_le_right (zero_le_one.trans hX) H1)
  obtain ⟨g, hg⟩ := h2 σ s N n d a b K F hσ ha hF M H hM H1 hG ge
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at sqrtNormIntegralDef hH hg ⊢
  have B := fun c c' k => e.val_fld_5762 c c' _ (finrank ℚ K) k X X r1 hH
  have mvpoly_poly_eq_lem_1986 : ∀ c, 1 ≤ IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) X := fun c => hH.trans (B c 0 0).1
  have matrix_linear_eq_lem_4104 : ∀ c, 0 ≤ IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) X := fun c => zero_le_one.trans (mvpoly_poly_eq_lem_1986 c)
  have mvpoly_poly_le_lem_86 : ∀ c c', c ≤ c' → IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) X ≤ IsMvpolyPolyCardExistsPred10 c' (finrank ℚ K) X := fun c c' l => (B c c' 0).2.2.1 l le_rfl le_rfl
  have complexAnalyticDef_134 := fun c c' => ((B c c' 1).2.2.2.2.2.2.1 (one_mul _).ge).1
  obtain ⟨D, CoreArithmeticNs646, PolynomialRingsNs2250, io⟩ := h3 σ s N n d a b K F hσ ha hF hb M g _ (mvpoly_poly_eq_lem_1986 _) hG hg
  obtain ⟨γ, t, t0, t1, h_step_hyp_14582, hγ⟩ := h1 N N le_rfl K M D g CoreArithmeticNs646 io
  refine ⟨g * γ, t, t0, t1, h_step_hyp_14582, fun α => ?_⟩
  have hF' := (((o.val_fld_1050 s N n d a b K F).1 hF).1 g).1
  replace PolynomialRingsNs2250 := PolynomialRingsNs2250.trans (complexAnalyticDef_134 _ _)
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast CoreArithmeticNs646
  have core_arithmetic_le_lem_1308 := (mul_le_mul PolynomialRingsNs2250 (sqrtNormIntegralDef.trans (B 0 0 0).1) (abs_nonneg _) (matrix_linear_eq_lem_4104 _)).trans (B _ 0 0).2.2.2.1
  have core_arithmetic_le_lem_2090 := ((e.val_fld_5762 (G₁ N) (g₁ σ) _ _ 0 _ _ r1 (one_le_mul_of_one_le_of_one_le D1 a2)).2.2.1 ((le N).trans (mvpolyPolyDef_182 (by omega))) le_rfl core_arithmetic_le_lem_1308).trans (complexAnalyticDef_134 _ _)
  have q := (h4 σ s N n d a b K _ hσ ha hF' _ (mvpoly_poly_eq_lem_1986 _)).1 ((D : K) • γ.val) (fun α => ArtinGaloisNs448.mono (hg α) (mvpoly_poly_le_lem_86 _ _ (by omega))) (fun i j => ArtinGaloisNs448.mono (hγ i j) core_arithmetic_le_lem_2090) α
  replace q := ArtinGaloisNs448.mono q ((mul_le_mul (B 0 0 _).2.1 (B _ 0 _).2.2.2.2.1 (pow_nonneg (matrix_linear_eq_lem_4104 _) _) (matrix_linear_eq_lem_4104 _)).trans (B _ _ 0).2.2.2.1)
  rw [((coreArithmeticDef_2492 s N K _).2.2.2.1 d hF'.matrix_linear_eq_zero_lem_420).2.1, (coreArithmeticDef_2492 s N K F).2.1, coeff_C_mul, ← Nat.cast_pow, ← Units.val_mul] at q
  have n1 : (s + 1) * d ≤ (σ + 1) * σ := Nat.mul_le_mul (by omega) (by omega)
  have polynomial_rings_not_lem_24 : ∀ A, 2 * A + 4 + (σ + 1) * σ ≤ (A + σ + 2) * (A + σ + 2) := fun A => by nlinarith [Nat.zero_le (A * A), Nat.zero_le (A * σ)]
  have convexMeasureDef_106 := polynomial_rings_not_lem_24 (h_step_hyp_58272 σ + g₁ σ + G₃ σ + G₂ σ)
  refine ⟨⟨_, pow_pos CoreArithmeticNs646 _, ?_, q.1⟩, fun ι => le_trans ?_ ((q.2 ι).trans (mvpoly_poly_le_lem_86 _ _ (le_trans (by omega) convexMeasureDef_106)))⟩
  · rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ D.cast_nonneg PolynomialRingsNs2250 _).trans ((B _ 0 _).2.2.2.2.1.trans (mvpoly_poly_le_lem_86 _ _ (le_trans (by omega) convexMeasureDef_106)))
  · rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (pow_pos CoreArithmeticNs646 _))

end ProjectiveVarieties.E
