import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.ArtinGalois.ProjectiveVarietiesMono

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties
open MvPolynomial NumberField Module
open SmoothHypersurfaces (PolynomialRingsNs56 PolynomialRingsNs10)
open SmoothHypersurfaces.MatrixLinearNs1876 (ArtinGaloisNs42)

theorem polynomial_rings_eq_lem_6934 : CoreArithmeticNs14 → IsFinrankCoeffValExistsPred → IsDiscrFinrankAbsExistsPred40 → IsDiscrCoeffValExistsPred → ArtinGaloisNs86 := by
  intro o polynomial_rings_prop_lem_664 subsetLogPrice ms s N n d a b r ha hb
  have coreArithmeticDef_2492 := o.matrixSumMatrixDef_20
  obtain ⟨c₁, h1⟩ := subsetLogPrice N r
  refine ⟨c₁, fun c₀ => ?_⟩
  obtain ⟨c₂, h2⟩ := ms s N n d a b c₀ ha
  obtain ⟨c₃, h3⟩ := polynomial_rings_prop_lem_664 s N n d a b r hb
  obtain ⟨c₄, h4⟩ := o.core_arithmetic_eq_lem_24628.2 s N d
  have polynomial_rings_eq_lem_6492 : ArtinGaloisNs42 fun X => X + (c₂ : ℝ) * X ^ c₂ := ArtinGaloisNs42.polynomial_rings_eq_lem_6.add ((ArtinGaloisNs42.const c₂).mul (ArtinGaloisNs42.polynomial_rings_eq_lem_6.pow c₂))
  have coeffDef_22 := (ArtinGaloisNs42.const c₃).mul (polynomial_rings_eq_lem_6492.pow c₃)
  obtain ⟨c, hc⟩ := ((ArtinGaloisNs42.const c₄).mul ((polynomial_rings_eq_lem_6492.add ((ArtinGaloisNs42.const c₁).mul ((coeffDef_22.mul ArtinGaloisNs42.polynomial_rings_eq_lem_6).pow c₁))).pow c₄)).add (coeffDef_22.pow ((s + 1) * d))
  refine ⟨c, ?_⟩
  intro K _ _ hr M F H hM H1 hF hG ge
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have sqrtNormIntegralDef : |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H :=
    (le_mul_of_one_le_left (abs_nonneg _) a1).trans (le_mul_of_one_le_right (zero_le_one.trans hX) H1)
  obtain ⟨g, hg⟩ := h2 K M F H hM H1 hF hG ge
  have k := (hc _ hH).2
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at sqrtNormIntegralDef hH hg k ⊢
  have MatrixLinearNs766 := zero_le_one.trans hH
  have MatrixLinearNs1718 : 1 ≤ X + (c₂ : ℝ) * X ^ c₂ := hH.trans (le_add_of_nonneg_right (by positivity))
  have hg' := fun α => ArtinGaloisNs448.mono (hg α) (le_add_of_nonneg_left MatrixLinearNs766)
  beta_reduce at k
  generalize X + (c₂ : ℝ) * X ^ c₂ = Y at MatrixLinearNs1718 hg' k
  have IsPolynomialRingsExistsPred146 := zero_le_one.trans MatrixLinearNs1718
  obtain ⟨D, CoreArithmeticNs646, PolynomialRingsNs2250, io⟩ := h3 K M F g Y hr.le MatrixLinearNs1718 hF hG hg'
  obtain ⟨γ, t, t0, t1, h_step_hyp_14582, hγ⟩ := h1 K hr M D g CoreArithmeticNs646 io
  refine ⟨g * γ, t, t0, t1, h_step_hyp_14582, fun α => ?_⟩
  have mu := ((coreArithmeticDef_2492 s N K F).2.2.2.1 d hF.matrix_linear_eq_zero_lem_420).1 g.val
  have q := (h4 K _ (Y + c₁ * (c₃ * Y ^ c₃ * X) ^ c₁) mu (MatrixLinearNs1718.trans (le_add_of_nonneg_right (by positivity)))).1 ((D : K) • γ.val)
    (fun α => ArtinGaloisNs448.mono (hg' α) (le_add_of_nonneg_right (by positivity))) (fun i j => ArtinGaloisNs448.mono (hγ i j) (le_add_of_nonneg_of_le IsPolynomialRingsExistsPred146
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul PolynomialRingsNs2250 sqrtNormIntegralDef (abs_nonneg _) (by positivity)) _) c₁.cast_nonneg))) α
  rw [((coreArithmeticDef_2492 s N K _).2.2.2.1 d mu).2.1, (coreArithmeticDef_2492 s N K F).2.1, coeff_C_mul, ← Nat.cast_pow, ← Units.val_mul] at q
  refine ⟨⟨_, pow_pos CoreArithmeticNs646 _, le_trans ?_ k, q.1⟩, fun ι => le_trans ?_ (((q.2 ι).trans (le_add_of_nonneg_right (by positivity))).trans k)⟩
  · rw [Nat.cast_pow]
    exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ D.cast_nonneg PolynomialRingsNs2250 _)
  · rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (pow_pos CoreArithmeticNs646 _))

end ProjectiveVarieties
