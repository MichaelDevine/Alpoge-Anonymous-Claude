import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.ArtinGalois.ProjectiveVarietiesMono

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties
open MvPolynomial NumberField Module
open SmoothHypersurfaces (PolynomialRingsNs56 PolynomialRingsNs10)
open SmoothHypersurfaces.MatrixLinearNs1876 (ArtinGaloisNs42)

theorem polynomial_rings_eq_lem_2838 : CoreArithmeticNs14 → IsDiscrCoeffValExistsPred := by
  intro o s N n d a b c₀ ha
  have coreArithmeticDef_2492 := o.matrixSumMatrixDef_20
  have sh := o.val_fld_6696
  obtain ⟨c₁, h1⟩ := o.val_fld_6668 c₀
  obtain ⟨c₆, core_arithmetic_eq_lem_23628⟩ := o.core_arithmetic_eq_lem_24628.2 s N d
  obtain ⟨c₂, c₃, c₄, h_step_hyp_20200, h3⟩ := ArtinGaloisNs448.matrix_linear_prop_of_matrix_lem coreArithmeticDef_2492 sh o.core_arithmetic_eq_lem_18102 o.val_fld_1050 o.val_fld_288 o.val_fld_2512 o.val_fld_52 o.core_arithmetic_prop_of_prime_lem_8 o.core_arithmetic_eq_lem_24628 ha b s N n d c₁
  have h_step_hyp_51980 : ArtinGaloisNs42 fun X => (c₆ : ℝ) * X ^ c₆ := (ArtinGaloisNs42.const c₆).mul (ArtinGaloisNs42.polynomial_rings_eq_lem_6.pow c₆)
  have core_arithmetic_ne_zero_lem_70 := (ArtinGaloisNs42.const c₃).mul (h_step_hyp_51980.pow c₃)
  obtain ⟨c, hc⟩ := (ArtinGaloisNs42.const c₂).mul ((h_step_hyp_51980.add (((((ArtinGaloisNs42.const h_step_hyp_20200).mul (((ArtinGaloisNs42.const 1).add core_arithmetic_ne_zero_lem_70).pow (c₁ * (N * N)))).mul
    ((ArtinGaloisNs42.const c₄).mul (h_step_hyp_51980.pow c₄))).mul ArtinGaloisNs42.polynomial_rings_eq_lem_6).mul core_arithmetic_ne_zero_lem_70)).pow c₂)
  refine ⟨c, ?_⟩
  intro K _ _ M F H hM H1 hF hG ⟨L, _, _, _, g, hL, h_eq_hyp_2056⟩
  obtain ⟨L', _, _, _, h_eq_hyp_8870, hL'⟩ := h1 L hL
  letI : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have eK : algebraMap K L' = (algebraMap L L').comp (algebraMap K L) := rfl
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have l1 : H ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_left (zero_le_one.trans H1) hX
  have sqrtNormIntegralDef : (M : ℝ) * |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_right (zero_le_one.trans hX) H1
  have hS : ∀ α, PolynomialRingsNs10 ((M : ℝ) * |(discr K : ℝ)| * H) ((matrixSumMatrixDef_20 g.val (map (algebraMap K L) F)).coeff α) := fun α =>
    ⟨(h_eq_hyp_2056 α).1.imp fun _ k => ⟨k.1, k.2.1.trans l1, k.2.2⟩, fun ι => ((h_eq_hyp_2056 α).2 ι).trans l1⟩
  have hF' : IsSuppSubsetPred d (map (algebraMap K L') F) := ((coreArithmeticDef_2492 s N K F).2.2.2.2.2.1 L' _).2.2.2.2 d hF.matrix_linear_eq_zero_lem_420
  let g' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (algebraMap L L') g
  have e1 : matrixSumMatrixDef_20 g'.val (map (algebraMap K L') F) = map (algebraMap L L') (matrixSumMatrixDef_20 g.val (map (algebraMap K L) F)) := by
    rw [((coreArithmeticDef_2492 s N L _).2.2.2.2.2.1 L' _).1, map_map, eK]
    rfl
  obtain ⟨t, ht, h_step_hyp_11214, hT⟩ := (core_arithmetic_eq_lem_23628 L' (matrixSumMatrixDef_20 g'.val (map (algebraMap K L') F)) _ (((coreArithmeticDef_2492 s N L' _).2.2.2.1 d hF').1 _) hH).2 hF.pos (by
    intro α
    rw [e1, coeff_map]
    exact ((sh L _).2.2 L' _).1.2 (hS α))
  have hb' : (t : L') ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  let h : GL (Fin N) L' := ⟨(t : L') • g'.val, (t : L')⁻¹ • (g'⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩
  rw [← ((coreArithmeticDef_2492 s N L' _).2.2.2.1 d hF').2.1] at hT
  obtain ⟨γ, hγ⟩ := h3 K L' M _ F h hL' hM (le_trans (by exact_mod_cast ht) h_step_hyp_11214) hF hG hT
  refine ⟨γ, fun α => ArtinGaloisNs448.mono (hγ α) (le_trans ?_ (hc _ hH).2)⟩
  have MatrixLinearNs766 := zero_le_one.trans hH
  have IsPolynomialRingsExistsPred146 := zero_le_one.trans hX
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at sqrtNormIntegralDef MatrixLinearNs766 ⊢
  generalize (M : ℝ) * |(discr K : ℝ)| = Y at sqrtNormIntegralDef IsPolynomialRingsExistsPred146 ⊢
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left sqrtNormIntegralDef (by positivity)) (by positivity))) _) c₂.cast_nonneg

end ProjectiveVarieties
