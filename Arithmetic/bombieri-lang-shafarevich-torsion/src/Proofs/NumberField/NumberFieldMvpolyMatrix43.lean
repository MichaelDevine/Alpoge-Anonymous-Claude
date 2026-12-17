import Proofs.General.AuxDefs4
import Proofs.Galois.GaloisNumberFieldMvpolyEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646
open MvPolynomial NumberField Module
open aux_sym_4033 (AuxNs211 AuxNs32)
open aux_sym_4033.AuxNs4685 (aux_sym_207)

theorem aux_lem_12835 : AuxStruct3 → numberFieldCoeffDef := by
  intro o s N n d a b c₀ ha
  have aux_sym_9404 := o.aux_sym_6299
  have sh := o.fld_2969
  obtain ⟨c₁, h1⟩ := o.fld_2955 c₀
  obtain ⟨c₆, aux_sym_10106⟩ := o.aux_sym_10516.2 s N d
  obtain ⟨c₂, c₃, c₄, h_step_17870, h3⟩ := GaloisNumberFieldNs19.aux_sym_216 aux_sym_9404 sh o.aux_sym_7831 o.fld_484 o.fld_135 o.fld_1115 o.fld_20 o.aux_sym_939 o.aux_sym_10516 ha b s N n d c₁
  have h_step_46027 : aux_sym_207 fun X => (c₆ : ℝ) * X ^ c₆ := (aux_sym_207.const c₆).mul (aux_sym_207.aux_decl_6.pow c₆)
  have aux_sym_838 := (aux_sym_207.const c₃).mul (h_step_46027.pow c₃)
  obtain ⟨c, hc⟩ := (aux_sym_207.const c₂).mul ((h_step_46027.add (((((aux_sym_207.const h_step_17870).mul (((aux_sym_207.const 1).add aux_sym_838).pow (c₁ * (N * N)))).mul
    ((aux_sym_207.const c₄).mul (h_step_46027.pow c₄))).mul aux_sym_207.aux_decl_6).mul aux_sym_838)).pow c₂)
  refine ⟨c, ?_⟩
  intro K _ _ M F H hM H1 hF hG ⟨L, _, _, _, g, hL, h_step_11691⟩
  obtain ⟨L', _, _, _, h_step_50758, hL'⟩ := h1 L hL
  letI : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have eK : algebraMap K L' = (algebraMap L L').comp (algebraMap K L) := rfl
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have l1 : H ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_left (zero_le_one.trans H1) hX
  have aux_sym_1247 : (M : ℝ) * |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_right (zero_le_one.trans hX) H1
  have hS : ∀ α, AuxNs32 ((M : ℝ) * |(discr K : ℝ)| * H) ((aux_sym_6299 g.val (map (algebraMap K L) F)).coeff α) := fun α =>
    ⟨(h_step_11691 α).1.imp fun _ k => ⟨k.1, k.2.1.trans l1, k.2.2⟩, fun ι => ((h_step_11691 α).2 ι).trans l1⟩
  have hF' : auxDef_4469 d (map (algebraMap K L') F) := ((aux_sym_9404 s N K F).2.2.2.2.2.1 L' _).2.2.2.2 d hF.aux_sym_3079
  let g' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (algebraMap L L') g
  have e1 : aux_sym_6299 g'.val (map (algebraMap K L') F) = map (algebraMap L L') (aux_sym_6299 g.val (map (algebraMap K L) F)) := by
    rw [((aux_sym_9404 s N L _).2.2.2.2.2.1 L' _).1, map_map, eK]
    rfl
  obtain ⟨t, ht, h_step_9845, hT⟩ := (aux_sym_10106 L' (aux_sym_6299 g'.val (map (algebraMap K L') F)) _ (((aux_sym_9404 s N L' _).2.2.2.1 d hF').1 _) hH).2 hF.pos (by
    intro α
    rw [e1, coeff_map]
    exact ((sh L _).2.2 L' _).1.2 (hS α))
  have hb' : (t : L') ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  let h : GL (Fin N) L' := ⟨(t : L') • g'.val, (t : L')⁻¹ • (g'⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩
  rw [← ((aux_sym_9404 s N L' _).2.2.2.1 d hF').2.1] at hT
  obtain ⟨γ, hγ⟩ := h3 K L' M _ F h hL' hM (le_trans (by exact_mod_cast ht) h_step_9845) hF hG hT
  refine ⟨γ, fun α => GaloisNumberFieldNs19.mono (hγ α) (le_trans ?_ (hc _ hH).2)⟩
  have aux_sym_2679 := zero_le_one.trans hH
  have aux_sym_3415 := zero_le_one.trans hX
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at aux_sym_1247 aux_sym_2679 ⊢
  generalize (M : ℝ) * |(discr K : ℝ)| = Y at aux_sym_1247 aux_sym_3415 ⊢
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left aux_sym_1247 (by positivity)) (by positivity))) _) c₂.cast_nonneg

end aux_sym_7646
