import Proofs.General.AuxDefs4
import Proofs.Galois.GaloisNumberFieldMvpolyEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646
open MvPolynomial NumberField Module
open aux_sym_4033 (AuxNs211 AuxNs32)
open aux_sym_4033.AuxNs4685 (aux_sym_207)

theorem aux_lem_31194 : AuxStruct3 → auxDef_3405 → numberFieldFinrankDef_105 → numberFieldCoeffDef → AuxNs428 := by
  intro o aux_sym_3724 aux_sym_7356 ms s N n d a b r ha hb
  have aux_sym_9404 := o.aux_sym_6299
  obtain ⟨c₁, h1⟩ := aux_sym_7356 N r
  refine ⟨c₁, fun c₀ => ?_⟩
  obtain ⟨c₂, h2⟩ := ms s N n d a b c₀ ha
  obtain ⟨c₃, h3⟩ := aux_sym_3724 s N n d a b r hb
  obtain ⟨c₄, h4⟩ := o.aux_sym_10516.2 s N d
  have aux_sym_9633 : aux_sym_207 fun X => X + (c₂ : ℝ) * X ^ c₂ := aux_sym_207.aux_decl_6.add ((aux_sym_207.const c₂).mul (aux_sym_207.aux_decl_6.pow c₂))
  have aux_sym_2382 := (aux_sym_207.const c₃).mul (aux_sym_9633.pow c₃)
  obtain ⟨c, hc⟩ := ((aux_sym_207.const c₄).mul ((aux_sym_9633.add ((aux_sym_207.const c₁).mul ((aux_sym_2382.mul aux_sym_207.aux_decl_6).pow c₁))).pow c₄)).add (aux_sym_2382.pow ((s + 1) * d))
  refine ⟨c, ?_⟩
  intro K _ _ hr M F H hM H1 hF hG ge
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have aux_sym_1247 : |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H :=
    (le_mul_of_one_le_left (abs_nonneg _) a1).trans (le_mul_of_one_le_right (zero_le_one.trans hX) H1)
  obtain ⟨g, hg⟩ := h2 K M F H hM H1 hF hG ge
  have k := (hc _ hH).2
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at aux_sym_1247 hH hg k ⊢
  have aux_sym_2679 := zero_le_one.trans hH
  have aux_sym_6754 : 1 ≤ X + (c₂ : ℝ) * X ^ c₂ := hH.trans (le_add_of_nonneg_right (by positivity))
  have hg' := fun α => GaloisNumberFieldNs19.mono (hg α) (le_add_of_nonneg_left aux_sym_2679)
  beta_reduce at k
  generalize X + (c₂ : ℝ) * X ^ c₂ = Y at aux_sym_6754 hg' k
  have aux_sym_3415 := zero_le_one.trans aux_sym_6754
  obtain ⟨D, aux_sym_1531, aux_sym_10601, io⟩ := h3 K M F g Y hr.le aux_sym_6754 hF hG hg'
  obtain ⟨γ, t, t0, t1, h_step_12857, hγ⟩ := h1 K hr M D g aux_sym_1531 io
  refine ⟨g * γ, t, t0, t1, h_step_12857, fun α => ?_⟩
  have mu := ((aux_sym_9404 s N K F).2.2.2.1 d hF.aux_sym_3079).1 g.val
  have q := (h4 K _ (Y + c₁ * (c₃ * Y ^ c₃ * X) ^ c₁) mu (aux_sym_6754.trans (le_add_of_nonneg_right (by positivity)))).1 ((D : K) • γ.val)
    (fun α => GaloisNumberFieldNs19.mono (hg' α) (le_add_of_nonneg_right (by positivity))) (fun i j => GaloisNumberFieldNs19.mono (hγ i j) (le_add_of_nonneg_of_le aux_sym_3415
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul aux_sym_10601 aux_sym_1247 (abs_nonneg _) (by positivity)) _) c₁.cast_nonneg))) α
  rw [((aux_sym_9404 s N K _).2.2.2.1 d mu).2.1, (aux_sym_9404 s N K F).2.1, coeff_C_mul, ← Nat.cast_pow, ← Units.val_mul] at q
  refine ⟨⟨_, pow_pos aux_sym_1531 _, le_trans ?_ k, q.1⟩, fun ι => le_trans ?_ (((q.2 ι).trans (le_add_of_nonneg_right (by positivity))).trans k)⟩
  · rw [Nat.cast_pow]
    exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ D.cast_nonneg aux_sym_10601 _)
  · rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (pow_pos aux_sym_1531 _))

end aux_sym_7646
