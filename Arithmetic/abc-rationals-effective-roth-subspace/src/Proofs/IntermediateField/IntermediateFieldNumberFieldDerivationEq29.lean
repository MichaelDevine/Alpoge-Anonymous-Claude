import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs13
import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomEq6

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

private theorem eq_of_derivation_lem_689 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω]
    (D : Derivation aux_sym_4014 Ω Ω) {z : Ω}
    (hz : z ≠ 0) (hD : D z = 1) (n : ℤ) : z * D (z ^ n) = n * z ^ n := by
  rw [Derivation.leibniz_zpow, hD, zpow_sub_one₀ hz]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one]
  field_simp

private theorem of_derivation_lem_290 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (D : Derivation aux_sym_4014 Ω Ω) {z : Ω}
    (hz : z ≠ 0)
    (hD : D z = 1) (a b : Ω) (m n : ℤ) :
    (m : Ω) * (a * z ^ m) * D (b * z ^ n) - n * (b * z ^ n) * D (a * z ^ m) =
      z ^ m * z ^ n * (m * a * D b - n * b * D a) := by
  have h1 := eq_of_derivation_lem_689 D hz hD n
  have h2 := eq_of_derivation_lem_689 D hz hD m
  apply mul_left_cancel₀ hz
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination (↑m * a * z ^ m * b) * h1 - (↑n * b * z ^ n * a) * h2

theorem aux_sym_4612 : auxDef_9075 := by
  intro Ω _ _ C v b e j w aux_sym_6589 hw
  have : aux_sym_6463.V.aux_sym_6047 aux_sym_4014 Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  let P : aux_sym_6463.V.aux_sym_360 aux_sym_4014 Ω := v
  have h_step_22719 : ∀ f, P.1 f = v.1 f := fun _ => rfl
  set z := P.u
  set D := aux_sym_4781.AuxNs418.aux_sym_1376 aux_sym_4014 z
  have hzs := aux_sym_4781.AuxNs418.aux_lem_28459 P
  have hDz : D z = 1 := aux_sym_4781.AuxNs418.aux_eq_lem_14274 hzs
  have h_step_18726 : z ≠ 0 := P.exp_ne_zero_lem_2.2.2
  have h_step_27208 : v.1 z = exp (-1 : ℤ) := P.exp_ne_zero_lem_2.1
  have h_step_48998 : ∀ n : ℤ, v.1 (z ^ n) = exp (-n) := fun n => by
    rw [map_zpow₀, h_step_27208, ← exp_zsmul, smul_eq_mul, mul_neg, mul_one]
  set x := C.t - algebraMap aux_sym_4014 Ω b with h_step_20676
  set c := C.d z
  have h_step_41877 : ∀ f, C.d f = c * D f := fun f => by
    conv_lhs => rw [aux_sym_4781.AuxNs418.eq_of_derivation_lem_793 hzs C.d]
    rfl
  have h_step_14152 : D x = D C.t := by
    rw [h_step_20676, map_sub, Derivation.map_algebraMap, sub_zero]
  have hc : c * D x = 1 := by rw [h_step_14152, ← h_step_41877, C.fld_1546]
  have hvx : v.1 x = exp (-(e : ℤ)) := aux_sym_6589.2
  have hx0 : x ≠ 0 := fun h => by
    rw [h, map_zero] at hvx
    exact exp_ne_zero hvx.symm
  have h_step_40396 : P.aux_sym_61 x = e := by
    rw [aux_sym_6463.V.aux_sym_360.aux_sym_61, h_step_22719, hvx, log_exp, neg_neg]
  have hn : ((P.aux_sym_61 x : ℤ) : aux_sym_4014) ≠ 0 := by
    rw [h_step_40396]; exact_mod_cast aux_sym_6589.1.ne'
  obtain ⟨h_step_46856, h_step_35886⟩ := aux_sym_4781.AuxNs418.aux_ne_zero_lem_743 P hx0 hn
  have h_step_21040 : v.1 (D x) = exp (1 - e : ℤ) := by
    rw [← h_step_22719, P.aux_eq_lem_12141 h_step_46856, h_step_35886, h_step_40396, neg_sub]
  obtain ⟨w₁, h_step_24521, hww⟩ : ∃ w₁, v.1 w₁ = 1 ∧ w = w₁ * z ^ j := by
    refine ⟨w * z ^ (-j), ?_, ?_⟩
    · rw [map_mul, hw, h_step_48998, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ h_step_18726, neg_add_cancel, zpow_zero, mul_one]
  obtain ⟨x₁, h_step_4612, hxx⟩ : ∃ x₁, v.1 x₁ = 1 ∧ x = x₁ * z ^ (e : ℤ) := by
    refine ⟨x * z ^ (-(e : ℤ)), ?_, ?_⟩
    · rw [map_mul, hvx, h_step_48998, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ h_step_18726, neg_add_cancel, zpow_zero, mul_one]
  have h_step_13657 : v.1 (D w₁) ≤ 1 := aux_sym_4781.AuxNs418.aux_le_lem_2068 P h_step_24521.le
  have h_step_17752 : v.1 (D x₁) ≤ 1 := aux_sym_4781.AuxNs418.aux_le_lem_2068 P h_step_4612.le
  set E := (e : Ω) * x * D w - j * w * D x with h_step_50942
  have hE : E = z ^ (e : ℤ) * z ^ j * ((e : Ω) * x₁ * D w₁ - j * w₁ * D x₁) := by
    have := of_derivation_lem_290 D h_step_18726 hDz x₁ w₁ (e : ℤ) j
    rw [Int.cast_natCast] at this
    rw [h_step_50942, hww, hxx, this]

  have h_step_20144 : v.1 E ≤ exp (-(e : ℤ) - j) := by
    rw [hE, map_mul, map_mul, h_step_48998, h_step_48998, ← exp_add, show -(e : ℤ) + -j = -(e : ℤ) - j by ring]
    refine mul_le_of_le_one_right' ((v.1.map_sub _ _).trans (max_le ?_ ?_))
    · rw [map_mul, map_mul, h_step_4612, mul_one, ← map_natCast (algebraMap aux_sym_4014 Ω)]
      exact mul_le_one' (aux_sym_6463.V.alg_hom_le_lem_19 P _) h_step_13657
    · rw [map_mul, map_mul, h_step_24521, mul_one, ← map_intCast (algebraMap aux_sym_4014 Ω)]
      exact mul_le_one' (aux_sym_6463.V.alg_hom_le_lem_19 P _) h_step_17752
  have hgoal : ((e : Ω) * x * C.d w - j * w) * D x = E := by
    rw [h_step_41877, h_step_50942]
    linear_combination (↑e * x * D w) * hc
  have aux_sym_8200 : v.1 ((e : Ω) * x * C.d w - j * w) * exp (1 - e : ℤ) ≤ exp (-(e : ℤ) - j) := by
    rw [← h_step_21040, ← map_mul, hgoal]
    exact h_step_20144
  refine lt_of_lt_of_eq ?_ hw.symm
  by_contra hlt
  have := (mul_le_mul' (not_lt.1 hlt) (le_refl (exp (1 - e : ℤ)))).trans aux_sym_8200
  rw [← exp_add, exp_le_exp] at this
  omega

end aux_sym_4781.AuxNs4211
