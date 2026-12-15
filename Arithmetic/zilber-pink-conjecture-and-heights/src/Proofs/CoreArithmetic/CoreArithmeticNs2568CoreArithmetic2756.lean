import Mathlib
import Proofs.MatrixLinear.CoreArithmeticNs2568ModuleUnit

set_option autoImplicit false

namespace PureShimura.CoreArithmeticNs2568

section h_step_hyp_36164
variable {Z : Type} [Group Z]

noncomputable def coreArithmeticDef_2756 (A B : Subgroup Z) : ℚ := (B.relIndex A : ℚ) / (A.relIndex B : ℚ)

def IsCoreArithmeticNeZeroPred8 (A B : Subgroup Z) : Prop := B.relIndex A ≠ 0 ∧ A.relIndex B ≠ 0

theorem core_arithmetic_eq_lem_11716 {A B : Subgroup Z} (h : IsCoreArithmeticNeZeroPred8 A B) : IsCoreArithmeticNeZeroPred8 B A := ⟨h.2, h.1⟩

theorem core_arithmetic_ne_zero_lem_76 {A B C : Subgroup Z} (h : IsCoreArithmeticNeZeroPred8 A B) (h' : IsCoreArithmeticNeZeroPred8 B C) : IsCoreArithmeticNeZeroPred8 A C :=
  ⟨Subgroup.relIndex_ne_zero_trans h'.1 h.1, Subgroup.relIndex_ne_zero_trans h.2 h'.2⟩

theorem core_arithmetic_eq_lem_7032 (D A B : Subgroup Z) (hA : D ≤ A) (hB : D ≤ B) (hDA : D.relIndex A ≠ 0) :
    coreArithmeticDef_2756 A B = (D.relIndex A : ℚ) / (D.relIndex B : ℚ) := by
  have e1 := Subgroup.relIndex_mul_relIndex D (A ⊓ B) A (le_inf hA hB) inf_le_left
  have e2 := Subgroup.relIndex_mul_relIndex D (A ⊓ B) B (le_inf hA hB) inf_le_right
  rw [Subgroup.inf_relIndex_left] at e1
  rw [Subgroup.inf_relIndex_right] at e2
  have hx : (D.relIndex (A ⊓ B) : ℚ) ≠ 0 := by
    intro h0
    apply hDA
    rw [← e1]
    simp only [Nat.cast_eq_zero] at h0
    simp [h0]
  unfold coreArithmeticDef_2756
  rw [← e1, ← e2, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hx]

theorem core_arithmetic_eq_lem_10166 {A B C : Subgroup Z} (h : IsCoreArithmeticNeZeroPred8 A B) (h' : IsCoreArithmeticNeZeroPred8 B C) :
    coreArithmeticDef_2756 A B * coreArithmeticDef_2756 B C = coreArithmeticDef_2756 A C := by
  have hAC := core_arithmetic_ne_zero_lem_76 h h'
  set D := A ⊓ B ⊓ C with hD
  have dA : D.relIndex A ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero (by simp [Subgroup.relIndex_self]) h.1) hAC.1
  have h_le_hyp_2858 : D.relIndex B ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero h.2 (by simp [Subgroup.relIndex_self])) h'.1
  have discrDef_14 : D.relIndex C ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero hAC.2 h'.2) (by simp [Subgroup.relIndex_self])
  have abelianHeightsDef_64 : D ≤ A := inf_le_left.trans inf_le_left
  have h_le_hyp_10052 : D ≤ B := inf_le_left.trans inf_le_right
  have h_step_hyp_906 : D ≤ C := inf_le_right
  rw [ core_arithmetic_eq_lem_7032 D A B abelianHeightsDef_64 h_le_hyp_10052 dA, core_arithmetic_eq_lem_7032 D B C h_le_hyp_10052 h_step_hyp_906 h_le_hyp_2858, core_arithmetic_eq_lem_7032 D A C abelianHeightsDef_64 h_step_hyp_906 dA]
  have : (D.relIndex B : ℚ) ≠ 0 := by exact_mod_cast h_le_hyp_2858
  field_simp

theorem core_arithmetic_ne_zero_lem_254 {A B : Subgroup Z} (h : IsCoreArithmeticNeZeroPred8 A B) : coreArithmeticDef_2756 A B * coreArithmeticDef_2756 B A = 1 := by
  unfold coreArithmeticDef_2756
  have a : (B.relIndex A : ℚ) ≠ 0 := by exact_mod_cast h.1
  have b : (A.relIndex B : ℚ) ≠ 0 := by exact_mod_cast h.2
  field_simp

theorem core_arithmetic_lt_lem_666 {A B : Subgroup Z} (h : IsCoreArithmeticNeZeroPred8 A B) : 0 < coreArithmeticDef_2756 A B := by
  unfold coreArithmeticDef_2756
  have a : (0 : ℚ) < B.relIndex A := by exact_mod_cast Nat.pos_of_ne_zero h.1
  have b : (0 : ℚ) < A.relIndex B := by exact_mod_cast Nat.pos_of_ne_zero h.2
  positivity

theorem core_arithmetic_eq_of_inj_lem_108 (f : Z →* Z) (hf : Function.Injective f) (A B : Subgroup Z) :
    coreArithmeticDef_2756 (A.map f) (B.map f) = coreArithmeticDef_2756 A B := by
  unfold coreArithmeticDef_2756
  rw [Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_map_map_of_injective _ _ hf]

theorem core_arithmetic_prop_of_inj_lem_20 (f : Z →* Z) (hf : Function.Injective f) {A B : Subgroup Z} (h : IsCoreArithmeticNeZeroPred8 A B) :
    IsCoreArithmeticNeZeroPred8 (A.map f) (B.map f) := by
  unfold IsCoreArithmeticNeZeroPred8
  rw [Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_map_map_of_injective _ _ hf]
  exact h

abbrev injDef_24 (z : Z) : Z →* Z := (MulAut.conj z).toMonoidHom

theorem inj_eq_lem_400 (z : Z) : Function.Injective (injDef_24 z) := (MulAut.conj z).injective

theorem core_arithmetic_eq_lem_10526 (a b : Z) : (injDef_24 b).comp (injDef_24 a) = injDef_24 (b * a) := by
  ext x
  simp [MulAut.conj_apply, mul_assoc]

theorem core_arithmetic_eq_lem_12098 (K : Subgroup Z) (a b : Z) : (K.map (injDef_24 a)).map (injDef_24 b) = K.map (injDef_24 (b * a)) := by
  rw [Subgroup.map_map, core_arithmetic_eq_lem_10526]

theorem core_arithmetic_eq_lem_22046 (K : Subgroup Z) : K.map (injDef_24 1) = K := by
  have : injDef_24 (1 : Z) = MonoidHom.id Z := by
    ext x
    simp [MulAut.conj_apply]
  rw [this, Subgroup.map_id]

end h_step_hyp_36164

theorem core_arithmetic_eq_lem_20210 : MatrixLinearStruct132 := by
  intro Z _ K S t w hw hK h_step_hyp_52528 hSK
  intro K₂
  have h_step_hyp_58418 : ∀ z : Z, IsCoreArithmeticNeZeroPred8 K (K.map (injDef_24 z)) := by
    intro z
    refine ⟨?_, hK z⟩
    have h := Subgroup.relIndex_map_map_of_injective K (K.map (injDef_24 z⁻¹)) (inj_eq_lem_400 z)
    rw [ core_arithmetic_eq_lem_12098, mul_inv_cancel, core_arithmetic_eq_lem_22046] at h
    rw [h]
    exact hK z⁻¹
  have cm2 : ∀ a b : Z, IsCoreArithmeticNeZeroPred8 (K.map (injDef_24 a)) (K.map (injDef_24 b)) := fun a b =>
    core_arithmetic_ne_zero_lem_76 (core_arithmetic_eq_lem_11716 (h_step_hyp_58418 a)) (h_step_hyp_58418 b)
  have matrixLinearDef_426 : IsCoreArithmeticNeZeroPred8 K S := ⟨hSK, h_step_hyp_52528⟩
  set δ := coreArithmeticDef_2756 (K.map (injDef_24 t)) K with hδ
  have s1 : coreArithmeticDef_2756 (K.map (injDef_24 t⁻¹)) K = coreArithmeticDef_2756 K (K.map (injDef_24 t)) := by
    rw [← core_arithmetic_eq_of_inj_lem_108 (injDef_24 t) (inj_eq_lem_400 t), core_arithmetic_eq_lem_12098, mul_inv_cancel, core_arithmetic_eq_lem_22046]
  have s1' : δ * coreArithmeticDef_2756 (K.map (injDef_24 t⁻¹)) K = 1 := by
    rw [s1]; exact core_arithmetic_ne_zero_lem_254 (core_arithmetic_eq_lem_11716 (h_step_hyp_58418 t))
  have s2 : coreArithmeticDef_2756 (K.map (injDef_24 (w * t * w⁻¹))) K = δ := by
    rw [← core_arithmetic_eq_of_inj_lem_108 (injDef_24 w⁻¹) (inj_eq_lem_400 w⁻¹), core_arithmetic_eq_lem_12098,
      show w⁻¹ * (w * t * w⁻¹) = t * w⁻¹ by group]
    have m1 := core_arithmetic_eq_lem_10166 (cm2 (t * w⁻¹) t) (core_arithmetic_eq_lem_11716 (h_step_hyp_58418 t))
    have log_sum_prod_exists_lem := core_arithmetic_eq_lem_10166 (core_arithmetic_eq_lem_11716 (h_step_hyp_58418 (t * w⁻¹))) (h_step_hyp_58418 w⁻¹)
    rw [← log_sum_prod_exists_lem, ← m1]
    have e : coreArithmeticDef_2756 (K.map (injDef_24 (t * w⁻¹))) (K.map (injDef_24 t)) = coreArithmeticDef_2756 (K.map (injDef_24 w⁻¹)) K := by
      rw [← core_arithmetic_eq_of_inj_lem_108 (injDef_24 t) (inj_eq_lem_400 t) (K.map (injDef_24 w⁻¹)) K, core_arithmetic_eq_lem_12098]
    rw [e, mul_comm (coreArithmeticDef_2756 _ K) δ, mul_assoc, core_arithmetic_ne_zero_lem_254 (core_arithmetic_eq_lem_11716 (h_step_hyp_58418 w⁻¹)), mul_one]
  rw [hw] at s2
  rw [s2] at s1'
  have finrank_lt_lem_46 : 0 < δ := core_arithmetic_lt_lem_666 (core_arithmetic_eq_lem_11716 (h_step_hyp_58418 t))
  have d1 : δ = 1 := by nlinarith
  have h_step_hyp_22884 : IsCoreArithmeticNeZeroPred8 K₂ S := core_arithmetic_ne_zero_lem_76 (core_arithmetic_eq_lem_11716 (h_step_hyp_58418 t)) matrixLinearDef_426
  refine ⟨h_step_hyp_22884.1, ?_⟩
  have key : coreArithmeticDef_2756 K₂ S = coreArithmeticDef_2756 K S := by
    rw [← core_arithmetic_eq_lem_10166 (core_arithmetic_eq_lem_11716 (h_step_hyp_58418 t)) matrixLinearDef_426]
    show δ * _ = _
    rw [d1, one_mul]
  unfold coreArithmeticDef_2756 at key
  have a : (K₂.relIndex S : ℚ) ≠ 0 := by exact_mod_cast h_step_hyp_22884.2
  have b : (K.relIndex S : ℚ) ≠ 0 := by exact_mod_cast h_step_hyp_52528
  rw [div_eq_div_iff a b] at key
  exact_mod_cast key

end PureShimura.CoreArithmeticNs2568
