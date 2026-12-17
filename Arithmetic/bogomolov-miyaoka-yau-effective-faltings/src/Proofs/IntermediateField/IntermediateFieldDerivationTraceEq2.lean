module
public import Proofs.IntermediateField.IntermediateFieldTraceLinearMapLe

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem aux_eq_lem_5738 (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

private theorem aux_lem_12988 {x : F} (hx : auxDef_12956 k x) (c : k) (b : aux_sym_360 k k⟮x⟯) :
    letI := aux_lem_20822 (k := k) hx;
    -1 ≤ b.aux_sym_61 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.aux_sym_61 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ≤ 1 := by
  classical
  let := aux_lem_20822 (k := k) hx
  obtain ⟨e, -, he⟩ := alg_hom_option_eq_lem_2 (aux_eq_lem_5738 (k := k) x)
  rw [← aux_eq_lem_1001, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> omega

variable {x : F} (hx : auxDef_12956 k x)
include hx

theorem aux_lem_22467 (h : F) :
    letI := aux_lem_20822 (k := k) hx
    haveI : Nonempty (aux_sym_360 k k⟮x⟯) := inferInstance
    ∀ b : aux_sym_360 k k⟮x⟯, ∑ᶠ (Q : aux_sym_360 k F) (_ : (intermediateFieldDef_25 x).aux_sym_81 Q = b), aux_sym_269 k x Q h =
      aux_sym_269 k (IntermediateField.AdjoinSimple.gen k x) b (Algebra.trace k⟮x⟯ F h) := by
  let := aux_lem_20822 (k := k) hx
  intro b
  have hg := intermediate_field_lem_6 hx
  set ξ := AdjoinSimple.gen k x with h_step_39748
  have h_step_18280 : (ξ : F) = x := AdjoinSimple.coe_gen k x
  have h_step_12211 : ξ ≠ 0 := fun e => hx.1 (by
    rw [← h_step_18280, e, ZeroMemClass.coe_zero]
    exact isAlgebraic_zero)
  rcases le_or_gt (b.1 ξ) 1 with hle | hlt
  ·
    set w := ξ - algebraMap k k⟮x⟯ (b.ev ξ) with hw
    have aux_sym_8036 : w ≠ 0 := fun e => hg.1 (by
      rw [sub_eq_zero.1 e]
      exact isAlgebraic_algebraMap _)
    have hb1 : b.aux_sym_61 w = 1 :=
      le_antisymm (aux_lem_12988 hx _ b).2 ((b.aux_lem_281 aux_sym_8036).2 (b.aux_lem_12156 hle))
    have hwK : auxDef_12956 k w := (aux_iff_lem_1412 hg).2 (by
      rw [hw, map_sub, aux_eq_lem_14274 hg, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have h_step_23308 : (w : F) = x - algebraMap k F (b.ev ξ) := by
      rw [hw, AddSubgroupClass.coe_sub, h_step_18280]
      rfl
    have h_step_35565 : auxDef_12956 k (w : F) := (aux_iff_lem_1412 hx).2 (by
      rw [h_step_23308, map_sub, aux_eq_lem_14274 hx, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have aux_sym_7216 : aux_sym_1376 k w ξ = 1 := by
      rw [← aux_eq_lem_14274 hwK, hw, map_sub (aux_sym_1376 k (ξ - _)) ξ, Derivation.map_algebraMap, sub_zero]
    have aux_sym_5884 : aux_sym_1376 k (w : F) x = 1 := by
      rw [← aux_eq_lem_14274 h_step_35565, h_step_23308, map_sub (aux_sym_1376 k (x - _)) x, Derivation.map_algebraMap,
        sub_zero]
    rw [aux_eq_lem_6433 hwK hg, aux_sym_7216, mul_one,
      ← intermediate_field_trace_eq_lem_2 hx w hwK h_step_35565 b hb1 h]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [aux_eq_lem_6433 h_step_35565 hx, aux_sym_5884, mul_one]
  ·
    have hi : auxDef_12956 k ξ⁻¹ := (aux_iff_lem_1412 hg).2 (by
      rw [Derivation.leibniz_inv, aux_eq_lem_14274 hg, smul_eq_mul, mul_one, neg_ne_zero]
      exact pow_ne_zero _ (inv_ne_zero h_step_12211))
    have hx0 : x ≠ 0 := fun e => h_step_12211 (Subtype.ext (h_step_18280.trans e))
    have h_step_54402 : auxDef_12956 k (ξ⁻¹ : k⟮x⟯).1 := by
      rw [IntermediateField.coe_inv, h_step_18280]
      exact (aux_iff_lem_1412 hx).2 (by
        rw [Derivation.leibniz_inv, aux_eq_lem_14274 hx, smul_eq_mul, mul_one, neg_ne_zero]
        exact pow_ne_zero _ (inv_ne_zero hx0))
    have aux_sym_7216 : aux_sym_1376 k ξ⁻¹ ξ = -ξ ^ 2 := by
      have e := (aux_sym_1376 k ξ⁻¹).leibniz_inv ξ
      rw [aux_eq_lem_14274 hi, smul_eq_mul] at e
      have e' : ξ⁻¹ ^ 2 * aux_sym_1376 k ξ⁻¹ ξ = -1 := by linear_combination e
      rw [← one_mul (aux_sym_1376 k ξ⁻¹ ξ), ← one_pow 2, ← mul_inv_cancel₀ h_step_12211, mul_pow, mul_assoc, e',
        mul_neg_one]
    have aux_sym_5884 : aux_sym_1376 k (ξ⁻¹ : k⟮x⟯).1 x = -x ^ 2 := by
      have e := (aux_sym_1376 k (ξ⁻¹ : k⟮x⟯).1).leibniz_inv x
      rw [show x⁻¹ = (ξ⁻¹ : k⟮x⟯).1 by rw [IntermediateField.coe_inv, h_step_18280], aux_eq_lem_14274 h_step_54402,
        smul_eq_mul] at e
      have e' : (ξ⁻¹ : k⟮x⟯).1 ^ 2 * aux_sym_1376 k (ξ⁻¹ : k⟮x⟯).1 x = -1 := by linear_combination e
      rw [IntermediateField.coe_inv, h_step_18280] at e'
      rw [← one_mul (aux_sym_1376 k (ξ⁻¹ : k⟮x⟯).1 x), ← one_pow 2, ← mul_inv_cancel₀ hx0, mul_pow,
        mul_assoc, IntermediateField.coe_inv, h_step_18280, e', mul_neg_one]
    have h_step_26621 : b.aux_sym_61 ξ < 0 := lt_of_not_ge fun h0 => (not_le.2 hlt) ((b.aux_lem_29087 ξ).1 h0)
    have h_step_3624 : b.aux_sym_61 ξ = -1 := by
      have := (aux_lem_12988 hx 0 b).1
      rw [map_zero, sub_zero, ← h_step_39748] at this
      omega
    have hb1 : b.aux_sym_61 ξ⁻¹ = 1 := by
      rw [← zpow_neg_one, aux_sym_360.aux_eq_lem_11419, h_step_3624]
      norm_num
    have key := intermediate_field_trace_eq_lem_2 hx ξ⁻¹ hi h_step_54402 b hb1 (h * -x ^ 2)
    rw [aux_eq_lem_6433 hi hg, aux_sym_7216]
    have aux_sym_6778 : Algebra.trace k⟮x⟯ F (h * -x ^ 2) = Algebra.trace k⟮x⟯ F h * -ξ ^ 2 := by
      rw [show h * -x ^ 2 = (-ξ ^ 2) • h by
          rw [Algebra.smul_def, map_neg, map_pow, AdjoinSimple.algebraMap_gen, mul_comm],
        map_smul, smul_eq_mul, mul_comm]
    rw [← aux_sym_6778, ← key]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [aux_eq_lem_6433 h_step_54402 hx, aux_sym_5884]

end AuxNs4718
