module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisLePart2

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem artin_galois_eq_lem_3564 (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

private theorem artin_galois_prop_lem_1282 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (c : k) (b : CoreArithmeticNs226 k k⟮x⟯) :
    letI := artin_galois_prop_lem_1954 (k := k) hx;
    -1 ≤ b.nat_deg_exists_lem (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.nat_deg_exists_lem (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ≤ 1 := by
  classical
  let := artin_galois_prop_lem_1954 (k := k) hx
  obtain ⟨e, -, he⟩ := artin_galois_eq_lem_5590 (artin_galois_eq_lem_3564 (k := k) x)
  rw [← supp_eq_lem_4, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> omega

variable {x : F} (hx : IsDerivCoeffExistsPred2 k x)
include hx

theorem artin_galois_prop_lem_2100 (h : F) :
    letI := artin_galois_prop_lem_1954 (k := k) hx
    haveI : Nonempty (CoreArithmeticNs226 k k⟮x⟯) := inferInstance
    ∀ b : CoreArithmeticNs226 k k⟮x⟯, ∑ᶠ (Q : CoreArithmeticNs226 k F) (_ : (artinGaloisDef_588 x).tensor_liouville_le_lem_2 Q = b), combinatoricsGraphDef_30 k x Q h =
      combinatoricsGraphDef_30 k (IntermediateField.AdjoinSimple.gen k x) b (Algebra.trace k⟮x⟯ F h) := by
  let := artin_galois_prop_lem_1954 (k := k) hx
  intro b
  have hg := artin_galois_mem_lem_46 hx
  set ξ := AdjoinSimple.gen k x with h_step_hyp_45016
  have h_eq_hyp_3212 : (ξ : F) = x := AdjoinSimple.coe_gen k x
  have h_ne_zero_hyp_416 : ξ ≠ 0 := fun e => hx.1 (by
    rw [← h_eq_hyp_3212, e, ZeroMemClass.coe_zero]
    exact isAlgebraic_zero)
  rcases le_or_gt (b.1 ξ) 1 with hle | hlt
  ·
    set w := ξ - algebraMap k k⟮x⟯ (b.ev ξ) with hw
    have coeff_ne_zero_of_val_lem : w ≠ 0 := fun e => hg.1 (by
      rw [sub_eq_zero.1 e]
      exact isAlgebraic_algebraMap _)
    have hb1 : b.nat_deg_exists_lem w = 1 :=
      le_antisymm (artin_galois_prop_lem_1282 hx _ b).2 ((b.val_lt_lem_2 coeff_ne_zero_of_val_lem).2 (b.schemes_curves_le_lem_178 hle))
    have hwK : IsDerivCoeffExistsPred2 k w := (artin_galois_iff_lem_552 hg).2 (by
      rw [hw, map_sub, artin_galois_eq_lem_9070 hg, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have h_eq_hyp_4116 : (w : F) = x - algebraMap k F (b.ev ξ) := by
      rw [hw, AddSubgroupClass.coe_sub, h_eq_hyp_3212]
      rfl
    have h_step_hyp_40286 : IsDerivCoeffExistsPred2 k (w : F) := (artin_galois_iff_lem_552 hx).2 (by
      rw [h_eq_hyp_4116, map_sub, artin_galois_eq_lem_9070 hx, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have abelianHeightsDef_568 : matrixLinearDef_196 k w ξ = 1 := by
      rw [← artin_galois_eq_lem_9070 hwK, hw, map_sub (matrixLinearDef_196 k (ξ - _)) ξ, Derivation.map_algebraMap, sub_zero]
    have polynomial_rings_eq_lem_3844 : matrixLinearDef_196 k (w : F) x = 1 := by
      rw [← artin_galois_eq_lem_9070 h_step_hyp_40286, h_eq_hyp_4116, map_sub (matrixLinearDef_196 k (x - _)) x, Derivation.map_algebraMap,
        sub_zero]
    rw [artin_galois_eq_lem_4010 hwK hg, abelianHeightsDef_568, mul_one,
      ← sum_eq_lem_2414 hx w hwK h_step_hyp_40286 b hb1 h]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [artin_galois_eq_lem_4010 h_step_hyp_40286 hx, polynomial_rings_eq_lem_3844, mul_one]
  ·
    have hi : IsDerivCoeffExistsPred2 k ξ⁻¹ := (artin_galois_iff_lem_552 hg).2 (by
      rw [Derivation.leibniz_inv, artin_galois_eq_lem_9070 hg, smul_eq_mul, mul_one, neg_ne_zero]
      exact pow_ne_zero _ (inv_ne_zero h_ne_zero_hyp_416))
    have hx0 : x ≠ 0 := fun e => h_ne_zero_hyp_416 (Subtype.ext (h_eq_hyp_3212.trans e))
    have h_step_hyp_61480 : IsDerivCoeffExistsPred2 k (ξ⁻¹ : k⟮x⟯).1 := by
      rw [IntermediateField.coe_inv, h_eq_hyp_3212]
      exact (artin_galois_iff_lem_552 hx).2 (by
        rw [Derivation.leibniz_inv, artin_galois_eq_lem_9070 hx, smul_eq_mul, mul_one, neg_ne_zero]
        exact pow_ne_zero _ (inv_ne_zero hx0))
    have abelianHeightsDef_568 : matrixLinearDef_196 k ξ⁻¹ ξ = -ξ ^ 2 := by
      have e := (matrixLinearDef_196 k ξ⁻¹).leibniz_inv ξ
      rw [artin_galois_eq_lem_9070 hi, smul_eq_mul] at e
      have e' : ξ⁻¹ ^ 2 * matrixLinearDef_196 k ξ⁻¹ ξ = -1 := by linear_combination e
      rw [← one_mul (matrixLinearDef_196 k ξ⁻¹ ξ), ← one_pow 2, ← mul_inv_cancel₀ h_ne_zero_hyp_416, mul_pow, mul_assoc, e',
        mul_neg_one]
    have polynomial_rings_eq_lem_3844 : matrixLinearDef_196 k (ξ⁻¹ : k⟮x⟯).1 x = -x ^ 2 := by
      have e := (matrixLinearDef_196 k (ξ⁻¹ : k⟮x⟯).1).leibniz_inv x
      rw [show x⁻¹ = (ξ⁻¹ : k⟮x⟯).1 by rw [IntermediateField.coe_inv, h_eq_hyp_3212], artin_galois_eq_lem_9070 h_step_hyp_61480,
        smul_eq_mul] at e
      have e' : (ξ⁻¹ : k⟮x⟯).1 ^ 2 * matrixLinearDef_196 k (ξ⁻¹ : k⟮x⟯).1 x = -1 := by linear_combination e
      rw [IntermediateField.coe_inv, h_eq_hyp_3212] at e'
      rw [← one_mul (matrixLinearDef_196 k (ξ⁻¹ : k⟮x⟯).1 x), ← one_pow 2, ← mul_inv_cancel₀ hx0, mul_pow,
        mul_assoc, IntermediateField.coe_inv, h_eq_hyp_3212, e', mul_neg_one]
    have h_step_hyp_30152 : b.nat_deg_exists_lem ξ < 0 := lt_of_not_ge fun h0 => (not_le.2 hlt) ((b.val_eq_zero_lem_16 ξ).1 h0)
    have h_step_hyp_4112 : b.nat_deg_exists_lem ξ = -1 := by
      have := (artin_galois_prop_lem_1282 hx 0 b).1
      rw [map_zero, sub_zero, ← h_step_hyp_45016] at this
      omega
    have hb1 : b.nat_deg_exists_lem ξ⁻¹ = 1 := by
      rw [← zpow_neg_one, CoreArithmeticNs226.artin_galois_eq_zero_lem_668, h_step_hyp_4112]
      norm_num
    have key := sum_eq_lem_2414 hx ξ⁻¹ hi h_step_hyp_61480 b hb1 (h * -x ^ 2)
    rw [artin_galois_eq_lem_4010 hi hg, abelianHeightsDef_568]
    have matrix_linear_mem_lem_1702 : Algebra.trace k⟮x⟯ F (h * -x ^ 2) = Algebra.trace k⟮x⟯ F h * -ξ ^ 2 := by
      rw [show h * -x ^ 2 = (-ξ ^ 2) • h by
          rw [Algebra.smul_def, map_neg, map_pow, AdjoinSimple.algebraMap_gen, mul_comm],
        map_smul, smul_eq_mul, mul_comm]
    rw [← matrix_linear_mem_lem_1702, ← key]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [artin_galois_eq_lem_4010 h_step_hyp_61480 hx, polynomial_rings_eq_lem_3844]

end ArtinGaloisNs2170
