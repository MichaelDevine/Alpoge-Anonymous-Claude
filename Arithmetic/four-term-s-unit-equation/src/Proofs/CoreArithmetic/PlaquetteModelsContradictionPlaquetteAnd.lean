module

public import Proofs.CoreArithmetic.PlaquetteModelsNormSumExists

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open CoreArithmeticNs214

theorem contradiction_of_plaquette_and_expander_routing (h₁ : SubexponentialPlaquetteApprox) (h₂ : LinearCapacityExpanderRouting) : False := by
  obtain ⟨a, e, K, n₀, a1, e1, K1, L⟩ := artinGaloisDef_40 h₁ h₂
  obtain ⟨cp, hp⟩ := inj_abs_le_lem_2
  obtain ⟨e', witt_subspace_eq_lem_2668, par⟩ := core_arithmetic_exists_lem_416 ⟨a, e, K, n₀, cp⟩ a1 e1 K1
  obtain ⟨x, c, c₂, C, c2, artinGaloisDef_132, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, xC, W⟩ := submoduleSubmoduleDef e'
  have matrix_linear_prop_lem_1058 : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) witt_subspace_eq_lem_2668).trans artinGaloisDef_132
  obtain ⟨C₁, mvpolyPolyDef_720⟩ := IsConvexMeasureLePred100 c2 matrix_linear_prop_lem_1058 combinatoricsGraphDef_634 xC matrix_linear_eq_lem_12938 W
  obtain ⟨C₂, X⟩ := core_arithmetic_exists_lem_636 (c2.trans ((Nat.le_self_pow (by omega) c).trans matrix_linear_prop_lem_1058)) mvpolyPolyDef_720
  obtain ⟨C₃, Y⟩ := core_arithmetic_exists_lem_36 (by omega) c2 artinGaloisDef_132 combinatoricsGraphDef_634 xC matrix_linear_eq_lem_12938 W mvpolyPolyDef_720
  obtain ⟨n₁, β, K', K0, q⟩ := matrix_linear_eq_lem_4018 h₁ (x + 1)
  obtain ⟨P, h⟩ := par ⟨e', x, C, C₂, C₃, n₁, β, K'⟩ rfl K0
  obtain ⟨φ, hφ⟩ := q _ _ _ h.x1 h.core_arithmetic_le_lem_5742 h.core_arithmetic_le_lem_5916
  obtain ⟨ε⟩ := norm_sum_exists_lem_4 P.T' (P.l + 1)
  obtain ⟨ψ, p1, p2⟩ := hp P.T (P.H + 1) P.π P.q P.b P.CombinatoricsGraphNs470 h.l1 P.H.succ_pos h.core_arithmetic_le_lem_4034 h.core_arithmetic_le_lem_1406 h.sqrtNormIntegralDef
    (le_trans (by omega) h.core_arithmetic_le_lem_1308) h.core_arithmetic_le_lem_2090 h.core_arithmetic_le_lem_6338
  obtain ⟨cn⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (P.H + 1) × Fin P.π ⊕ Fin P.ArtinGaloisNs2632 × Bool ⊕ Fin P.matrix_linear_prop_lem_860)
    (β := BitHypercube P.T) (by simpa [add_assoc] using h.core_arithmetic_le_lem_1308)
  have c0 : card Val.witt_subspace_exists_lem_2.IsPolynomialRingsExistsPred124 = 0 := Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))
  have cf : card (@CoreArithmeticNs638 Val.witt_subspace_exists_lem_2) = 6561 := by rw [tensor_liouville_eq_lem_798, c0]; rfl
  obtain ⟨V₁, E, v1, v2, v3, -, primeSpectrumIdealPrimeDef_4, v6, h_step_hyp_39770⟩ := L Val.witt_subspace_exists_lem_2 P.D₁ 1 (P.l + 1) P.I₁ P.Co P.IsArtinGaloisExistsPred436 P.no (a * P.I₁ + 1) P.γ₁ P.val_fld_2772
    Val.core_arithmetic_eq_lem_2432 h.matrix_linear_le_lem_2040 h.polynomial_rings_le_lem_1078 h.core_arithmetic_le_lem_1400 h.core_arithmetic_le_lem_2942 h.core_arithmetic_le_lem_1704 h.core_arithmetic_le_lem_6436 h.core_arithmetic_le_lem_3714 h.core_arithmetic_le_lem_4550 h.core_arithmetic_le_lem_5488 h.core_arithmetic_le_lem_2474 le_rfl (cf ▸ h.core_arithmetic_le_lem_6670)
  have mvpoly_poly_eq_lem_1628 : card (P.tensorLiouvilleDef_52 ⟨a, e, K, n₀, cp⟩ ε ψ cn).CoreArithmeticNs226 = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrix_linear_prop_lem_860) := by simp
  refine core_arithmetic_prop_lem_1624 (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.core_arithmetic_le_lem_4272)) (E := E) p1
    (fun Kv _ => by simpa using p2 Kv) (fun z => ⟨(core_arithmetic_le_lem_4360 h.CoreArithmeticNs646 h.D1 _).trans (primeSpectrumIdealPrimeDef_4 z).1, (primeSpectrumIdealPrimeDef_4 z).2⟩) (fun f hf => ?_)
    fun j => card_le_lem_4 h L X Y K0 hφ v1 v2 (by rwa [c0, Nat.zero_add] at v3) (v6 P.q₁ h.core_arithmetic_le_lem_5788 (cf ▸ h.core_arithmetic_le_lem_6556) h.core_arithmetic_le_lem_3056 h.core_arithmetic_le_lem_962) ε ψ cn j
  exact core_arithmetic_prop_lem_32 (𝓛 := P.tensorLiouvilleDef_52 ⟨a, e, K, n₀, cp⟩ ε ψ cn) (P := ⟨P.MatrixLinearNs718 _, P.val_fld_5096, 1, 1, P.c₁, P.σ₁⟩)
    (h_step_hyp_39770 P.T' P.T P.y P.n₁ P.σ₁ ε _ _ (cond · (16 * a * 2 ^ (a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.IsMatrixLinearExistsPred280))) h.core_arithmetic_le_lem_1694
      (mvpoly_poly_eq_lem_1628 ▸ h.core_arithmetic_le_lem_6764) rfl h.core_arithmetic_le_lem_6744 h.core_arithmetic_le_lem_5412 h.D1 rfl (core_arithmetic_lt_lem_180 h) h.core_arithmetic_le_lem_922 h.core_arithmetic_eq_lem_21712 (mvpoly_poly_eq_lem_1628 ▸ h.core_arithmetic_le_lem_5192)
      (Nat.le_mul_of_pos_right _ (by positivity)) f hf) le_rfl (by simp) h.mvpoly_poly_eq_lem_1986 h.polynomial_rings_eq_lem_4406 (by positivity) h.polynomial_rings_eq_lem_3516 h.core_arithmetic_le_lem_4034 h.MatrixLinearNs2180 h.core_arithmetic_le_lem_1406
    h.polynomial_rings_exists_lem_690 h.core_arithmetic_le_lem_4402

end
end PlacedTensorLiouville.PlaquetteModels
