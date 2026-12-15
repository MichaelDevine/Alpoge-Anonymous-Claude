module
public import Proofs.CoreArithmetic.PlaquetteModelsNormSumExistsPart2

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
  obtain ⟨a, e, K, n₀, ha, he, hK, L⟩ := artinGaloisDef_40 h₁ h₂
  obtain ⟨cp, h_eq_hyp_6708⟩ := inj_abs_le_lem_2
  obtain ⟨e', matrix_linear_eq_zero_lem_1192, hP⟩ := core_arithmetic_exists_lem_416 ⟨a, e, K, n₀, cp⟩ ha he hK
  obtain ⟨x, c, c₂, C, hc, hcx, hc₂, h_step_hyp_38772, hxC, hW⟩ := submoduleSubmoduleDef e'
  have h_dvd_hyp_98 : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) matrix_linear_eq_zero_lem_1192).trans hcx
  obtain ⟨C', hT⟩ := IsConvexMeasureLePred100 hc h_dvd_hyp_98 h_step_hyp_38772 hxC hc₂ hW
  obtain ⟨C₂, hX⟩ := core_arithmetic_exists_lem_636 (hc.trans ((Nat.le_self_pow (by norm_num) c).trans h_dvd_hyp_98)) hT
  obtain ⟨C₃, hY⟩ := core_arithmetic_exists_lem_36 (by omega) hc hcx h_step_hyp_38772 hxC hc₂ hW hT
  obtain ⟨euclid_norm_eq_lem_8, β, matrixLinearDef_710, h_ideal_prime_le_hyp_2, hq⟩ := matrix_linear_eq_lem_4018 h₁ (x + 1)
  obtain ⟨P, h⟩ := hP ⟨e', x, C, C₂, C₃, euclid_norm_eq_lem_8, β, matrixLinearDef_710⟩ rfl h_ideal_prime_le_hyp_2
  set k : PolynomialRingsPointsNs := ⟨a, e, K, n₀, cp⟩
  obtain ⟨φ, hφ⟩ := hq P.C₀ P.C₀' P.n h.x1 h.core_arithmetic_le_lem_5742 h.core_arithmetic_le_lem_5916
  obtain ⟨ε⟩ := norm_sum_exists_lem_4 P.T' (P.l + 1)
  obtain ⟨ψ, hψ, hΘ⟩ := h_eq_hyp_6708 P.T (P.H + 1) P.π P.q P.b P.CombinatoricsGraphNs470 h.l1 (Nat.succ_pos _) h.core_arithmetic_le_lem_4034 h.core_arithmetic_le_lem_1406 h.sqrtNormIntegralDef
    (le_trans (by omega) h.core_arithmetic_le_lem_1308) h.core_arithmetic_le_lem_2090 h.core_arithmetic_le_lem_6338
  obtain ⟨cn⟩ : Nonempty (Fin (P.H + 1) × Fin P.π ⊕ Fin P.ArtinGaloisNs2632 × Bool ⊕ Fin P.matrix_linear_prop_lem_860 ↪ BitHypercube P.T) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm, Nat.add_assoc] using h.core_arithmetic_le_lem_1308)
  have h0 : card (@Val.IsPolynomialRingsExistsPred124 Val.witt_subspace_exists_lem_2) = 0 := Fintype.card_eq_zero_iff.2 ⟨nofun⟩
  have hfac : card (@CoreArithmeticNs638 Val.witt_subspace_exists_lem_2) = 6561 := by rw [@tensor_liouville_eq_lem_798 Val.witt_subspace_exists_lem_2, h0]; simp
  obtain ⟨V₁, E, v1, v2, v3, -, hE, h_step_hyp_33864, hS⟩ := L Val.witt_subspace_exists_lem_2 P.D₁ 1 (P.l + 1) P.I₁ P.Co P.IsArtinGaloisExistsPred436 P.no
    (k.a * P.I₁ + 1) P.γ₁ P.val_fld_2772 nofun h.matrix_linear_le_lem_2040 h.polynomial_rings_le_lem_1078 h.core_arithmetic_le_lem_1400 h.core_arithmetic_le_lem_2942 h.core_arithmetic_le_lem_1704 h.core_arithmetic_le_lem_6436 h.core_arithmetic_le_lem_3714 h.core_arithmetic_le_lem_4550 h.core_arithmetic_le_lem_5488 h.core_arithmetic_le_lem_2474 le_rfl
    (by rw [hfac]; exact h.core_arithmetic_le_lem_6670)
  have hPl : card (P.tensorLiouvilleDef_52 k ε ψ cn).CoreArithmeticNs226 = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrix_linear_prop_lem_860) := by simp
  refine core_arithmetic_prop_lem_1624 (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.core_arithmetic_le_lem_4272)) (E := E) hψ
    (fun Kv _ => ?_) (fun z => ⟨(core_arithmetic_le_lem_4360 h.CoreArithmeticNs646 h.D1 _).trans (hE z).1, (hE z).2⟩) (fun f hf => ?_)
    fun j => card_le_lem_4 h L hX hY h_ideal_prime_le_hyp_2 hφ v1 v2 (by simpa [h0] using v3)
      (h_step_hyp_33864 P.q₁ h.core_arithmetic_le_lem_5788 (by rw [hfac]; exact h.core_arithmetic_le_lem_6556) h.core_arithmetic_le_lem_3056 h.core_arithmetic_le_lem_962) ε ψ cn j
  · obtain ⟨Θ, hR, hx⟩ := hΘ Kv
    exact ⟨Θ, by simpa [Nat.mul_assoc] using hR, hx⟩
  · have mvpoly_poly_submodule_exists_lem_6 := hS P.T' P.T P.y P.n₁ P.σ₁ ε (P.tensorLiouvilleDef_52 k ε ψ cn).CoreArithmeticNs226 ⟨P.MatrixLinearNs718 k, P.val_fld_5096, 1, 1, P.c₁, P.σ₁⟩
      (fun b => cond b (16 * k.a * 2 ^ (k.a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.IsMatrixLinearExistsPred280))) h.core_arithmetic_le_lem_1694
      (hPl ▸ h.core_arithmetic_le_lem_6764) rfl h.core_arithmetic_le_lem_6744 h.core_arithmetic_le_lem_5412 h.D1 rfl (core_arithmetic_lt_lem_180 h) h.core_arithmetic_le_lem_922 h.core_arithmetic_eq_lem_21712 (by rw [hPl]; exact h.core_arithmetic_le_lem_5192)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) f hf
    exact core_arithmetic_prop_lem_32 mvpoly_poly_submodule_exists_lem_6 le_rfl (by simp) h.mvpoly_poly_eq_lem_1986 h.polynomial_rings_eq_lem_4406 (Nat.two_pow_pos _) h.polynomial_rings_eq_lem_3516 h.core_arithmetic_le_lem_4034 h.MatrixLinearNs2180 h.core_arithmetic_le_lem_1406 h.polynomial_rings_exists_lem_690 h.core_arithmetic_le_lem_4402

end
end PlacedTensorLiouville.PlaquetteModels
