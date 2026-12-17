module
public import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomEq2

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem exp_eq_lem_14 (P : aux_sym_360 k F) (m : ℤ) :
    P.1 (P.u ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, P.exp_ne_zero_lem_2.1, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one]

private theorem aux_sym_7880 {x : ℤᵐ⁰} (hx : x < 1) : x ≤ WithZero.exp (-1) := by
  refine (WithZero.lt_mul_exp_iff_le (WithZero.exp_ne_zero)).1 ?_
  rwa [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]

private theorem alg_hom_lem_43 (P : aux_sym_360 k F) {M : ℕ} (hk : ((M - 1 : ℕ) : k) ≠ 0) (hM : 1 ≤ M)
    (a : k) :
    aux_sym_1376 k P.u (algebraMap k F (a / ((1 - (M : ℤ) : ℤ) : k)) * P.u ^ (1 - (M : ℤ))) =
      algebraMap k F a * P.u ^ (-(M : ℤ)) := by
  have aux_sym_8036 : ((1 - (M : ℤ) : ℤ) : k) ≠ 0 := by
    have e : ((1 - (M : ℤ) : ℤ) : k) = -((M - 1 : ℕ) : k) := by
      rw [Nat.cast_sub hM]
      push_cast
      ring
    rw [e]
    exact neg_ne_zero.2 hk
  rw [← Algebra.smul_def, Derivation.map_smul, Derivation.leibniz_zpow,
    aux_eq_lem_14274 (aux_lem_28459 P), smul_eq_mul, mul_one, zsmul_eq_mul, Algebra.smul_def,
    ← map_intCast (algebraMap k F), ← mul_assoc, ← map_mul, div_mul_cancel₀ _ aux_sym_8036]
  congr 2
  ring

private theorem exp_le_of_alg_hom_lem_3 (P : aux_sym_360 k F) {M : ℕ} (hM : 2 ≤ M)
    (hk : ((M - 1 : ℕ) : k) ≠ 0) {φ G : F} (hφ : P.1 φ ≤ WithZero.exp (M : ℤ))
    (hG : P.1 (G - algebraMap k F (P.ev (φ * P.u ^ M) / ((1 - (M : ℤ) : ℤ) : k)) *
      P.u ^ (1 - (M : ℤ))) = WithZero.exp ((M : ℤ) - 2)) :
    P.1 (φ - aux_sym_1376 k P.u G) ≤ WithZero.exp ((M : ℤ) - 1) := by
  set a := P.ev (φ * P.u ^ M) with ha
  set T := algebraMap k F (a / ((1 - (M : ℤ) : ℤ) : k)) * P.u ^ (1 - (M : ℤ)) with hT
  have hu0 : P.u ≠ 0 := P.exp_ne_zero_lem_2.2.2
  have hreg : P.1 (φ * P.u ^ M) ≤ 1 := by
    rw [map_mul, ← zpow_natCast, exp_eq_lem_14]
    calc P.1 φ * WithZero.exp (-(M : ℤ)) ≤ WithZero.exp (M : ℤ) * WithZero.exp (-(M : ℤ)) :=
          mul_le_mul_left hφ _
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have hsplit : φ - aux_sym_1376 k P.u G =
      (φ * P.u ^ M - algebraMap k F a) * P.u ^ (-(M : ℤ)) - aux_sym_1376 k P.u (G - T) := by
    rw [map_sub, hT, alg_hom_lem_43 P hk (by omega) a, sub_mul, mul_assoc, zpow_neg,
      ← zpow_natCast, mul_inv_cancel₀ (zpow_ne_zero _ hu0)]
    ring
  rw [hsplit]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, exp_eq_lem_14, neg_neg]
    calc P.1 (φ * P.u ^ M - algebraMap k F a) * WithZero.exp (M : ℤ)
        ≤ WithZero.exp (-1) * WithZero.exp (M : ℤ) :=
          mul_le_mul_left (aux_sym_7880 (P.aux_lem_12156 hreg)) _
      _ = WithZero.exp ((M : ℤ) - 1) := by rw [← WithZero.exp_add, neg_add_eq_sub]
  · have aux_sym_8036 : G - T ≠ 0 := fun e => by
      rw [e, map_zero] at hG
      exact WithZero.exp_ne_zero hG.symm
    have h_step_26621 : P.aux_sym_61 (G - T) = 2 - (M : ℤ) := by
      rw [aux_sym_360.aux_sym_61, hG, WithZero.log_exp]
      ring
    refine (exp_le_lem_306 P aux_sym_8036).trans (WithZero.exp_le_exp.2 ?_)
    rw [h_step_26621]
    omega

theorem exp_le_of_finset_lem_5 {w : F} (hw : auxDef_12956 k w) (S : Finset (aux_sym_360 k F)) {M : ℕ}
    (hM : 2 ≤ M) (hk : ((M - 1 : ℕ) : k) ≠ 0) {h : F}
    (hh : ∀ Q ∈ S, Q.1 (h * aux_sym_1376 k Q.u w) ≤ WithZero.exp (M : ℤ)) :
    ∃ G : F, ∀ Q ∈ S, Q.1 ((h - aux_sym_1376 k w G) * aux_sym_1376 k Q.u w) ≤ WithZero.exp ((M : ℤ) - 1) := by
  obtain ⟨G, hG⟩ := approx S
    (fun Q => algebraMap k F (Q.ev (h * aux_sym_1376 k Q.u w * Q.u ^ M) / ((1 - (M : ℤ) : ℤ) : k)) *
      Q.u ^ (1 - (M : ℤ))) fun _ => (M : ℤ) - 2
  refine ⟨G, fun Q hQ => ?_⟩
  rw [sub_mul, mul_comm (aux_sym_1376 k w G), ← aux_eq_lem_9095 (aux_lem_28459 Q) hw G]
  exact exp_le_of_alg_hom_lem_3 Q hM hk (hh Q hQ) (hG Q hQ)

end AuxNs4718
