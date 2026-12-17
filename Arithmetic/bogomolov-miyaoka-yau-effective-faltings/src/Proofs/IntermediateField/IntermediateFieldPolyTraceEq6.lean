module
public import Proofs.Valuation.ValuationDerivationPoly3
public import Proofs.WittVector.WittPolySubmodule
public import Proofs.IntermediateField.IntermediateFieldPolyAlgHom14
public import Proofs.IntermediateField.IntermediateFieldPolyTrace
import Proofs.IntermediateField.IntermediateFieldAlgHomFinsuppEq
import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomEq

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [aux_sym_6047 k K]

theorem trace_linear_map_eq_lem_2 {t : K} (ht : auxDef_12956 k t) :
    ∃ res : k → k⟮t⟯ →ₗ[k] k, (∀ a, AuxNs150.PolyLinearMapAlgHomStruct k (res a) (AdjoinSimple.gen k t) {a}) ∧
      ∀ (a : k) (g : K), sumDef_32 k t (algHomDef_64 t a g) = res a (Algebra.trace k⟮t⟯ K g) := by
  classical
  let := aux_lem_20822 (k := k) ht
  have hg := intermediate_field_lem_6 (k := k) ht
  set ξ := AdjoinSimple.gen k t with hξ
  have hB : ∀ a : k, ∃ b : aux_sym_360 k k⟮t⟯, 0 < b.aux_sym_61 (ξ - algebraMap k k⟮t⟯ a) ∧
      b.aux_sym_61 (ξ - algebraMap k k⟮t⟯ a) = 1 := fun a => (aux_lem_8958 ht a).exists
  choose B hB using hB
  let res : k → k⟮t⟯ →ₗ[k] k := fun a =>
    { toFun := aux_sym_269 k ξ (B a)
      map_add' := aux_eq_lem_8275 hg (B a)
      map_smul' := fun c h => by
        rw [Algebra.smul_def, aux_eq_lem_9274 hg, RingHom.id_apply, smul_eq_mul] }
  refine ⟨res, fun a => ?_, fun a g => ?_⟩
  · have hlt : (B a).1 (ξ - algebraMap k k⟮t⟯ a) < 1 := by
      have aux_sym_8036 : ξ - algebraMap k k⟮t⟯ a ≠ 0 := fun e => hg.1 (by
        rw [sub_eq_zero.1 e]
        exact isAlgebraic_algebraMap _)
      exact ((B a).aux_lem_281 aux_sym_8036).1 (hB a).1
    have h_step_4151 : (B a).1 ξ ≤ 1 := by
      rw [show ξ = (ξ - algebraMap k k⟮t⟯ a) + algebraMap k k⟮t⟯ a by ring]
      exact (B a).1.map_add_le hlt.le (alg_hom_le_lem_19 _ a)
    refine ⟨hg.1, fun G D hD => ?_, fun b hb => ?_, fun b hb n hn => ?_⟩
    · have h_step_47264 := hD a rfl
      have hdiff : (B a).1 (aeval ξ D - algebraMap k k⟮t⟯ (D.eval a)) < 1 := by
        have e : aeval ξ D - algebraMap k k⟮t⟯ (D.eval a) =
            (ξ - algebraMap k k⟮t⟯ a) * aeval ξ (D /ₘ (X - C a)) := by
          conv_lhs => rw [← modByMonic_add_div D (X - C a), modByMonic_X_sub_C_eq_C_eval]
          simp
        rw [e, map_mul]
        exact mul_lt_one_of_lt_of_le hlt (aeval_le_of_poly_lem_7 _ h_step_4151 _)
      have h_step_19628 : (B a).1 (aeval ξ D) ≤ 1 := aeval_le_of_poly_lem_7 _ h_step_4151 _
      have h_step_24874 : 1 ≤ (B a).1 (aeval ξ D) := by
        refine le_of_not_gt fun h => h_step_47264 ?_
        rw [← (B a).aux_sym_4299 hdiff]
        exact ((B a).aux_iff_lem_914 h_step_19628).2 h
      refine aux_eq_zero_lem_1551 hg (B a) ?_
      rw [map_mul, map_div₀]
      refine mul_le_one' ?_ (aux_le_lem_2068 (B a) h_step_4151)
      exact div_le_one_of_le₀ ((aeval_le_of_poly_lem_7 _ h_step_4151 _).trans h_step_24874) zero_le
    · rw [Set.mem_singleton_iff.1 hb]
      change aux_sym_269 k ξ (B a) _ = 1
      have := alg_hom_eq_lem_407 hg a 1 (B a) (hB a).1
      rw [pow_one] at this
      rw [this, (hB a).2]
      simp
    · rw [Set.mem_singleton_iff.1 hb]
      change aux_sym_269 k ξ (B a) _ = 0
      rw [alg_hom_eq_lem_407 hg a n (B a) (hB a).1]
      simp only [show n ≠ 1 by omega, ↓reduceIte]
  · have aux_sym_9449 : t - algebraMap k K a ≠ 0 := fun e => ht.1 (by
      rw [sub_eq_zero.1 e]
      exact isAlgebraic_algebraMap _)
    change _ = aux_sym_269 k ξ (B a) _
    rw [← aux_lem_22467 ht g (B a), sumDef_32]
    refine finsum_congr fun Q => ?_
    rw [finsum_eq_if]
    have hiff : (intermediateFieldDef_25 t).aux_sym_81 Q = B a ↔ Q.1 (t - algebraMap k K a) < 1 :=
      (aux_lem_14199 ht a Q (B a) (hB a).1).trans (Q.aux_lem_281 aux_sym_9449)
    by_cases h : Q.1 (t - algebraMap k K a) < 1
    · simp only [algHomDef_64, h, hiff.2 h, ↓reduceIte]
    · simp only [algHomDef_64, h, mt hiff.1 h, ↓reduceIte]
      simpa using aux_eq_lem_9274 ht Q 0 0

end aux_sym_5167.aux_sym_3096
