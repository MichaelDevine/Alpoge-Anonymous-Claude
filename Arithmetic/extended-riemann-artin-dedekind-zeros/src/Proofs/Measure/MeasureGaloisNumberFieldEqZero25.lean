module

public import Proofs.Measure.MeasureGaloisNumberField141
public import Proofs.Galois.GaloisNumberFieldPolyEq3

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961.MeasureGaloisNs77

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020 aux_sym_10207.AuxNs214.aux_sym_7961
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_eq_zero_lem_632 {k : ℕ} (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) : aux_decl_102 h E (fun _ => (0 : h.W.M.F)) 1 = 0 := by
  classical
  have hV : aux_decl_228 h (fun _ => (0 : h.W.M.F)) 1 =
      aux_sym_10033.aux_sym_3244 fun p : Fin k × Fin (2 * 1) => if (p.2 : ℕ) = 0 then ⊥ else ⊤ := by
    unfold aux_decl_228
    congr 1
    funext p
    rw [aux_sym_6440.aux_sym_8603]
    have := p.2.isLt
    rcases Nat.lt_or_ge (p.2 : ℕ) 1 with h1 | h1
    · have h2 : (p.2 : ℕ) = 0 := by omega
      rw [if_pos h2, if_neg]
      rw [h2]; norm_num
    · have h2 : (p.2 : ℕ) = 1 := by omega
      rw [if_neg (show ¬ ((p.2 : ℕ) = 0) by omega), if_pos]
      rw [h2]; norm_num
  have hG : auxDef_7742 h E (fun _ => (0 : h.W.M.F)) 1 =
      aux_sym_10033.aux_sym_3244 fun m : Fin (aux_sym_8738 k 1) => if (m : ℕ) < k then ⊤ else ⊥ := by
    apply AuxStruct26.Sub.ext
    intro x
    rw [auxDef_7742, aux_sym_9676, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.iff_of_matrix_lem, aux_sym_2966, hV, aux_sym_10033.aux_iff_lem_857, aux_sym_10033.aux_iff_lem_857]
    constructor
    · intro hx m
      split_ifs with hm
      · exact AuxStruct26.Sub.aux_lem_554 _
      · rw [AuxStruct26.Sub.aux_sym_334]
        funext u
        refine GaloisNumberFieldNs90.eq_zero_of_sum_lem_8 E h₀ x (fun v => ?_) m (not_lt.1 hm)
        have h0 := hx (v, ⟨0, by omega⟩)
        rw [if_pos rfl, AuxStruct26.Sub.aux_sym_334] at h0
        have h_step_51736 := congrFun h0 ()
        rw [aux_sym_9294, Pi.zero_apply] at h_step_51736
        refine Eq.trans (Finset.sum_congr rfl fun m' _ => ?_) h_step_51736
        split_ifs with h1
        · rw [GaloisNumberFieldNs90.aux_eq_zero_lem_71 E v _ rfl m' h1]
        · rw [GaloisNumberFieldNs90.aux_lem_6278 E v _ rfl m' (not_lt.1 h1)]
    · intro hx p
      obtain ⟨v, i⟩ := p
      split_ifs with hp
      · rw [AuxStruct26.Sub.aux_sym_334]
        funext u
        rw [aux_sym_9294]
        refine Finset.sum_eq_zero fun m' _ => ?_
        by_cases h1 : (m' : ℕ) < k
        · rw [GaloisNumberFieldNs90.aux_eq_zero_lem_71 E v i hp m' h1, _root_.zero_smul]
        · have hm' := hx m'
          rw [if_neg h1, AuxStruct26.Sub.aux_sym_334] at hm'
          rw [congrFun hm' (), Pi.zero_apply, _root_.smul_zero]
      · exact AuxStruct26.Sub.aux_lem_554 _
  have h_step_25290 : h.W.AuxNs457 (⊤ : h.W.M.Sub Unit) := AuxStruct26.AuxNs457.gen h.W.aux_mem_lem_1565
  have h_step_39649 : h.W.AuxNs457 (⊥ : h.W.M.Sub Unit) := AuxStruct26.AuxNs457.bot Unit
  unfold aux_decl_102
  rw [hG, hV, h.sum_eq_lem_453 _ (fun m => by split_ifs; exacts [h_step_25290, h_step_39649]),
    h.sum_eq_lem_453 _ (fun p => by split_ifs; exacts [h_step_39649, h_step_25290])]
  simp only [apply_ite h.auxDef_6549, h.aux_eq_zero_lem_958, h.aux_eq_zero_lem_1971, ite_self, Finset.sum_const_zero, sub_zero]

end aux_sym_10207.AuxNs214.aux_sym_7961.MeasureGaloisNs77
