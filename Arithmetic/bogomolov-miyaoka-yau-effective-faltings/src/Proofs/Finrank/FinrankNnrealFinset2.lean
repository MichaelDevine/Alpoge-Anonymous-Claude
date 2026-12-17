import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_6798 : auxDef_3858 := by
  intro c hA hB hI hT h_step_8167 hS hL L Ω F _ _ _ _ _ _ t ht hg C p hp h_step_47666 a a' n α α' ha' ha hF hN hN'
  have ad : ∀ m : ℤ, 2 ≤ m → AuxNs1126 (C.ν m) (C.X.R m 0) := fun m hm => (hB L Ω F t ht hg C m hm).1
  have h1 := ad a (by omega)
  have h2 := ad a' (by omega)
  have hτ := h_step_8167 Ω F F L t ht _ _ _ _ h1 h2
  have e0 : aux_sym_8373 C.X a a' 0 = box (C.X.R a 0) (C.X.R a' 0) := by rw [aux_sym_8373, aux_lem_30857, inf_top_eq]
  have h_step_34474 := (hA.degree L Ω t ht F F (F ⊗[Ω] F)).tensor _ _ _ (TensorProduct.mk Ω F F) _ _ α α' h1 h2 hτ
    (fun b v aux_sym_6589 v' hv' => (hT Ω F F b.1 _ _ _ _ (h1.1 b) (h2.1 b)).2.2 v aux_sym_6589 v' hv') hN hN'
  have := hS Ω (F ⊗[Ω] F) F L t ht _ (fun i => C.ν (a + a' + i)) (aux_sym_8373 C.X a a') (aux_sym_7426 C.X.D) p
    (fun i => ((i * (i - a) : ℕ) : ℝ) / 2) (α + α') n (e0 ▸ hτ) (fun i => by rw [aux_sym_8373, linear_map_eq_of_derivation_lem_2, aux_sym_8373, inf_assoc])
    (e0 ▸ h_step_34474) hp fun i hi => by
      rw [hF i hi]
      exact ⟨ad _ (by omega), fun b => hL L Ω F t ht C.X b hg _ (h_step_47666 b) a a' i ha' ha (hF i hi)⟩
  refine this.trans (add_le_add (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
  · rw [hF i (Finset.mem_range.1 hi)]
  · have rk : ∀ m : ℕ, 2 ≤ m → (finrank Ω (C.X.R m 0) : ℝ) ≤ 2 * aux_sym_2928 Ω F * m := by
      intro m hm
      have hd : ((m : ℤ) • C.X.K + 0).aux_sym_377 = m * (2 * aux_sym_2928 Ω F - 2) := by rw [add_zero, aux_eq_lem_11932, c.fld_1093]
      have hg' : (2 : ℤ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
      have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
      have := c.fld_1690 Ω F _ (by rw [hd]; nlinarith)
      rw [hd] at this
      have h' : (finrank Ω (C.X.R m 0) : ℤ) ≤ 2 * aux_sym_2928 Ω F * m := by
        unfold Frame.R
        nlinarith
      exact_mod_cast h'
    rw [e0, ((hI Ω F F _).2 _).1]
    push_cast
    refine (mul_le_mul (rk a (by omega)) (rk a' (by omega)) (by positivity) (by positivity)).trans (le_of_eq ?_)
    ring

end aux_sym_5167.AuxNs6291.AuxNs417
