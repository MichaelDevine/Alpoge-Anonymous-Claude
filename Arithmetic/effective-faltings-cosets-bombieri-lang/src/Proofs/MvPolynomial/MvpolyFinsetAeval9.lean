import Proofs.NumberField.NumberFieldMvpolyFinset15

namespace aux_sym_5167.AuxNs409.AuxNs279
open MvPolynomial AuxNs2565

namespace AuxNs1719

theorem aux_lem_12409 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (hmn : m ≤ n)
    (hG : aux_sym_270 β m G) : aux_sym_270 β n G :=
  ⟨hG.1, hG.2.1.trans hmn, fun α => (hG.2.2 α).trans hmn⟩

theorem mvpoly_aeval_eq_lem_97 {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F] {β : τ → Bool} {x : τ → F} {n : ℕ}
    {S : AuxNs343 β x n} {v : τ → τ → F} (aux_sym_6589 : S.Dual v) {s : τ} (hs : s ∉ S.D) {G : MvPolynomial τ ℤ}
    (hG : ∀ l ∈ G.vars, l ∉ S.D) :
    ∑ l, v s l * aeval x (pderiv l G) = aeval x (pderiv s G) := by
  rw [Finset.sum_eq_single s]
  · simp [(aux_sym_6589 s hs).1 s hs]
  · intro l _ hls
    by_cases hl : l ∈ G.vars
    · simp [(aux_sym_6589 s hs).1 l (hG l hl), Ne.symm hls]
    · rw [pderiv_eq_zero_of_notMem_vars hl, map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ s) h

end AuxNs1719

open AuxNs1719 in
theorem aux_lem_2950 : AuxNs1719 := by
  intro hAdd h_step_49297 τ F _ _ _ _ β x N E S v H aux_sym_6589 hH hHs h_step_31574 hx
  obtain ⟨H', s, hs, h_step_11800, h_step_255, hx', hd, hbase⟩ := h_step_49297 τ F β x E H hH hHs hx
  have h_step_33768 : s ∉ S.D := h_step_31574 s hs
  refine ⟨s, h_step_33768, hAdd τ F β x N _ S v H' s aux_sym_6589 (Nat.le_add_right _ _) (aux_lem_12409 (Nat.le_add_left _ _) h_step_255) hx'
    h_step_33768 ?_ hbase⟩
  rw [mvpoly_aeval_eq_lem_97 aux_sym_6589 h_step_33768 fun l hl => h_step_31574 l (h_step_11800 hl)]
  exact hd

end aux_sym_5167.AuxNs409.AuxNs279
