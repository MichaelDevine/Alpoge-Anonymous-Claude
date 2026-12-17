import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly52
import Proofs.Matrix.MatrixDetSubmodule5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.C

namespace AuxNs975

theorem aux_sym_9894 (aux_sym_5952 : aux_sym_1422.J.complexDef_544) {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : auxDef_12854 x i k) :
    complexDef_255 x i k ∨ (i ≠ k ∧ complexDef_255 x i i ∧ complexDef_255 x k k) := by
  unfold auxDef_12854 at h
  by_cases hik : i = k
  · left
    unfold complexDef_255
    rw [if_pos hik] at h ⊢
    exact h
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h
    by_cases hc : complexDef_637 (x i)
    · right
      refine ⟨hik, ?_, ?_⟩
      · unfold complexDef_255
        rw [if_pos rfl]
        exact hc
      · unfold complexDef_255
        rw [if_pos rfl]
        exact (aux_sym_5952 N _ _ hN).1 hc
    · left
      unfold complexDef_255
      rw [if_neg hik]
      exact ⟨hc, N, hN⟩

def aux_sym_9820 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (t : Fin n × Fin n × Fin n × Fin n) : Set (Fin n → ℂ) :=
  {x | x ∈ mvpolyIdealComplexDef_50 p ∧ s(t.1, t.2.1) ≠ s(t.2.2.1, t.2.2.2) ∧ complexDef_255 x t.1 t.2.1 ∧
    complexDef_255 x t.2.2.1 t.2.2.2}

theorem of_mvpoly_ideal_lem_45 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    {p : Ideal (MvPolynomial (Fin n) K)} (h : mvpolyIdealAlgHomDef_7 p) (T : Finset (Fin n)) :
    mvpolyIdealAlgHomDef_14 T p :=
  ⟨fun i _ c hc => h.1 i c hc, fun i _ k _ N hik => h.2 i k N hik⟩

theorem aux_ne_lem_144 {n : ℕ} {a b : Fin n} (h : a ≠ b) : s(a, a) ≠ s(b, b) := by
  intro he
  rw [Sym2.eq_iff] at he
  rcases he with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h h1

end AuxNs975

open AuxNs975 in
theorem aux_lem_6243 (hC : auxDef_11668) (aux_sym_5952 : aux_sym_1422.J.complexDef_544) : auxDef_11599 := by
  intro A B hA hU K _ _ _ n p hp hdim h_step_44574
  have hfin : ∀ t : Fin n × Fin n × Fin n × Fin n, (aux_sym_9820 p t).Finite := by
    intro t
    by_cases aux_sym_8036 : s(t.1, t.2.1) ≠ s(t.2.2.1, t.2.2.2)
    · exact (hC A B hA hU K n p hp (le_of_eq hdim) t.1 t.2.1 t.2.2.1 t.2.2.2 aux_sym_8036
        (of_mvpoly_ideal_lem_45 h_step_44574 _)).subset (fun x hx => ⟨hx.1, hx.2.2.1, hx.2.2.2⟩)
    · exact Set.finite_empty.subset (fun x hx => (aux_sym_8036 hx.2.1).elim)
  refine (Set.finite_iUnion hfin).subset ?_
  rintro x ⟨hx, i, k, i', k', aux_sym_8036, h1, h2⟩
  rw [Set.mem_iUnion]
  rcases aux_sym_9894 aux_sym_5952 h1 with g1 | ⟨hik, ga, gb⟩
  · rcases aux_sym_9894 aux_sym_5952 h2 with g2 | ⟨hik', aux_sym_4305, gb'⟩
    · exact ⟨(i, k, i', k'), hx, aux_sym_8036, g1, g2⟩
    · exact ⟨(i', i', k', k'), hx, aux_ne_lem_144 hik', aux_sym_4305, gb'⟩
  · exact ⟨(i, i, k, k), hx, aux_ne_lem_144 hik, ga, gb⟩

theorem aux_lem_25005 : auxDef_4574 := fun hC aux_sym_5952 => aux_lem_6243 hC aux_sym_5952

theorem aux_lem_14096 (hC : auxDef_11668) : auxDef_11599 := aux_lem_6243 hC aux_sym_1422.J.aux_lem_18687

end aux_sym_1422.C
