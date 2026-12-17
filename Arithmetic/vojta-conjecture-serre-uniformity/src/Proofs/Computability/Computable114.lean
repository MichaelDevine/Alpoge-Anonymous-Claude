module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037

private theorem computable_lem_639 {G : ℕ → ℕ} (hG : Computable G) :
    Computable fun p : ℕ × ℕ => G^[p.1] p.2 := by
  have h : Computable fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) p.2 (fun _ y => G y) p.1 :=
    Computable.nat_rec Computable.fst Computable.snd
      (hG.comp (Computable.snd.comp Computable.snd)).to₂
  refine h.of_eq fun p => ?_
  obtain ⟨n, b⟩ := p
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]

theorem aux_sym_1529 : computableDef_3 := fun G hG => by
  have hI := computable_lem_639 hG
  have h_step_46925 : Computable fun b : ℕ => G^[99] b :=
    hI.comp ((Computable.const 99).pair Computable.id)
  exact (hI.comp (h_step_46925.pair Computable.id)).of_eq fun b => rfl

end aux_sym_5167.V.aux_sym_7037
