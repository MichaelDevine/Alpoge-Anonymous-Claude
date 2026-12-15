module
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

@[expose] public section

namespace Arithmetic2.V.EffectiveForm

private theorem computable_eq_lem_994 {G : ℕ → ℕ} (hG : Computable G) :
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

theorem linear_recurrence_eq_lem_118 : IsComputableEqPred2 := fun G hG => by
  have hI := computable_eq_lem_994 hG
  have h_step_hyp_53004 : Computable fun b : ℕ => G^[99] b :=
    hI.comp ((Computable.const 99).pair Computable.id)
  exact (hI.comp (h_step_hyp_53004.pair Computable.id)).of_eq fun b => rfl

end Arithmetic2.V.EffectiveForm
