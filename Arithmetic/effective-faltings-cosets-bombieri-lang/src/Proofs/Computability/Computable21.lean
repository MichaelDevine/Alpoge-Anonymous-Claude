import Proofs.Computability.Computable44
import Proofs.Computability.Computable13

namespace aux_sym_5167.D

section
variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem aux_sym_840 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_lem_722 : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem computable_lem_251 (hf : Computable f) : Computable fun a => (f a).factorial :=
  computable_lem_722.to_comp.comp hf
end

private theorem aux_decl_307 : Computable fun q : ℕ × ℕ × ℕ => q.1 := Computable.fst
private theorem aux_decl_352 : Computable fun q : ℕ × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
private theorem aux_lem_313 : Computable fun q : ℕ × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd

private theorem computable_lem_731 : Computable fun q : ℕ × ℕ × ℕ => aux_decl_457 q.1 q.2.1 := by
  unfold aux_decl_457 aux_sym_4230
  exact aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 8) aux_decl_307) (aux_lem_67 aux_decl_352 (aux_sym_435 2))) (aux_sym_10502 (aux_sym_828 aux_decl_307 aux_decl_352) (aux_sym_435 2)))
    (aux_sym_828 (aux_sym_828 (aux_sym_435 2) aux_decl_307) (aux_sym_840 aux_decl_352 (aux_sym_435 1)))

private theorem computable_lem_387 : Computable fun q : ℕ × ℕ × ℕ => auxDef_8448 q.1 q.2.1 q.2.2 := by
  unfold auxDef_8448
  exact aux_sym_10502 (aux_sym_828 (computable_lem_251 aux_decl_352) (aux_lem_67 (aux_sym_828 (aux_sym_828 (aux_sym_10502 aux_decl_352 (aux_sym_435 1)) (aux_sym_10502 aux_decl_352 (aux_sym_435 2)))
    (aux_lem_67 (aux_sym_10502 (aux_sym_828 aux_decl_307 aux_decl_352) (aux_sym_435 1)) (aux_sym_435 2))) (aux_sym_828 aux_decl_352 (aux_sym_10502 aux_decl_352 (aux_sym_435 1))))) (aux_sym_828 aux_decl_352 (aux_sym_10502 aux_decl_352 (aux_sym_435 1)))

private theorem computable_lem_214 : Computable fun q : ℕ × ℕ × ℕ => auxDef_13512 q.1 q.2.1 q.2.2 := by
  unfold auxDef_13512
  exact aux_sym_10502 aux_lem_313 (aux_sym_828 aux_decl_352 (aux_sym_828 aux_decl_307 (aux_sym_840 aux_decl_352 (aux_sym_435 1))))

private theorem computable_lem_11 : Computable fun q : ℕ × ℕ × ℕ => auxDef_9252 q.1 q.2.1 q.2.2 := by
  unfold auxDef_9252
  exact aux_sym_828 (aux_sym_10502 (aux_sym_828 aux_decl_307 aux_decl_352) (aux_sym_435 2)) (aux_sym_10502 (aux_sym_10502 computable_lem_214 aux_lem_313) (aux_sym_435 2))

private theorem computable_lem_453 : Computable fun q : ℕ × ℕ × ℕ => auxDef_10432 q.1 q.2.1 := by
  unfold auxDef_10432
  exact aux_sym_10502 (aux_sym_828 aux_decl_352 (aux_sym_840 (aux_sym_828 aux_decl_307 aux_decl_352) (aux_sym_435 1))) (aux_sym_828 aux_decl_352 (aux_sym_828 aux_decl_307 (aux_sym_840 aux_decl_352 (aux_sym_435 1))))

private theorem computable_lem_652 : Computable fun q : ℕ × ℕ × ℕ => auxDef_5863 q.1 q.2.1 := by
  unfold auxDef_5863
  exact aux_sym_828 (aux_sym_828 (aux_sym_435 64) (aux_lem_67 (aux_sym_10502 aux_decl_352 (aux_sym_435 1)) (aux_sym_435 6))) (aux_lem_67 (aux_sym_10502 (aux_sym_828 aux_decl_307 aux_decl_352) (aux_sym_435 1)) (aux_sym_435 4))

private theorem computable_lem_868 : Computable fun q : ℕ × ℕ × ℕ => auxDef_8193 q.1 q.2.1 := by
  unfold auxDef_8193
  exact aux_sym_10502 (aux_sym_828 (aux_sym_10502 (aux_sym_840 aux_decl_352 (aux_sym_435 1)) (aux_sym_435 1)) (aux_sym_10502 (aux_sym_828 aux_decl_307 aux_decl_352) (aux_sym_435 1)))
    (aux_sym_828 (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) aux_decl_352) (aux_sym_435 1)) (aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_435 2) aux_decl_307) aux_decl_352) (aux_sym_435 1)))

private theorem computable_lem_556 : Computable fun q : ℕ × ℕ × ℕ => auxDef_12128 q.1 q.2.1 := by
  unfold auxDef_12128
  exact aux_sym_10502 (aux_sym_828 (aux_sym_10502 (aux_sym_840 aux_decl_352 (aux_sym_435 1)) (aux_sym_435 1)) (aux_sym_10502 (aux_sym_828 aux_decl_307 aux_decl_352) (aux_sym_435 1)))
    (aux_sym_828 (aux_sym_10502 (aux_sym_840 aux_decl_352 (aux_sym_435 1)) (aux_sym_435 1)) (aux_sym_10502 (aux_sym_828 aux_decl_307 aux_decl_352) (aux_sym_435 1)))

private theorem computable_lem_543 : Computable fun q : ℕ × ℕ × ℕ => auxDef_6623 q.1 q.2.1 q.2.2 := by
  unfold auxDef_6623
  have h3 : Computable fun q : ℕ × ℕ × ℕ => (3 * q.2.1 + 1) * (3 * q.1 * q.2.1 + 1) :=
    aux_sym_828 (aux_sym_10502 (aux_sym_828 (aux_sym_435 3) aux_decl_352) (aux_sym_435 1)) (aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_435 3) aux_decl_307) aux_decl_352) (aux_sym_435 1))
  have h2 : Computable fun q : ℕ × ℕ × ℕ => (2 * q.2.1 + 1) * (2 * q.1 * q.2.1 + 1) :=
    aux_sym_828 (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) aux_decl_352) (aux_sym_435 1)) (aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_435 2) aux_decl_307) aux_decl_352) (aux_sym_435 1))
  exact aux_sym_10502 (aux_sym_828 (aux_sym_828 aux_lem_313 (aux_sym_10502 h3 computable_lem_868)) (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 computable_lem_652 h3) computable_lem_868) (aux_sym_435 3)))
    (aux_sym_828 (aux_sym_828 aux_lem_313 (aux_sym_10502 h2 computable_lem_556)) (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 computable_lem_652 h2) computable_lem_556) (aux_sym_435 3)))

theorem aux_lem_25570 : computableDef_91 := by
  intro aux_sym_8218 h_step_9736
  have hr := computable_lem_387
  have hm : Computable fun q : ℕ × ℕ × ℕ => auxDef_14258 auxDef_8448 q.1 q.2.1 q.2.2 := by
    unfold auxDef_14258
    exact aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_828 hr (aux_sym_10502 (aux_sym_10502 (aux_sym_435 1) aux_decl_352) computable_lem_11)) (aux_sym_435 1)) computable_lem_214) computable_lem_11
  have h1 : Computable fun q : ℕ × ℕ × ℕ =>
      auxDef_7748 (auxDef_14258 auxDef_8448) aux_sym_8218 q.1 q.2.1 q.2.2 := by
    unfold auxDef_7748
    exact aux_sym_10502 hm (aux_sym_828 h_step_9736 (aux_sym_10502 hm (aux_sym_435 1)))
  have hg : Computable fun q : ℕ × ℕ × ℕ => auxDef_10309 auxDef_8448 q.1 q.2.1 q.2.2 := by
    unfold auxDef_10309
    exact aux_sym_828 (aux_sym_828 aux_lem_313 (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) computable_lem_453) (aux_sym_435 2)))
      (aux_sym_10502 (aux_sym_10502 (aux_sym_828 hr (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_828 aux_decl_307 aux_decl_352) aux_decl_352) aux_decl_307) (aux_sym_435 6))) (aux_sym_828 (aux_sym_435 2) computable_lem_453)) (aux_sym_435 3))
  have h3 : Computable fun q : ℕ × ℕ × ℕ => auxDef_9253 (auxDef_10309 auxDef_8448) auxDef_6623 q.1 q.2.1 q.2.2 := by
    unfold auxDef_9253
    exact aux_sym_10502 hg computable_lem_543
  have h5 : Computable fun q : ℕ × ℕ × ℕ => auxDef_10293 auxDef_8448 q.1 q.2.1 q.2.2 := by
    unfold auxDef_10293
    exact aux_sym_828 aux_lem_313 (aux_sym_10502 (aux_sym_10502 (aux_sym_435 1) (aux_sym_828 (aux_sym_435 4) (aux_sym_828 aux_decl_352 (aux_sym_828 aux_decl_307 (aux_sym_840 aux_decl_352 (aux_sym_435 1))))))
      (aux_sym_828 (aux_sym_435 2) (aux_sym_828 hr (aux_sym_10502 aux_decl_352 (aux_sym_435 1)))))
  unfold auxDef_13742 auxDef_4765
  exact aux_sym_828 (aux_sym_828 (aux_sym_10502 h1 (aux_sym_435 1)) (aux_sym_10502 (aux_sym_10502 h3 h5) (aux_sym_435 1))) (aux_sym_10502 (aux_sym_828 (aux_sym_435 4) computable_lem_731) (aux_sym_435 4))

end aux_sym_5167.D
