import Proofs.General.AuxLemmas1228

namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial aux_sym_4249 aux_sym_5167.D aux_sym_349

section
variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem aux_sym_10502 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem aux_sym_840 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem aux_sym_828 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem aux_lem_67 (hf : Computable f) (c : ℕ) : Computable fun a => f a ^ c :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf (Computable.const c)

private theorem aux_sym_435 (c : ℕ) : Computable fun _ : α => c := Computable.const c
end

private theorem computable_lem_722 : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n :=
    Primrec.nat_rec' Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.factorial_succ, ← ih]

private theorem aux_decl_307 : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
private theorem aux_decl_352 : Computable fun p : ℕ × ℕ => p.2 := Computable.snd

private theorem computable_lem_269 {f g : ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun p => f p ^ g p :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem computable_lem_483 : Computable fun p : ℕ × ℕ => p.1 + p.2 + 2 :=
  aux_sym_10502 (aux_sym_10502 aux_decl_307 aux_decl_352) (aux_sym_435 2)

private theorem computable_lem_537 : Computable fun p : ℕ × ℕ => aux_sym_1615 p.1 p.2 := by
  unfold aux_sym_1615 aux_decl_457 aux_sym_5167.D.aux_sym_4230
  exact aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 8) aux_decl_307) (aux_lem_67 aux_decl_352 2)) (aux_sym_10502 (aux_sym_828 aux_decl_307 aux_decl_352) (aux_sym_435 2)))
    (aux_sym_828 (aux_sym_828 (aux_sym_435 2) aux_decl_307) (aux_sym_840 aux_decl_352 (aux_sym_435 1)))) (aux_sym_828 (aux_sym_828 (aux_sym_435 100) (aux_lem_67 aux_decl_307 2)) (aux_lem_67 aux_decl_352 4))) (aux_sym_435 5)

private theorem computable_lem_358 :
    Computable fun p : ℕ × ℕ => auxDef_8448 p.1 p.2 0 := by
  have hN1 : Computable fun p : ℕ × ℕ => p.2 * (p.2 + 1) := aux_sym_828 aux_decl_352 (aux_sym_10502 aux_decl_352 (aux_sym_435 1))
  have hbase : Computable fun p : ℕ × ℕ => (p.2 + 1) * (p.2 + 2) * (p.1 * p.2 + 1) ^ 2 :=
    aux_sym_828 (aux_sym_828 (aux_sym_10502 aux_decl_352 (aux_sym_435 1)) (aux_sym_10502 aux_decl_352 (aux_sym_435 2))) (aux_lem_67 (aux_sym_10502 (aux_sym_828 aux_decl_307 aux_decl_352) (aux_sym_435 1)) 2)
  unfold auxDef_8448
  exact aux_sym_10502 (aux_sym_828 (computable_lem_722.to_comp.comp aux_decl_352) (computable_lem_269 hbase hN1)) hN1

private theorem computable_lem_412 : Computable fun p : ℕ × ℕ => auxDef_14258 p.1 p.2 := by
  unfold auxDef_14258
  exact aux_sym_828 (aux_sym_10502 computable_lem_358 (aux_sym_435 1)) (aux_sym_828 (aux_sym_435 64) (aux_lem_67 computable_lem_483 8))

private theorem computable_lem_759 : Computable fun p : ℕ × ℕ => auxDef_10293 p.1 p.2 := by
  unfold auxDef_10293
  exact aux_sym_828 (aux_sym_435 64) (aux_lem_67 computable_lem_483 8)

private theorem computable_lem_289 : Computable fun p : ℕ × ℕ => auxDef_13136 p.1 p.2 := by
  unfold auxDef_13136
  exact aux_lem_67 computable_lem_483 24

private theorem computable_lem_822 : Computable fun p : ℕ × ℕ => auxDef_2057 p.1 p.2 := by
  unfold auxDef_2057
  exact aux_lem_67 computable_lem_483 24

private theorem computable_lem_533 : Computable fun p : ℕ × ℕ => auxDef_9253 p.1 p.2 := by
  unfold auxDef_9253
  exact aux_sym_10502 computable_lem_289 computable_lem_822

private theorem computable_lem_811 : Computable fun p : ℕ × ℕ => auxDef_11893 p.1 p.2 := by
  unfold auxDef_11893
  exact aux_lem_67 computable_lem_483 16

private theorem computable_lem_468 {cm aux_sym_8218 cd cp : ℕ → ℕ → ℕ} {B : ℕ → ℕ}
    (hm : Computable fun p : ℕ × ℕ => cm p.1 p.2) (hq : Computable fun p : ℕ × ℕ => aux_sym_8218 p.1 p.2)
    (hd : Computable fun p : ℕ × ℕ => cd p.1 p.2) (hp : Computable fun p : ℕ × ℕ => cp p.1 p.2)
    (hB : Computable B) : Computable fun p : ℕ × ℕ => aux_sym_3671 cm aux_sym_8218 cd cp B p.1 p.2 := by
  have hk := computable_lem_537
  unfold aux_sym_3671
  exact aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 8) hk) (aux_sym_10502 hm (aux_sym_435 1))) (aux_sym_10502 hq (aux_sym_435 1)))
    (aux_sym_10502 (aux_sym_10502 hd hp) (aux_sym_435 1))) (aux_sym_10502 (hB.comp hk) (aux_sym_435 1))

theorem computable_lem_349 {B : ℕ → ℕ} (hB : Computable B) :
    Computable fun p : ℕ × ℕ => auxDef_11053 B p.1 p.2 := by
  unfold auxDef_11053
  exact computable_lem_468 computable_lem_412 computable_lem_759 computable_lem_533
    computable_lem_811 hB

theorem computable_lem_829 {B : ℕ → ℕ} (hB : Computable B) :
    Computable fun p : ℕ × ℕ => 9 * auxDef_11053 B p.1 p.2 * (auxDef_11053 B p.1 p.2).factorial := by
  have hc := computable_lem_349 hB
  exact aux_sym_828 (aux_sym_828 (aux_sym_435 9) hc) (computable_lem_722.to_comp.comp hc)

private theorem computable_sum_mem_lem_3 {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    Computable fun δ : ℕ => ∑ N ∈ Finset.range (δ + 1), g δ N := by
  have h : Computable fun δ : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + g δ y) (δ + 1) :=
    Computable.nat_rec (aux_sym_10502 Computable.id (aux_sym_435 1)) (aux_sym_435 0)
      (aux_sym_10502 (Computable.snd.comp Computable.snd) (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine h.of_eq fun δ => ?_
  induction δ + 1 with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]

theorem computable_lem_320 {B : ℕ → ℕ} (hB : Computable B) :
    Computable (aux_sym_10775 (auxDef_11053 B)) := by
  have hc := computable_lem_349 hB
  have hg : Computable₂ fun δ N : ℕ => auxDef_11053 B (28 * δ ^ 9) N :=
    (hc.comp (Computable.pair (aux_sym_828 (aux_sym_435 28) (aux_lem_67 Computable.fst 9)) Computable.snd)).to₂
  unfold aux_sym_10775
  exact aux_sym_828 (aux_sym_828 (aux_sym_435 4) (aux_lem_67 (aux_sym_10502 Computable.id (aux_sym_435 2)) 216)) (aux_sym_10502 (computable_sum_mem_lem_3 hg) (aux_sym_435 1))

end aux_sym_5167.aux_sym_10058
