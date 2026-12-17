module
public import Proofs.Computability.ComputableFinsetCard

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

namespace AuxNs1117

variable {α : Type*} [Primcodable α]

theorem computable_lem_767 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq
    fun a n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, ← ih]

theorem computable_lem_48 {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a ^ g a :=
  computable_lem_767.comp hf hg

theorem computable_lem_57 {m k : α → ℕ} (hm : Primrec m) (hk : Primrec k) :
    Primrec fun a => auxDef_9190 (m a) (k a) :=
  computable_lem_48 (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hk hm)) hk

theorem computable_lem_416 {m k c : α → ℕ} (hm : Primrec m) (hk : Primrec k)
    (hc : Primrec c) : Primrec fun a => auxDef_3956 (m a) (k a) (c a) := by
  have hS := computable_lem_57 hm hk
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.const 1) hS)
    (computable_lem_48
      (Primrec.nat_mul.comp (computable_lem_48 (Primrec.nat_add.comp hc (Primrec.const 1)) hk)
        (computable_lem_48 (Primrec.nat_mul.comp hS (computable_lem_48 hk hk))
          (Primrec.nat_add.comp hk (Primrec.const 1))))
      hk)

theorem computable_lem_99 {k : α → ℕ} (hk : Primrec k) :
    Primrec fun a => auxDef_1909 (k a) :=
  computable_lem_48 (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.nat_add.comp hk (Primrec.const 1)) hk)

theorem computable_lem_858 {m k c : α → ℕ} (hm : Primrec m) (hk : Primrec k)
    (hc : Primrec c) : Primrec fun a => auxDef_8174 (m a) (k a) (c a) :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 4) (computable_lem_416 hm hk hc))
      (computable_lem_48 (computable_lem_99 hk) (Primrec.const 2)))
    (Primrec.nat_mul.comp (Primrec.const 2) (computable_lem_48 hk hk))

theorem computable_finset_mem_lem_8 {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ =>
      ∑ k ∈ Finset.range p.2, auxDef_8174 p.1 k (K (k - 1)) := by
  have hbound : Computable fun r : ℕ × ℕ × ℕ => auxDef_8174 r.1 r.2.1 r.2.2 :=
    (computable_lem_858 Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to_comp
  have h_step_21392 : Computable fun q : ℕ × ℕ => (q.1, q.2, K (q.2 - 1)) :=
    Computable.pair Computable.fst (Computable.pair Computable.snd
      (hK.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)).to_comp))
  have h_step_12338 : Computable fun q : ℕ × ℕ => auxDef_8174 q.1 q.2 (K (q.2 - 1)) :=
    Computable.comp (f := fun r : ℕ × ℕ × ℕ => auxDef_8174 r.1 r.2.1 r.2.2)
      (g := fun q : ℕ × ℕ => (q.1, q.2, K (q.2 - 1))) hbound h_step_21392
  have h_step_16059 : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => (x.1.1, x.2.1) :=
    Computable.pair (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have aux_sym_5024 : Computable fun x : (ℕ × ℕ) × ℕ × ℕ =>
      x.2.2 + auxDef_8174 x.1.1 x.2.1 (K (x.2.1 - 1)) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.comp (f := fun q : ℕ × ℕ => auxDef_8174 q.1 q.2 (K (q.2 - 1)))
        (g := fun x : (ℕ × ℕ) × ℕ × ℕ => (x.1.1, x.2.1)) h_step_12338 h_step_16059)
  refine (Computable.nat_rec (f := fun p : ℕ × ℕ => p.2) (g := fun _ => 0)
    (h := fun p q => q.2 + auxDef_8174 p.1 q.1 (K (q.1 - 1)))
    Computable.snd (Computable.const 0) aux_sym_5024.to₂).of_eq ?_
  rintro ⟨m, n⟩
  induction n with
  | zero => simp
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ, ← ih]

end AuxNs1117

open AuxNs1117 in
theorem aux_lem_32604 : AuxNs1117 := by
  refine ⟨computable_lem_858 Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd), fun K hK => ?_⟩
  have hsum := computable_finset_mem_lem_8 hK
  have h_step_21392 : Computable fun m : ℕ => (m, m + 2) :=
    Computable.pair Computable.id (Primrec.nat_add.comp Primrec.id (Primrec.const 2)).to_comp
  have aux_sym_11019 : Computable fun m : ℕ =>
      ∑ k ∈ Finset.range (m + 2), auxDef_8174 m k (K (k - 1)) :=
    Computable.comp (f := fun p : ℕ × ℕ =>
      ∑ k ∈ Finset.range p.2, auxDef_8174 p.1 k (K (k - 1)))
      (g := fun m : ℕ => (m, m + 2)) hsum h_step_21392
  exact Primrec.nat_add.to_comp.comp (Computable.const 1) aux_sym_11019

end aux_sym_5167.AuxNs3164.AuxNs3439
