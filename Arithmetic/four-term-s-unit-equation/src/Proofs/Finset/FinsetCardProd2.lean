module

public import Proofs.Finset.FinsetCardProd5

@[expose] public section

namespace aux_sym_4249.AuxNs385.aux_sym_4546
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {Q J B J' AuxStruct224 Kv : Type} {j : ℕ}

def aux_sym_6938 (t : Fin j → F) : AuxStruct297 (Fin j ⊕ AuxStruct224) Kv → F ⊕ AuxStruct297 AuxStruct224 Kv :=
  Sum.elim (Sum.elim (fun b => .inr (.inl (.inl b))) (Sum.elim (fun s => .inl (t s)) fun k => .inr (.inl (.inr k))))
    fun v => .inr (.inr v)

lemma prod_eq_lem_36 [Fintype Q] [Fintype B] (aux_sym_8121 : Q → B) (tg : Q → Fin j → F) (pl : Q → J → J')
    (h1 : ∀ q q', aux_sym_8121 q = aux_sym_8121 q' → tg q = tg q' → q = q') (h2 : ∀ q, (pl q).Injective)
    (z : Q × J × AuxStruct297 AuxStruct224 Kv → F) (z' : B × J' × AuxStruct297 (Fin j ⊕ AuxStruct224) Kv → F)
    (hz : ∀ q i c, z' (aux_sym_8121 q, pl q i, c) = (aux_sym_6938 (tg q) c).elim id fun c => z (q, i, c))
    (h0 : ∀ b i', z' (b, i', aux_sym_47) = 1 → ∃ q i, aux_sym_8121 q = b ∧ pl q i = i') :
    ∏ b, aux_sym_7730 (fun p => z' (b, p)) = ∏ q, aux_sym_7730 fun p => z (q, p) := by
  rw [← Fintype.prod_fiberwise aux_sym_8121]
  refine prod_congr rfl fun b _ => ?_
  have hz' : ∀ (q : {q // aux_sym_8121 q = b}) i c,
      z' (b, pl q i, c) = (aux_sym_6938 (tg q) c).elim id fun c => z (q, i, c) := by
    rintro ⟨q, rfl⟩; exact hz q
  refine prod_eq_lem_110 (I := fun _ => J) (fun q : {q // aux_sym_8121 q = b} => fun p => z (q, p)) _ (fun q => pl q)
    (fun i' m => ?_) fun q i _ => ⟨fun _ => hz' .., fun _ => hz' .., fun q' i' m => ?_,
      fun i' _ => ⟨fun e => h2 _ e, ?_⟩⟩
  · obtain ⟨q, i, rfl, rfl⟩ := h0 b i' m
    exact ⟨⟨q, rfl⟩, i, (hz q i aux_sym_47).symm.trans m, rfl⟩
  · refine Subtype.ext (h1 _ _ (q.2.trans q'.2.symm) (funext fun s => ?_))
    exact (hz' q i _).symm.trans ((m.2.2 (.inl s)).trans (hz' q' i' _))
  · simp [hz', aux_sym_6938]

lemma card_prod_le_lem_5 [Fintype Q] [Fintype J] {κ N : ℕ} (hκ : κ ≤ j) (hN : 2 ^ (j - κ) * card J ≤ N) :
    ∃ (m : ℕ) (ρ : Fin m × Fin N × AuxStruct297 (Fin j ⊕ AuxStruct224) Kv → F ⊕ Q × J × AuxStruct297 AuxStruct224 Kv),
      2 ^ j * m ≤ 2 ^ κ * card Q + 2 ^ j ∧
      ∀ z : Q × J × AuxStruct297 AuxStruct224 Kv → F, ∏ b, aux_sym_7730 (fun p => (ρ (b, p)).elim id z) = ∏ q, aux_sym_7730 fun p => z (q, p) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  rw [Nat.add_sub_cancel_left] at hN
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Q) (β := Fin (card Q / 2 ^ i + 1) × Fin (2 ^ i)) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact (Nat.lt_mul_div_succ _ (Nat.two_pow_pos i)).le)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (2 ^ i) × J) (β := Fin N) (by simpa using hN)
  let E : Q × J → Fin (card Q / 2 ^ i + 1) × Fin N := fun p => ((e p.1).1, e' ((e p.1).2, p.2))
  have hE : E.Injective := fun p p' h => by
    obtain ⟨a, b⟩ := Prod.ext_iff.1 h
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := Prod.ext_iff.1 (e'.injective b)
    exact Prod.ext (e.injective (Prod.ext a aux_sym_8407)) aux_sym_6691
  let tg : Q → Fin (κ + i) → F := fun q => aux_sym_7789 (κ + i) (e q).2
  have hlt : ∀ s : Fin (2 ^ i), aux_sym_8261 (aux_sym_7789 (κ + i) s) = s :=
    fun s => aux_sym_845 (s.2.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  let ρ : Fin (card Q / 2 ^ i + 1) × Fin N → AuxStruct297 (Fin (κ + i) ⊕ AuxStruct224) Kv → F ⊕ Q × J × AuxStruct297 AuxStruct224 Kv :=
    Function.extend E (fun p c => (aux_sym_6938 (tg p.1) c).map id fun c => (p.1, p.2, c)) fun _ _ => .inl 0
  refine ⟨_, fun p => ρ (p.1, p.2.1) p.2.2, ?_, fun z => ?_⟩
  · have := Nat.mul_le_mul_left (2 ^ κ) (Nat.mul_div_le (card Q) (2 ^ i))
    rw [mul_add, mul_one, pow_add, mul_assoc]; omega
  refine prod_eq_lem_36 (fun q => (e q).1) tg (fun q i => e' ((e q).2, i))
    (fun q q' a b => e.injective (Prod.ext a (Fin.ext ?_))) (fun q i i' h => (Prod.ext_iff.1 (e'.injective h)).2) z
    (fun p => (ρ (p.1, p.2.1) p.2.2).elim id z) (fun q i c => ?_) fun b i' m => ?_
  · rw [← hlt, ← hlt (e q').2]; exact congrArg aux_sym_8261 b
  · show (ρ (E (q, i)) c).elim id z = _
    simp only [ρ, hE.extend_apply]
    cases aux_sym_6938 (tg q) c <;> rfl
  · by_contra n
    have : ρ (b, i') = fun _ => .inl 0 := Function.extend_apply' _ _ _ fun ⟨p, h⟩ => n ⟨p.1, p.2, Prod.ext_iff.1 h⟩
    simp only [this] at m
    exact zero_ne_one m

end
end aux_sym_4249.AuxNs385.aux_sym_4546
