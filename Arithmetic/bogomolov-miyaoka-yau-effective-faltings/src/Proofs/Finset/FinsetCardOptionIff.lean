module

public import Proofs.Finset.FinsetCard4
public import Proofs.Finset.FinsetCardOption2

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs3241
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma aux_sym_6949 {α β : Type} [LT α] [LT β] (a a' : α) (b b' : β) :
    toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := Prod.Lex.toLex_lt_toLex

lemma aux_eq_lem_12889 {n β : ℕ} {f : Fin n ×ₗ Fin (β + 1) → ℕ} {σ : Equiv.Perm _} (H : AuxStruct23 f σ) (b i) (c : Fin n)
    (h1 : ∀ j, σ (toLex (b, i)) < toLex (c, j)) (h2 : ∀ j, f (toLex (c, j)) = f (σ (toLex (b, i)))) :
    f (σ (toLex (b, i))) = f (σ (toLex (b, .last β))) := by
  obtain rfl | l := i.le_last.eq_or_lt
  · rfl
  refine ((H _ _ ((aux_sym_6949 ..).2 (.inr ⟨rfl, l⟩))).resolve_left fun o => ?_).1
  have place : ∀ j, ∃ u, σ (toLex (b, u)) = toLex (c, j) ∧ u ≠ .last β := fun j => by
    obtain ⟨⟨a, u⟩, e⟩ := σ.surjective (toLex (c, j))
    change σ (toLex (a, u)) = _ at e
    have a1 := H (toLex (a, u)) (toLex (b, i))
    have a2 := H (toLex (b, .last β)) (toLex (a, u))
    rw [e, h2, aux_sym_6949] at a1 a2
    have := (h1 j).not_gt
    obtain rfl : a = b := by grind
    exact ⟨u, e, fun r => o.ne (by rw [← r, e, h2])⟩
  choose π p1 p2 using place
  obtain ⟨j, e⟩ := Finite.surjective_of_injective (f := π) (fun j j' e =>
    congrArg Prod.snd ((p1 j).symm.trans (e ▸ p1 j') : (c, j) = (c, j'))) (.last β)
  exact p2 j e

variable {G B β L h : ℕ} {Kv : Type}

abbrev AuxNs3567 (L h : ℕ) (Kv : Type) := Fin L × Fin h ⊕ Option Kv
abbrev aux_sym_360 (B β : ℕ) := Fin (B + 1) ×ₗ Fin (β + 1)
abbrev aux_sym_5701 (G B : ℕ) := Fin (G + 1) ×ₗ Fin (B + 1)
abbrev aux_sym_6119 (G B β : ℕ) := aux_sym_5701 G B ×ₗ Fin (β + 1)

def aux_sym_102 (r : Fin L) (v : AuxNs3567 L h Kv → F) : ℕ := aux_sym_8261 fun b => v (.inl (r, b))

section
variable {I I' : Type} {X : I → AuxNs3567 L h Kv → F} {Y : I' → AuxNs3567 L h Kv → F} {src : I' → I}

lemma aux_iff_lem_1055 (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p)) (h2 : ∀ p, ∃ q, X p = Y q) : aux_sym_10572 Y ↔ aux_sym_10572 X := by
  refine ⟨fun H p q => ?_, fun H p q a b => ?_⟩
  · obtain ⟨p', e⟩ := h2 p
    obtain ⟨q', e'⟩ := h2 q
    rw [e, e']
    exact H p' q'
  · have := H (src p) (src q)
    rw [← h1 p a, ← h1 q b] at this
    exact this a b

lemma aux_le_lem_3645 [LT I] [LT I'] (r : Fin L) (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2 : ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      aux_sym_102 r (Y p) ≤ aux_sym_102 r (Y q) ∧ (aux_sym_102 r (Y p) = aux_sym_102 r (Y q) → src p < src q))
    (c : AuxStruct17 (r.1 + 1 ≤ ·.1.1) X) : AuxStruct17 (r.1 ≤ ·.1.1) Y := by
  intro p q u l1 aux_sym_1247 a1 a2 a3 aux_sym_6438 ⟨t, j⟩ ht
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := h2 p q l1 a1 a2
  obtain ⟨aux_sym_5404, aux_sym_9087⟩ := h2 q u aux_sym_1247 a2 a3
  have e : aux_sym_102 r (Y p) = aux_sym_102 r (Y u) := congrArg aux_sym_8261 (funext fun b => aux_sym_6438 (r, b) le_rfl)
  obtain e' | ht := ht.eq_or_lt
  · obtain rfl : r = t := Fin.ext e'
    exact congrFun (aux_injective_lem_145 (aux_sym_8407.antisymm (e ▸ aux_sym_5404))) j
  have := c _ _ _ (aux_sym_6691 (by omega)) (aux_sym_9087 (by omega))
  rw [← h1 p a1, ← h1 q a2, ← h1 u a3] at this
  exact this a1 a2 a3 (fun t o => aux_sym_6438 t (Nat.le_of_succ_le o)) _ ht
end

lemma aux_le_lem_6192 : B + 1 ≤ 2 ^ h + B + 1 := by simp

def ext (x : aux_sym_6119 G B β × AuxNs3567 L h Kv → F) (g : Fin (G + 1)) (y : aux_sym_360 (2 ^ h + B) β × AuxNs3567 L h Kv) : F :=
  if o : (ofLex y.1).1.1 < B + 1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t => aux_sym_7789 h ((ofLex y.1).1.1 - (B + 1)) t.2) 0

lemma aux_lem_19448 (g : Fin (G + 1)) (y : aux_sym_360 (2 ^ h + B) β × AuxNs3567 L h Kv) : aux_sym_9419 (ext · g y) :=
  aux_sym_9419.aux_lem_459 (fun _ => .aux_sym_353 _) fun _ => .const _

lemma aux_eq_lem_11872 (x : aux_sym_6119 G B β × AuxNs3567 L h Kv → F) (g) (b : Fin (B + 1)) (i t) :
    ext x g (toLex (Fin.castLE aux_le_lem_6192 b, i), t) = x (toLex (toLex (g, b), i), t) := dite_eq_left b.2

lemma aux_eq_lem_12412 (x : aux_sym_6119 G B β × AuxNs3567 L h Kv → F) (g b i t) (o : B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t => aux_sym_7789 h (b.1 - (B + 1)) t.2) 0 := dite_eq_right (not_lt.2 o)

structure AuxNs184 (r : Fin L) (x : aux_sym_6119 G B β × AuxNs3567 L h Kv → F) (σ : Fin (G + 1) → Equiv.Perm (aux_sym_360 (2 ^ h + B) β))
    (a : aux_sym_5701 G (2 ^ h + B) → Fin (β + 1) → AuxNs3567 L h Kv → F) (ρ : Equiv.Perm (aux_sym_5701 G (2 ^ h + B))) : Prop where
  hσ : ∀ g, AuxStruct23 (fun p => aux_sym_102 r ((ext x g).curry p)) (σ g)
  ha : ∀ g b i, a (toLex (g, b)) i = (ext x g).curry (σ g (toLex (b, i)))
  hρ : AuxStruct23 (fun u => aux_sym_102 r (a u (.last β))) ρ

namespace AuxNs184
variable {r : Fin L} {x : aux_sym_6119 G B β × AuxNs3567 L h Kv → F} {σ : Fin (G + 1) → Equiv.Perm (aux_sym_360 (2 ^ h + B) β)}
  {a : aux_sym_5701 G (2 ^ h + B) → Fin (β + 1) → AuxNs3567 L h Kv → F} {ρ : Equiv.Perm (aux_sym_5701 G (2 ^ h + B))}
  (P : AuxNs184 r x σ a ρ)
include P

lemma aux_sym_6542 {g b i} (o : a (toLex (g, b)) i (.inr none) = 1) :
    ∃ (c : Fin (B + 1)) (j : Fin (β + 1)), σ g (toLex (b, i)) = toLex (Fin.castLE aux_le_lem_6192 c, j) := by
  rw [P.ha] at o
  generalize σ _ _ = y at o ⊢
  exact ⟨⟨y.1, not_le.1 fun q => zero_ne_one ((aux_eq_lem_12412 _ _ _ _ _ q).symm.trans o)⟩, y.2, rfl⟩

lemma aux_eq_lem_2718 {u i} (o : a u i (.inr none) = 1) : aux_sym_102 r (a u i) = aux_sym_102 r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := toLex.surjective u
  obtain ⟨c, j, e⟩ := P.aux_sym_6542 o
  have lt : aux_sym_102 r (a (toLex (g, b)) i) < 2 ^ h := aux_lt_lem_699 _
  rw [P.ha, P.ha]
  refine aux_eq_lem_12889 (P.hσ g) b i ⟨aux_sym_102 r (a (toLex (g, b)) i) + (B + 1), by omega⟩
    (fun k => e.trans_lt ((aux_sym_6949 ..).2 (.inl (Nat.lt_add_left _ c.2)))) fun k => ?_
  rw [← P.ha]
  refine (congrArg aux_sym_8261 (funext fun t => (aux_eq_lem_12412 _ _ _ _ _ (by simp; omega)).trans ?_)).trans (aux_sym_845 lt)
  simp only [Sum.elim_inl, Nat.add_sub_cancel]

lemma order {p q : aux_sym_6119 G (2 ^ h + B) β} (l : p < q) (a1 : a (ρ p.1) p.2 (.inr none) = 1)
    (a2 : a (ρ q.1) q.2 (.inr none) = 1) : aux_sym_102 r (a (ρ p.1) p.2) < aux_sym_102 r (a (ρ q.1) q.2) ∨
      aux_sym_102 r (a (ρ p.1) p.2) = aux_sym_102 r (a (ρ q.1) q.2) ∧ toLex (ρ p.1, p.2) < toLex (ρ q.1, q.2) := by
  rw [P.aux_eq_lem_2718 a1, P.aux_eq_lem_2718 a2, aux_sym_6949]
  rcases (aux_sym_6949 p.1 q.1 p.2 q.2).1 l with o | o
  · exact (P.hρ _ _ o).imp id (.imp id .inl)
  · exact .inr ⟨o.1 ▸ rfl, .inr ⟨o.1 ▸ rfl, o.2⟩⟩

lemma aux_decl_205 : ∃ src : aux_sym_5701 G (2 ^ h + B) → Fin (β + 1) → aux_sym_6119 G B β,
    (∀ u i, a u i (.inr none) = 1 → a u i = x.curry (src u i)) ∧
    ∀ u i v j, a u i (.inr none) = 1 → a v j (.inr none) = 1 → aux_sym_102 r (a u i) = aux_sym_102 r (a v j) →
      toLex (u, i) < toLex (v, j) → src u i < src v j := by
  choose! aux_sym_6682 aux_sym_2891 k using fun g b i => P.aux_sym_6542 (g := g) (b := b) (i := i)
  refine ⟨fun u i => toLex (toLex (u.1, aux_sym_6682 u.1 u.2 i), aux_sym_2891 u.1 u.2 i), fun u i o => ?_, fun u i v j a1 a2 e l => ?_⟩
  · exact (P.ha ..).trans ((congrArg _ (k _ _ _ o)).trans (funext fun t => aux_eq_lem_11872 ..))
  obtain ⟨⟨γ, u⟩, rfl⟩ := toLex.surjective u
  obtain ⟨⟨γ', v⟩, rfl⟩ := toLex.surjective v
  simp only [aux_sym_6949, toLex_inj, Prod.mk.injEq] at l ⊢
  by_cases q : γ < γ'
  · exact .inl (.inl q)
  obtain rfl : γ = γ' := by tauto
  rw [P.ha, P.ha] at e
  have := ((P.hσ γ (toLex (u, i)) (toLex (v, j)) ((aux_sym_6949 ..).2 (by tauto))).resolve_left e.not_lt).2
  rw [k _ _ _ a1, k _ _ _ a2, aux_sym_6949] at this
  exact this.imp (fun o => .inr ⟨rfl, o⟩) fun o => ⟨⟨rfl, Fin.castLE_injective _ o.1⟩, o.2⟩

lemma aux_sym_1139 (p : aux_sym_6119 G B β) : ∃ u : aux_sym_6119 G (2 ^ h + B) β, x.curry p = a (ρ u.1) u.2 := by
  obtain ⟨y, e⟩ := (σ p.1.1).surjective (toLex (Fin.castLE aux_le_lem_6192 p.1.2, p.2))
  obtain ⟨g, e'⟩ := ρ.surjective (toLex (p.1.1, y.1))
  exact ⟨(g, y.2), (e' ▸ (P.ha ..).trans ((congrArg _ e).trans (funext fun t => aux_eq_lem_11872 ..))).symm⟩

theorem spec : (aux_sym_10572 (fun p : aux_sym_6119 G (2 ^ h + B) β => a (ρ p.1) p.2) ↔ aux_sym_10572 x.curry) ∧
    (AuxStruct17 (r.1 + 1 ≤ ·.1.1) x.curry → AuxStruct17 (r.1 ≤ ·.1.1) fun p : aux_sym_6119 G (2 ^ h + B) β => a (ρ p.1) p.2) := by
  obtain ⟨src, s1, s2⟩ := P.aux_decl_205
  refine ⟨aux_iff_lem_1055 (fun p => s1 _ _) P.aux_sym_1139, aux_le_lem_3645 r (fun p => s1 _ _) fun p q l a1 a2 => ?_⟩
  have o := P.order l a1 a2
  exact ⟨o.elim (·.le) (·.1.le), fun e => s2 _ _ _ _ a1 a2 e (o.resolve_left e.not_lt).2⟩
end AuxNs184

end
end aux_sym_4249.AuxNs385.AuxNs3241
