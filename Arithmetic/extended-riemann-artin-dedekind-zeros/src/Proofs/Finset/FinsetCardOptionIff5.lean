module

public import Proofs.Finset.FinsetCard30
public import Proofs.Finset.FinsetCardOption50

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
    toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := by
  exact Prod.Lex.toLex_lt_toLex

private lemma aux_decl_272 {α : Type} (u : Lex α) : ∃ s, u = toLex s := ⟨_, (toLex_ofLex u).symm⟩

lemma aux_eq_lem_12889 {n β : ℕ} {f : Fin n ×ₗ Fin (β + 1) → ℕ} {σ : Equiv.Perm _} (H : AuxStruct23 f σ) (b i)
    (c : Fin n) (h1 : ∀ j, σ (toLex (b, i)) < toLex (c, j))
    (h2 : ∀ j, f (toLex (c, j)) = f (σ (toLex (b, i)))) :
    f (σ (toLex (b, i))) = f (σ (toLex (b, .last β))) := by
  by_contra aux_sym_8036
  have hl := (H (toLex (b, i)) (toLex (b, .last β)) ((aux_sym_6949 _ _ _ _).2
    (.inr ⟨rfl, (Fin.le_last i).lt_of_ne fun e => aux_sym_8036 (e ▸ rfl)⟩))).resolve_right (aux_sym_8036 ·.1)
  have key : ∀ j, ∃ u : Fin (β + 1), u ≠ .last β ∧ σ (toLex (b, u)) = toLex (c, j) := by
    intro j
    obtain ⟨⟨p, u⟩, hp⟩ := aux_decl_272 (σ.symm (toLex (c, j)))
    rw [Equiv.symm_apply_eq, eq_comm] at hp
    have e := hp ▸ h2 j
    rcases lt_trichotomy (toLex (p, u)) (toLex (b, i)) with l | l | l
    · rcases H _ _ l with d | d
      · omega
      · exact absurd (hp ▸ d.2) (h1 j).not_gt
    · exact absurd (hp ▸ l ▸ h1 j) (lt_irrefl _)
    rcases lt_trichotomy (toLex (p, u)) (toLex (b, .last β)) with m | m | m
    · rw [aux_sym_6949] at l m
      obtain rfl : p = b := by grind
      exact ⟨u, by grind, hp⟩
    · rw [m] at e; omega
    · have := H _ _ m; omega
  choose u hu hσ using key
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective (f := u) (fun j j' e =>
    congrArg Prod.snd (toLex.injective ((hσ j).symm.trans (e ▸ hσ j')))) (.last β)
  exact hu j hj

variable {G B β L h : ℕ} {Kv : Type}

abbrev AuxNs3567 (L h : ℕ) (Kv : Type) := Fin L × Fin h ⊕ Option Kv
abbrev aux_sym_360 (B β : ℕ) := Fin (B + 1) ×ₗ Fin (β + 1)
abbrev aux_sym_5701 (G B : ℕ) := Fin (G + 1) ×ₗ Fin (B + 1)
abbrev aux_sym_6119 (G B β : ℕ) := aux_sym_5701 G B ×ₗ Fin (β + 1)

def aux_sym_102 (r : Fin L) (v : AuxNs3567 L h Kv → F) : ℕ := aux_sym_8261 fun b => v (.inl (r, b))

section
variable {I I' : Type} {X : I → AuxNs3567 L h Kv → F} {Y : I' → AuxNs3567 L h Kv → F} {src : I' → I}

lemma aux_iff_lem_1055 (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p)) (h2 : ∀ p, ∃ q, X p = Y q) :
    aux_sym_10572 Y ↔ aux_sym_10572 X := by
  constructor
  · intro c p q hp hq ht
    obtain ⟨p', e⟩ := h2 p
    obtain ⟨q', e'⟩ := h2 q
    simp only [e, e'] at hp hq ht ⊢
    exact c p' q' hp hq ht
  · intro c p q hp hq ht
    have e := h1 p hp
    have e' := h1 q hq
    simp only [e, e'] at hp hq ht ⊢
    exact c _ _ hp hq ht

lemma aux_le_lem_3645 [LT I] [LT I'] (r : Fin L) (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2 : ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      aux_sym_102 r (Y p) ≤ aux_sym_102 r (Y q) ∧ (aux_sym_102 r (Y p) = aux_sym_102 r (Y q) → src p < src q))
    (c : AuxStruct17 (r.1 + 1 ≤ ·.1.1) X) : AuxStruct17 (r.1 ≤ ·.1.1) Y := by
  intro p q u aux_sym_9366 aux_sym_7971 hp hq hu e ⟨t, b⟩ ht
  have h_step_25203 : aux_sym_102 r (Y p) = aux_sym_102 r (Y u) := congrArg aux_sym_8261 (funext fun b => e _ le_rfl)
  obtain ⟨d1, s1⟩ := h2 p q aux_sym_9366 hp hq
  obtain ⟨d2, s2⟩ := h2 q u aux_sym_7971 hq hu
  have dpq : aux_sym_102 r (Y p) = aux_sym_102 r (Y q) := by omega
  rcases Nat.eq_or_lt_of_le ht with h | h
  · obtain rfl : t = r := Fin.ext h.symm
    exact congrFun (aux_injective_lem_145 dpq) b
  · have a1 := s1 dpq
    have a2 := s2 (by omega)
    simp only [h1 p hp, h1 q hq, h1 u hu] at hp hq hu e ⊢
    exact c _ _ _ a1 a2 hp hq hu (fun t ht => e t (Nat.le_of_succ_le ht)) (t, b) h
end

lemma aux_le_lem_6192 : B + 1 ≤ 2 ^ h + B + 1 :=
  Nat.succ_le_succ (Nat.le_add_left _ _)

def ext (x : aux_sym_6119 G B β × AuxNs3567 L h Kv → F) (g : Fin (G + 1)) (y : aux_sym_360 (2 ^ h + B) β × AuxNs3567 L h Kv) : F :=
  if o : (ofLex y.1).1.1 < B + 1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t => aux_sym_7789 h ((ofLex y.1).1.1 - (B + 1)) t.2) 0

lemma aux_lem_19448 (g : Fin (G + 1)) (y : aux_sym_360 (2 ^ h + B) β × AuxNs3567 L h Kv) : aux_sym_9419 (ext · g y) := by
  unfold ext; exact aux_sym_9419.aux_lem_459 (fun _ => aux_sym_9419.aux_sym_353 _) fun _ => aux_sym_9419.const _

lemma aux_eq_lem_11872 (x : aux_sym_6119 G B β × AuxNs3567 L h Kv → F) (g) (b : Fin (B + 1)) (i t) :
    ext x g (toLex (Fin.castLE aux_le_lem_6192 b, i), t) = x (toLex (toLex (g, b), i), t) := by
  simp [ext, b.isLt]

lemma aux_eq_lem_12412 (x : aux_sym_6119 G B β × AuxNs3567 L h Kv → F) (g b i t) (o : B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t => aux_sym_7789 h (b.1 - (B + 1)) t.2) 0 := by
  simp [ext, show ¬ (b : ℕ) < B + 1 by omega]

private lemma aux_eq_lem_15321 (r : Fin L) (x : aux_sym_6119 G B β × AuxNs3567 L h Kv → F) (g) (b : Fin (2 ^ h + B + 1))
    (j) (o : B < b.1) (hb : b.1 - (B + 1) < 2 ^ h) :
    aux_sym_102 r ((ext x g).curry (toLex (b, j))) = b.1 - (B + 1) := by
  unfold aux_sym_102
  simp only [Function.curry, aux_eq_lem_12412 x g b j _ o, Sum.elim_inl]
  exact aux_sym_845 hb

structure AuxNs184 (r : Fin L) (x : aux_sym_6119 G B β × AuxNs3567 L h Kv → F)
    (σ : Fin (G + 1) → Equiv.Perm (aux_sym_360 (2 ^ h + B) β))
    (a : aux_sym_5701 G (2 ^ h + B) → Fin (β + 1) → AuxNs3567 L h Kv → F) (ρ : Equiv.Perm (aux_sym_5701 G (2 ^ h + B))) :
    Prop where
  hσ : ∀ g, AuxStruct23 (fun p => aux_sym_102 r ((ext x g).curry p)) (σ g)
  ha : ∀ g b i, a (toLex (g, b)) i = (ext x g).curry (σ g (toLex (b, i)))
  hρ : AuxStruct23 (fun u => aux_sym_102 r (a u (.last β))) ρ

namespace AuxNs184
variable {r : Fin L} {x : aux_sym_6119 G B β × AuxNs3567 L h Kv → F}
  {σ : Fin (G + 1) → Equiv.Perm (aux_sym_360 (2 ^ h + B) β)}
  {a : aux_sym_5701 G (2 ^ h + B) → Fin (β + 1) → AuxNs3567 L h Kv → F} {ρ : Equiv.Perm (aux_sym_5701 G (2 ^ h + B))}
  (P : AuxNs184 r x σ a ρ)
include P

lemma aux_sym_6542 {g b i} (o : a (toLex (g, b)) i (.inr none) = 1) :
    ∃ (c : Fin (B + 1)) (j : Fin (β + 1)), σ g (toLex (b, i)) = toLex (Fin.castLE aux_le_lem_6192 c, j) := by
  rw [P.ha] at o
  obtain ⟨⟨b', j⟩, hs⟩ : ∃ q, σ g (toLex (b, i)) = toLex q := ⟨_, (toLex_ofLex _).symm⟩
  by_cases hb : b'.1 < B + 1
  · exact ⟨⟨b'.1, hb⟩, j, hs⟩
  · simp [Function.curry, hs, aux_eq_lem_12412 x g b' j _ (show B < b'.1 by omega)] at o

lemma aux_eq_lem_2718 {u i} (o : a u i (.inr none) = 1) : aux_sym_102 r (a u i) = aux_sym_102 r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := aux_decl_272 u
  obtain ⟨c, j, hc⟩ := P.aux_sym_6542 o
  have hd : aux_sym_102 r (a (toLex (g, b)) i) < 2 ^ h := aux_lt_lem_699 _
  rw [P.ha, P.ha]
  rw [P.ha] at hd
  refine aux_eq_lem_12889 (P.hσ g) b i ⟨B + 1 + aux_sym_102 r ((ext x g).curry (σ g (toLex (b, i)))), by omega⟩
    (fun j' => ?_) fun j' => ?_
  · have := c.2
    refine lt_of_eq_of_lt hc ((aux_sym_6949 _ _ _ _).2 (.inl ?_))
    simp only [Fin.lt_iff_val_lt_val, Fin.coe_castLE]
    omega
  · refine (aux_eq_lem_15321 r x g _ j' (Nat.lt_add_right _ (Nat.lt_succ_self B))
      (by simpa using hd)).trans ?_
    simp

lemma order {p q : aux_sym_6119 G (2 ^ h + B) β} (l : p < q) (a1 : a (ρ p.1) p.2 (.inr none) = 1)
    (a2 : a (ρ q.1) q.2 (.inr none) = 1) : aux_sym_102 r (a (ρ p.1) p.2) < aux_sym_102 r (a (ρ q.1) q.2) ∨
      aux_sym_102 r (a (ρ p.1) p.2) = aux_sym_102 r (a (ρ q.1) q.2) ∧
        toLex (ρ p.1, p.2) < toLex (ρ q.1, q.2) := by
  obtain ⟨⟨u, i⟩, rfl⟩ := aux_decl_272 p
  obtain ⟨⟨v, j⟩, rfl⟩ := aux_decl_272 q
  rw [P.aux_eq_lem_2718 a1, P.aux_eq_lem_2718 a2]
  rcases (aux_sym_6949 u v i j).1 l with l | ⟨rfl, m⟩
  · rcases P.hρ u v l with h | ⟨h, h'⟩
    · exact .inl h
    · exact .inr ⟨h, (aux_sym_6949 _ _ _ _).2 (.inl h')⟩
  · exact .inr ⟨rfl, (aux_sym_6949 _ _ _ _).2 (.inr ⟨rfl, m⟩)⟩

lemma aux_decl_205 : ∃ src : aux_sym_5701 G (2 ^ h + B) → Fin (β + 1) → aux_sym_6119 G B β,
    (∀ u i, a u i (.inr none) = 1 → a u i = x.curry (src u i)) ∧
    ∀ u i v j, a u i (.inr none) = 1 → a v j (.inr none) = 1 → aux_sym_102 r (a u i) = aux_sym_102 r (a v j) →
      toLex (u, i) < toLex (v, j) → src u i < src v j := by
  choose! c k hcj using fun g b i (o : a (toLex (g, b)) i (.inr none) = 1) => P.aux_sym_6542 o
  refine ⟨fun u i => toLex (toLex ((ofLex u).1, c (ofLex u).1 (ofLex u).2 i),
      k (ofLex u).1 (ofLex u).2 i),
    fun u i o => ?_, fun u i v j ou aux_sym_7136 hd l => ?_⟩
  · obtain ⟨⟨g, b⟩, rfl⟩ := aux_decl_272 u
    funext t
    simp only [P.ha, Function.curry, hcj g b i o, aux_eq_lem_11872]
    rfl
  obtain ⟨⟨g, b⟩, rfl⟩ := aux_decl_272 u
  obtain ⟨⟨g', b'⟩, rfl⟩ := aux_decl_272 v
  show toLex (toLex (g, c g b i), k g b i) < toLex (toLex (g', c g' b' j), k g' b' j)
  simp only [aux_sym_6949, toLex_inj, Prod.mk.injEq] at l ⊢
  rcases l with (m | ⟨rfl, m⟩) | ⟨⟨rfl, m0⟩, m⟩
  · exact .inl (.inl m)
  all_goals
    have hs := P.hσ g (toLex (b, i)) (toLex (b', j))
      ((aux_sym_6949 _ _ _ _).2 (by first | exact .inl m | exact .inr ⟨m0, m⟩))
    rw [P.ha, P.ha, hcj _ _ _ ou, hcj _ _ _ aux_sym_7136] at hd
    rw [hcj _ _ _ ou, hcj _ _ _ aux_sym_7136] at hs
    beta_reduce at hs
    rcases hs with hs | ⟨-, hs⟩
    · omega
    rcases (aux_sym_6949 _ _ _ _).1 hs with hs | ⟨hs, hs'⟩
    · exact .inl (.inr ⟨rfl, hs⟩)
    · exact .inr ⟨⟨rfl, Fin.ext (by simpa using congrArg Fin.val hs)⟩, hs'⟩

lemma aux_sym_1139 (p : aux_sym_6119 G B β) : ∃ u : aux_sym_6119 G (2 ^ h + B) β, x.curry p = a (ρ u.1) u.2 := by
  obtain ⟨⟨q, i⟩, rfl⟩ := aux_decl_272 p
  obtain ⟨⟨g, b⟩, rfl⟩ := aux_decl_272 q
  obtain ⟨⟨b', i'⟩, e⟩ := aux_decl_272 ((σ g).symm (toLex (Fin.castLE aux_le_lem_6192 b, i)))
  rw [Equiv.symm_apply_eq, eq_comm] at e
  refine ⟨toLex (ρ.symm (toLex (g, b')), i'), funext fun t => ?_⟩
  show _ = a (ρ (ρ.symm (toLex (g, b')))) i' t
  simp only [Equiv.apply_symm_apply, P.ha, Function.curry, e, aux_eq_lem_11872]

theorem spec : (aux_sym_10572 (fun p : aux_sym_6119 G (2 ^ h + B) β => a (ρ p.1) p.2) ↔ aux_sym_10572 x.curry) ∧
    (AuxStruct17 (r.1 + 1 ≤ ·.1.1) x.curry →
      AuxStruct17 (r.1 ≤ ·.1.1) fun p : aux_sym_6119 G (2 ^ h + B) β => a (ρ p.1) p.2) := by
  obtain ⟨src, h1, h2⟩ := P.aux_decl_205
  refine ⟨aux_iff_lem_1055 (fun p o => h1 _ _ o) P.aux_sym_1139,
    aux_le_lem_3645 r (fun p o => h1 _ _ o) fun p q l aux_sym_9003 aux_sym_6212 => ?_⟩
  rcases P.order l aux_sym_9003 aux_sym_6212 with d | ⟨d, d'⟩
  · exact ⟨d.le, fun e => absurd e d.ne⟩
  · exact ⟨d.le, fun _ => h2 _ _ _ _ aux_sym_9003 aux_sym_6212 d d'⟩
end AuxNs184

end
end aux_sym_4249.AuxNs385.AuxNs3241
