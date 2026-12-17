module

public import Proofs.Finset.FinsetCardOptionIff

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
attribute [local instance] Val.aux_sym_209

def cardDef_106 (N v h s a : ℕ) {X : Type} (P : (X → F) → aux_sym_7418) : Prop :=
  ∀ (I Kv : Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] (aux_sym_10871 : Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ : (I × Kv → F) → Equiv.Perm I,
      (∀ x, AuxStruct23 (fun p => aux_sym_8261 fun b => x (p, aux_sym_10871 b)) (σ x)) ∧ AuxNs5900 s a (aux_decl_290 σ) P

lemma aux_lem_13936 {N τ : ℕ} (v h : ℕ) (hN : N ≤ 2 ^ τ) :
    cardDef_106 N v h (N * (5 * (h + τ) + 3)) (N * τ) (aux_sym_7730 (J := Fin (2 * N)) (AuxStruct224 := Fin τ) (Kv := Fin v)) :=
  fun _ _ _ _ _ _ _ aux_sym_10871 hI aux_sym_6589 => exists_of_card_lem aux_sym_10871 hI hN aux_sym_6589

variable {G B β L h n b s₁ a₁ s₂ a₂ : ℕ} {Kv X₁ X₂ : Type} {P₁ : (X₁ → F) → aux_sym_7418} {P₂ : (X₂ → F) → aux_sym_7418}

def auxDef_2617 (σ : (aux_sym_360 (2 ^ h + B) β × AuxNs3567 L h Kv → F) → Equiv.Perm (aux_sym_360 (2 ^ h + B) β))
    (x : aux_sym_6119 G B β × AuxNs3567 L h Kv → F) (y : aux_sym_6119 G (2 ^ h + B) β × AuxNs3567 L h Kv) : F :=
  aux_decl_290 σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)

def aux_sym_6983 {W : Type} (a : aux_sym_6119 G B β × W → F) (z : aux_sym_5701 G B × Fin (β + 1) × W) : F := a (toLex (z.1, z.2.1), z.2.2)

def auxDef_2313 {W : Type} (π : (aux_sym_5701 G B × Fin (β + 1) × W → F) → Equiv.Perm (aux_sym_5701 G B)) (a : aux_sym_6119 G B β × W → F)
    (y : aux_sym_6119 G B β × W) : F := aux_decl_290 π (aux_sym_6983 a) (y.1.1, y.1.2, y.2)

lemma aux_lem_9829 {σ : (aux_sym_360 (2 ^ h + B) β × AuxNs3567 L h Kv → F) → Equiv.Perm (aux_sym_360 (2 ^ h + B) β)}
    (H : AuxNs5900 s₁ a₁ (aux_decl_290 σ) P₁) :
    AuxNs5900 ((G + 1) * s₁) ((G + 1) * a₁) (auxDef_2617 (G := G) σ) (aux_decl_615 (Fin (G + 1)) P₁) := by
  refine (((AuxNs2685.aux_decl_100 (Fin (G + 1)) H).mono (by simp) (by simp)).comp
    (fun (x : aux_sym_6119 G B β × AuxNs3567 L h Kv ⊕ aux_sym_6119 G (2 ^ h + B) β × AuxNs3567 L h Kv → F) k =>
      k.2.elim (ext (fun i => x (.inl i)) k.1) fun i => x (.inr (toLex (toLex (k.1, i.1.1), i.1.2), i.2))) ?_).congr
    fun x => ?_
  · rintro ⟨g, i | i⟩
    exacts [(aux_lem_19448 g i).aux_sym_9758 Sum.inl, .aux_sym_353 _]
  · simp only [aux_decl_615, prod_eq_lem_128, funext_iff, Sum.elim_inl, Sum.elim_inr]
    exact aux_eq_lem_4920 ⟨fun H g i => H (toLex (toLex (g, i.1.1), i.1.2), i.2),
      fun H y => H y.1.1.1 (toLex (y.1.1.2, y.1.2), y.2)⟩

lemma aux_lem_31276 {W : Type} {π : (aux_sym_5701 G B × Fin (β + 1) × W → F) → Equiv.Perm (aux_sym_5701 G B)}
    (H : AuxNs5900 s₂ a₂ (aux_decl_290 π) P₂) : AuxNs5900 s₂ a₂ (auxDef_2313 π) P₂ := by
  refine (AuxNs2685.comp H (fun (x : aux_sym_6119 G B β × W ⊕ aux_sym_6119 G B β × W → F) k =>
    x (k.map (fun z => (toLex (z.1, z.2.1), z.2.2)) fun z => (toLex (z.1, z.2.1), z.2.2))) fun _ => .aux_sym_353 _).congr
    fun x => ?_
  simp only [funext_iff, Sum.map_inl, Sum.map_inr]
  exact aux_eq_lem_4920 ⟨fun H z => H (toLex (z.1, z.2.1), z.2.2), fun H y => H (y.1.1, y.1.2, y.2)⟩

variable [Fintype Kv]

lemma card_le_lem_188 (hb : L * h + card Kv + 1 ≤ b) (hB : B + 1 ≤ n) :
    card (aux_sym_6119 G B β × AuxNs3567 L h Kv) ≤ (G + 1) * n * (β + 1) * b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_fin, Fintype.card_sum, Fintype.card_option]
  gcongr
  omega

lemma aux_decl_986 (H₁ : cardDef_106 (n * (β + 1)) b h s₁ a₁ P₁) (H₂ : cardDef_106 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hb : L * h + card Kv + 1 ≤ b) (r : ℕ) : r ≤ L → ∀ B, B + 1 + r * 2 ^ h ≤ n →
    ∃ Φ : (aux_sym_6119 G B β × AuxNs3567 L h Kv → F) → aux_sym_7418,
      AuxNs2685 (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + r * ((G + 1) * s₁ + s₂))
        (r * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) Φ
        (aux_decl_615 (Fin r) (aux_sym_352 (aux_decl_615 (Fin (G + 1)) P₁) P₂)) ∧
      ∀ x, AuxStruct17 (r ≤ ·.1.1) x.curry → Φ x = aux_sym_294 (aux_sym_10572 x.curry) := by
  induction r with
  | zero =>
    intro _ B l
    obtain ⟨Φ, h1, h2, h3⟩ := card_option_eq_lem_4 (I := aux_sym_6119 G B β) (AuxStruct224 := Fin L × Fin h) (Kv := Kv)
    have := card_le_lem_188 (G := G) (β := β) hb (show B + 1 ≤ n by omega)
    have e : card (aux_sym_6119 G B β) * (card (Fin L × Fin h) + card Kv + 1) = card (aux_sym_6119 G B β × AuxNs3567 L h Kv) := by
      rw [Fintype.card_prod (aux_sym_6119 G B β), Fintype.card_sum, Fintype.card_option, add_assoc]
    exact ⟨Φ, (AuxNs2685.aux_decl_157 h1 h2 fun _ => by simp [aux_decl_615]).mono (by omega) (Nat.zero_le _), by simpa using h3⟩
  | succ r ih =>
    intro l B hB
    rw [add_one_mul] at hB
    obtain ⟨Φ, aux_sym_7635, aux_sym_4725⟩ := ih (by omega) (2 ^ h + B) (by omega)
    obtain ⟨σ, s1, s2⟩ := H₁ (aux_sym_360 (2 ^ h + B) β) (AuxNs3567 L h Kv) (fun b => .inl (⟨r, l⟩, b))
      (by simp; omega) (by simp; omega)
    obtain ⟨π, p1, p2⟩ := H₂ (aux_sym_5701 G (2 ^ h + B)) (Fin (β + 1) × AuxNs3567 L h Kv) (fun b => (.last β, .inl (⟨r, l⟩, b)))
      (by simp; omega) (by simp; omega)
    have c := card_le_lem_188 (G := G) (β := β) hb (show 2 ^ h + B + 1 ≤ n by omega)
    refine ⟨_, ((aux_lem_9829 s2).use ((aux_lem_31276 p2).use aux_sym_7635)).aux_lem_58.aux_decl_83.mono (by linarith) (by linarith),
      fun x hx => ?_⟩
    have P : AuxNs184 ⟨r, l⟩ x (fun g => σ (ext x g)) (fun u i t => auxDef_2617 σ x (toLex (u, i), t))
        (π (aux_sym_6983 (auxDef_2617 σ x))) :=
      ⟨fun g => s1 _, fun _ _ _ => rfl, p1 (aux_sym_6983 (auxDef_2617 σ x))⟩
    exact (aux_sym_4725 (auxDef_2313 π (auxDef_2617 σ x)) (P.spec.2 hx)).trans (aux_eq_lem_4920 P.spec.1)

variable {J AuxStruct224 : Type} [Fintype J] [Fintype AuxStruct224]

def option_aux (f : aux_sym_6119 G B β → Option J) (f' : Fin L × Fin h → Option AuxStruct224) (x : J × (AuxStruct224 ⊕ Kv) ⊕ Unit → F)
    (y : aux_sym_6119 G B β × AuxNs3567 L h Kv) : F :=
  (f y.1).elim 0 fun j => y.2.elim (fun t => (f' t).elim 0 fun t => x (.inl (j, .inl t)))
    fun k => k.elim 1 fun k => x (.inl (j, .inr k))

lemma of_option_lem_34 (f : aux_sym_6119 G B β → Option J) (f' : Fin L × Fin h → Option AuxStruct224) (y : aux_sym_6119 G B β × AuxNs3567 L h Kv) :
    aux_sym_9419 (option_aux f f' · y) := by
  obtain ⟨p, t⟩ := y
  unfold option_aux
  dsimp only
  cases f p
  · exact .const _
  rcases t with t | _ | k
  · dsimp only [Sum.elim_inl, Option.elim_some]
    cases f' t
    exacts [.const _, .aux_sym_353 _]
  exacts [.const _, .aux_sym_353 _]

lemma eq_of_option_lem_41 {f : aux_sym_6119 G B β → Option J} {f' : Fin L × Fin h → Option AuxStruct224} (hf : ∀ j, ∃ p, f p = some j)
    (hf' : f'.Surjective) (x : J × (AuxStruct224 ⊕ Kv) → F) : aux_sym_294 (aux_sym_10572 (option_aux f f' (Sum.elim x 0)).curry) = AuxNs288 x := by
  have tag : ∀ i j, (∀ t, ((f' t).elim 0 fun t => x (i, .inl t)) = (f' t).elim 0 fun t => x (j, .inl t)) ↔
      ∀ t, x (i, .inl t) = x (j, .inl t) := fun i j => by
    rw [← hf'.forall (p := fun t => (t.elim 0 fun t => x (i, .inl t)) = t.elim 0 fun t => x (j, .inl t))]
    simp [Option.forall]
  refine aux_eq_lem_4920 ⟨fun H i j e k => ?_, fun H p q => ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    have := H p q
    simp only [Function.curry, option_aux, hp, hq, Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr,
      tag] at this
    exact this trivial trivial e (some k)
  · simp only [Function.curry, option_aux]
    rcases f p with _ | i
    · simp
    rcases f q with _ | j
    · simp
    simp only [Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr, tag, Option.forall, true_and]
    exact fun _ _ => H i j

lemma of_card_lem_46 (H₁ : cardDef_106 (n * (β + 1)) b h s₁ a₁ P₁) (H₂ : cardDef_106 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (aux_sym_5952 : card J ≤ (G + 1) * (B + 1) * (β + 1)) (aux_sym_6589 : card AuxStruct224 + 1 ≤ L * h) (hb : L * h + card Kv + 1 ≤ b)
    (hn : B + 1 + L * 2 ^ h ≤ n) :
    AuxNs2685 (1 + (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + L * ((G + 1) * s₁ + s₂)))
      (1 + L * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) (AuxNs288 (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
      (aux_decl_615 (Fin L) (aux_sym_352 (aux_decl_615 (Fin (G + 1)) P₁) P₂)) := by
  obtain ⟨Φ, aux_sym_7635, aux_sym_4725⟩ := aux_decl_986 (Kv := Kv) H₁ H₂ hb L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := aux_sym_6119 G B β) (by simpa using aux_sym_5952)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option AuxStruct224) (β := Fin L × Fin h) (by simpa using aux_sym_6589)
  refine (aux_sym_7635.aux_lem_73 _ (of_option_lem_34 (Function.partialInv e) (Function.invFun e'))).congr fun x => ?_
  rw [aux_sym_4725 _ fun _ _ _ _ _ _ _ _ _ t o => absurd t.1.2 o.not_gt]
  exact (eq_of_option_lem_41 (fun j => ⟨e j, Function.partialInv_left e.injective j⟩)
    (Function.invFun_surjective e'.injective) x).symm

end
end aux_sym_4249.AuxNs385.AuxNs3241
