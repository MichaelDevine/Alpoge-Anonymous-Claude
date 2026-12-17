module

public import Proofs.Finset.FinsetCardOptionIff5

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
  ∀ (I Kv : Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv]
    (aux_sym_10871 : Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ : (I × Kv → F) → Equiv.Perm I,
      (∀ x, AuxStruct23 (fun p => aux_sym_8261 fun b => x (p, aux_sym_10871 b)) (σ x)) ∧ AuxNs5900 s a (aux_decl_290 σ) P

lemma aux_lem_13936 {N τ : ℕ} (v h : ℕ) (hN : N ≤ 2 ^ τ) :
    cardDef_106 N v h (N * (5 * (h + τ) + 3)) (N * τ)
      (aux_sym_7730 (J := Fin (2 * N)) (AuxStruct224 := Fin τ) (Kv := Fin v)) :=
  fun _ _ _ _ _ _ _ aux_sym_10871 hI aux_sym_6589 => exists_of_card_lem aux_sym_10871 hI hN aux_sym_6589

variable {G B β L h n b s₁ a₁ s₂ a₂ : ℕ} {Kv X₁ X₂ : Type} {P₁ : (X₁ → F) → aux_sym_7418}
  {P₂ : (X₂ → F) → aux_sym_7418}

def auxDef_2617 (σ : (aux_sym_360 (2 ^ h + B) β × AuxNs3567 L h Kv → F) → Equiv.Perm (aux_sym_360 (2 ^ h + B) β))
    (x : aux_sym_6119 G B β × AuxNs3567 L h Kv → F) (y : aux_sym_6119 G (2 ^ h + B) β × AuxNs3567 L h Kv) : F :=
  aux_decl_290 σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)

def aux_sym_6983 {W : Type} (a : aux_sym_6119 G B β × W → F) (z : aux_sym_5701 G B × Fin (β + 1) × W) : F :=
  a (toLex (z.1, z.2.1), z.2.2)

def auxDef_2313 {W : Type} (π : (aux_sym_5701 G B × Fin (β + 1) × W → F) → Equiv.Perm (aux_sym_5701 G B))
    (a : aux_sym_6119 G B β × W → F)
    (y : aux_sym_6119 G B β × W) : F := aux_decl_290 π (aux_sym_6983 a) (y.1.1, y.1.2, y.2)

lemma aux_lem_9829 {σ : (aux_sym_360 (2 ^ h + B) β × AuxNs3567 L h Kv → F) → Equiv.Perm (aux_sym_360 (2 ^ h + B) β)}
    (H : AuxNs5900 s₁ a₁ (aux_decl_290 σ) P₁) :
    AuxNs5900 ((G + 1) * s₁) ((G + 1) * a₁) (auxDef_2617 (G := G) σ) (aux_decl_615 (Fin (G + 1)) P₁) := by
  refine ((H.aux_decl_100 (Fin (G + 1))).comp (fun x q => q.2.elim (ext (fun i => x (.inl i)) q.1)
    fun p => x (.inr (toLex (toLex (q.1, p.1.1), p.1.2), p.2))) ?_).congr (fun x => ?_)
    |>.mono (by simp) (by simp)
  · rintro ⟨g, y | p⟩
    exacts [(aux_lem_19448 g y).aux_sym_9758 _, .aux_sym_353 _]
  simp only [aux_decl_615, prod_eq_lem_128]
  exact aux_eq_lem_4920 ⟨fun h g => funext fun k => congrFun h _,
    fun h => funext fun y => congrFun (h y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)⟩

lemma aux_lem_31276 {W : Type} {π : (aux_sym_5701 G B × Fin (β + 1) × W → F) → Equiv.Perm (aux_sym_5701 G B)}
    (H : AuxNs5900 s₂ a₂ (aux_decl_290 π) P₂) : AuxNs5900 s₂ a₂ (auxDef_2313 π) P₂ :=
  (H.comp (fun x => x ∘ Sum.map (fun z => (toLex (z.1, z.2.1), z.2.2))
    fun z => (toLex (z.1, z.2.1), z.2.2)) fun _ => .aux_sym_353 _).congr fun x =>
    aux_eq_lem_4920 ⟨fun h => funext fun k => congrFun h _,
      fun h => funext fun y => congrFun h (y.1.1, y.1.2, y.2)⟩

variable [Fintype Kv]

lemma card_le_lem_188 (hb : L * h + card Kv + 1 ≤ b) (hB : B + 1 ≤ n) :
    card (aux_sym_6119 G B β × AuxNs3567 L h Kv) ≤ (G + 1) * n * (β + 1) * b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_option]
  gcongr <;> omega

lemma aux_decl_986 (H₁ : cardDef_106 (n * (β + 1)) b h s₁ a₁ P₁)
    (H₂ : cardDef_106 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hb : L * h + card Kv + 1 ≤ b) (r : ℕ) : r ≤ L → ∀ B, B + 1 + r * 2 ^ h ≤ n →
    ∃ Φ : (aux_sym_6119 G B β × AuxNs3567 L h Kv → F) → aux_sym_7418,
      AuxNs2685 (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + r * ((G + 1) * s₁ + s₂))
        (r * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) Φ
        (aux_decl_615 (Fin r) (aux_sym_352 (aux_decl_615 (Fin (G + 1)) P₁) P₂)) ∧
      ∀ x, AuxStruct17 (r ≤ ·.1.1) x.curry → Φ x = aux_sym_294 (aux_sym_10572 x.curry) := by
  induction r with
  | zero =>
    intro _ B hB
    obtain ⟨Φ, p, sg, e⟩ := card_option_eq_lem_4 (I := aux_sym_6119 G B β) (AuxStruct224 := Fin L × Fin h) (Kv := Kv)
    refine ⟨Φ, (AuxNs2685.aux_decl_157 p sg fun _ => Fin.prod_univ_zero _).mono ?_ (Nat.zero_le _),
      fun x hx => e x (by simpa using hx)⟩
    have := card_le_lem_188 (G := G) (β := β) hb (by omega : B + 1 ≤ n)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option] at this ⊢
    linarith
  | succ r ih =>
    intro hr B hB
    have hB' : 2 ^ h + B + 1 + r * 2 ^ h ≤ n := by linarith
    obtain ⟨Φ, hL, hΦ⟩ := ih (by omega) _ hB'
    obtain ⟨σ, hs, hσ⟩ := H₁ (aux_sym_360 (2 ^ h + B) β) (AuxNs3567 L h Kv) (fun c => .inl (⟨r, hr⟩, c))
      (by simp; first | omega | (gcongr <;> omega)) (by simp; omega)
    obtain ⟨π, hp, hπ⟩ := H₂ (aux_sym_5701 G (2 ^ h + B)) (Fin (β + 1) × AuxNs3567 L h Kv)
      (fun c => (.last β, .inl (⟨r, hr⟩, c))) (by simp; first | omega | (gcongr <;> omega))
      (by simp; first | omega | (gcongr <;> omega))
    refine ⟨_, ((aux_lem_9829 (G := G) hσ).use ((aux_lem_31276 hπ).use hL)).aux_lem_58.aux_decl_83.mono
      (by linarith)
      (by linarith [card_le_lem_188 (G := G) (B := 2 ^ h + B) (β := β) (n := n) hb (by omega)]),
      fun x hx => ?_⟩
    have P : AuxNs184 ⟨r, hr⟩ x (fun g => σ (ext x g))
      (fun u i => (auxDef_2617 σ x).curry (toLex (u, i))) (π (aux_sym_6983 (auxDef_2617 σ x))) :=
      ⟨fun g => hs (ext x g), fun _ _ _ => rfl, hp (aux_sym_6983 (auxDef_2617 σ x))⟩
    exact (hΦ (auxDef_2313 π (auxDef_2617 σ x)) (P.spec.2 hx)).trans (aux_eq_lem_4920 P.spec.1)

variable {J AuxStruct224 : Type} [Fintype J] [Fintype AuxStruct224]

def option_aux (f : aux_sym_6119 G B β → Option J) (f' : Fin L × Fin h → Option AuxStruct224)
    (x : J × (AuxStruct224 ⊕ Kv) ⊕ Unit → F)
    (y : aux_sym_6119 G B β × AuxNs3567 L h Kv) : F :=
  (f y.1).elim 0 fun j => y.2.elim (fun t => (f' t).elim 0 fun t => x (.inl (j, .inl t)))
    fun k => k.elim 1 fun k => x (.inl (j, .inr k))

lemma of_option_lem_34 (f : aux_sym_6119 G B β → Option J) (f' : Fin L × Fin h → Option AuxStruct224)
    (y : aux_sym_6119 G B β × AuxNs3567 L h Kv) :
    aux_sym_9419 (option_aux f f' · y) := by
  obtain ⟨p, t | _ | k⟩ := y <;> simp only [option_aux, Sum.elim_inl, Sum.elim_inr] <;> cases f p <;>
    try cases f' t
  all_goals first | exact .const 0 | exact .const 1 | exact .aux_sym_353 _

lemma eq_of_option_lem_41 {f : aux_sym_6119 G B β → Option J} {f' : Fin L × Fin h → Option AuxStruct224}
    (hf : ∀ j, ∃ p, f p = some j)
    (hf' : f'.Surjective) (x : J × (AuxStruct224 ⊕ Kv) → F) :
    aux_sym_294 (aux_sym_10572 (option_aux f f' (Sum.elim x 0)).curry) = AuxNs288 x := by
  refine aux_eq_lem_4920 ⟨fun H i j e k => ?_, fun H p q hp hq e k => ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    simpa [option_aux, hp, hq] using H p q (by simp [option_aux, hp]) (by simp [option_aux, hq])
      (fun t => by simp [option_aux, hp, hq, e]) (some k)
  rcases hi : f p with _ | i <;> rcases hj : f q with _ | j <;> simp [option_aux, hi, hj] at hp hq ⊢
  rcases k with _ | k
  · rfl
  refine H i j (fun t => ?_) k
  obtain ⟨u, hu⟩ := hf' (some t)
  simpa [option_aux, hi, hj, hu] using e u

lemma of_card_lem_46 (H₁ : cardDef_106 (n * (β + 1)) b h s₁ a₁ P₁)
    (H₂ : cardDef_106 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (aux_sym_5952 : card J ≤ (G + 1) * (B + 1) * (β + 1)) (aux_sym_6589 : card AuxStruct224 + 1 ≤ L * h)
    (hb : L * h + card Kv + 1 ≤ b)
    (hn : B + 1 + L * 2 ^ h ≤ n) :
    AuxNs2685 (1 + (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + L * ((G + 1) * s₁ + s₂)))
      (1 + L * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂)))
      (AuxNs288 (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
      (aux_decl_615 (Fin L) (aux_sym_352 (aux_decl_615 (Fin (G + 1)) P₁) P₂)) := by
  obtain ⟨Φ, hL, hΦ⟩ := aux_decl_986 H₁ H₂ hb L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := aux_sym_6119 G B β)
    (by simpa using aux_sym_5952)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option AuxStruct224) (β := Fin L × Fin h)
    (by simpa using aux_sym_6589)
  exact (hL.aux_lem_73 (option_aux (Function.partialInv e) (Function.invFun e'))
    (of_option_lem_34 _ _)).congr fun x => ((hΦ _ fun _ _ _ _ _ _ _ _ _ t ht =>
      (Nat.not_le.2 t.1.2 ht).elim).trans (eq_of_option_lem_41 (fun j => ⟨e j, Function.partialInv_left
        e.injective j⟩) (Function.invFun_surjective e'.injective) x)).symm

end
end aux_sym_4249.AuxNs385.AuxNs3241
