module

public import Proofs.Finset.FinsetCardOption26

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429.AuxNs1576
open Finset aux_sym_10366 Classical
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable {𝓦 : AuxNs4427} {V P S J E H G Λ : Type} [Fintype V] [Fintype S] [Fintype J] [Fintype E]
  [Fintype H] [Fintype G]

lemma aux_sym_7083 (t : Prop) (l : Λ) : 𝓦.aux_sym_6738 Λ fun a => aux_sym_294 (t → a l = 0) := by
  by_cases ht : t
  · simpa [ht] using 𝓦.aux_sym_9758 (𝓦.eq true false) fun b => cond b (some l) none
  · simpa [ht] using 𝓦.aux_sym_2745 (Λ := Λ) 1 (.inr rfl)

lemma aux_eq_zero_lem_498 (en : P → Bool → V) (T : S → Prop) (v : S → V) (l : S → Λ) :
    aux_sym_8586 (card S) en (fun _ => 0)
      fun x : V → Λ → 𝓦.W => aux_sym_294 (∀ s, T s → x (v s) (l s) = 0) :=
  ((aux_sym_8586.aux_decl_100 (N := fun _ => 1) (n := fun _ _ => 0) (en := en) fun s =>
    aux_sym_8586.aux_decl_367 (v s) (aux_sym_7083 (𝓦 := 𝓦) (T s) (l s))).mono (by simp) fun _ => by simp).congr
    fun x => (prod_eq_lem_128 fun s => T s → x (v s) (l s) = 0).symm

lemma aux_sym_7360 [AddCommGroup H] (g : G → H) {pos : ℕ → E → H} {mv : ℕ → E → Option G}
    (step : ∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) (i : ℕ) :
    aux_sym_7879 𝓦 ((4 * i + 3) * card E) (auxDef_5585 fun o => Equiv.addRight (g o))
      (fun p => ∑ s : Fin i, aux_sym_5 fun e => pos s e = p.1 ∧ mv s e = some p.2)
      (pos 0) (pos i) := by
  induction i with
  | zero =>
    exact aux_sym_7879.mono (aux_sym_7879.aux_decl_391 (fun _ => none) fun _ => rfl) (le_of_eq (by ring)) fun _ => by simp
  | succ i ih =>
    refine aux_sym_7879.mono (aux_sym_7879.trans ih (aux_sym_7879.aux_decl_391 (fun e => (mv i e).map (pos i e, ·)) fun e => ?_))
      (le_of_eq (by ring)) fun p => ?_
    · rcases h : mv i e with _ | o <;> simp [step, h, auxDef_5585]
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      refine Nat.add_le_add_left (aux_lem_21254 fun e he => ?_) _
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 he
      exact ⟨rfl, ho⟩

variable [AddCommGroup H] {Q B : Type} [Fintype Q] [Fintype B]

lemma sum_prod_eq_zero_lem_4 {W : Type} [Fintype W] [Zero W] {p c : E → H} {s : E → (Q × H) × B}
    (inj : (fun e => (p e, s e)).Injective) (hc : ∀ e, p e + (s e).1.2 = c e) (w : E → W)
    (T : (E → W) → Prop) :
    ∑ y : H → (Q × H) × Bool × B → W,
      aux_sym_294 (∀ e, w e = y (p e) ((s e).1, true, (s e).2)) *
        aux_sym_294 (T fun e => y (c e) ((s e).1, false, (s e).2)) *
        aux_sym_294 (∀ z : H × (Q × H) × B, (¬ ∃ e, (p e, s e) = z) →
          y z.1 (z.2.1, true, z.2.2) = 0) *
        ∏ q : Q × H, aux_sym_294 (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t)) =
      (aux_sym_294 (T w) : aux_sym_7418) := by
  simp only [prod_eq_lem_128, aux_eq_lem_2442, and_assoc]
  obtain ⟨st, hp, h0⟩ : ∃ st : H × (Q × H) × B → W, (∀ e, st (p e, s e) = w e) ∧
      ∀ z, (¬ ∃ e, (p e, s e) = z) → st z = 0 :=
    ⟨Function.extend _ w 0, inj.extend_apply w 0, fun z hz => Function.extend_apply' _ _ _ hz⟩
  refine sum_eq_lem_771 (fun y ⟨h1, h2, _, h4⟩ => ?_) fun hT =>
    ⟨fun v r => cond r.2.1 (st (v, r.1, r.2.2)) (st (v - r.1.2, r.1, r.2.2)),
      ⟨fun e => (hp e).symm, ?_, h0, fun q v t => by simp⟩, fun y ⟨h1, _, h3, h4⟩ => ?_⟩
  · convert h2 using 1
    funext e
    rw [h1 e, h4, hc]
  · convert hT using 1
    funext e
    simp [← hc, hp]
  · have hz : ∀ z : H × (Q × H) × B, y z.1 (z.2.1, true, z.2.2) = st z := fun z => by
      by_cases hz : ∃ e, (p e, s e) = z
      · obtain ⟨e, rfl⟩ := hz
        rw [hp]
        exact (h1 e).symm
      · rw [h0 z hz]
        exact h3 z hz
    funext v ⟨q, b, t⟩
    cases b
    · simpa using (h4 q (v - q.2) t).symm.trans (hz (v - q.2, q, t))
    · exact hz (v, q, t)

lemma card_sum_eq_lem_4 {en : P → Bool → H} {N : ℕ} {n : P → ℕ} {a b c : J → H} {p : J × Bool → H}
    {s : J × Bool → (Q × H) × B} (hw : aux_sym_7879 𝓦 N en n (fun e => cond e.2 a b e.1) p)
    (inj : (fun e => (p e, s e)).Injective) (hc : ∀ e, p e + (s e).1.2 = c e.1)
    (cl h_step_55972 : J → Λ) :
    ∃ g : (H → Λ ⊕ (Q × H) × Bool × B → 𝓦.W) → aux_sym_7418,
      aux_sym_8586 (N + 3 * card J + card H * (card H * (card Q * card B))) en n g ∧
      ∀ x : H → Λ → 𝓦.W, aux_sym_294 (∀ j, x (a j) (cl j) = x (b j) (h_step_55972 j)) =
        ∑ y : H → (Q × H) × Bool × B → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) *
          ∏ q : Q × H, aux_sym_294 (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t)) :=
  ⟨_, aux_sym_8586.mono (((hw _ (fun e => .inl (cond e.2 cl h_step_55972 e.1))
        fun e => .inr ((s e).1, true, (s e).2)).mul
      ((aux_sym_7879.aux_decl_391 (a := c) (b := c) (fun _ => (none : Option P)) fun _ => rfl) _
        (fun j => .inr ((s (j, true)).1, false, (s (j, true)).2))
        fun j => .inr ((s (j, false)).1, false, (s (j, false)).2))).mul
      (aux_eq_zero_lem_498 en (fun z => ¬ ∃ e, (p e, s e) = z) (fun z => z.1)
        fun z => .inr (z.2.1, true, z.2.2)))
      (le_of_eq (by simp only [Fintype.card_prod]; ring)) fun _ => by simp,
    fun x => by
      refine (sum_prod_eq_zero_lem_4 (W := 𝓦.W) (c := fun e : J × Bool => c e.1) inj hc
        (fun e => x (cond e.2 a b e.1) (cond e.2 cl h_step_55972 e.1))
        fun w => ∀ j, w (j, true) = w (j, false)).symm.trans (Fintype.sum_congr _ _ fun y => ?_)
      simp only [Sum.elim_inl, Sum.elim_inr]⟩

end
end aux_sym_4249.AuxNs385.AuxNs429.AuxNs1576
