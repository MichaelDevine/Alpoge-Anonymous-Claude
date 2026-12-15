module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphNs734

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs848
open Finset CombinatoricsGraphNs1028 Classical
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable {𝓦 : CoreArithmeticNs2594} {V P S J E H G Λ : Type} [Fintype V] [Fintype S] [Fintype J] [Fintype E]
  [Fintype H] [Fintype G]

lemma core_arithmetic_eq_zero_lem_680 (t : Prop) (l : Λ) : 𝓦.ArtinGaloisNs1958 Λ fun a => propIndicator (t → a l = 0) := by
  by_cases ht : t
  · simpa [ht] using 𝓦.core_arithmetic_eq_lem_22754 (𝓦.eq true false) fun b => cond b (some l) none
  · simpa [ht] using 𝓦.IsAbelianHeightsLePred24 (Λ := Λ) 1 (.inr rfl)

lemma core_arithmetic_eq_zero_lem_248 (en : P → Bool → V) (T : S → Prop) (v : S → V) (l : S → Λ) :
    CoreArithmeticNs3162 (card S) en (fun _ => 0)
      fun x : V → Λ → 𝓦.W => propIndicator (∀ s, T s → x (v s) (l s) = 0) :=
  ((CoreArithmeticNs3162.sum_prod_mem_of_mvpoly_poly_lem (N := fun _ => 1) (n := fun _ _ => 0) (en := en) fun s =>
    CoreArithmeticNs3162.core_arithmetic_eq_lem_236 (v s) (core_arithmetic_eq_zero_lem_680 (𝓦 := 𝓦) (T s) (l s))).mono (by simp) fun _ => by simp).congr
    fun x => (prod_eq_lem_438 fun s => T s → x (v s) (l s) = 0).symm

lemma sum_eq_lem_1714 [AddCommGroup H] (g : G → H) {pos : ℕ → E → H} {mv : ℕ → E → Option G}
    (step : ∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) (i : ℕ) :
    CoreArithmeticNs2910 𝓦 ((4 * i + 3) * card E) (combinatoricsGraphDef_280 fun o => Equiv.addRight (g o))
      (fun p => ∑ s : Fin i, absDef fun e => pos s e = p.1 ∧ mv s e = some p.2)
      (pos 0) (pos i) := by
  induction i with
  | zero =>
    exact CoreArithmeticNs2910.mono (CoreArithmeticNs2910.core_arithmetic_eq_lem_258 (fun _ => none) fun _ => rfl) (le_of_eq (by ring)) fun _ => by simp
  | succ i ih =>
    refine CoreArithmeticNs2910.mono (CoreArithmeticNs2910.trans ih (CoreArithmeticNs2910.core_arithmetic_eq_lem_258 (fun e => (mv i e).map (pos i e, ·)) fun e => ?_))
      (le_of_eq (by ring)) fun p => ?_
    · rcases h : mv i e with _ | o <;> simp [step, h, combinatoricsGraphDef_280]
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      refine Nat.add_le_add_left (inj_sum_prod_exists_lem fun e he => ?_) _
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 he
      exact ⟨rfl, ho⟩

variable [AddCommGroup H] {Q B : Type} [Fintype Q] [Fintype B]

lemma core_arithmetic_prop_of_inj_sum_lem_2 {W : Type} [Fintype W] [Zero W] {p c : E → H} {s : E → (Q × H) × B}
    (inj : (fun e => (p e, s e)).Injective) (hc : ∀ e, p e + (s e).1.2 = c e) (w : E → W)
    (T : (E → W) → Prop) :
    ∑ y : H → (Q × H) × Bool × B → W,
      propIndicator (∀ e, w e = y (p e) ((s e).1, true, (s e).2)) *
        propIndicator (T fun e => y (c e) ((s e).1, false, (s e).2)) *
        propIndicator (∀ z : H × (Q × H) × B, (¬ ∃ e, (p e, s e) = z) →
          y z.1 (z.2.1, true, z.2.2) = 0) *
        ∏ q : Q × H, propIndicator (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t)) =
      (propIndicator (T w) : ConvexMeasureNs1494) := by
  simp only [prod_eq_lem_438, tensor_liouville_eq_zero_lem_10, and_assoc]
  obtain ⟨st, hp, h0⟩ : ∃ st : H × (Q × H) × B → W, (∀ e, st (p e, s e) = w e) ∧
      ∀ z, (¬ ∃ e, (p e, s e) = z) → st z = 0 :=
    ⟨Function.extend _ w 0, inj.extend_apply w 0, fun z hz => Function.extend_apply' _ _ _ hz⟩
  refine sum_eq_lem_2162 (fun y ⟨h1, h2, _, h4⟩ => ?_) fun hT =>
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

lemma core_arithmetic_prop_of_inj_sum_lem {en : P → Bool → H} {N : ℕ} {n : P → ℕ} {a b c : J → H} {p : J × Bool → H}
    {s : J × Bool → (Q × H) × B} (hw : CoreArithmeticNs2910 𝓦 N en n (fun e => cond e.2 a b e.1) p)
    (inj : (fun e => (p e, s e)).Injective) (hc : ∀ e, p e + (s e).1.2 = c e.1)
    (cl h_mem_hyp_4370 : J → Λ) :
    ∃ g : (H → Λ ⊕ (Q × H) × Bool × B → 𝓦.W) → ConvexMeasureNs1494,
      CoreArithmeticNs3162 (N + 3 * card J + card H * (card H * (card Q * card B))) en n g ∧
      ∀ x : H → Λ → 𝓦.W, propIndicator (∀ j, x (a j) (cl j) = x (b j) (h_mem_hyp_4370 j)) =
        ∑ y : H → (Q × H) × Bool × B → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) *
          ∏ q : Q × H, propIndicator (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t)) :=
  ⟨_, CoreArithmeticNs3162.mono (((hw _ (fun e => .inl (cond e.2 cl h_mem_hyp_4370 e.1))
        fun e => .inr ((s e).1, true, (s e).2)).mul
      ((CoreArithmeticNs2910.core_arithmetic_eq_lem_258 (a := c) (b := c) (fun _ => (none : Option P)) fun _ => rfl) _
        (fun j => .inr ((s (j, true)).1, false, (s (j, true)).2))
        fun j => .inr ((s (j, false)).1, false, (s (j, false)).2))).mul
      (core_arithmetic_eq_zero_lem_248 en (fun z => ¬ ∃ e, (p e, s e) = z) (fun z => z.1)
        fun z => .inr (z.2.1, true, z.2.2)))
      (le_of_eq (by simp only [Fintype.card_prod]; ring)) fun _ => by simp,
    fun x => by
      refine (core_arithmetic_prop_of_inj_sum_lem_2 (W := 𝓦.W) (c := fun e : J × Bool => c e.1) inj hc
        (fun e => x (cond e.2 a b e.1) (cond e.2 cl h_mem_hyp_4370 e.1))
        fun w => ∀ j, w (j, true) = w (j, false)).symm.trans (Fintype.sum_congr _ _ fun y => ?_)
      simp only [Sum.elim_inl, Sum.elim_inr]⟩

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs848
