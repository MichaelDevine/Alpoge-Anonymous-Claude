module

public import Proofs.Finset.FinsetCardOptionLe2
public import Proofs.ZMod.ZmodFinsetCardDefs

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.aux_sym_209

def AuxNs4318 {ι κ : Type} (AuxStruct77 : (ι → F) → Prop) (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  ∃ Φ : (ι ⊕ κ → F) → aux_sym_7418, auxDef_9346 s Φ ∧ ∀ x, AuxStruct77 x → ∀ b, Φ (Sum.elim x b) = aux_sym_294 (b = g x)

variable {ι κ μ : Type} {AuxStruct77 : (ι → F) → Prop} {s s' : ℕ} {a : (ι → F) → κ → F} {g : (ι → F) → μ → F}

lemma aux_sym_6047.on (h : aux_sym_6047 s a) : AuxNs4318 AuxStruct77 s a := ⟨_, h, fun _ _ _ => rfl⟩

lemma AuxNs4318.le {a' : (ι → F) → κ → F} (h : AuxNs4318 AuxStruct77 s a) (hs : s ≤ s') (e : ∀ x, AuxStruct77 x → a' x = a x) :
    AuxNs4318 AuxStruct77 s' a' := by
  obtain ⟨Φ, h1, h2⟩ := h
  exact ⟨Φ, aux_lem_18852 h1 hs, fun x hx b => by rw [h2 x hx, e x hx]⟩

lemma AuxNs4318.ext (h : AuxNs4318 AuxStruct77 s a) {Ψ : (κ ⊕ μ → F) → aux_sym_7418} (h' : auxDef_9346 s' Ψ)
    (e : ∀ x, AuxStruct77 x → ∀ b, Ψ (Sum.elim (a x) b) = aux_sym_294 (b = g x)) :
    AuxNs4318 AuxStruct77 (s + s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, (aux_lem_20789 h1 (Sum.map id .inl)).mul (aux_lem_20789 h' .inr), fun x hx b => ?_⟩
  have e1 : (fun i => Sum.elim x b (Sum.map id Sum.inl i)) = Sum.elim x fun k => b (.inl k) := by
    funext i; cases i <;> rfl
  have e2 : (fun i => Sum.elim x b (Sum.inr i)) = Sum.elim (fun k => b (.inl k)) fun k => b (.inr k) := by
    funext i; cases i <;> rfl
  rw [e1, e2, h2 x hx]
  by_cases q : (fun k => b (.inl k)) = a x
  · rw [q, e x hx, aux_eq_lem_2840 rfl, one_mul]
    exact aux_eq_lem_4920 (by simp [funext_iff, ← q])
  · rw [aux_sym_7818 q, zero_mul, aux_sym_7818 fun o => q (by rw [o]; rfl)]

lemma AuxNs4318.aux_lem_28680 (h : AuxNs4318 AuxStruct77 s a) {f : (κ → F) → μ → F} (h' : aux_sym_6047 s' f) (e : ∀ x, AuxStruct77 x → g x = f (a x)) :
    AuxNs4318 AuxStruct77 (s + s') fun x => Sum.elim (a x) (g x) :=
  h.ext h' fun x hx b => by rw [e x hx]; rfl

lemma AuxNs4318.proj [Fintype κ] [Fintype μ] (h : AuxNs4318 AuxStruct77 s a) (r : μ → κ) :
    AuxNs4318 AuxStruct77 (card κ + (s + card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, card_sum_lem_7 ((aux_lem_20789 h1 (Sum.map .inl id)).mul (card_eq_lem_35 (f := fun x k => x (.inl (.inr k)))
    (g := fun x k => x (.inr (r k))) (fun _ => .aux_sym_353 _) fun _ => .aux_sym_353 _)), fun x hx b => ?_⟩
  have e1 : ∀ u : κ → F, (fun i => Sum.elim (Sum.elim x b) u (Sum.map Sum.inl id i)) = Sum.elim x u := fun u => by
    funext i; cases i <;> rfl
  simp only [e1, h2 x hx, sum_eq_lem_921, Sum.elim_inl, Sum.elim_inr]

lemma AuxNs4318.aux_sym_5799 {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ : ℕ} (h : AuxNs4318 AuxStruct77 s a)
    (aux_sym_5119 : (κ → F) → Q → K → F) (aux_sym_5284 : (κ → F) → D → K → F) (aux_sym_10892 : (κ → F) → D → V → F)
    (lq : ∀ j k, aux_sym_9419 (aux_sym_5119 · j k)) (ld : ∀ j k, aux_sym_9419 (aux_sym_5284 · j k)) (lv : ∀ j k, aux_sym_9419 (aux_sym_10892 · j k))
    {key : Z → K → F} (h_step_2030 : key.Injective) (val : (ι → F) → Z → V → F) (aux_sym_3395 : (ι → F) → Q → Z)
    (aux_sym_1289 : (ι → F) → D → Z) (e1 : ∀ x, AuxStruct77 x → ∀ j, aux_sym_5119 (a x) j = key (aux_sym_3395 x j))
    (e2 : ∀ x, AuxStruct77 x → ∀ j, aux_sym_5284 (a x) j = key (aux_sym_1289 x j) ∧ aux_sym_10892 (a x) j = val x (aux_sym_1289 x j))
    (aux_sym_7858 : ∀ x, AuxStruct77 x → ∀ j, ∃ d, aux_sym_1289 x d = aux_sym_3395 x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    AuxNs4318 AuxStruct77 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Q × V => val x (aux_sym_3395 x p.1) p.2 := by
  refine h.ext (aux_lem_18852 (aux_lem_30474 (κ ⊕ Q × V) (Q ⊕ D) K V σ
    (fun y => Sum.elim (aux_sym_5119 fun i => y (.inl i)) (aux_sym_5284 fun i => y (.inl i)))
    (fun y => Sum.elim (fun j k => y (.inr (j, k))) (aux_sym_10892 fun i => y (.inl i))) (by simpa using h1.trans h2)
    (by rintro (j | j) k; exacts [(lq j k).aux_sym_9758 _, (ld j k).aux_sym_9758 _])
    (by rintro (j | j) k; exacts [.aux_sym_353 _, (lv j k).aux_sym_9758 _])) ?_) fun x hx b => aux_eq_lem_4920 ?_
  · calc _ ≤ q * N * q * q ^ 2 := by rw [Fintype.card_sum]; gcongr
      _ = _ := by ring
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall, e1 x hx, (e2 x hx _).1, (e2 x hx _).2, h_step_2030.eq_iff]
  constructor
  · intro H
    funext ⟨j, k⟩
    obtain ⟨d, hd⟩ := aux_sym_7858 x hx j
    simpa [hd] using congrFun ((H.1 j).2 d hd.symm) k
  · rintro rfl
    exact ⟨fun j => ⟨fun j' o => by simp [o], fun d o => by simp [o]⟩,
      fun d => ⟨fun j o => by simp [o], fun d' o => by simp [o]⟩⟩

lemma AuxNs4318.aux_decl_172 [Fintype μ] (h : AuxNs4318 AuxStruct77 s g) (hG : aux_sym_6047 s' fun x (_ : Unit) => aux_sym_294 (AuxStruct77 x)) :
    aux_sym_6047 (1 + (s' + (10 * s + 10 * card μ))) fun x k => aux_sym_294 (AuxStruct77 x) * g x k := by
  obtain ⟨Φ, h1, h2⟩ := h
  have z : auxDef_9346 (card μ) fun y : (ι ⊕ μ) ⊕ Unit → F => aux_sym_294 ((fun k => y (.inl (.inr k))) = 0) :=
    card_eq_lem_35 (fun _ => .aux_sym_353 _) fun _ => .const _
  refine aux_lem_33111 (aux_lem_18852 (aux_sym_6047.use (hG.aux_sym_9758 (R := ι ⊕ μ) .inl)
    (aux_eq_lem_4352 (.aux_sym_353 (.inr ())) (aux_lem_20789 h1 .inl) z)) (by simp)) fun y => ?_
  have e : (fun i => y i) = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := by funext i; cases i <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, aux_sym_9302]
  by_cases q : AuxStruct77 fun i => y (.inl i)
  · rw [ite_eq_left q, e, h2 _ q]; simp [q]
  · rw [ite_eq_right q]; simp [q, Pi.zero_def]

lemma aux_sym_6047.card_le_lem_130 {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J → F} (ha : ∀ j, aux_sym_9419 (act · j))
    (aux_sym_5952 : card J < 2 ^ w) : aux_sym_6047 (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => aux_sym_294 (wt (act x) ≤ n) := by
  have v : ∀ t, aux_sym_9419 fun x : (ι ⊕ Unit) ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
  have hc : ∀ (p : J → Prop) t, aux_sym_8261 (aux_sym_7789 w (aux_sym_1771 p t)) = aux_sym_1771 p t := fun p t => aux_sym_845 ((card_le_univ _).trans_lt aux_sym_5952)
  have hn : aux_sym_8261 (aux_sym_7789 w (min n (card J))) = min n (card J) := aux_sym_845 ((min_le_right ..).trans_lt aux_sym_5952)
  have hw : ∀ x, wt (act x) ≤ n ↔ aux_sym_1771 (act x · = 1) (card J) ≤ min n (card J) := fun x => by
    rw [card_eq_lem_85, le_min_iff, and_iff_left (card_le_univ _), wt]; congr!
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (card_eq_lem_134 (fun j => (ha j).aux_sym_9758 fun i => .inl (.inl i)) fun t k => v (t, k))
    (AuxNs385.ZmodFinsetNs5.aux_iff_lem_1013 w (fun k => v (.last _, k)) (fun k => aux_sym_9419.const (aux_sym_7789 w (min n (card J)) k))
      (aux_sym_9419.const 1) (aux_sym_9419.aux_sym_353 (.inl (.inr ()))))) (fun x p => aux_sym_7789 w (aux_sym_1771 (act (fun i => x (.inl i)) · = 1) p.1) p.2)
    fun x b => ?_) (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, hn, ← le_iff_lt_or_eq, hw, funext_iff (α := Unit),
    Unique.forall_iff, aux_iff_lem_858]
  refine ⟨fun h => ⟨funext fun p => congrFun (aux_injective_lem_145 ((h.1 p.1).trans (hc _ _).symm)) p.2,
    by rw [h.2, h.1]; rfl⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc _ t, by rw [h]; exact iff_of_eq (congrArg (· ≤ _) (hc _ _).symm)⟩

lemma aux_sym_6047.aux_decl_173 [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {aux_sym_5829 : R → Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    aux_sym_6047 (50 * (card ι + 2 * k + 1) * (w + 1)) fun x (_ : Unit) =>
      aux_sym_294 ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ AuxNs429.aux_sym_8606 σ aux_sym_5829 fun r => x (e r)) := by
  have hR := Fintype.card_le_of_embedding e
  let aux_sym_7528 := fun j : Fin k × Bool => {r // aux_sym_5829 r = some (i₀ + j.1, j.2)}
  have hF : ∑ j, card (aux_sym_7528 j) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, h⟩ ⟨⟨j', b'⟩, r', h'⟩ (rfl : r = r')
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h'))
    obtain rfl : j = j' := Fin.ext (Nat.add_left_cancel h1)
    rfl
  have h1 : aux_sym_6047 (∑ j, 20 * (card (aux_sym_7528 j) + 1) * (w + 1)) fun (x : ι → F) (j : Fin k × Bool) =>
      aux_sym_294 (wt (fun r : aux_sym_7528 j => x (e r)) ≤ σ) :=
    aux_lem_33111 (aux_sym_5976.aux_sym_5300 fun j => aux_lem_20789 (aux_sym_6047.card_le_lem_130 (w := w) σ (act := fun x (r : aux_sym_7528 j) => x (e r)) (fun _ => .aux_sym_353 _)
      (by have := Fintype.card_subtype_le fun r => aux_sym_5829 r = some (i₀ + j.1, j.2); simp only [aux_sym_7528]; omega))
      (Sum.map id fun _ => j)) fun x => by simp [prod_eq_lem_128, funext_iff]
  have h2 := aux_sym_6047.card_le_lem_130 (ι := ι ⊕ Fin k × Bool) (w := w) 0 (J := ι ⊕ Fin k × Bool)
    (act := fun y => Sum.elim (fun p => if ∃ r, e r = p then 0 else y (.inl p)) fun j => y (.inr j) + 1)
    (by rintro (p | j); exacts [(aux_sym_9419.aux_sym_353 _).map fun a => if ∃ r, e r = p then 0 else a, (aux_sym_9419.aux_sym_353 _).map (· + 1)])
    (by simp; omega)
  refine aux_lem_33111 (aux_lem_18852 (aux_sym_6047.use (h1.aux_sym_9758 (R := ι ⊕ Unit) .inl)
    (aux_lem_20789 h2 (Sum.elim (Sum.map .inl id) fun u => .inl (.inr u)))) ?_) fun y => aux_eq_lem_4920 ?_
  · rw [← sum_mul, ← mul_sum, sum_add_distrib]
    have := Nat.mul_le_mul_right (w + 1) (hF.trans hR)
    simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul]
    nlinarith [Nat.zero_le (k * w), Nat.zero_le (card ι * w)]
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id]
  refine iff_of_eq (congrArg _ (funext fun _ => aux_eq_lem_4920 ?_))
  obtain ⟨x, hx⟩ : ∃ x : ι → F, ∀ i, y (.inl i) = x i := ⟨_, fun _ => rfl⟩
  simp only [hx]
  have c : ∀ j : Fin k × Bool, wt (fun r : aux_sym_7528 j => x (e r)) = aux_sym_4293 aux_sym_5829 (fun r => x (e r)) (i₀ + j.1, j.2) := fun j => by
    unfold wt aux_sym_4293
    refine card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext) fun r h => ?_
    have h := (mem_filter.1 h).2
    exact ⟨⟨r, h.1⟩, by simpa using h.2, rfl⟩
  have aux_sym_8407 : ∀ a : F, ¬ a = 1 ↔ a = 0 := by decide
  have aux_sym_6691 : ∀ p : Prop, (aux_sym_294 p : F) + 1 = 0 ↔ p := fun p => by by_cases p <;> simp [*]; decide
  simp only [c]
  simp only [wt, Nat.le_zero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, aux_sym_8407, aux_sym_6691, ite_eq_left_iff]
  refine and_congr Iff.rfl ⟨fun h j => h _, fun h j => ?_⟩
  by_cases q : i₀ ≤ j.1 ∧ j.1 < i₀ + k
  · simpa [Nat.add_sub_cancel' q.1] using h (⟨j.1 - i₀, by omega⟩, j.2)
  · rw [aux_sym_4293, filter_eq_empty_iff.2 fun r _ o => q (hl r j o.1)]; simp

end
end aux_sym_4249.AuxNs385
