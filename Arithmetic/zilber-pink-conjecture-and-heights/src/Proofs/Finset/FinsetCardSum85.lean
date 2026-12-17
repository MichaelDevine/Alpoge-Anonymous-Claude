module
public import Proofs.Finset.FinsetCardLe19
public import Proofs.Finset.FinsetCardSumEq17

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs4452
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val] {D i x w s : ℕ} {p : AuxNs841}

abbrev AuxNs6024 (x w : ℕ) := (c : Fin (x + 1)) → Fin 4 → (Fin w → F) → (aux_sym_5109 x w → F) → (aux_sym_5109 c w → F) →
  (aux_sym_5109 (x + 1 - c) w → F) → aux_sym_7418

def hat (P : AuxNs6024 x w) (c : Fin (x + 1)) (X : Fin 4 → aux_sym_5109 x w → F) : aux_sym_7418 :=
  ∑ θ, ∑ f₀, ∑ f₁, ∑ t₀, ∑ t₁,
    P c 0 θ (X 0) f₀ t₀ * P c 1 θ (X 1) f₀ t₁ * P c 2 θ (X 2) f₁ t₁ * P c 3 θ (X 3) f₁ t₀

structure AuxNs4330 (D i : ℕ) (p : AuxNs841) (x w s : ℕ) where
  P : AuxNs6024 x w
  G : Bool → (Fin 4 → aux_sym_5109 x w → F) → aux_sym_7418
  fld_673 : ∀ {ι : Type} [Nonempty ι] (c : Fin (x + 1)) v {θ : (ι → F) → Fin w → F} {X : (ι → F) → aux_sym_5109 x w → F}
    {f : (ι → F) → aux_sym_5109 c w → F} {t : (ι → F) → aux_sym_5109 (x + 1 - c) w → F},
    (∀ k, aux_sym_9419 (θ · k)) → (∀ k, aux_sym_9419 (X · k)) → (∀ k, aux_sym_9419 (f · k)) → (∀ k, aux_sym_9419 (t · k)) →
    aux_sym_9917 D i s fun z => P c v (θ z) (X z) (f z) (t z)
  fld_2905 : ∀ {ι : Type} b {X : (ι → F) → Fin 4 → aux_sym_5109 x w → F}, (∀ v k, aux_sym_9419 (X · v k)) → aux_sym_5976 s fun z => G b (X z)
  fld_2565 : ∀ b X, aux_sym_2804 D (G b X) ≤ 2 ^ (2 * s)
  aux_sym_9805 : ∀ X, AuxNs2322 D i p (X 0 = X 2 ∧ X 1 = X 3) fun st => st.elim (∑ c, hat P c X) (G · X)

lemma AuxNs4330.aux_lem_4620 (S : AuxNs4330 D i p x w s) {ι : Type} (b) {X : (ι → F) → Fin 4 → aux_sym_5109 x w → F}
    (h : ∀ v k, aux_sym_9419 (X · v k)) : aux_sym_9917 D i s fun z => S.G b (X z) :=
  ⟨S.fld_2905 b h, fun z => ⟨(S.aux_sym_9805 (X z)).aux_sym_2 (some b), S.fld_2565 b (X z)⟩⟩

lemma sum_eq_lem_330 {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → aux_sym_7418)
    (h : ∀ y, H y ≠ 0 → ∀ q, (¬ ∃ a, e a = q) → y q = 0) : ∑ y, H y = ∑ y, H (Function.extend e y 0) := by
  rw [← sum_eq_zero_lem_33]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : H y = 0
  · simp [hy]
  · rw [aux_eq_lem_2840 (h y hy), one_mul]

lemma sum_eq_lem_342 {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B] (e : A ↪ B) (e' : A' ↪ B)
    (H : (B → F) → (B → F) → (B → F) → (B → F) → aux_sym_7418) (h : ∀ a b c d, H a b c d ≠ 0 →
      (∀ q, (¬ ∃ a, e a = q) → a q = 0 ∧ b q = 0) ∧ ∀ q, (¬ ∃ a, e' a = q) → c q = 0 ∧ d q = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, H a b c d = ∑ a, ∑ b, ∑ c, ∑ d, H (Function.extend e a 0) (Function.extend e b 0)
      (Function.extend e' c 0) (Function.extend e' d 0) := by
  refine (sum_eq_lem_330 e (fun a => ∑ b, ∑ c, ∑ d, H a b c d) fun a ha q hq => ?_).trans
    (sum_congr rfl fun a _ => ?_)
  · obtain ⟨b, -, hb⟩ := exists_ne_zero_of_sum_ne_zero ha
    obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hb
    obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
    exact ((h _ _ _ _ hd).1 q hq).1
  refine (sum_eq_lem_330 e (fun b => ∑ c, ∑ d, H _ b c d) fun b hb q hq => ?_).trans
    (sum_congr rfl fun b _ => ?_)
  · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hb
    obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
    exact ((h _ _ _ _ hd).1 q hq).2
  refine (sum_eq_lem_330 e' (fun c => ∑ d, H _ _ c d) fun c hc q hq => ?_).trans
    (sum_congr rfl fun c _ => sum_eq_lem_330 e' _ fun d hd q hq => ((h _ _ _ _ hd).2 q hq).2)
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
  exact ((h _ _ _ _ hd).2 q hq).1

lemma sum_eq_lem_622 {α : Type} [Fintype α] (H : α → α → α → α → aux_sym_7418) :
    ∑ u : Fin 4 → α, H (u 0) (u 1) (u 2) (u 3) = ∑ a, ∑ b, ∑ c, ∑ d, H a b c d := by
  let e : (Fin 4 → α) ≃ α × α × α × α :=
    ⟨fun u => (u 0, u 1, u 2, u 3), fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2],
      fun u => by ext i; fin_cases i <;> rfl, fun _ => rfl⟩
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

def lo (c : Fin (x + 1)) : aux_sym_5109 c w ↪ aux_sym_5109 (x + 1) w :=
  (Fin.castLEEmb c.2.le).prodMap (.refl _)
def aux_sym_231 (c : Fin (x + 1)) : aux_sym_5109 (x + 1 - c) w ↪ aux_sym_5109 (x + 1) w :=
  ⟨fun q => (⟨c + q.1, by omega⟩, q.2), fun q q' h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2⟩
lemma aux_eq_lem_1871 {c : Fin (x + 1)} {q : aux_sym_5109 (x + 1) w} (h : q.1.1 < c.1) : ∃ a, lo c a = q :=
  ⟨(⟨_, h⟩, q.2), rfl⟩
lemma aux_eq_lem_15756 {c : Fin (x + 1)} {q : aux_sym_5109 (x + 1) w} (h : ¬ q.1.1 < c.1) : ∃ a, aux_sym_231 c a = q :=
  ⟨(⟨q.1.1 - c, by omega⟩, q.2), Prod.ext (Fin.ext (show (c : ℕ) + (q.1.1 - c) = q.1.1 by omega)) rfl⟩

lemma aux_lem_2087 {α β ι : Type} [Nonempty ι] (e : α → β) {f : (ι → F) → α → F} (hf : ∀ k, aux_sym_9419 (f · k)) (b) :
    aux_sym_9419 fun z => Function.extend e (f z) 0 b := by
  unfold Function.extend
  exact Comp.aux_sym_9419.aux_lem_459 (fun _ => hf _) fun _ => Comp.aux_sym_9419.const 0

theorem aux_nonempty_lem_64 (h : aux_sym_5642 D i p x w s) : Nonempty (AuxNs4330 D i p x w s) := by
  obtain ⟨A, G, hA, hG, h_step_10671, h_step_49339, -, hz, hT⟩ := h
  refine ⟨{
    P := fun c v θ X f t => A c v (Sum.elim θ (Sum.elim X fun q =>
      cond q.1 (Function.extend (aux_sym_231 c) t 0 q.2) (Function.extend (lo c) f 0 q.2)))
    G := fun b X => G b fun q => X q.1 q.2
    fld_673 := fun {ι} [Nonempty ι] c v {θ X f t} hθ hX hf ht => aux_sym_9917.comp ⟨hA c v, h_step_10671 c v⟩ <| by
      rintro (k | k | ⟨_ | _, j⟩)
      · exact hθ k
      · exact hX k
      · exact aux_lem_2087 (lo c) hf j
      · exact aux_lem_2087 (aux_sym_231 c) ht j
    fld_2905 := fun {ι} b {X} hX => (hG b).comp fun q => hX q.1 q.2
    fld_2565 := fun b X => h_step_49339 b _
    aux_sym_9805 := fun X => ?_ }⟩
  refine (congrArg₂ (AuxNs2322 D i p) (propext ?_) (funext ?_)).mpr (hT fun q => X q.1 q.2)
  · exact ⟨fun ⟨h₁, h₂⟩ => ⟨congrFun h₁, congrFun h₂⟩, fun ⟨h₁, h₂⟩ => ⟨funext h₁, funext h₂⟩⟩
  rintro (_ | b)
  · refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => ?_
    let H : (aux_sym_5109 (x + 1) w → F) → (aux_sym_5109 (x + 1) w → F) → (aux_sym_5109 (x + 1) w → F) → (aux_sym_5109 (x + 1) w → F) → aux_sym_7418 :=
      fun a b t₀ t₁ =>
        A c 0 (Sum.elim θ (Sum.elim (X 0) fun q => cond q.1 (t₀ q.2) (a q.2))) *
        A c 1 (Sum.elim θ (Sum.elim (X 1) fun q => cond q.1 (t₁ q.2) (a q.2))) *
        A c 2 (Sum.elim θ (Sum.elim (X 2) fun q => cond q.1 (t₁ q.2) (b q.2))) *
        A c 3 (Sum.elim θ (Sum.elim (X 3) fun q => cond q.1 (t₀ q.2) (b q.2)))
    have hs : ∀ a b t₀ t₁, H a b t₀ t₁ ≠ 0 → (∀ q, (¬ ∃ r, lo c r = q) → a q = 0 ∧ b q = 0) ∧
        ∀ q, (¬ ∃ r, aux_sym_231 c r = q) → t₀ q = 0 ∧ t₁ q = 0 := by
      intro a b t₀ t₁ hH
      have h₂ := left_ne_zero_of_mul hH
      have h₁ := left_ne_zero_of_mul h₂
      have h₀ := left_ne_zero_of_mul h₁
      replace h₁ := right_ne_zero_of_mul h₁
      replace h₂ := right_ne_zero_of_mul h₂
      have lo' : ∀ q : aux_sym_5109 (x + 1) w, (¬ ∃ r, lo c r = q) → (q.1.1 < c.1 ↔ false = true) := fun q hq =>
        ⟨fun hl => (hq (aux_eq_lem_1871 hl)).elim, fun h => nomatch h⟩
      have hi' : ∀ q : aux_sym_5109 (x + 1) w, (¬ ∃ r, aux_sym_231 c r = q) → (q.1.1 < c.1 ↔ true = true) := fun q hq =>
        ⟨fun _ => rfl, fun _ => by_contra fun hn => hq (aux_eq_lem_15756 hn)⟩
      exact ⟨fun q hq => ⟨hz c 0 _ h₀ false q (lo' q hq), hz c 2 _ h₂ false q (lo' q hq)⟩,
        fun q hq => ⟨hz c 0 _ h₀ true q (hi' q hq), hz c 1 _ h₁ true q (hi' q hq)⟩⟩
    refine ((sum_eq_lem_342 (lo c) (aux_sym_231 c) H hs).symm.trans (sum_eq_lem_622 H).symm).trans
      (sum_congr rfl fun u _ => ?_)
    simp only [H, Fin.prod_univ_four]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_ <;>
      exact congrArg (A c _) (congrArg (Sum.elim θ) (congrArg (Sum.elim _)
        (funext fun ⟨b, j⟩ => by cases b <;> rfl)))
  · rfl

end
end aux_sym_4249.AuxNs385.AuxNs4452
