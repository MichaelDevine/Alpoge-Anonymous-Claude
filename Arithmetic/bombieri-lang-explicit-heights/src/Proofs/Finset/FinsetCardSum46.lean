module

public import Proofs.Finset.FinsetCardLe3
public import Proofs.Finset.FinsetCardSumEq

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
  ⟨S.fld_2905 b h, fun z => ⟨(S.aux_sym_9805 (X z)).aux_sym_2 (some b), S.fld_2565 ..⟩⟩

lemma sum_eq_lem_330 {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → aux_sym_7418)
    (h : ∀ y, H y ≠ 0 → ∀ q, (¬ ∃ a, e a = q) → y q = 0) : ∑ y, H y = ∑ y, H (Function.extend e y 0) := by
  rw [← sum_eq_zero_lem_33]
  refine sum_congr rfl fun y _ => ?_
  by_cases q : H y = 0
  · simp [q]
  · rw [aux_eq_lem_2840 (h y q), one_mul]

lemma sum_eq_lem_342 {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B] (e : A ↪ B) (e' : A' ↪ B)
    (H : (B → F) → (B → F) → (B → F) → (B → F) → aux_sym_7418) (h : ∀ a b c d, H a b c d ≠ 0 →
      (∀ q, (¬ ∃ a, e a = q) → a q = 0 ∧ b q = 0) ∧ ∀ q, (¬ ∃ a, e' a = q) → c q = 0 ∧ d q = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, H a b c d = ∑ a, ∑ b, ∑ c, ∑ d, H (Function.extend e a 0) (Function.extend e b 0)
      (Function.extend e' c 0) (Function.extend e' d 0) := by
  have ex : ∀ {f : (B → F) → aux_sym_7418}, ∑ y, f y ≠ 0 → ∃ y, f y ≠ 0 := fun h =>
    (exists_ne_zero_of_sum_ne_zero h).imp fun _ => And.right
  refine (sum_eq_lem_330 e _ fun a k q hq => ?_).trans (sum_congr rfl fun a _ => (sum_eq_lem_330 e _ fun b k q hq => ?_).trans
    (sum_congr rfl fun b _ => (sum_eq_lem_330 e' _ fun c k q hq => ?_).trans
    (sum_congr rfl fun c _ => sum_eq_lem_330 e' _ fun d k q hq => ((h _ _ _ _ k).2 q hq).2)))
  · obtain ⟨b, k⟩ := ex k; obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).1
  · obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).2
  · obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).2 q hq).1

lemma sum_eq_lem_622 {α : Type} [Fintype α] (H : α → α → α → α → aux_sym_7418) :
    ∑ u : Fin 4 → α, H (u 0) (u 1) (u 2) (u 3) = ∑ a, ∑ b, ∑ c, ∑ d, H a b c d := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u 0, u 1, u 2, u 3), fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2],
    fun u => by ext j : 1; fin_cases j <;> rfl, fun _ => rfl⟩ _ _ fun _ => rfl

def lo (c : Fin (x + 1)) : aux_sym_5109 c w ↪ aux_sym_5109 (x + 1) w :=
  (Fin.castLEEmb c.2.le).prodMap (.refl _)
def aux_sym_231 (c : Fin (x + 1)) : aux_sym_5109 (x + 1 - c) w ↪ aux_sym_5109 (x + 1) w :=
  ⟨fun q => (⟨c + q.1, by omega⟩, q.2), fun q q' h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2⟩
lemma aux_eq_lem_1871 {c : Fin (x + 1)} {q : aux_sym_5109 (x + 1) w} (h : q.1.1 < c.1) : ∃ a, lo c a = q := ⟨(⟨q.1, h⟩, q.2), rfl⟩
lemma aux_eq_lem_15756 {c : Fin (x + 1)} {q : aux_sym_5109 (x + 1) w} (h : ¬ q.1.1 < c.1) : ∃ a, aux_sym_231 c a = q :=
  ⟨(⟨q.1 - c, by omega⟩, q.2), Prod.ext (Fin.ext (Nat.add_sub_cancel' (not_lt.1 h))) rfl⟩

lemma aux_lem_2087 {α β ι : Type} [Nonempty ι] (e : α → β) {f : (ι → F) → α → F} (hf : ∀ k, aux_sym_9419 (f · k)) (b) :
    aux_sym_9419 fun z => Function.extend e (f z) 0 b := aux_sym_9419.aux_lem_459 (fun _ => hf _) fun _ => .const _

theorem aux_nonempty_lem_64 (h : aux_sym_5642 D i p x w s) : Nonempty (AuxNs4330 D i p x w s) := by
  obtain ⟨A, G, hA, hG, aux_sym_4, h_step_2443, -, supp, aux_sym_9805⟩ := h
  let A' := fun c v θ X (f t : aux_sym_5109 (x + 1) w → F) => A c v (Sum.elim θ (Sum.elim X fun q => cond q.1 t f q.2))
  have s0 : ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, lo c a = q) → f q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h false q (by simpa using mt aux_eq_lem_1871 hq)
  have s1 : ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, aux_sym_231 c a = q) → t q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h true q (by simpa using mt aux_eq_lem_15756 hq)
  refine ⟨fun c v θ X f t => A' c v θ X (Function.extend (lo c) f 0) (Function.extend (aux_sym_231 c) t 0),
    fun b X => G b fun q => X q.1 q.2, fun c v _ _ _ _ h1 h2 h3 h4 => aux_sym_9917.comp ⟨hA c v, aux_sym_4 c v⟩ ?_,
    fun b _ h => (hG b).comp fun q => h q.1 q.2, fun b X => h_step_2443 b _, fun X => ?_⟩
  · rintro (k | k | ⟨_ | _, k⟩)
    exacts [h1 k, h2 k, aux_lem_2087 _ h3 k, aux_lem_2087 _ h4 k]
  have := aux_sym_9805 fun q => X q.1 q.2
  simp only [← funext_iff] at this
  convert this using 2 with st
  rcases st with _ | b
  swap; · rfl
  refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => ?_
  have e : ∀ u : Fin 4 → aux_sym_5109 (x + 1) w → F, ∏ v, A c v (Sum.elim θ (Sum.elim (X v) fun q => u (auxDef_1111 v q.1) q.2)) =
      A' c 0 θ (X 0) (u 0) (u 2) * A' c 1 θ (X 1) (u 0) (u 3) * A' c 2 θ (X 2) (u 1) (u 3) *
        A' c 3 θ (X 3) (u 1) (u 2) := fun u => by
    have k : ∀ v, (fun q : Bool × aux_sym_5109 (x + 1) w => u (auxDef_1111 v q.1) q.2) =
        fun q => cond q.1 (u (auxDef_1111 v true)) (u (auxDef_1111 v false)) q.2 := fun v => funext fun ⟨b, k⟩ => by cases b <;> rfl
    simp only [k, Fin.prod_univ_four]
    rfl
  simp only [e]
  rw [sum_eq_lem_622 fun a b c' d => A' c 0 θ (X 0) a c' * A' c 1 θ (X 1) a d * A' c 2 θ (X 2) b d * A' c 3 θ (X 3) b c',
    sum_eq_lem_342 (lo c) (aux_sym_231 c) _ fun a b c' d h => ?_]
  simp only [ne_eq, mul_eq_zero, not_or] at h
  exact ⟨fun q hq => ⟨s0 _ _ _ _ _ _ h.1.1.1 q hq, s0 _ _ _ _ _ _ h.2 q hq⟩,
    fun q hq => ⟨s1 _ _ _ _ _ _ h.2 q hq, s1 _ _ _ _ _ _ h.1.2 q hq⟩⟩

end
end aux_sym_4249.AuxNs385.AuxNs4452
