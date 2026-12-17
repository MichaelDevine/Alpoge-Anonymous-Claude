module

public import Proofs.Finset.LogFinsetCardDefs4

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209
set_option maxRecDepth 8000
section
variable {q N a b i j : ℕ}
lemma aux_le_lem_6887 (h : a ≤ q) : a ≤ q ^ 1 := by simpa
lemma aux_le_lem_9658 (n) (h : a ≤ q ^ i) : a ^ n ≤ q ^ (i * n) := by rw [pow_mul]; gcongr
lemma aux_sym_6918 (h : a ≤ N) : a ≤ N * q ^ 0 := by simpa
lemma aux_sym_4977 (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : a * b ≤ N * q ^ (i + j) := by
  rw [pow_add, ← mul_assoc]; gcongr
lemma aux_sym_8017 (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : b * a ≤ N * q ^ (i + j) := mul_comm a b ▸ aux_sym_4977 h h'
lemma aux_le_lem_2300 [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : b ≤ N * q ^ j) : a + b ≤ N * q ^ (i + j + 1) :=
  (add_le_add h h').trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (aux_sym_7340 le_rfl le_rfl))
lemma aux_le_lem_186 [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : i ≤ j) : a ≤ N * q ^ j :=
  h.trans (Nat.mul_le_mul_left _ (aux_sym_2007 h'))
end
syntax "pb" : tactic
macro_rules | `(tactic| pb) => `(tactic| first
  | with_reducible assumption | with_reducible exact le_rfl | exact aux_le_lem_6887 (by omega)
  | ((with_reducible apply aux_sym_7340) <;> pb) | ((with_reducible apply aux_lem_1546) <;> pb) | ((with_reducible apply aux_le_lem_9658); pb))
syntax "w011662" : tactic
macro_rules | `(tactic| h_step_654) => `(tactic| first
  | with_reducible assumption | exact aux_sym_6918 (by omega) | ((with_reducible apply aux_le_lem_2300) <;> h_step_654)
  | ((with_reducible apply aux_sym_4977); (case h' => pb); h_step_654) | ((with_reducible apply aux_sym_8017); (case h' => pb); h_step_654))
macro "nb" : tactic => `(tactic| (apply aux_le_lem_186; (case h => h_step_654); omega))

variable {ι κ R N N' : Type} {s s' m S : ℕ}
lemma aux_sym_6047.le {g g' : (ι → F) → κ → F} (h : aux_sym_6047 s g) (hs : s ≤ s') (e : ∀ x, g' x = g x) : aux_sym_6047 s' g' := by
  rw [funext e]; exact aux_lem_18852 h hs
lemma aux_sym_6047.aux_sym_9758 {g : (ι → F) → κ → F} (h : aux_sym_6047 s g) (r : ι → R) : aux_sym_6047 s fun x => g fun i => x (r i) :=
  aux_lem_20789 h (Sum.map r id)
lemma aux_sym_6047.comp [Fintype κ] {g : (ι → F) → κ → F} {f : (κ → F) → R → F} (h : aux_sym_6047 s g) (h' : aux_sym_6047 s' f) :
    aux_sym_6047 (card κ + (s + s')) fun x => f (g x) :=
  aux_sym_6047.use (h.aux_sym_9758 (R := ι ⊕ R) .inl)
    (aux_lem_20789 h' (Sum.elim Sum.inr fun r => Sum.inl (Sum.inr r)) :)
lemma aux_sym_6047.aux_decl_151 [Fintype N] {g : N → (ι → F) → κ → F} (h : ∀ j, aux_sym_6047 s (g j)) :
    aux_sym_6047 (card N * s) fun x (p : N × κ) => g p.1 x p.2 :=
  aux_lem_33111 (card_lem_107 fun j => aux_lem_20789 (h j) (Sum.map id (j, ·))) fun x => by simp [funext_iff]
lemma aux_sym_6047.aux_decl_424 [Fintype κ] {g : (ι → F) → κ → F} (h : ∀ k, aux_sym_6047 s fun x (_ : Unit) => g x k) :
    aux_sym_6047 (card κ * s) g :=
  aux_lem_33111 (card_lem_107 fun k => aux_lem_20789 (h k) (Sum.map id fun _ => k)) fun x => by simp [funext_iff]
lemma aux_sym_6047.card_lem_14 [Fintype κ] (r : κ → ι) (g : (κ → F) → F) :
    aux_sym_6047 (16 * 2 ^ card κ) fun x (_ : Unit) => g fun k => x (r k) :=
  aux_lem_18852 (aux_lem_20789 (card_lem_50 (κ ⊕ Unit) fun y => aux_sym_294 ((fun k => y (.inr k)) = fun _ => g fun k => y (.inl k)))
    (Sum.map r id)) (by simp [pow_succ]; omega)
lemma aux_sym_6047.aux_decl_384 {J V : Type} [Fintype J] [Fintype V] {σ n : ℕ} (h : card J + n ≤ 2 ^ σ) (act : J → ι)
    (val : J → V → ι) : aux_sym_6047 (10 ^ 5 * (card J + n) * (card V + σ + 1) * (σ + 1) ^ 2)
      fun x (p : Fin n × V) => aux_decl_384 (fun j => x (act j) = 1) (fun j k => x (val j k)) p.1 p.2 :=
  aux_lem_33111 (aux_lem_24055 _ J V σ n _ _ _ h (fun j => aux_sym_9419.aux_sym_353 (Sum.inl (act j))) (fun j k => aux_sym_9419.aux_sym_353 (.inl (val j k)))
    fun i k => aux_sym_9419.aux_sym_353 (.inr (i, k))) fun x => by simp [funext_iff]

lemma AuxNs4362.aux_sym_10991 {Λ : Type} [Fintype Λ] {ν : (R → F) → N} {σ : Λ → (R → F) → N'} (h : AuxNs4362 m S ν)
    (h' : ∀ i, AuxNs4362 m S (σ i)) (sl : N → Option Λ) (g : N → Option N' → F) :
    aux_sym_6047 ((card Λ + 1) * (2 * (m + S) + 16 * (2 ^ m) ^ 2)) fun ω (_ : Unit) => g (ν ω) ((sl (ν ω)).map (σ · ω)) := by
  obtain ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  refine aux_lem_33111 (aux_lem_18852 (card_lem_107 (p := fun (o : Option Λ) x => sl (ν fun i => x (.inl i)) = o →
    x (.inr ()) = g (ν fun i => x (.inl i)) (o.map (σ · fun i => x (.inl i)))) fun o => ?_) (by simp; rfl))
    fun x => by simp [funext_iff, Unique.forall_iff]
  obtain ⟨I', _, μ', aux_sym_10547, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ : AuxNs4362 m S fun ω => o.map (σ · ω) := by
    cases o with
    | none => exact ⟨Empty, inferInstance, 0, fun _ => none, by simp, fun _ => rfl,
        aux_lem_33111 aux_lem_2250 fun _ => by simp [funext_iff]⟩
    | some i =>
      obtain ⟨I', _, μ', aux_sym_10547, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := h' i
      exact ⟨I', _, μ', fun u => some (aux_sym_10547 u), aux_sym_5336, fun ω => congrArg some (aux_sym_5555 ω), aux_sym_3657⟩
  have := aux_sym_6047.use (h3.aux_sym_9758 (R := R ⊕ Unit) .inl)
    (aux_sym_6047.use (aux_sym_3657.aux_sym_9758 fun i => .inl (.inl i))
    (aux_lem_20789 (card_lem_50 ((Unit ⊕ I) ⊕ I') fun y => aux_sym_294 (sl (dec fun i => y (.inl (.inr i))) = o →
      y (.inl (.inl ())) = g (dec fun i => y (.inl (.inr i))) (aux_sym_10547 fun i => y (.inr i))))
      (Sum.map (Sum.map .inr id) id)))
  refine aux_lem_33111 (aux_lem_18852 this ?_) fun x => by simp only [h2, aux_sym_5555]; rfl
  have := Nat.mul_le_mul (aux_decl_287 h1) (aux_decl_287 aux_sym_5336)
  simp [pow_add, mul_assoc, sq]; omega

def aux_decl_87 {J : Type} [Fintype J] (S : J → Prop) (i : ℕ) : Option J :=
  if h : ∃ j, S j ∧ aux_sym_332 S j = i then some h.choose else none
lemma aux_eq_lem_4085 {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i) :
    aux_decl_384 S v i = (aux_decl_87 S i).elim 0 v := by unfold aux_decl_384 aux_decl_87; split_ifs <;> rfl
lemma aux_iff_lem_756 {J : Type} [Fintype J] {S : J → Prop} {i j} : aux_decl_87 S i = some j ↔ S j ∧ aux_sym_332 S j = i := by
  unfold aux_decl_87; split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun e => congrArg _ (aux_sym_2180 h.choose_spec.1 e.1 (h.choose_spec.2.trans e.2.symm))⟩
  · simpa using fun a b => h ⟨j, a, b⟩
lemma option_eq_zero_of_card_lem {A K : Type} [Fintype A] [Fintype K] (h : card A < 2 ^ card K) :
    ∃ e : Option A ↪ (K → F), e none = 0 := by
  obtain ⟨e⟩ : Nonempty (Option A ↪ (K → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨⟨fun o => e o - e none, fun a b h => by simpa using h⟩, sub_self _⟩
lemma prod_eq_of_option_lem_7 {S C : Type} [Fintype S] [Fintype C] (o : S → Option C) (f : C → aux_sym_7418)
    (h : ∀ c, f c ≠ 1 → ∃! s, o s = some c) : ∏ s, (o s).elim 1 f = ∏ c, f c := by
  rw [prod_congr rfl (g := fun s => ∏ c, if o s = some c then f c else 1) fun s _ => by cases o s <;> simp, prod_comm]
  refine prod_congr rfl fun c _ => ?_
  by_cases q : f c = 1
  · simp [q]
  obtain ⟨s, a, b⟩ := h c q
  rw [Fintype.prod_eq_single s fun t e => if_neg fun r => e (b t r), if_pos a]
lemma sum_eq_lem_328 {A B : Type} [Fintype A] [Fintype B] {p : A → Prop} {q : B → Prop} {f : A → aux_sym_7418} {g : B → aux_sym_7418} (φ : A → B)
    (h1 : ∀ a, p a → q (φ a) ∧ g (φ a) = f a) (h2 : ∀ a b, p a → p b → φ a = φ b → a = b)
    (h3 : ∀ b, q b → ∃ a, p a ∧ φ a = b) : ∑ a, aux_sym_294 (p a) * f a = ∑ b, aux_sym_294 (q b) * g b := by
  simp only [aux_sym_1225, ite_mul, one_mul, zero_mul, ← sum_filter]
  exact sum_bij (fun a _ => φ a) (fun a h => by simpa using (h1 a (by simpa using h)).1)
    (fun a h b h' => h2 a b (by simpa using h) (by simpa using h')) (fun b h => by simpa using h3 b (by simpa using h))
    fun a h => (h1 a (by simpa using h)).2.symm

def aux_decl_458 {J : Type} [Fintype J] (S : J → Prop) : ℕ := #{j | S j}
lemma aux_iff_lem_1169 {J : Type} [Fintype J] {S : J → Prop} {i} : aux_decl_87 S i = none ↔ aux_decl_458 S ≤ i := by
  rw [← not_lt, Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h hi => let ⟨j, a⟩ := aux_eq_lem_9502 hi; h j (aux_iff_lem_756.2 a),
    fun h j a => h ((aux_iff_lem_756.1 a).2 ▸ aux_lt_lem_1161 (aux_iff_lem_756.1 a).1)⟩
lemma aux_eq_lem_2435 (p : Prop) : ((aux_sym_294 p : F) = 1) = p := propext (aux_iff_lem_858.1 rfl)

end
end aux_sym_4249.AuxNs385
