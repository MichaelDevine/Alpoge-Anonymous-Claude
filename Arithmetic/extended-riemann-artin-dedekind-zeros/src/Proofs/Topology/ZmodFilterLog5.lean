module

public import Proofs.ZMod.ZmodFinsetCardEq12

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
variable [Val]
variable {ι κ : Type} {s s' : ℕ}


lemma card_lem_110 {K : Type} [Fintype K] {g : (ι → F) → K → F} (hg : ∀ k, aux_sym_9419 (g · k))
    (Φ : (K → F) → aux_sym_7418) (hΦ : ∀ x, AuxNs5954 (Φ x) := by h_step_20072) :
    aux_sym_5976 (8 * 2 ^ card K) fun x => Φ (g x) := by
  exact (card_lem_50 K Φ hΦ).comp hg
lemma card_eq_lem_35 {K : Type} [Fintype K] {f g : (ι → F) → K → F} (hf : ∀ k, aux_sym_9419 (f · k))
    (hg : ∀ k, aux_sym_9419 (g · k)) :
    aux_sym_5976 (card K) fun x => aux_sym_294 (f x = g x) := by
  exact (card_lem_107 fun k => aux_sym_8141 (hf k) (hg k) (hf k) fun a b _ => a = b).mono (by simp)
    fun x => aux_eq_lem_4920 funext_iff.symm
lemma aux_eq_lem_16202 {n} (c : Fin (n + 1) → F) : aux_sym_8261 c = (c 0).val + 2 * aux_sym_8261 fun i => c i.succ := by
  simp only [aux_sym_4844, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
lemma aux_sym_4108 {n k} {a : Fin n → F} (h : aux_sym_8261 a = k) : a = aux_sym_7789 n k := by
  subst h; exact aux_injective_lem_145 (aux_sym_845 (aux_lt_lem_699 a)).symm

lemma card_sum_eq_lem_3 [Nonempty ι] {J : Type} [Fintype J] {w} {a : (ι → F) → J → Fin w → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, aux_sym_9419 (a · j i)) (ho : ∀ i, aux_sym_9419 (o · i)) :
    aux_sym_5976 (300 * (card J + 1) * (w + 1)) fun x => aux_sym_294 (aux_sym_8261 (o x) = ∑ j, aux_sym_8261 (a x j)) := by
  suffices H : ∀ (S : Finset J) {ι : Type} [Nonempty ι] {a : (ι → F) → J → Fin w → F}
      {o : (ι → F) → Fin w → F}, (∀ j i, aux_sym_9419 (a · j i)) → (∀ i, aux_sym_9419 (o · i)) →
      aux_sym_5976 (300 * (#S + 1) * (w + 1)) fun x => aux_sym_294 (aux_sym_8261 (o x) = ∑ j ∈ S, aux_sym_8261 (a x j)) by
    simpa using H univ ha ho
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine (aux_eq_lem_3576 w (a := o) (b := o) (c := o) (ci := fun _ => 0) ho ho ho (aux_sym_9419.const _)).mono
      (by simp; omega) fun x => aux_eq_lem_4920 ?_
    simp
  | @insert j S hj ih =>
    intro ι _ a o ha ho
    refine aux_lem_18852 (card_lem_40 (B := Fin w) (aux_lem_26413 (ih (a := fun y => a fun i => y (.inl i))
      (o := fun y i => y (.inr i)) (fun j i => (ha j i).aux_sym_9758 _) fun i => aux_sym_9419.aux_sym_353 _)
      (aux_eq_lem_3576 w (a := fun y => a (fun i => y (.inl i)) j) (b := fun y i => y (.inr i))
        (c := fun y => o fun i => y (.inl i)) (ci := fun _ => 0) (fun i => (ha j i).aux_sym_9758 _)
        (fun i => aux_sym_9419.aux_sym_353 _) (fun i => (ho i).aux_sym_9758 _) (aux_sym_9419.const _)))
      (fun x => aux_sym_7789 w (∑ j ∈ S, aux_sym_8261 (a x j))) fun x b => ?_) (by simp [hj]; nlinarith)
    simp only [Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, add_zero, Finset.sum_insert hj]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨aux_sym_4108 h1, by rw [← h1]; exact h2⟩
    · rintro ⟨rfl, h2⟩
      have : ∑ j ∈ S, aux_sym_8261 (a x j) < 2 ^ w := by have := aux_lt_lem_699 (o x); omega
      rw [aux_sym_845 this]; exact ⟨rfl, h2⟩

def aux_sym_287 {n} (w : ℕ) (a : Fin n → F) (i : Fin w) : F := if h : i < n then a ⟨i, h⟩ else 0
lemma aux_eq_lem_14809 {n w} (h : n ≤ w) (a : Fin n → F) : aux_sym_8261 (aux_sym_287 w a) = aux_sym_8261 a := by
  let g : ℕ → ℕ := fun j => if h : j < n then (a ⟨j, h⟩).val * 2 ^ j else 0
  have e1 : aux_sym_8261 (aux_sym_287 w a) = ∑ j ∈ range w, g j := by
    rw [aux_sym_4844, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [aux_sym_287, g]; split_ifs <;> simp
  have e2 : aux_sym_8261 a = ∑ j ∈ range n, g j := by
    rw [aux_sym_4844, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [g, i.2]
  rw [e1, e2]
  exact (Finset.sum_subset (range_mono h) fun j _ hj =>
    by simp only [g, dif_neg (by simpa using hj : ¬ j < n)]).symm
lemma aux_lem_3365 [Nonempty ι] {n w} {a : (ι → F) → Fin n → F} (h : ∀ i, aux_sym_9419 (a · i)) (i) :
    aux_sym_9419 fun x => aux_sym_287 w (a x) i := by
  unfold aux_sym_287; exact aux_sym_9419.aux_lem_459 (fun _ => h _) fun _ => aux_sym_9419.const 0

lemma card_lem_81 {G : Type} [Fintype G] {w} {v : (ι → F) → G → ℕ} (aux_sym_6589 : ∀ x g, v x g < 2 ^ w)
    {p : (ι → F) → (G → ℕ) → Prop}
    (h : aux_sym_5976 s fun x : ι ⊕ G × Fin w → F =>
      aux_sym_294 (∀ g, aux_sym_8261 (fun i => x (.inr (g, i))) = v (fun i => x (.inl i)) g))
    (h' : aux_sym_5976 s' fun x : ι ⊕ G × Fin w → F =>
      aux_sym_294 (p (fun i => x (.inl i)) fun g => aux_sym_8261 fun i => x (.inr (g, i)))) :
    aux_sym_5976 (card G * w + (s + s')) fun x => aux_sym_294 (p x (v x)) := by
  have hv' : ∀ x g, aux_sym_8261 (aux_sym_7789 w (v x g)) = v x g := fun x g => aux_sym_845 (aux_sym_6589 x g)
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 h h') (fun x q => aux_sym_7789 w (v x q.1) q.2) fun x b => ?_) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun hb => funext fun q => congrFun (aux_sym_4108 (hb q.1)) q.2,
    by rintro rfl g; exact hv' x g⟩).trans (and_congr_right ?_)
  rintro rfl; simp [hv']

lemma card_eq_lem_169 [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] {σ : ℕ}
    (h : card J + 2 ^ card K1 ≤ 2 ^ σ) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    {g : (ι → F) → (K1 → F) → K2 → F} (ha : ∀ j k, aux_sym_9419 (a · j k)) (ho : ∀ j k, aux_sym_9419 (o · j k))
    (hg : ∀ j k, aux_sym_9419 (g · j k)) :
    aux_sym_5976 (1000 * (card J + 2 ^ card K1) * (card K1 + card K2 + 1) * (σ + 1) ^ 2)
      fun x => aux_sym_294 (∀ j, o x j = g x (a x j)) := by
  refine (aux_lem_30474 ι (J ⊕ (K1 → F)) K1 K2 σ (fun x => Sum.elim (a x) id)
    (fun x => Sum.elim (o x) (g x)) (by simpa using h)
    (by rintro (j | y) k; exacts [ha j k, aux_sym_9419.const _])
    (by rintro (j | y) k; exacts [ho j k, hg y k])).mono (by simp)
    fun x => aux_eq_lem_4920 ⟨fun H j => H (.inl j) (.inr (a x j)) rfl, ?_⟩
  rintro H (j | y) (j' | y') e <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at e ⊢
  · rw [H, H, e]
  · rw [H, e]
  · rw [H, e]
  · rw [e]

lemma card_le_lem_399 {ι J : Type} [Fintype J] {w n : ℕ} {act : (ι → F) → J → F}
    (ha : ∀ j, aux_sym_9419 (act · j)) (aux_sym_5952 : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    aux_sym_5976 (20 * (card J + 1) * (w + 1)) fun x => aux_sym_294 (aux_sym_1771 (act x · = 1) (card J) ≤ n) := by
  haveI : Nonempty (ι ⊕ Fin (card J + 1) × Fin (w + 1)) := ⟨.inr (0, 0)⟩
  have hct : ∀ x t, aux_sym_1771 (act x · = 1) t < 2 ^ (w + 1) := fun x t =>
    (card_le_univ _).trans_lt aux_sym_5952
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (card_eq_lem_134 (act := fun y => act fun i => y (.inl i))
      (r := fun y t k => y (.inr (t, k))) (fun j => (ha j).aux_sym_9758 _) fun t k => aux_sym_9419.aux_sym_353 _)
    (ZmodFinsetNs5.aux_iff_lem_1013 (w + 1) (a := fun y k => y (.inr (Fin.last _, k)))
      (b := fun _ => aux_sym_7789 (w + 1) n) (ci := fun _ => 1) (co := fun _ => 1) (fun k => aux_sym_9419.aux_sym_353 _)
      (fun k => aux_sym_9419.const _) (aux_sym_9419.const _) (aux_sym_9419.const _)))
    (fun x q => aux_sym_7789 (w + 1) (aux_sym_1771 (act x · = 1) q.1) q.2) fun x b => ?_) ?_
  · have hv' : ∀ t, aux_sym_8261 (aux_sym_7789 (w + 1) (aux_sym_1771 (act x · = 1) t)) = aux_sym_1771 (act x · = 1) t :=
      fun t => aux_sym_845 (hct x t)
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine (and_congr_left' ⟨fun hb => funext fun q => congrFun (aux_sym_4108 (hb q.1)) q.2,
      by rintro rfl t; exact hv' t⟩).trans (and_congr_right ?_)
    rintro rfl
    simp [hv', aux_sym_845 hn, ← le_iff_lt_or_eq]
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (card J * w)]

lemma aux_lem_27554 {ι : Type} {a b c e : (ι → F) → F} (ha : aux_sym_9419 a) (hb : aux_sym_9419 b) (hc : aux_sym_9419 c) (he : aux_sym_9419 e)
    (p : F → F → F → F → Prop) : aux_sym_5976 128 fun x => aux_sym_294 (p (a x) (b x) (c x) (e x)) := by
  exact (card_lem_110 (K := Bool × Bool) (g := fun x k => match k with
    | (false, false) => a x | (false, true) => b x | (true, false) => c x | (true, true) => e x)
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) fun y =>
      aux_sym_294 (p (y (false, false)) (y (false, true)) (y (true, false)) (y (true, true)))).mono
    (by simp) fun x => rfl
section
variable {J : Type} [Fintype J] {S : J → Prop} {v v' : J → F}
lemma aux_eq_lem_9633 (h : ∀ j, S j → v j = v' j) : aux_decl_384 S v = aux_decl_384 S v' := by
  funext i; unfold aux_decl_384; split_ifs with hi
  · exact h _ hi.choose_spec.1
  · rfl
lemma aux_sym_3300 {K : Type} (v : J → K → F) (i k) : aux_decl_384 S v i k = aux_decl_384 S (v · k) i := by
  unfold aux_decl_384; split_ifs <;> rfl
lemma aux_sym_9302 {p : Prop} : (aux_sym_294 p : F) = 1 ↔ p := by
  by_cases hp : p <;> simp [aux_sym_294, hp]
end
lemma aux_lem_10008 {α β : Type} (s : α ↪ β) (f g : α → F) :
    (∀ b, Function.extend s f 0 b = Function.extend s g 0 b) ↔ ∀ a, f a = g a := by
  simp only [← funext_iff]; exact (Function.extend_injective s.injective 0).eq_iff
lemma aux_lem_2087 {α β ι : Type} [Nonempty ι] (s : α → β) (r : α → ι) (b) :
    aux_sym_9419 fun x : ι → F => Function.extend s (fun a => x (r a)) 0 b := by
  unfold Function.extend; exact aux_sym_9419.aux_lem_459 (fun _ => aux_sym_9419.aux_sym_353 _) fun _ => aux_sym_9419.const 0

lemma aux_lem_20625 {D : Type} {Φ : (D ⊕ ι → F) → aux_sym_7418} (h : aux_sym_5976 s Φ) (d : D → F) :
    aux_sym_5976 (s + 2) fun x => Φ (Sum.elim d x) := by
  haveI : Nonempty (ι ⊕ Unit) := ⟨.inr ()⟩
  refine (card_sum_lem_7 (B := Unit) ((aux_sym_8141 (aux_sym_9419.aux_sym_353 (.inr ())) (aux_sym_9419.aux_sym_353 (.inr ())) (aux_sym_9419.aux_sym_353 (.inr ()))
    fun a _ _ => a = 0).mul (h.comp (g := fun y : ι ⊕ Unit → F => Sum.elim d fun i => y (.inl i))
      (by rintro (j | i); exacts [aux_sym_9419.const _, aux_sym_9419.aux_sym_353 _])))).mono
    (by rw [Fintype.card_unit]; omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  exact (Fintype.sum_equiv (Equiv.funUnique Unit F) _ (fun c => aux_sym_294 (c = 0) * Φ (Sum.elim d x))
    fun _ => rfl).trans (by simp)

lemma aux_le_lem_5087 (κ a : ℕ) : ∃ b₀, ∀ b ≥ b₀, (κ * b + 2) ^ a ≤ 2 ^ b := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt (2 * a) one_lt_two).eventually
      (gt_mem_nhds zero_lt_one))
  refine ⟨N + κ + 2, fun b hb => ?_⟩
  have h1 : ((b : ℝ) ^ (2 * a) / 2 ^ b) < 1 := hN b (by omega)
  rw [div_lt_one (by positivity)] at h1
  have h3 : κ * b + 2 ≤ b ^ 2 := by nlinarith [Nat.mul_le_mul_right b (show κ + 2 ≤ b by omega)]
  calc (κ * b + 2) ^ a ≤ (b ^ 2) ^ a := Nat.pow_le_pow_left h3 a
    _ = b ^ (2 * a) := by rw [← pow_mul]
    _ ≤ 2 ^ b := by exact_mod_cast h1.le

lemma aux_eq_lem_4352 {Φ Ψ : (ι → F) → aux_sym_7418} {b : (ι → F) → F} (hb : aux_sym_9419 b) (h : aux_sym_5976 s Φ) (h' : aux_sym_5976 s' Ψ) :
    aux_sym_5976 (10 * s + 10 * s') fun x => if b x = 1 then Φ x else Ψ x := by
  refine ((aux_lem_18076 _ _ _ _ hb h).mul (aux_lem_18076 _ _ _ _ (hb.map (· + 1)) h')).mono le_rfl fun x => ?_
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (b x) with e | e <;>
    simp [e, show (1 + 1 : F) ≠ 1 by decide]

lemma aux_eq_lem_10083 (c : Prop) {_ : Decidable c} (p q : Prop) :
    (if c then aux_sym_294 p else aux_sym_294 q : aux_sym_7418) = aux_sym_294 ((c → p) ∧ (¬ c → q)) := by
  by_cases hc : c <;> simp [hc]
lemma aux_lem_29348 {A : ℕ} {Φ : (ι → F) → aux_sym_7418} (h : aux_sym_2032 A Φ) (hΦ : ∀ x, AuxNs5954 (Φ x) := by h_step_20072) :
    aux_sym_5976 (8 * 2 ^ A) Φ := by
  obtain ⟨S, hS, h_step_47923⟩ := h
  refine aux_lem_18852 (s := 8 * 2 ^ Fintype.card S) (aux_lem_33111 (card_lem_110 (K := S)
    (g := fun (x : ι → F) k => x k) (fun k => aux_sym_9419.aux_sym_353 _)
    (fun y => Φ fun i => if h : i ∈ S then y ⟨i, h⟩ else 0) fun y => hΦ _)
      fun x => h_step_47923 x (fun i => if h : i ∈ S then x i else 0) fun i hi => by rw [dif_pos hi]) ?_
  exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right two_pos (by simpa using hS))
lemma sum_eq_zero_lem_33 {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → aux_sym_7418) :
    ∑ y, aux_sym_294 (∀ p, (¬ ∃ a, e a = p) → y p = 0) * H y = ∑ y, H (Function.extend e y 0) := by
  refine (Fintype.sum_of_injective (fun y => Function.extend e y 0) (fun y z h => ?_) _ _
    (fun y hy => ?_) fun y => ?_).symm
  · ext a; simpa [e.injective.extend_apply] using congrFun h (e a)
  · by_contra aux_sym_8036
    refine hy ⟨fun a => y (e a), funext fun p => ?_⟩
    by_cases hp : ∃ a, e a = p
    · obtain ⟨a, rfl⟩ := hp; exact e.injective.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hp).trans (aux_lem_23864 (left_ne_zero_of_mul aux_sym_8036) p hp).symm
  · have hz : ∀ p, (¬ ∃ a, e a = p) → Function.extend e y 0 p = 0 :=
      fun p hp => Function.extend_apply' _ _ _ hp
    rw [aux_eq_lem_2840 hz, one_mul]

def wt {J : Type} [Fintype J] (a : J → F) : ℕ := #{j | a j = 1}
def aux_sym_6360 (w : ℕ) : ℕ := (Nat.log 2 w + 1) ^ 3
lemma aux_sym_10983 {J J' : Type} [Fintype J] [Fintype J'] (f : (J ⊕ J' → F) → aux_sym_7418) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := by
  exact sum_eq_lem_922 f
lemma aux_sym_5877 (a : F) : a = 0 ∨ a = 1 := by
  revert a; decide

end
end aux_sym_4249.AuxNs385
