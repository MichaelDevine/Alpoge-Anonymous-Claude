module

public import Proofs.Topology.TendstoNhdsFilterLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6390
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : AuxNs5882 P B G)

theorem aux_lem_8135 {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hq' : q <;> simp [h, hq']

theorem aux_eq_lem_2156 {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r} (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> by_cases hq' : q <;> simp [h, hp', hq']

theorem aux_eq_lem_4063 {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hq' : q <;> simp [h, hq']

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
theorem aux_sym_7606.of_prod_lem_2 [Fintype V'] {S : AuxStruct302 B Z' W' V' X'} {T : AuxStruct302 B Z W V X} {y' : V' → P} {y : V → P}
    (e : Z' ≃ Z) (κ : W' → W) (a : ∀ v, X' v → ℚ) {g : (∀ v, X' v) → ∀ v, X v} (hg : AuxNs1591 y' y g)
    (h : ∀ z w x, S z w x = (∏ v, a v (x v)) * T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : aux_sym_7606 S y' T y := by
  classical
  refine aux_sym_7606.of_prod_lem_4 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) ((Loc.aux_decl_100 univ (L := fun v x _ => a v (x v))
    fun v _ => AuxNs3781.aux_decl_367 (p := y' v) fun x x' _ _ h _ => by rw [h v rfl]).mul (Loc.subst hg)) fun z w x => ?_
  rw [h, aux_eq_lem_2857]; simp

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
theorem aux_sym_7606.aux_lem_24 [Nonempty Z'] {S : AuxStruct302 B Z' W' V' X'} {T : AuxStruct302 B Z W V X} {y' : V' → P} {y : V → P}
    (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K} (hK : Loc y' y K)
    (h : ∀ z w x, S z w x = if ∀ b, z b ∈ D b then aux_decl_539 K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    aux_sym_7606 S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b z _ => if z ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← aux_eq_lem_1894]
  funext z w x
  simp only [h, sumProdDef_11, aux_decl_667, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  rw [sum_eq_single (fun b => j b (z b)) (fun z' _ hz => ?_) (by simp)]
  · by_cases hD : ∀ b, z b ∈ D b
    · rw [ite_eq_left hD, ite_eq_left fun b => (hj b).leftInvOn_invFunOn (hD b),
        ite_eq_left fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    · rw [ite_eq_right hD]
      split_ifs with h1 h2
      · exact absurd (fun b => h1 b ▸ Function.invFunOn_mem (h2 b)) hD
      · simp
      · rfl
  · split_ifs with h1 h2
    · exact absurd (funext fun b => by rw [← h1 b, Function.invFunOn_eq (h2 b)]) hz
    · simp
    · rfl

def aux_sym_5829 (node : A → B) (aux_sym_8984 : B → Finset M) : AuxStruct302 B M Unit A fun _ => M := fun z _ x => open Classical in
  if (∀ b, z b ∈ aux_sym_8984 b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem ne_zero_of_finset_lem_20 (node : A → B) {aux_sym_8984 : B → Finset M} (h : ∀ b, (aux_sym_8984 b).Nonempty) : aux_sym_5829 node aux_sym_8984 ≠ 0 := by
  choose z hz using h
  exact aux_iff_lem_484.2 ⟨z, default, fun a => z (node a), by simp [aux_sym_5829, hz]⟩

theorem of_finset_lem_144 (T : AuxStruct302 B Z W V X) (node : A → B) (aux_sym_8984 : B → Finset M) (y : V ⊕ A → P) :
    aux_sym_7606 (T.finsetDef_10 node aux_sym_8984) y (auxDef_9584 T (aux_sym_5829 node aux_sym_8984)) y :=
  aux_sym_7606.aux_sym_724 (.refl _) (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => aux_eq_lem_4063 Iff.rfl

theorem of_finset_lem_98 (T : AuxStruct302 B Z W V X) (node : A → B) (aux_sym_8984 : B → Finset M) (y : V ⊕ A → P) :
    aux_sym_7606 (auxDef_9584 T (aux_sym_5829 node aux_sym_8984)) y (T.finsetDef_10 node aux_sym_8984) y :=
  aux_sym_7606.aux_sym_724 (.refl _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (aux_eq_lem_4063 Iff.rfl).symm

theorem of_finset_card_lem_9 {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {aux_sym_8984 : B → Finset M} {h_step_20529 : B → Finset M'} (h : ∀ b, (aux_sym_8984 b).card ≤ (h_step_20529 b).card) :
    aux_sym_7606 (aux_sym_5829 node aux_sym_8984) pos (aux_sym_5829 node h_step_20529) pos := by
  classical
  choose j hm hj using fun b => (aux_sym_8984 b).finite_toSet.exists_injOn_of_encard_le (t := (h_step_20529 b : Set M'))
    (by simpa using h b)
  refine aux_sym_7606.aux_lem_24 j (fun b => aux_sym_8984 b) hj id ((Loc.aux_decl_100 univ
    (L := fun a (x : A → M) (_ : A → M') => if x a ∈ aux_sym_8984 (node a) then (1 : ℚ) else 0) fun a _ =>
    AuxNs3781.aux_decl_367 (p := pos a) fun x x' _ _ h _ => by simp only [h a rfl]).mul
    (Loc.subst (AuxNs1591.aux_lem_51 (h := id) (fun _ => rfl) fun a => j (node a)))) fun z w x => ?_
  rw [aux_eq_lem_2857]
  simp only [aux_sym_5829, prod_ite_zero, prod_const_one, mem_univ, forall_const, mem_coe, id]
  by_cases hz : ∀ b, z b ∈ aux_sym_8984 b
  · have hz' : ∀ b, j b (z b) ∈ h_step_20529 b := fun b => hm b (hz b)
    simp only [hz, hz', implies_true, true_and, ite_true, ite_zero_mul_ite_zero, mul_one]
    refine aux_lem_8135 ⟨fun H => ⟨fun a => H a ▸ hz _, fun a => by rw [H a]⟩, fun H a => ?_⟩
    exact hj _ (H.1 a) (hz _) (H.2 a)
  · simp [hz]

theorem of_finset_lem_117 {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (aux_sym_8984 : B → Finset M)
    (h_step_20529 : B → Finset M') :
    aux_sym_7606 (aux_sym_5829 node fun b => aux_sym_8984 b ×ˢ h_step_20529 b) pos ((aux_sym_5829 node aux_sym_8984).aux_sym_6806 (aux_sym_5829 node h_step_20529)) pos ∧
      aux_sym_7606 ((aux_sym_5829 node aux_sym_8984).aux_sym_6806 (aux_sym_5829 node h_step_20529)) pos (aux_sym_5829 node fun b => aux_sym_8984 b ×ˢ h_step_20529 b) pos := by
  have key : ∀ z w w' x, (aux_sym_5829 node fun b => aux_sym_8984 b ×ˢ h_step_20529 b) z w x = (aux_sym_5829 node aux_sym_8984).aux_sym_6806 (aux_sym_5829 node h_step_20529) z w' x := by
    intro z w w' x
    refine aux_eq_lem_2156 ?_
    simp only [mem_product, Prod.ext_iff, forall_and]
    tauto
  exact ⟨aux_sym_7606.aux_sym_724 (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => key ..,
    aux_sym_7606.aux_sym_724 (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (key ..).symm⟩

def finsetDef_301 (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem aux_iff_lem_552 {b : B} {z : B → Bool} : (∀ b', z b' ∈ finsetDef_301 b b') ↔ ∀ b', b' ≠ b → z b' = false :=
  forall_congr' fun b' => by by_cases h : b' = b <;> simp [finsetDef_301, h]

theorem aux_eq_lem_15665 (node : A → B) (pos : A → P) (b : B) :
    aux_sym_7606 (AuxStruct302.auxDef_13948 b {a // node a = b}) (fun a => pos a) (aux_sym_5829 node (finsetDef_301 b)) pos := by
  refine aux_sym_7606.aux_sym_724 (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' H => ?_) fun z _ x => ?_
  · by_cases h : node a = b
    · simp only [h, dite_true]; exact H ⟨a, h⟩ rfl
    · simp only [h, dite_false]
  · simp only [AuxStruct302.auxDef_13948, aux_sym_5829, aux_iff_lem_552, Equiv.refl_apply]
    refine aux_lem_8135 (and_congr_right fun hz => ⟨fun H a => ?_, fun H a => ?_⟩)
    · by_cases h : node a = b
      · simp only [h, dite_true]; exact H ⟨a, h⟩
      · simp only [h, dite_false]; exact (hz _ h).symm
    · simpa only [a.2, dite_true] using H a

theorem aux_eq_lem_15577 (node : A → B) (pos : A → P) (b : B) :
    aux_sym_7606 (aux_sym_5829 node (finsetDef_301 b)) pos (AuxStruct302.auxDef_13948 b {a // node a = b}) fun a => pos a := by
  classical
  refine aux_sym_7606.of_prod_lem_2 (.refl _) id (fun a x => if node a ≠ b → x = false then 1 else 0)
    (AuxNs1591.aux_lem_51 (h := Subtype.val) (fun _ => rfl) fun _ => id) fun z _ x => ?_
  simp only [AuxStruct302.auxDef_13948, aux_sym_5829, aux_iff_lem_552, Equiv.refl_apply, prod_ite_zero, prod_const_one, mem_univ,
    forall_const, id]
  refine aux_eq_lem_2156 ?_
  refine ⟨fun ⟨hz, H⟩ => ⟨fun a h => (H a).trans (hz _ h), hz, fun a => (H a).trans (by rw [a.2])⟩,
    fun ⟨H, hz, H'⟩ => ⟨hz, fun a => ?_⟩⟩
  by_cases h : node a = b
  · rw [h]; exact H' ⟨a, h⟩
  · rw [H a h, hz _ h]

theorem aux_le_lem_6857 {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra hab
  have hp : 0 < a - b := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ hp] at hn
  linarith [h n]

theorem log_eq_lem_48 (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) : μ k = μ 2 / Real.log 2 * Real.log k := by
  have one : μ 1 = 0 := by have := mul 1 1 one_pos one_pos; rw [mul_one] at this; linarith
  have aux_sym_9569 : ∀ a n : ℕ, 0 < a → μ (a ^ n) = n * μ a := fun a n ha => by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ, mul _ _ (by positivity) ha, ih]; push_cast; ring
  have aux_sym_1247 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 ≤ μ 2 / Real.log 2 := div_nonneg (one ▸ mono 1 2 one_pos one_le_two) aux_sym_1247.le
  have e2 : μ 2 = μ 2 / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ aux_sym_1247.ne').symm
  set c := μ 2 / Real.log 2
  have key : ∀ n : ℕ, ∃ j : ℕ, j * μ 2 ≤ n * μ k ∧ n * μ k ≤ (j + 1) * μ 2 ∧
      j * Real.log 2 ≤ n * Real.log k ∧ n * Real.log k ≤ (j + 1) * Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hk n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    set j := Nat.log 2 (k ^ n)
    have a1 := mono _ _ (by positivity) h1
    have a2 := mono _ _ (by positivity) h2
    have aux_sym_8407 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h1)
    have aux_sym_6691 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h2)
    rw [aux_sym_9569 _ _ two_pos, aux_sym_9569 _ _ hk] at a1 a2
    push_cast at a2 aux_sym_8407 aux_sym_6691
    rw [Real.log_pow, Real.log_pow] at aux_sym_8407 aux_sym_6691
    push_cast at aux_sym_6691
    exact ⟨j, a1, a2, aux_sym_8407, aux_sym_6691⟩
  refine le_antisymm (aux_le_lem_6857 (C := μ 2) fun n => ?_) (aux_le_lem_6857 (C := μ 2) fun n => ?_)
  · obtain ⟨j, -, a2, aux_sym_8407, -⟩ := key n
    have := mul_le_mul_of_nonneg_left aux_sym_8407 hc
    rw [e2] at a2 ⊢; linarith
  · obtain ⟨j, a1, -, -, aux_sym_6691⟩ := key n
    have := mul_le_mul_of_nonneg_left aux_sym_6691 hc
    rw [e2] at a1 ⊢; linarith

def finsetDef_334 (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _) : m b ≤ univ.sup m + 1))

theorem card_eq_lem_32 (m : B → ℕ) (b : B) : (finsetDef_334 m b).card = m b := by simp [finsetDef_334]

theorem eq_of_finset_card_lem_2 {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {aux_sym_8984 : B → Finset M} {h_step_20529 : B → Finset M'} (h : ∀ b, (aux_sym_8984 b).card = (h_step_20529 b).card) :
    ψ.val (aux_sym_5829 node aux_sym_8984) pos = ψ.val (aux_sym_5829 node h_step_20529) pos :=
  aux_lem_24248 ψ (of_finset_card_lem_9 node pos fun b => (h b).le) (of_finset_card_lem_9 node pos fun b => (h b).ge)

theorem log_card_eq_of_finset_lem_2 (node : A → B) (pos : A → P) {aux_sym_8984 : B → Finset M} (hM : ∀ b, (aux_sym_8984 b).Nonempty) :
    ψ.val (aux_sym_5829 node aux_sym_8984) pos = ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (aux_sym_8984 b).card := by
  rcases isEmpty_or_nonempty B with _ | ⟨⟨b₀⟩⟩
  · rw [sum_of_isEmpty]
    refine le_antisymm ((aux_le_lem_8051 ψ ?_).trans (aux_eq_zero_lem_2148 ψ 1 Empty.elim).le) (aux_sym_189 ..)
    refine aux_sym_7606.of_prod_lem_4 (fun b => isEmptyElim b) (fun _ _ => id) (fun _ _ _ => 1) Loc.aux_sym_62 fun z w x => ?_
    have : IsEmpty A := node.isEmpty
    simp [aux_sym_5829, aux_decl_539, aux_sym_5205, AuxStruct302.auxDef_12120]
  have : Nonempty M := ⟨(hM b₀).choose⟩
  let lam : (B → ℕ) → ℝ := fun m => ψ.val (aux_sym_5829 node (finsetDef_334 m)) pos
  have ne : ∀ {m : B → ℕ}, (∀ b, 0 < m b) → aux_sym_5829 node (finsetDef_334 m) ≠ 0 := fun h =>
    ne_zero_of_finset_lem_20 node fun b => card_pos.1 (by rw [card_eq_lem_32]; exact h b)
  have mul : ∀ m m' : B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) → lam (m * m') = lam m + lam m' := fun m m' h h' => by
    rw [← ψ.mul pos (ne h) (ne h'), ← aux_lem_24248 ψ (of_finset_lem_117 ..).1 (of_finset_lem_117 ..).2]
    exact eq_of_finset_card_lem_2 ψ node pos fun b => by simp [card_eq_lem_32]
  have mono : ∀ m m' : B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    aux_le_lem_8051 ψ (of_finset_card_lem_9 node pos fun b => by simpa only [card_eq_lem_32] using h b)
  have pos1 : ∀ (b : B) (k : ℕ), 0 < k → ∀ b', 0 < Pi.mulSingle (M := fun _ => ℕ) b k b' := fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs; exacts [hk, one_pos]
  have single : ∀ b k, 0 < k → lam (Pi.mulSingle b k) =
      ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := fun b k hk => by
    have := log_eq_lem_48 (fun k => lam (Pi.mulSingle b k))
      (fun a a' ha ha' => by rw [Pi.mulSingle_mul]; exact mul _ _ (pos1 b a ha) (pos1 b a' ha'))
      (fun a a' _ h => mono _ _ (Pi.mulSingle_le_mulSingle.2 h)) hk
    rw [this, AuxNs5882.I, aux_lem_24248 ψ (aux_eq_lem_15665 node pos b) (aux_eq_lem_15577 node pos b)]
    congr 2
    refine eq_of_finset_card_lem_2 ψ node pos fun b' => ?_
    rw [card_eq_lem_32, Pi.mulSingle_apply, finsetDef_301]
    split_ifs <;> simp
  have all : ∀ (m : B → ℕ), (∀ b, 0 < m b) → ∀ s : Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) = ∑ b ∈ s, lam (Pi.mulSingle b (m b)) := fun m hm s => by
    induction s using Finset.induction_on with
    | empty =>
      have := mul 1 1 (fun _ => one_pos) fun _ => one_pos
      rw [mul_one] at this
      rw [prod_empty, sum_empty]; linarith
    | insert b s hb ih =>
      rw [prod_insert hb, sum_insert hb, mul _ _ (pos1 b _ (hm b)), ih]
      intro b'
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => pos1 i _ (hm i) b'
  have := all (fun b => (aux_sym_8984 b).card) (fun b => card_pos.2 (hM b)) univ
  rw [Finset.univ_prod_mulSingle] at this
  rw [eq_of_finset_card_lem_2 ψ node pos fun b => (card_eq_lem_32 (fun b => (aux_sym_8984 b).card) b).symm]
  exact this.trans (sum_congr rfl fun b _ => single b _ (card_pos.2 (hM b)))

theorem log_card_eq_of_finset_lem_5 {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (aux_sym_8984 : B → Finset M) (hM : ∀ b, (aux_sym_8984 b).Nonempty) :
    ψ.val (T.finsetDef_10 node aux_sym_8984) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (aux_sym_8984 b).card := by
  rw [aux_lem_24248 ψ (of_finset_lem_144 ..) (of_finset_lem_98 ..), aux_eq_lem_10557 ψ h0 (ne_zero_of_finset_lem_20 node hM), log_card_eq_of_finset_lem_2 ψ node pos hM]

theorem aux_le_lem_548 (b : B) (pos : A → P) : 0 ≤ ψ.I b pos := div_nonneg (aux_sym_189 ..) (Real.log_pos one_lt_two).le

theorem aux_le_lem_9922 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (aux_le_lem_8051 ψ ?_) (Real.log_pos one_lt_two).le
  refine aux_sym_7606.of_prod_lem_4 (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (Loc.aux_decl_100 univ
    (L := fun a (x' : A' → Bool) (x : A → Bool) => if x' a = x (f a) then (1 : ℚ) else 0) fun a _ =>
    AuxNs3781.aux_decl_367 (p := pos (f a)) fun x x' _ _ h h' => by simp only [h a rfl, h' (f a) rfl]) fun z w x => ?_
  simp only [aux_decl_539, prod_const_one, one_mul, Equiv.refl_apply]
  rw [sum_eq_single (fun _ => z b) (fun x' _ hx => ?_) (by simp)]
  · simp only [AuxStruct302.auxDef_13948, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one,
      implies_true, and_true]
    exact aux_lem_8135 and_comm
  · rw [AuxStruct302.auxDef_13948, ite_eq_right fun h => hx (funext h.2), mul_zero]

theorem aux_eq_lem_6918 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) {f : A' → A}
    (hf : Function.Surjective f) : ψ.I b (pos ∘ f) = ψ.I b pos := by
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  refine le_antisymm (aux_le_lem_9922 ψ b pos f) ?_
  have := aux_le_lem_9922 ψ b (pos ∘ f) g
  rwa [Function.comp_assoc, hg.comp_eq_id, Function.comp_id] at this

theorem aux_le_lem_6114 {F : AuxStruct18 P} (hF : ψ.AuxNs652 F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos := by
  rcases isEmpty_or_nonempty A with _ | ⟨⟨a₀⟩⟩
  · rw [AuxStruct18.g, F.aux_sym_10984 _ _ fun u => isEmptyElim u, zero_div]
    exact aux_le_lem_548 ..
  refine div_le_div_of_nonneg_right ((hF _ pos).symm.trans_le ?_) (Real.log_pos one_lt_two).le
  have : finset_aux (A := Bool) (univ : Finset A) = (AuxStruct302.auxDef_13948 b A).aux_decl_17 (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [AuxStruct302.aux_decl_17, prod_const_one, one_mul]
    rw [sum_eq_single (Pi.single b (x a₀)) (fun z _ hz => ?_) (by simp)]
    · simp only [finset_aux, AuxStruct302.auxDef_13948, mem_univ, forall_const, Pi.single_eq_same]
      exact aux_lem_8135 ⟨fun h => ⟨fun b' hb => Pi.single_eq_of_ne hb _, fun a => h a a₀⟩,
        fun h u v => (h.2 u).trans (h.2 v).symm⟩
    · refine ite_eq_right fun h => hz (funext fun b' => ?_)
      by_cases hb : b' = b
      · rw [hb, Pi.single_eq_same, h.2 a₀]
      · rw [Pi.single_eq_of_ne hb, h.1 b' hb]; rfl
  rw [this]
  exact aux_le_lem_2032 ..

end aux_sym_4249.AuxNs65.AuxNs6390
