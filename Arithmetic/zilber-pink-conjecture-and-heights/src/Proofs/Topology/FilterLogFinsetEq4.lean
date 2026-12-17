module

public import Proofs.Topology.TendstoNhdsFilterLe18

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6390
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : AuxNs5882 P B G)

theorem aux_lem_8135 {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q)
    {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hp' : p <;> simp_all

theorem aux_eq_lem_2156 {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r}
    (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> by_cases hq' : q <;> simp_all

theorem aux_eq_lem_4063 {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> simp_all

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
theorem aux_sym_7606.of_prod_lem_2 [Fintype V'] {S : AuxStruct302 B Z' W' V' X'} {T : AuxStruct302 B Z W V X} {y' : V' → P}
    {y : V → P}
    (e : Z' ≃ Z) (κ : W' → W) (a : ∀ v, X' v → ℚ) {g : (∀ v, X' v) → ∀ v, X v} (hg : AuxNs1591 y' y g)
    (h : ∀ z w x, S z w x = (∏ v, a v (x v)) * T (fun b => e (z b)) (fun b => κ (w b)) (g x)) :
    aux_sym_7606 S y' T y := by
  classical
  refine aux_sym_7606.of_prod_lem_4 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1)
    ((Loc.aux_decl_100 (L := fun v (x' : ∀ v, X' v) (_ : ∀ v, X v) => a v (x' v)) univ fun v _ =>
      AuxNs3781.aux_decl_367 (p := y' v) fun _ _ _ _ h1 _ => by simp only [h1 v rfl]).mul (Loc.subst hg))
    fun z w x => ?_
  rw [aux_eq_lem_2857, h]
  simp

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
theorem aux_sym_7606.aux_lem_24 [Nonempty Z'] {S : AuxStruct302 B Z' W' V' X'} {T : AuxStruct302 B Z W V X} {y' : V' → P}
    {y : V → P} (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K}
    (hK : Loc y' y K) (h : ∀ z w x, S z w x =
      if ∀ b, z b ∈ D b then aux_decl_539 K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    aux_sym_7606 S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b u _ => if u ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← aux_eq_lem_1894]
  funext z' w' x
  simp only [sumProdDef_11, aux_decl_667, Fintype.prod_ite_zero, prod_const_one, h]
  split_ifs with hD
  · rw [Fintype.sum_eq_single (fun b => j b (z' b)),
      if_pos fun b => (hj b).leftInvOn_invFunOn (hD b),
      if_pos fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    intro z hz
    refine ite_eq_right_iff.2 fun hf => ?_
    rw [if_neg fun hi => hz (funext fun b => by rw [← hf b, Function.invFunOn_eq (hi b)]), zero_mul]
  · refine (Fintype.sum_eq_zero _ fun z => ite_eq_right_iff.2 fun hf => ?_).symm
    rw [if_neg fun hi => hD fun b => hf b ▸ Function.invFunOn_mem (hi b), zero_mul]

def aux_sym_5829 (node : A → B) (aux_sym_8984 : B → Finset M) : AuxStruct302 B M Unit A fun _ => M :=
  fun z _ x => open Classical in
  if (∀ b, z b ∈ aux_sym_8984 b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem ne_zero_of_finset_lem_20 (node : A → B) {aux_sym_8984 : B → Finset M} (h : ∀ b, (aux_sym_8984 b).Nonempty) :
    aux_sym_5829 node aux_sym_8984 ≠ 0 := by
  choose m hm using h
  intro h0
  have := congrFun (congrFun (congrFun h0 m) fun _ => ()) fun a => m (node a)
  simp [aux_sym_5829, hm] at this

theorem of_finset_lem_144 (T : AuxStruct302 B Z W V X) (node : A → B) (aux_sym_8984 : B → Finset M) (y : V ⊕ A → P) :
    aux_sym_7606 (T.finsetDef_10 node aux_sym_8984) y (auxDef_9584 T (aux_sym_5829 node aux_sym_8984)) y := by
  exact aux_sym_7606.aux_sym_724 (.refl _) (fun w => (w, ())) (g := id) (fun _ _ _ h => h _ rfl) fun _ _ _ =>
    aux_eq_lem_4063 Iff.rfl

theorem of_finset_lem_98 (T : AuxStruct302 B Z W V X) (node : A → B) (aux_sym_8984 : B → Finset M) (y : V ⊕ A → P) :
    aux_sym_7606 (auxDef_9584 T (aux_sym_5829 node aux_sym_8984)) y (T.finsetDef_10 node aux_sym_8984) y := by
  exact aux_sym_7606.aux_sym_724 (.refl _) Prod.fst (g := id) (fun _ _ _ h => h _ rfl) fun _ _ _ =>
    (aux_eq_lem_4063 Iff.rfl).symm

theorem of_finset_card_lem_9 {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B)
    (pos : A → P)
    {aux_sym_8984 : B → Finset M} {h_step_20529 : B → Finset M'} (h : ∀ b, (aux_sym_8984 b).card ≤ (h_step_20529 b).card) :
    aux_sym_7606 (aux_sym_5829 node aux_sym_8984) pos (aux_sym_5829 node h_step_20529) pos := by
  classical
  choose j hjm hji using fun b => (aux_sym_8984 b).finite_toSet.exists_injOn_of_encard_le
    (t := (h_step_20529 b : Set M')) (by simpa using h b)
  refine aux_sym_7606.aux_lem_24 j (aux_sym_8984 ·) hji id
    ((Loc.aux_decl_100 (L := fun a (x' : A → M) (_ : A → M') => if x' a ∈ aux_sym_8984 (node a) then (1 : ℚ) else 0)
      univ fun a _ => AuxNs3781.aux_decl_367 (p := pos a) fun _ _ _ _ h1 _ =>
        congrArg (fun t => if t ∈ aux_sym_8984 (node a) then (1 : ℚ) else 0) (h1 a rfl)).mul
      (Loc.subst (g := fun (x : A → M) a => j (node a) (x a)) fun v _ _ h => by
        simp only [h v rfl])) fun z w x => ?_
  rw [aux_eq_lem_2857]
  simp only [aux_sym_5829, Fintype.prod_ite_zero, prod_const_one, Finset.mem_coe]
  by_cases hz : ∀ b, z b ∈ aux_sym_8984 b
  · rw [if_pos hz]
    exact aux_eq_lem_2156 ⟨fun ⟨_, hx⟩ => ⟨fun a => hx a ▸ hz _, fun b => hjm b (hz b),
      fun a => by rw [hx a]⟩, fun ⟨hx, _, he⟩ => ⟨hz, fun a => hji _ (hx a) (hz _) (he a)⟩⟩
  · rw [if_neg hz, if_neg fun h => hz h.1]

theorem of_finset_lem_117 {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (aux_sym_8984 : B → Finset M)
    (h_step_20529 : B → Finset M') :
    aux_sym_7606 (aux_sym_5829 node fun b => aux_sym_8984 b ×ˢ h_step_20529 b) pos ((aux_sym_5829 node aux_sym_8984).aux_sym_6806 (aux_sym_5829 node h_step_20529)) pos ∧
      aux_sym_7606 ((aux_sym_5829 node aux_sym_8984).aux_sym_6806 (aux_sym_5829 node h_step_20529)) pos (aux_sym_5829 node fun b => aux_sym_8984 b ×ˢ h_step_20529 b) pos := by
  have h : ∀ z w x, aux_sym_5829 node (fun b => aux_sym_8984 b ×ˢ h_step_20529 b) z w x =
      (aux_sym_5829 node aux_sym_8984).aux_sym_6806 (aux_sym_5829 node h_step_20529) z (fun _ => ((), ())) x := by
    intro z w x
    simp only [AuxStruct302.aux_sym_6806, aux_sym_4249.aux_sym_6806, aux_sym_5829]
    exact aux_eq_lem_2156 (by simp only [mem_product, Prod.ext_iff, forall_and]; tauto)
  exact ⟨aux_sym_7606.aux_sym_724 (.refl _) (fun _ => ((), ())) (g := id) (fun _ _ _ h => h _ rfl) h,
    aux_sym_7606.aux_sym_724 (.refl _) (fun _ => ()) (g := id) (fun _ _ _ h => h _ rfl) fun z _ x =>
      (h z _ x).symm⟩

def finsetDef_301 (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem aux_iff_lem_552 {b : B} {z : B → Bool} :
    (∀ b', z b' ∈ finsetDef_301 b b') ↔ ∀ b', b' ≠ b → z b' = false := by
  exact forall_congr' fun b' => by by_cases h : b' = b <;> simp [finsetDef_301, h]

theorem aux_eq_lem_15665 (node : A → B) (pos : A → P) (b : B) :
    aux_sym_7606 (AuxStruct302.auxDef_13948 b {a // node a = b}) (fun a => pos a) (aux_sym_5829 node (finsetDef_301 b)) pos := by
  classical
  refine aux_sym_7606.aux_sym_724 (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' hx => by
      show dite _ _ _ = dite _ _ _
      split
      exacts [hx _ rfl, rfl]) fun z w x => ?_
  simp only [AuxStruct302.auxDef_13948, aux_sym_5829, Equiv.refl_apply, id, aux_iff_lem_552]
  refine aux_lem_8135 ⟨fun ⟨h1, h2⟩ => ⟨h1, fun a => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun a => ?_⟩⟩
  · by_cases ha : node a = b
    · rw [dif_pos ha, h2, ha]
    · rw [dif_neg ha, h1 _ ha]
  · have := h2 a.1
    rwa [dif_pos a.2, a.2] at this

theorem aux_eq_lem_15577 (node : A → B) (pos : A → P) (b : B) :
    aux_sym_7606 (aux_sym_5829 node (finsetDef_301 b)) pos (AuxStruct302.auxDef_13948 b {a // node a = b}) fun a => pos a := by
  classical
  refine aux_sym_7606.of_prod_lem_2 (.refl _) id (fun a t => if node a ≠ b → t = false then 1 else 0)
    (g := fun x a => x a.1) (fun v _ _ h => h v.1 rfl) fun z w x => ?_
  simp only [aux_sym_5829, AuxStruct302.auxDef_13948, Fintype.prod_ite_zero, prod_const_one, Equiv.refl_apply, id,
    aux_iff_lem_552]
  refine aux_eq_lem_2156 ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => (h2 a).trans (h1 _ ha), h1,
    fun a => (h2 a).trans (by rw [a.2])⟩, fun ⟨h0, h1, h2⟩ => ⟨h1, fun a => ?_⟩⟩
  by_cases ha : node a = b
  · exact (h2 ⟨a, ha⟩).trans (by rw [ha])
  · exact (h0 a ha).trans (h1 _ ha).symm

theorem aux_le_lem_6857 {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra hab
  push_neg at hab
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ (sub_pos.2 hab)] at hn
  linarith [h n]

theorem log_eq_lem_48 (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) :
    μ k = μ 2 / Real.log 2 * Real.log k := by
  have h1 : μ 1 = 0 := by simpa using mul 1 1 one_pos one_pos
  have hp : ∀ a n : ℕ, 0 < a → μ (a ^ n) = n * μ a := fun a n ha => by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, mul _ _ (pow_pos ha n) ha, ih]; push_cast; ring
  have hl := Real.log_pos one_lt_two
  have h2 : 0 ≤ μ 2 := by linarith [mono 1 2 one_pos one_le_two]
  rw [div_mul_eq_mul_div, eq_div_iff hl.ne']
  refine le_antisymm (aux_le_lem_6857 (C := μ 2 * Real.log 2) fun n => ?_)
    (aux_le_lem_6857 (C := μ 2 * Real.log 2) fun n => ?_)
  all_goals
    have aux_sym_11025 := pow_pos hk n
    have hlo := Nat.pow_log_le_self 2 aux_sym_11025.ne'
    have hhi := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    have a1 := mono _ _ (pow_pos two_pos _) hlo
    have a2 := mono _ _ aux_sym_11025 hhi
    have aux_sym_8407 := Real.log_le_log (by positivity) ((Nat.cast_le (α := ℝ)).2 hlo)
    have aux_sym_6691 := Real.log_le_log (by exact_mod_cast aux_sym_11025) ((Nat.cast_le (α := ℝ)).2 hhi)
    simp only [hp _ _ hk, hp _ _ two_pos, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_succ]
      at a1 a2 aux_sym_8407 aux_sym_6691
    nlinarith [mul_le_mul_of_nonneg_right a1 hl.le, mul_le_mul_of_nonneg_right a2 hl.le,
      mul_le_mul_of_nonneg_left aux_sym_8407 h2, mul_le_mul_of_nonneg_left aux_sym_6691 h2]

def finsetDef_334 (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _) : m b ≤ univ.sup m + 1))

theorem card_eq_lem_32 (m : B → ℕ) (b : B) : (finsetDef_334 m b).card = m b := by
  simp [finsetDef_334]

theorem eq_of_finset_card_lem_2 {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B)
    (pos : A → P)
    {aux_sym_8984 : B → Finset M} {h_step_20529 : B → Finset M'} (h : ∀ b, (aux_sym_8984 b).card = (h_step_20529 b).card) :
    ψ.val (aux_sym_5829 node aux_sym_8984) pos = ψ.val (aux_sym_5829 node h_step_20529) pos := by
  exact aux_lem_24248 ψ (of_finset_card_lem_9 node pos fun b => (h b).le) (of_finset_card_lem_9 node pos fun b => (h b).ge)

theorem log_card_eq_of_finset_lem_2 (node : A → B) (pos : A → P) {aux_sym_8984 : B → Finset M} (hM : ∀ b, (aux_sym_8984 b).Nonempty) :
    ψ.val (aux_sym_5829 node aux_sym_8984) pos =
      ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (aux_sym_8984 b).card := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · have : IsEmpty A := ⟨fun a => isEmptyElim (node a)⟩
    rw [show aux_sym_5829 node aux_sym_8984 = aux_sym_201 default 1 by ext; simp [aux_sym_5829, aux_sym_201]; exact Subsingleton.elim _ _,
      Finset.univ_eq_empty, Finset.sum_empty]
    exact le_antisymm ((aux_le_lem_8051 ψ (aux_lem_17520 _ 1 pos Empty.elim)).trans_eq (aux_eq_zero_lem_2148 ψ 1 _))
      (aux_sym_189 ψ _ _)
  haveI : Nonempty M := ⟨(hM b₀).choose⟩
  set lam : (B → ℕ) → ℝ := fun m => ψ.val (aux_sym_5829 node (finsetDef_334 m)) pos
  have h_step_54194 : ∀ {M' : Type} [Fintype M'] [Nonempty M'] (h_step_20529 : B → Finset M'),
      ψ.val (aux_sym_5829 node h_step_20529) pos = lam fun b => (h_step_20529 b).card := fun h_step_20529 =>
    eq_of_finset_card_lem_2 ψ node pos fun b => (card_eq_lem_32 (fun b => (h_step_20529 b).card) b).symm
  have hmono : ∀ m m' : B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    aux_le_lem_8051 ψ (of_finset_card_lem_9 node pos fun b => by rw [card_eq_lem_32, card_eq_lem_32]; exact h b)
  have aux_sym_8036 : ∀ m : B → ℕ, (∀ b, 0 < m b) → aux_sym_5829 node (finsetDef_334 m) ≠ 0 := fun m hm =>
    ne_zero_of_finset_lem_20 node fun b => card_pos.1 (by rw [card_eq_lem_32]; exact hm b)
  have aux_sym_1264 : ∀ m m' : B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) →
      lam (m * m') = lam m + lam m' := by
    intro m m' hm hm'
    have e1 : ψ.val (aux_sym_5829 node fun b => finsetDef_334 m b ×ˢ finsetDef_334 m' b) pos = lam (m * m') := by
      rw [h_step_54194 (fun b => finsetDef_334 m b ×ˢ finsetDef_334 m' b)]
      congr 1; funext b; simp [card_product, card_eq_lem_32]
    rw [← e1, aux_lem_24248 ψ (of_finset_lem_117 node pos _ _).1 (of_finset_lem_117 node pos _ _).2,
      ψ.mul pos (aux_sym_8036 m hm) (aux_sym_8036 m' hm')]
  have h1 : lam 1 = 0 := by simpa using aux_sym_1264 1 1 (fun _ => one_pos) fun _ => one_pos
  have hms : ∀ (b : B) (k : ℕ), 0 < k → ∀ b', 0 < (Pi.mulSingle b k : B → ℕ) b' :=
    fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs
    exacts [hk, one_pos]
  have h_step_13455 : ∀ b (k : ℕ), 0 < k →
      lam (Pi.mulSingle b k) = ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := by
    intro b k hk
    have e : lam (Pi.mulSingle b 2) = ψ.val (aux_sym_5829 node (finsetDef_301 b)) pos := by
      rw [h_step_54194 (finsetDef_301 b)]
      congr 1; funext b'; by_cases h : b' = b <;> simp [finsetDef_301, h, Pi.mulSingle_apply]
    rw [log_eq_lem_48 (fun k => lam (Pi.mulSingle b k)) (fun a a' ha ha' => by
        rw [← aux_sym_1264 _ _ (hms b a ha) (hms b a' ha'), Pi.mulSingle_mul])
      (fun a a' _ h => hmono _ _ (Pi.mulSingle_mono b h)) hk, e,
      aux_lem_24248 ψ (aux_eq_lem_15577 node pos b) (aux_eq_lem_15665 node pos b), AuxNs5882.I]
  have aux_sym_8200 : ∀ m : B → ℕ, (∀ b, 0 < m b) → ∀ s : Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) =
        ∑ b ∈ s, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (m b) := by
    intro m hm s
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, aux_sym_1264 _ _ (hms a _ (hm a)) ?_, h_step_13455 a _ (hm a), ih]
      intro b
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => hms i _ (hm i) b
  rw [h_step_54194 aux_sym_8984, ← aux_sym_8200 _ (fun b => card_pos.2 (hM b)), univ_prod_mulSingle]

theorem log_card_eq_of_finset_lem_5 {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (aux_sym_8984 : B → Finset M) (hM : ∀ b, (aux_sym_8984 b).Nonempty) :
    ψ.val (T.finsetDef_10 node aux_sym_8984) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (aux_sym_8984 b).card := by
  rw [aux_lem_24248 ψ (of_finset_lem_144 T node aux_sym_8984 _) (of_finset_lem_98 T node aux_sym_8984 _),
    aux_eq_lem_10557 ψ h0 (ne_zero_of_finset_lem_20 node hM) y pos, log_card_eq_of_finset_lem_2 ψ node pos hM]

theorem aux_le_lem_9922 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (aux_le_lem_8051 ψ (aux_sym_7606.of_prod_lem_4 (fun _ => .refl _) (fun _ _ => id)
    (fun _ _ _ => 1) (Loc.aux_decl_100 (L := fun a (x' : A' → Bool) (x : A → Bool) =>
      if x' a = x (f a) then (1 : ℚ) else 0) univ fun a _ => AuxNs3781.aux_decl_367 (p := pos (f a))
        fun _ _ _ _ h1 h2 =>
          congrArg₂ (fun s t => if s = t then (1 : ℚ) else 0) (h1 a rfl) (h2 (f a) rfl))
      fun z w x' => ?_))
    (Real.log_pos one_lt_two).le
  simp only [Equiv.refl_apply, id, prod_const_one, one_mul, aux_decl_539, AuxStruct302.auxDef_13948]
  rw [Fintype.sum_eq_single (fun _ => z b) fun x hx =>
    mul_eq_zero_of_right _ (if_neg fun h => hx (funext h.2))]
  simp only [Fintype.prod_ite_zero, prod_const_one]
  exact aux_eq_lem_2156 (by tauto)

theorem aux_eq_lem_6918 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) {f : A' → A}
    (hf : Function.Surjective f) : ψ.I b (pos ∘ f) = ψ.I b pos := by
  refine le_antisymm (aux_le_lem_9922 ψ b pos f) ?_
  have := aux_le_lem_9922 ψ b (pos ∘ f) (Function.surjInv hf)
  rwa [show (pos ∘ f) ∘ Function.surjInv hf = pos from
    funext fun a => by simp [Function.surjInv_eq hf]] at this

theorem aux_le_lem_6114 {F : AuxStruct18 P} (hF : ψ.AuxNs652 F id id) (b : B) (pos : A → P) :
    F.g pos ≤ ψ.I b pos := by
  classical
  rw [AuxStruct18.g, AuxNs5882.I]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · rw [F.aux_sym_10984 (finset_aux (A := Bool) (univ : Finset A)) pos fun u => isEmptyElim u]
    exact aux_sym_189 ψ _ _
  have he : finset_aux (A := Bool) (univ : Finset A) =
      (AuxStruct302.auxDef_13948 b A).aux_decl_17 (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [AuxStruct302.aux_decl_17, prod_const_one, one_mul, AuxStruct302.auxDef_13948]
    rw [Fintype.sum_eq_single (Function.update (fun _ => false) b (x a₀)) fun z hz => ?_]
    · simp only [finset_aux, mem_univ, true_implies, forall_const, Function.update_self]
      exact aux_lem_8135 ⟨fun h => ⟨fun b' hb' => Function.update_of_ne hb' _ _, fun a => h a a₀⟩,
        fun ⟨_, h⟩ u v => (h u).trans (h v).symm⟩
    exact if_neg fun ⟨h1, h2⟩ => hz (funext fun b' => if hb : b' = b then by subst hb; simp [h2 a₀]
      else by simp [h1 b' hb, Function.update_of_ne hb])
  exact (hF _ pos).symm.trans_le (by rw [he]; exact aux_le_lem_2032 ψ _ pos _ _)

end aux_sym_4249.AuxNs65.AuxNs6390
