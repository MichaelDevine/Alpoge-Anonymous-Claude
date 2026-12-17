module

public import Proofs.Topology.FilterLogFinsetEq4

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6390
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : AuxNs5882 P B G)

def aux_decl_366 {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

theorem sum_prod_lem_24 {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)]
    (L : ∀ p, E p → R) (c : E (.inr ())) (h1 : L (.inr ()) c = 1)
    (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y =
      ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (aux_decl_366 y c) := by
  rw [← (Equiv.sumPiEquivProdPi E).symm.sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun y => (Fintype.sum_eq_single (fun _ => c) fun z hz => ?_).trans ?_
  · obtain ⟨u, hu⟩ := Function.ne_iff.1 hz
    rw [Fintype.prod_sum_type, Finset.prod_eq_zero (Finset.mem_univ u) (h0 _ hu), mul_zero,
      zero_mul]
  · rw [Fintype.prod_sum_type,
      show (Equiv.sumPiEquivProdPi E).symm (y, fun _ => c) = aux_decl_366 y c from
        funext fun p => by rcases p with v | ⟨⟩ <;> rfl]
    simp [aux_decl_366, h1]

def flat (T : AuxStruct302 B Z W V X) (x : ∀ p, aux_sym_10363 X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
def polyDef_75 {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, aux_sym_10363 X (fun _ : Unit => Λ) p → aux_sym_10363 Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem aux_sym_10573 (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)]
    {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : AuxStruct302 B Z W V X} {T : AuxStruct302 B Z W V Y}
    (h : ∀ z w, IsTensorDegenerationAt A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hd : IsTensorDegenerationAt (polyDef_75 ((B → Z) × (B → W)) A) e (flat S) (flat T) := by
    intro x i hi
    rw [sum_prod_lem_24 (fun p => polyDef_75 _ A p (x p)) (x (.inr ())) (by simp [polyDef_75])
      (fun b hb => by simp [polyDef_75, hb]) fun y => Polynomial.C (flat T y)]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := IsTensorDegenerationAt.poly_sum_ne_lem (polyDef_75 ((B → Z) × (B → W)) A) e (.inl v₀)
  refine le_of_log_lem_25 D hG.le fun n => ?_
  obtain ⟨L, aux_sym_9303, hL2⟩ := hD n
  have hL := fun j => aux_sym_9303 j (.inr ()) (by simp) (fun a b => if b = a then 1 else 0)
    fun _ _ => by simp only [polyDef_75]; congr
  let R : Fin (D * n + 1) → AuxStruct302 B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
    fun j z w => aux_decl_727 (fun v => L j (.inl v)) (T.aux_sym_9569 n z w)
  have hR : S.aux_sym_9569 n = ∑ j, R j := by
    funext z w x
    simp only [Finset.sum_apply]
    refine (congrFun (hL2 _ _ hd) (aux_decl_366 x fun i => (fun b => z b i, fun b => w b i))).trans ?_
    rw [Finset.sum_apply]
    refine Fintype.sum_congr _ _ fun j =>
      sum_prod_lem_24 (E := fun p => Fin n → aux_sym_10363 Y (fun _ : Unit => _) p) _
        (fun i => (fun b => z b i, fun b => w b i)) ?_ ?_ _
    · show L j (.inr ()) _ _ = 1
      rw [hL j]; simp [aux_decl_366]
    · intro b hb
      show L j (.inr ()) _ _ = 0
      rw [hL j]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [← AuxNs6390.pow ψ S y n, ← AuxNs6390.pow ψ T y n, hR]
  by_cases h0 : ∑ j, R j = 0
  · rw [h0, ψ.zero]
    exact add_nonneg (aux_sym_189 ψ _ _) (mul_nonneg hG.le (Real.log_natCast_nonneg _))
  · simpa using
      aux_lem_504 ψ hG R y (fun j hj => ψ.res y ⟨fun v => L j (.inl v), fun _ _ _ => rfl⟩ hj) h0

variable {F : AuxStruct18 P}

theorem aux_eq_lem_1547 (hF : ψ.AuxNs652 F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T : AuxStruct302 B Z W V X}
    (hT : T ≠ 0) {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => aux_sym_6806 (T z w) U : AuxStruct302 B Z W V _) y = ψ.val T y + F.val (aux_sym_2072 U y) := by
  refine (aux_lem_24248 ψ (T := T.aux_sym_6806 (AuxStruct302.auxDef_12120 B U)) (y := y) ?_ ?_).trans ?_
  · exact aux_sym_7606.aux_sym_724 (Equiv.prodPUnit Z).symm (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl)
      fun _ _ _ => rfl
  · exact aux_sym_7606.aux_sym_724 (Equiv.prodPUnit Z) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  · rw [ψ.mul y hT (aux_iff_lem_1009.2 hU)]
    exact congrArg _ (hF U y)

def finsetDef_453 (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem aux_nonempty_lem_44 (m : ℕ) [NeZero m] (b b' : B) : (finsetDef_453 m b b').Nonempty := by
  unfold finsetDef_453
  split_ifs <;> simp

theorem log_eq_lem_68 (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (aux_sym_5829 (fun _ : A => b) (finsetDef_453 m b)) pos = ψ.I b pos * Real.log m := by
  rw [log_card_eq_of_finset_lem_2 ψ _ pos (aux_nonempty_lem_44 m b),
    Fintype.sum_eq_single b fun b' hb => by simp [finsetDef_453, hb],
    show finsetDef_453 m b b = univ from if_pos rfl, card_univ, Fintype.card_fin]
  congr 1
  exact aux_eq_lem_6918 ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩

theorem log_card_le_lem_36 (hG : 0 < G) (hF : ψ.AuxNs652 F id id) [Nonempty A] (b : B) (pos : A → P)
    (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  set yo : Option A → P := fun o => o.elim q pos
  set S := (univ : Finset A).map Function.Embedding.some
  have hq : none ∉ S := by simp [S]
  let T' : AuxStruct302 B (Fin m) Unit (Option A) fun _ => Fin m :=
    fun z w x => aux_sym_5829 (fun _ : A => b) (finsetDef_453 m b) z w fun a => x (some a)
  have hT' : T' ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := aux_iff_lem_484.1 (ne_zero_of_finset_lem_20 (fun _ : A => b) (aux_nonempty_lem_44 m b))
    exact aux_iff_lem_484.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := poly_card_ne_zero_of_finset_lem m S (by simp [S]) none hq fun _ => id
  have h1 := aux_sym_10573 ψ hG (S := fun z w => aux_sym_5038 S none (fun _ => id) (T' z w))
    (fun z w => hrel (T' z w) fun x hx u hu v aux_sym_6589 => by
      simp only [T', aux_sym_5829] at hx
      split_ifs at hx with hl
      · obtain _ | a := u; · exact absurd hu hq
        obtain _ | a' := v; · exact absurd aux_sym_6589 hq
        exact (hl.2 a).trans (hl.2 a').symm
      · exact absurd rfl hx) yo
  have h2 := aux_le_lem_8051 ψ (y' := yo) (y := yo) (S := fun z w =>
      aux_sym_6806 (aux_sym_5829 (fun _ : Option A => b) (finsetDef_453 m b) z w) (finset_aux (A := Fin m) S))
    (aux_sym_7606.aux_sym_724 (T := fun z w => aux_sym_5038 S none (fun _ => id) (T' z w)) (.refl _) id
    (AuxNs1591.aux_lem_51 (h := id) (fun _ => rfl)
      fun o (a : Fin m × Fin m) => (a.1, if o = none then a.1 else a.2))
    fun z w aux_sym_4166 => by
      have hS : ∀ {p : Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
      obtain ⟨a₀⟩ := ‹Nonempty A›
      simp only [aux_sym_6806, aux_sym_5038, T', aux_sym_5829, finset_aux, hS, Option.forall, id, Equiv.refl_apply, ← ite_and,
        reduceCtorEq, ↓reduceIte]
      refine (aux_eq_lem_2156 ?_).symm
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, (h1 a₀).symm.trans (h4 a₀), h4⟩, h2⟩,
        fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩)
  have h3 := aux_le_lem_8051 ψ (y' := yo) (y := pos)
    (aux_sym_7606.aux_sym_724 (S := T') (T := aux_sym_5829 (fun _ : A => b) (finsetDef_453 m b)) (.refl _) id
    (AuxNs1591.aux_lem_51 (h := some) (fun _ => rfl) fun _ => id)
    fun _ _ _ => rfl)
  rw [aux_eq_lem_1547 ψ hF hT' (ne_zero_of_finset_lem_31 _), F.log_card_eq_of_finset_lem_3, Fintype.card_fin,
    show S.card = Fintype.card A by simp [S],
    F.aux_eq_lem_2826 (y' := yo) (by ext; simp [S, yo, Option.exists])] at h1
  rw [aux_eq_lem_1547 ψ hF (ne_zero_of_finset_lem_20 _ (aux_nonempty_lem_44 m b)) (ne_zero_of_finset_lem_31 _),
    log_eq_lem_68, F.log_card_eq_of_finset_lem_3,
    Fintype.card_fin, F.aux_eq_lem_2826 (y' := pos) (by ext; simp [S, yo])] at h2
  rw [log_eq_lem_68] at h3
  linarith

theorem option_le_lem (hG : 0 < G) (hF : ψ.AuxNs652 F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  refine le_of_mul_le_mul_right (aux_le_lem_6857 (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) (Real.log_pos one_lt_two)
  have h := log_card_le_lem_36 ψ hG hF b pos q (2 ^ n)
  have hl : Real.log ((2 * Fintype.card A * 2 ^ n + 1 : ℕ) : ℝ) ≤
      Real.log ((2 * Fintype.card A + 1) * 2 ^ n) :=
    Real.log_le_log (by positivity)
      (by push_cast; nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := n)])
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  push_cast [Real.log_pow] at h hl
  nlinarith [mul_le_mul_of_nonneg_left hl (F.aux_sym_342 (fun o : Option A => o.elim q pos))]

theorem move (hF : ψ.AuxNs652 F id id) [Nonempty M] (T : AuxStruct302 B Z W V fun _ => M) (y : V → P)
    (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  rcases eq_or_ne T 0 with rfl | hT
  · simp only [ψ.zero, zero_add]
    exact mul_nonneg (F.aux_sym_1976 _ _) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let yo : Option V → P := fun o => o.elim q y
  let H z w a (x : Option V → M) := T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨aux_sym_9070, -, hBt⟩ := aux_ne_lem_222 (X := fun _ : Option V => M) (some v) none (by simp) a₀
  have aux_sym_7635 := aux_le_lem_8051 ψ (y' := Function.update y v q) (y := yo) (S := T)
    (T := fun z w => aux_sym_8914 none (H z w)) (aux_sym_7606.aux_sym_724 (.refl Z) id
    (g := fun x o => o.elim (x v, x v) fun u => (if u = v then a₀ else x u, a₀)) (fun o x x' h => by
      obtain _ | u := o
      · simp [h v (Function.update_self v q y)]
      by_cases hu : u = v
      · simp [hu]
      · simp [hu, h u (Function.update_of_ne hu q y)]) fun z w x =>
    congrArg (T z w) (funext fun u => by by_cases hu : u = v <;> simp [hu]))
  have aux_sym_4725 := aux_le_lem_8051 ψ (aux_sym_7606.aux_lem_24561 (y := yo) (S := fun z w => aux_sym_8914 none (H z w))
    ⟨_, fun z w x => congrFun (hBt (H z w)) x⟩)
  have aux_sym_5959 := aux_le_lem_8051 ψ (S := fun z w => aux_sym_8914 (some v) (H z w)) (aux_sym_7606.aux_sym_724 (.refl Z) id
    (g := fun x => Function.update (fun u => (x (some u)).1) v (x (some v)).2) (fun u x x' h => by
      by_cases hu : u = v
      · subst hu; simp [h (some u) rfl]
      · simp [hu, h (some u) rfl]) fun _ _ _ => rfl) (T := T) (y' := yo) (y := y)
  have hS : (fun z w => aux_sym_8914 (some v) (H z w) : AuxStruct302 B Z W (Option V) _) ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := aux_iff_lem_484.1 hT
    exact aux_iff_lem_484.2
      ⟨z, w, fun o => o.elim (a₀, a₀) fun u => (x u, x u), by simpa [H, aux_sym_8914] using hx⟩
  rw [aux_eq_lem_1547 ψ hF hS (ne_zero_of_finset_lem_31 _), F.aux_eq_lem_4838] at aux_sym_4725
  exact aux_sym_7635.trans (aux_sym_4725.trans (add_le_add aux_sym_5959 le_rfl))

theorem log_card_le_lem_20 (hF : ψ.AuxNs652 F id id) [Nonempty M] (T : AuxStruct302 B Z W V fun _ => M) (y y' : V → P) :
    ψ.val T y' ≤ ψ.val T y + (∑ v, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
  have key : ∀ s : Finset V, ψ.val T (s.piecewise y' y) ≤
      ψ.val T y + (∑ v ∈ s, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.piecewise_insert, Finset.sum_insert ha]
      have := move ψ hF T (s.piecewise y' y) a (y' a)
      rw [Finset.piecewise_eq_of_notMem _ _ _ ha] at this
      linarith
  simpa using key univ

theorem sum_le_lem_262 (hF : ψ.AuxNs652 F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have h2 := Real.log_pos one_lt_two
  unfold AuxNs5882.I
  rw [div_le_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
  simpa using log_card_le_lem_20 ψ hF (AuxStruct302.auxDef_13948 b A) pos pos'

end aux_sym_4249.AuxNs65.AuxNs6390
