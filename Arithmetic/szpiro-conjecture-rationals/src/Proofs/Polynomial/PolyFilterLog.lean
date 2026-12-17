module

public import Proofs.Topology.FilterLogFinsetEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6390
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : AuxNs5882 P B G)

def aux_decl_366 {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

theorem sum_prod_lem_24 {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)] (L : ∀ p, E p → R)
    (c : E (.inr ())) (h1 : L (.inr ()) c = 1) (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y = ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (aux_decl_366 y c) := by
  classical
  have inj : Function.Injective fun y : ∀ v, E (.inl v) => aux_decl_366 y c := fun y y' h =>
    funext fun v => congrFun h (.inl v)
  symm
  refine sum_of_injOn (fun y => aux_decl_366 y c) inj.injOn (fun _ _ => mem_univ _) (fun y _ hy => ?_) fun y _ => ?_
  · have : y (.inr ()) ≠ c := fun h => hy ⟨fun v => y (.inl v), mem_coe.2 (mem_univ _), by
      funext p; rcases p with v | ⟨⟨⟩⟩; exacts [rfl, h.symm]⟩
    rw [prod_eq_zero (mem_univ (Sum.inr ())) (h0 _ this), zero_mul]
  · rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), show L (.inr default) (aux_decl_366 y c _) = 1 from h1,
      mul_one]
    rfl

def flat (T : AuxStruct302 B Z W V X) (x : ∀ p, aux_sym_10363 X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
def polyDef_75 {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, aux_sym_10363 X (fun _ : Unit => Λ) p → aux_sym_10363 Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem aux_sym_10573 (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)] {A : ∀ v, X v → Y v → Polynomial ℚ}
    {e : ℕ} {S : AuxStruct302 B Z W V X} {T : AuxStruct302 B Z W V Y} (h : ∀ z w, IsTensorDegenerationAt A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  by_cases h0 : S = 0
  · rw [h0, ψ.zero]; exact aux_sym_189 ..
  have hd : IsTensorDegenerationAt (polyDef_75 ((B → Z) × (B → W)) A) e (flat S) (flat T) := fun x i hi => by
    rw [sum_prod_lem_24 (fun p => polyDef_75 _ A p (x p)) (x (.inr ())) (by simp [polyDef_75])
      fun b hb => by simp [polyDef_75, hb]]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := IsTensorDegenerationAt.poly_sum_ne_lem (polyDef_75 ((B → Z) × (B → W)) A) e (.inl (Classical.arbitrary V))
  refine le_of_log_lem_25 D hG.le fun n => ?_
  obtain ⟨L, hL, hrel⟩ := hD n
  have aux_sym_8526 := fun j => hL j (.inr ()) Sum.inr_ne_inl (fun a b => if b = a then 1 else 0)
    fun _ _ => congrArg Polynomial.C (aux_lem_8135 Iff.rfl)
  have key : S.aux_sym_9569 n = ∑ j, fun z w => aux_decl_727 (fun v => L j (.inl v)) (T.aux_sym_9569 n z w) := by
    funext z w x
    have := congrFun (hrel _ _ hd) (aux_decl_366 x fun i => (fun b => z b i, fun b => w b i))
    simp only [Finset.sum_apply] at this ⊢
    refine this.trans (sum_congr rfl fun j _ => ?_)
    refine sum_prod_lem_24 (fun p => L j p (aux_decl_366 (E := fun p => Fin n → _) x _ p))
      (fun i => (fun b => z b i, fun b => w b i)) ?_ (fun b hb => ?_) _
    · rw [aux_sym_8526]; exact prod_eq_one fun i _ => ite_eq_left rfl
    · rw [aux_sym_8526]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have h1 : S.aux_sym_9569 n ≠ 0 := aux_ne_zero_lem_34 (T := fun _ => S) fun _ => h0
  rw [← pow, ← pow, key]
  refine (aux_lem_504 ψ hG _ y (fun j hj => ψ.res y ⟨_, fun _ _ _ => rfl⟩ hj) (key ▸ h1)).trans_eq ?_
  rw [Fintype.card_fin]

variable {F : AuxStruct18 P}

theorem aux_eq_lem_1547 (hF : ψ.AuxNs652 F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T : AuxStruct302 B Z W V X} (hT : T ≠ 0)
    {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => aux_sym_6806 (T z w) U : AuxStruct302 B Z W V _) y = ψ.val T y + F.val (aux_sym_2072 U y) := by
  have e : ψ.val (AuxStruct302.auxDef_12120 B U) y = F.val (aux_sym_2072 U y) := hF U y
  rw [← e, ← ψ.mul y hT (aux_iff_lem_1009.2 hU)]
  exact aux_lem_24248 ψ (aux_sym_7606.aux_sym_724 (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl) (aux_sym_7606.aux_sym_724 (Equiv.prodPUnit _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

def finsetDef_453 (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem aux_nonempty_lem_44 (m : ℕ) [NeZero m] (b b' : B) : (finsetDef_453 m b b').Nonempty := by
  unfold finsetDef_453; split_ifs <;> simp

theorem log_eq_lem_68 (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (aux_sym_5829 (fun _ : A => b) (finsetDef_453 m b)) pos = ψ.I b pos * Real.log m := by
  rw [log_card_eq_of_finset_lem_2 ψ _ pos (aux_nonempty_lem_44 m b), sum_eq_single b (fun b' _ h => by simp [finsetDef_453, h]) (by simp)]
  congr 1
  · exact aux_eq_lem_6918 ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩
  · simp [finsetDef_453]

theorem eq_of_finset_lem_382 {node : A → B} {aux_sym_8984 : B → Finset M} {z w x} (h : aux_sym_5829 node aux_sym_8984 z w x ≠ 0) :
    (∀ b, z b ∈ aux_sym_8984 b) ∧ ∀ a, x a = z (node a) := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem log_card_le_lem_36 (hG : 0 < G) (hF : ψ.AuxNs652 F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  classical
  let y : Option A → P := fun o => o.elim q pos
  let S : Finset (Option A) := univ.map Function.Embedding.some
  have hS : ∀ {p : Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
  let T : AuxStruct302 B (Fin m) Unit (Option A) fun _ => Fin m := fun z w x =>
    aux_sym_5829 (fun _ : A => b) (finsetDef_453 m b) z w fun a => x (some a)
  have hT : aux_sym_7606 T y (aux_sym_5829 (fun _ : A => b) (finsetDef_453 m b)) pos :=
    aux_sym_7606.aux_sym_724 (.refl _) id (AuxNs1591.aux_lem_51 (h := some) (fun _ => rfl) fun _ => id) fun _ _ _ => rfl
  have aux_sym_4786 : T ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := aux_iff_lem_484.1 (ne_zero_of_finset_lem_20 (fun _ : A => b) (aux_nonempty_lem_44 m b))
    exact aux_iff_lem_484.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := poly_card_ne_zero_of_finset_lem (X := fun _ : Option A => Fin m) m S (by simp [S]) none (by simp [S])
    fun _ => id
  have mid := aux_sym_10573 ψ hG (S := fun z w => aux_sym_5038 S none (fun _ => id) (T z w)) (fun z w => hrel (T z w)
    fun x hx => hS.2 fun u => hS.2 fun v => by
      have := (eq_of_finset_lem_382 hx).2
      exact (this u).trans (this v).symm) y
  rw [aux_eq_lem_1547 ψ hF aux_sym_4786 (ne_zero_of_finset_lem_31 _), F.log_card_eq_of_finset_lem_3, Fintype.card_fin, card_map, card_univ,
    F.aux_eq_lem_2826 (y' := y) (by ext p; simp [S, y, Option.exists])] at mid
  have low : aux_sym_7606 (fun z w => aux_sym_6806 (aux_sym_5829 (fun _ : Option A => b) (finsetDef_453 m b) z w) (finset_aux (A := Fin m) S)) y
      (fun z w => aux_sym_5038 S none (fun _ => id) (T z w)) y := by
    refine aux_sym_7606.aux_sym_724 (.refl _) id (AuxNs1591.aux_lem_51 (h := id) (fun _ => rfl)
      fun o (a : Fin m × Fin m) => o.elim (0, a.1) fun _ => a) fun z w x => ?_
    simp only [aux_sym_6806, aux_sym_5038, T, aux_sym_5829, finset_aux, hS, Option.forall, Option.elim, id, Equiv.refl_apply, ← ite_and]
    refine (aux_eq_lem_2156 ?_).symm
    refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, ?_, h4⟩, h2⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    exact (h1 a).symm.trans (h4 a)
  have aux_sym_10273 := aux_le_lem_8051 ψ low
  rw [aux_eq_lem_1547 ψ hF (ne_zero_of_finset_lem_20 _ (aux_nonempty_lem_44 m b)) (ne_zero_of_finset_lem_31 _), log_eq_lem_68, F.log_card_eq_of_finset_lem_3,
    Fintype.card_fin, F.aux_eq_lem_2826 (y' := pos) (by ext p; simp [S, y])] at aux_sym_10273
  have up := aux_le_lem_8051 ψ hT
  rw [log_eq_lem_68] at up
  linarith

theorem option_le_lem (hG : 0 < G) (hF : ψ.AuxNs652 F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  have aux_sym_1247 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_of_mul_le_mul_right (aux_le_lem_6857 (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) aux_sym_1247
  have h := log_card_le_lem_36 ψ hG hF b pos q (2 ^ n)
  have h1 : Real.log (2 * Fintype.card A * 2 ^ n + 1 : ℕ) ≤ Real.log (2 * Fintype.card A + 1) + n * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    push_cast; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (F.aux_sym_342 fun o : Option A => o.elim q pos)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
  linarith

theorem move (hF : ψ.AuxNs652 F id id) [Nonempty M] (T : AuxStruct302 B Z W V fun _ => M) (y : V → P) (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  by_cases h0 : T = 0
  · rw [h0, ψ.zero, ψ.zero, zero_add]
    exact mul_nonneg (F.aux_sym_1976 ..) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let y' : Option V → P := fun o => o.elim q y
  let H : (B → Z) → (B → W) → M → (Option V → M) → ℚ := fun z w a x =>
    T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨L, -, hrel⟩ := aux_ne_lem_222 (X := fun _ : Option V => M) (some v) none (Option.some_ne_none v) a₀
  have aux_sym_7635 : aux_sym_7606 T (Function.update y v q) (fun z w => aux_sym_8914 none (H z w)) y' := by
    refine aux_sym_7606.aux_sym_724 (.refl _) id (g := fun x o => o.elim (a₀, x v) fun u => (Function.update x v a₀ u, a₀))
      (fun o x x' h => ?_) fun z w x => by simp [aux_sym_8914, H]
    rcases o with _ | u
    · simp only [Option.elim, h v (Function.update_self ..)]
    · by_cases hu : u = v
      · simp [hu]
      · simp only [Option.elim, Function.update_of_ne hu, h u (Function.update_of_ne hu ..)]
  have aux_sym_4725 : aux_sym_7606 (fun z w => aux_sym_8914 (some v) (H z w) : AuxStruct302 B Z W _ _) y' T y := by
    refine aux_sym_7606.aux_sym_724 (.refl _) id (AuxNs1591.aux_lem_51 (h := some) (fun _ => rfl)
      fun u (a : M × M) => if u = v then a.2 else a.1) fun z w x => ?_
    refine congrArg (T z w) (funext fun u => ?_)
    by_cases hu : u = v <;> simp [hu]
  have aux_sym_5959 : aux_sym_7606 (fun z w => aux_sym_8914 none (H z w) : AuxStruct302 B Z W _ _) y'
      (fun z w => aux_sym_6806 (aux_sym_8914 (some v) (H z w)) (finset_aux (A := M) {some v, none})) y' :=
    aux_sym_7606.aux_lem_24561 ⟨_, fun z w => congrFun (hrel (H z w))⟩
  have h1 : (fun z w => aux_sym_8914 (some v) (H z w) : AuxStruct302 B Z W _ _) ≠ 0 := fun h => (aux_sym_7635.trans aux_sym_5959).aux_sym_356 h0 (by
    funext z w x; simp only [aux_sym_6806, congrFun (congrFun h z) w, Pi.zero_apply, zero_mul])
  have := aux_le_lem_8051 ψ (aux_sym_7635.trans aux_sym_5959)
  rw [aux_eq_lem_1547 ψ hF h1 (ne_zero_of_finset_lem_31 _), F.aux_eq_lem_4838] at this
  exact this.trans (add_le_add_left (aux_le_lem_8051 ψ aux_sym_4725) _)

theorem log_card_le_lem_20 (hF : ψ.AuxNs652 F id id) [Nonempty M] (T : AuxStruct302 B Z W V fun _ => M) (y y' : V → P) :
    ψ.val T y' ≤ ψ.val T y + (∑ v, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
  have key : ∀ s : Finset V, ψ.val T (s.piecewise y' y) ≤
      ψ.val T y + (∑ v ∈ s, F.d (y v) (y' v)) * Real.log (Fintype.card M) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s aux_sym_6589 ih =>
      have := move ψ hF T (s.piecewise y' y) v (y' v)
      rw [piecewise_eq_of_notMem _ _ _ aux_sym_6589] at this
      rw [piecewise_insert, sum_insert aux_sym_6589]
      linarith
  simpa using key univ

theorem sum_le_lem_262 (hF : ψ.AuxNs652 F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have aux_sym_1247 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have := log_card_le_lem_20 ψ hF (AuxStruct302.auxDef_13948 b A) pos pos'
  rw [Fintype.card_bool, Nat.cast_ofNat] at this
  rw [AuxNs5882.I, AuxNs5882.I, div_le_iff₀ aux_sym_1247, add_mul, div_mul_cancel₀ _ aux_sym_1247.ne']
  exact this

end aux_sym_4249.AuxNs65.AuxNs6390
