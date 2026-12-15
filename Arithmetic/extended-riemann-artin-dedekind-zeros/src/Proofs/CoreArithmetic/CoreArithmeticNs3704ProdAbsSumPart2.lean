module

public import Proofs.CoreArithmetic.CoreArithmeticNs3704CoreArithmeticEqPart4

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : TensorLiouvilleExtNs P B G)

def IsProdAbsSumPropPred {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

theorem prod_prop_of_sum_lem_34 {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)]
    (L : ∀ p, E p → R) (c : E (.inr ())) (h1 : L (.inr ()) c = 1)
    (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y =
      ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (IsProdAbsSumPropPred y c) := by
  rw [← (Equiv.sumPiEquivProdPi E).symm.sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun y => (Fintype.sum_eq_single (fun _ => c) fun z hz => ?_).trans ?_
  · obtain ⟨u, hu⟩ := Function.ne_iff.1 hz
    rw [Fintype.prod_sum_type, Finset.prod_eq_zero (Finset.mem_univ u) (h0 _ hu), mul_zero,
      zero_mul]
  · rw [Fintype.prod_sum_type,
      show (Equiv.sumPiEquivProdPi E).symm (y, fun _ => c) = IsProdAbsSumPropPred y c from
        funext fun p => by rcases p with v | ⟨⟩ <;> rfl]
    simp [IsProdAbsSumPropPred, h1]

def flat (T : ConvexMeasureNs1988 B Z W V X) (x : ∀ p, matrix_linear_mem_lem_2650 X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
def IsPolyAbsLePred {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, matrix_linear_mem_lem_2650 X (fun _ : Unit => Λ) p → matrix_linear_mem_lem_2650 Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem core_arithmetic_le_of_poly_lem_2 (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)]
    {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : ConvexMeasureNs1988 B Z W V X} {T : ConvexMeasureNs1988 B Z W V Y}
    (h : ∀ z w, CoreArithmeticNs682 A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hd : CoreArithmeticNs682 (IsPolyAbsLePred ((B → Z) × (B → W)) A) e (flat S) (flat T) := by
    intro x i hi
    rw [prod_prop_of_sum_lem_34 (fun p => IsPolyAbsLePred _ A p (x p)) (x (.inr ())) (by simp [IsPolyAbsLePred])
      (fun b hb => by simp [IsPolyAbsLePred, hb]) fun y => Polynomial.C (flat T y)]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := CoreArithmeticNs682.poly_sum_prod_ne_lem (IsPolyAbsLePred ((B → Z) × (B → W)) A) e (.inl v₀)
  refine core_arithmetic_le_of_log_lem_14 D hG.le fun n => ?_
  obtain ⟨L, val_fld_5668, hL2⟩ := hD n
  have hL := fun j => val_fld_5668 j (.inr ()) (by simp) (fun a b => if b = a then 1 else 0)
    fun _ _ => by simp only [IsPolyAbsLePred]; congr
  let R : Fin (D * n + 1) → ConvexMeasureNs1988 B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
    fun j z w => tensorLiouvilleDef_120 (fun v => L j (.inl v)) (T.tensorPower n z w)
  have hR : S.tensorPower n = ∑ j, R j := by
    funext z w x
    simp only [Finset.sum_apply]
    refine (congrFun (hL2 _ _ hd) (IsProdAbsSumPropPred x fun i => (fun b => z b i, fun b => w b i))).trans ?_
    rw [Finset.sum_apply]
    refine Fintype.sum_congr _ _ fun j =>
      prod_prop_of_sum_lem_34 (E := fun p => Fin n → matrix_linear_mem_lem_2650 Y (fun _ : Unit => _) p) _
        (fun i => (fun b => z b i, fun b => w b i)) ?_ ?_ _
    · show L j (.inr ()) _ _ = 1
      rw [hL j]; simp [IsProdAbsSumPropPred]
    · intro b hb
      show L j (.inr ()) _ _ = 0
      rw [hL j]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [← CoreArithmeticNs3704.pow ψ S y n, ← CoreArithmeticNs3704.pow ψ T y n, hR]
  by_cases h0 : ∑ j, R j = 0
  · rw [h0, ψ.zero]
    exact add_nonneg (tensor_liouville_le_lem_6 ψ _ _) (mul_nonneg hG.le (Real.log_natCast_nonneg _))
  · simpa using
      log_card_sum_le_lem_2 ψ hG R y (fun j hj => ψ.res y ⟨fun v => L j (.inl v), fun _ _ _ => rfl⟩ hj) h0

variable {F : LogPlacedTensorCost P}

theorem core_arithmetic_eq_lem_2204 (hF : ψ.SchemesCurvesNs66 F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T : ConvexMeasureNs1988 B Z W V X}
    (hT : T ≠ 0) {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => tensorKronecker (T z w) U : ConvexMeasureNs1988 B Z W V _) y = ψ.val T y + F.val (core_arithmetic_eq_lem_4396 U y) := by
  refine (tensor_liouville_eq_lem_710 ψ (T := T.tensorKronecker (ConvexMeasureNs1988.coreArithmeticDef_2494 B U)) (y := y) ?_ ?_).trans ?_
  · exact TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.prodPUnit Z).symm (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl)
      fun _ _ _ => rfl
  · exact TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.prodPUnit Z) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  · rw [ψ.mul y hT (core_arithmetic_iff_lem_528.2 hU)]
    exact congrArg _ (hF U y)

def coreArithmeticDef_2948 (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem log_lt_lem_18 (m : ℕ) [NeZero m] (b b' : B) : (coreArithmeticDef_2948 m b b').Nonempty := by
  unfold coreArithmeticDef_2948
  split_ifs <;> simp

theorem log_eq_lem_162 (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (convexMeasureDef_462 (fun _ : A => b) (coreArithmeticDef_2948 m b)) pos = ψ.I b pos * Real.log m := by
  rw [log_card_sum_eq_lem_10 ψ _ pos (log_lt_lem_18 m b),
    Fintype.sum_eq_single b fun b' hb => by simp [coreArithmeticDef_2948, hb],
    show coreArithmeticDef_2948 m b b = univ from if_pos rfl, card_univ, Fintype.card_fin]
  congr 1
  exact core_arithmetic_eq_of_surj_lem_4 ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩

theorem log_card_le_lem_86 (hG : 0 < G) (hF : ψ.SchemesCurvesNs66 F id id) [Nonempty A] (b : B) (pos : A → P)
    (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  set yo : Option A → P := fun o => o.elim q pos
  set S := (univ : Finset A).map Function.Embedding.some
  have hq : none ∉ S := by simp [S]
  let T' : ConvexMeasureNs1988 B (Fin m) Unit (Option A) fun _ => Fin m :=
    fun z w x => convexMeasureDef_462 (fun _ : A => b) (coreArithmeticDef_2948 m b) z w fun a => x (some a)
  have hT' : T' ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := core_arithmetic_iff_lem_264.1 (core_arithmetic_ne_zero_lem_526 (fun _ : A => b) (log_lt_lem_18 m b))
    exact core_arithmetic_iff_lem_264.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := core_arithmetic_ne_zero_of_poly_card_lem m S (by simp [S]) none hq fun _ => id
  have h1 := core_arithmetic_le_of_poly_lem_2 ψ hG (S := fun z w => IsTensorLiouvillePropPred4 S none (fun _ => id) (T' z w))
    (fun z w => hrel (T' z w) fun x hx u hu v core_arithmetic_eq_lem_15176 => by
      simp only [T', convexMeasureDef_462] at hx
      split_ifs at hx with hl
      · obtain _ | a := u; · exact absurd hu hq
        obtain _ | a' := v; · exact absurd core_arithmetic_eq_lem_15176 hq
        exact (hl.2 a).trans (hl.2 a').symm
      · exact absurd rfl hx) yo
  have h2 := tensor_liouville_le_lem_220 ψ (y' := yo) (y := yo) (S := fun z w =>
      tensorKronecker (convexMeasureDef_462 (fun _ : Option A => b) (coreArithmeticDef_2948 m b) z w) (core_arithmetic_prop_lem_1934 (A := Fin m) S))
    (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (T := fun z w => IsTensorLiouvillePropPred4 S none (fun _ => id) (T' z w)) (.refl _) id
    (CoreArithmeticClosureNs.matrix_linear_prop_of_mvpoly_poly_lem (h := id) (fun _ => rfl)
      fun o (a : Fin m × Fin m) => (a.1, if o = none then a.1 else a.2))
    fun z w matrixDef_400 => by
      have hS : ∀ {p : Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
      obtain ⟨a₀⟩ := ‹Nonempty A›
      simp only [tensorKronecker, IsTensorLiouvillePropPred4, T', convexMeasureDef_462, core_arithmetic_prop_lem_1934, hS, Option.forall, id, Equiv.refl_apply, ← ite_and,
        reduceCtorEq, ↓reduceIte]
      refine (core_arithmetic_eq_lem_3152 ?_).symm
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, (h1 a₀).symm.trans (h4 a₀), h4⟩, h2⟩,
        fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩)
  have h3 := tensor_liouville_le_lem_220 ψ (y' := yo) (y := pos)
    (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (S := T') (T := convexMeasureDef_462 (fun _ : A => b) (coreArithmeticDef_2948 m b)) (.refl _) id
    (CoreArithmeticClosureNs.matrix_linear_prop_of_mvpoly_poly_lem (h := some) (fun _ => rfl) fun _ => id)
    fun _ _ _ => rfl)
  rw [core_arithmetic_eq_lem_2204 ψ hF hT' (core_arithmetic_ne_zero_lem_664 _), F.tensor_liouville_prop_lem_124, Fintype.card_fin,
    show S.card = Fintype.card A by simp [S],
    F.tensor_liouville_eq_lem_158 (y' := yo) (by ext; simp [S, yo, Option.exists])] at h1
  rw [core_arithmetic_eq_lem_2204 ψ hF (core_arithmetic_ne_zero_lem_526 _ (log_lt_lem_18 m b)) (core_arithmetic_ne_zero_lem_664 _),
    log_eq_lem_162, F.tensor_liouville_prop_lem_124,
    Fintype.card_fin, F.tensor_liouville_eq_lem_158 (y' := pos) (by ext; simp [S, yo])] at h2
  rw [log_eq_lem_162] at h3
  linarith

theorem tensor_liouville_le_lem_28 (hG : 0 < G) (hF : ψ.SchemesCurvesNs66 F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  refine le_of_mul_le_mul_right (core_arithmetic_le_lem_4450 (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) (Real.log_pos one_lt_two)
  have h := log_card_le_lem_86 ψ hG hF b pos q (2 ^ n)
  have hl : Real.log ((2 * Fintype.card A * 2 ^ n + 1 : ℕ) : ℝ) ≤
      Real.log ((2 * Fintype.card A + 1) * 2 ^ n) :=
    Real.log_le_log (by positivity)
      (by push_cast; nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := n)])
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  push_cast [Real.log_pow] at h hl
  nlinarith [mul_le_mul_of_nonneg_left hl (F.log_le_lem_16 (fun o : Option A => o.elim q pos))]

theorem move (hF : ψ.SchemesCurvesNs66 F id id) [Nonempty M] (T : ConvexMeasureNs1988 B Z W V fun _ => M) (y : V → P)
    (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  rcases eq_or_ne T 0 with rfl | hT
  · simp only [ψ.zero, zero_add]
    exact mul_nonneg (F.tensor_liouville_eq_zero_lem_14 _ _) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let yo : Option V → P := fun o => o.elim q y
  let H z w a (x : Option V → M) := T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨coreArithmeticDef_2398, -, hBt⟩ := core_arithmetic_eq_lem_22608 (X := fun _ : Option V => M) (some v) none (by simp) a₀
  have core_arithmetic_le_lem_4728 := tensor_liouville_le_lem_220 ψ (y' := Function.update y v q) (y := yo) (S := T)
    (T := fun z w => val_iff_lem_392 none (H z w)) (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl Z) id
    (g := fun x o => o.elim (x v, x v) fun u => (if u = v then a₀ else x u, a₀)) (fun o x x' h => by
      obtain _ | u := o
      · simp [h v (Function.update_self v q y)]
      by_cases hu : u = v
      · simp [hu]
      · simp [hu, h u (Function.update_of_ne hu q y)]) fun z w x =>
    congrArg (T z w) (funext fun u => by by_cases hu : u = v <;> simp [hu]))
  have core_arithmetic_le_lem_2850 := tensor_liouville_le_lem_220 ψ (TensorLiouvilleNs146.core_arithmetic_eq_lem_18900 (y := yo) (S := fun z w => val_iff_lem_392 none (H z w))
    ⟨_, fun z w x => congrFun (hBt (H z w)) x⟩)
  have core_arithmetic_le_lem_3670 := tensor_liouville_le_lem_220 ψ (S := fun z w => val_iff_lem_392 (some v) (H z w)) (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl Z) id
    (g := fun x => Function.update (fun u => (x (some u)).1) v (x (some v)).2) (fun u x x' h => by
      by_cases hu : u = v
      · subst hu; simp [h (some u) rfl]
      · simp [hu, h (some u) rfl]) fun _ _ _ => rfl) (T := T) (y' := yo) (y := y)
  have hS : (fun z w => val_iff_lem_392 (some v) (H z w) : ConvexMeasureNs1988 B Z W (Option V) _) ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := core_arithmetic_iff_lem_264.1 hT
    exact core_arithmetic_iff_lem_264.2
      ⟨z, w, fun o => o.elim (a₀, a₀) fun u => (x u, x u), by simpa [H, val_iff_lem_392] using hx⟩
  rw [core_arithmetic_eq_lem_2204 ψ hF hS (core_arithmetic_ne_zero_lem_664 _), F.tensor_liouville_prop_lem_76] at core_arithmetic_le_lem_2850
  exact core_arithmetic_le_lem_4728.trans (core_arithmetic_le_lem_2850.trans (add_le_add core_arithmetic_le_lem_3670 le_rfl))

theorem log_card_sum_le_lem_14 (hF : ψ.SchemesCurvesNs66 F id id) [Nonempty M] (T : ConvexMeasureNs1988 B Z W V fun _ => M) (y y' : V → P) :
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

theorem sum_le_lem_890 (hF : ψ.SchemesCurvesNs66 F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have h2 := Real.log_pos one_lt_two
  unfold TensorLiouvilleExtNs.I
  rw [div_le_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
  simpa using log_card_sum_le_lem_14 ψ hF (ConvexMeasureNs1988.IsCoreArithmeticNePred26 b A) pos pos'

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
