module

public import Proofs.CoreArithmetic.CoreArithmeticNs3704CoreArithmeticEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : TensorLiouvilleExtNs P B G)

def IsProdAbsSumPropPred {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

theorem prod_prop_of_sum_lem_34 {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)] (L : ∀ p, E p → R)
    (c : E (.inr ())) (h1 : L (.inr ()) c = 1) (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y = ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (IsProdAbsSumPropPred y c) := by
  classical
  have inj : Function.Injective fun y : ∀ v, E (.inl v) => IsProdAbsSumPropPred y c := fun y y' h =>
    funext fun v => congrFun h (.inl v)
  symm
  refine sum_of_injOn (fun y => IsProdAbsSumPropPred y c) inj.injOn (fun _ _ => mem_univ _) (fun y _ hy => ?_) fun y _ => ?_
  · have : y (.inr ()) ≠ c := fun h => hy ⟨fun v => y (.inl v), mem_coe.2 (mem_univ _), by
      funext p; rcases p with v | ⟨⟨⟩⟩; exacts [rfl, h.symm]⟩
    rw [prod_eq_zero (mem_univ (Sum.inr ())) (h0 _ this), zero_mul]
  · rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), show L (.inr default) (IsProdAbsSumPropPred y c _) = 1 from h1,
      mul_one]
    rfl

def flat (T : ConvexMeasureNs1988 B Z W V X) (x : ∀ p, matrix_linear_mem_lem_2650 X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
def IsPolyAbsLePred {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, matrix_linear_mem_lem_2650 X (fun _ : Unit => Λ) p → matrix_linear_mem_lem_2650 Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem core_arithmetic_le_of_poly_lem_2 (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)] {A : ∀ v, X v → Y v → Polynomial ℚ}
    {e : ℕ} {S : ConvexMeasureNs1988 B Z W V X} {T : ConvexMeasureNs1988 B Z W V Y} (h : ∀ z w, CoreArithmeticNs682 A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  by_cases h0 : S = 0
  · rw [h0, ψ.zero]; exact tensor_liouville_le_lem_6 ..
  have hd : CoreArithmeticNs682 (IsPolyAbsLePred ((B → Z) × (B → W)) A) e (flat S) (flat T) := fun x i hi => by
    rw [prod_prop_of_sum_lem_34 (fun p => IsPolyAbsLePred _ A p (x p)) (x (.inr ())) (by simp [IsPolyAbsLePred])
      fun b hb => by simp [IsPolyAbsLePred, hb]]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := CoreArithmeticNs682.poly_sum_prod_ne_lem (IsPolyAbsLePred ((B → Z) × (B → W)) A) e (.inl (Classical.arbitrary V))
  refine core_arithmetic_le_of_log_lem_14 D hG.le fun n => ?_
  obtain ⟨L, hL, hrel⟩ := hD n
  have coreArithmeticDef_2274 := fun j => hL j (.inr ()) Sum.inr_ne_inl (fun a b => if b = a then 1 else 0)
    fun _ _ => congrArg Polynomial.C (core_arithmetic_eq_lem_6280 Iff.rfl)
  have key : S.tensorPower n = ∑ j, fun z w => tensorLiouvilleDef_120 (fun v => L j (.inl v)) (T.tensorPower n z w) := by
    funext z w x
    have := congrFun (hrel _ _ hd) (IsProdAbsSumPropPred x fun i => (fun b => z b i, fun b => w b i))
    simp only [Finset.sum_apply] at this ⊢
    refine this.trans (sum_congr rfl fun j _ => ?_)
    refine prod_prop_of_sum_lem_34 (fun p => L j p (IsProdAbsSumPropPred (E := fun p => Fin n → _) x _ p))
      (fun i => (fun b => z b i, fun b => w b i)) ?_ (fun b hb => ?_) _
    · rw [coreArithmeticDef_2274]; exact prod_eq_one fun i _ => ite_eq_left rfl
    · rw [coreArithmeticDef_2274]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have h1 : S.tensorPower n ≠ 0 := sum_ne_zero_lem_2 (T := fun _ => S) fun _ => h0
  rw [← pow, ← pow, key]
  refine (log_card_sum_le_lem_2 ψ hG _ y (fun j hj => ψ.res y ⟨_, fun _ _ _ => rfl⟩ hj) (key ▸ h1)).trans_eq ?_
  rw [Fintype.card_fin]

variable {F : LogPlacedTensorCost P}

theorem core_arithmetic_eq_lem_2204 (hF : ψ.SchemesCurvesNs66 F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T : ConvexMeasureNs1988 B Z W V X} (hT : T ≠ 0)
    {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => tensorKronecker (T z w) U : ConvexMeasureNs1988 B Z W V _) y = ψ.val T y + F.val (core_arithmetic_eq_lem_4396 U y) := by
  have e : ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B U) y = F.val (core_arithmetic_eq_lem_4396 U y) := hF U y
  rw [← e, ← ψ.mul y hT (core_arithmetic_iff_lem_528.2 hU)]
  exact tensor_liouville_eq_lem_710 ψ (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl) (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.prodPUnit _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

def coreArithmeticDef_2948 (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem log_lt_lem_18 (m : ℕ) [NeZero m] (b b' : B) : (coreArithmeticDef_2948 m b b').Nonempty := by
  unfold coreArithmeticDef_2948; split_ifs <;> simp

theorem log_eq_lem_162 (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (convexMeasureDef_462 (fun _ : A => b) (coreArithmeticDef_2948 m b)) pos = ψ.I b pos * Real.log m := by
  rw [log_card_sum_eq_lem_10 ψ _ pos (log_lt_lem_18 m b), sum_eq_single b (fun b' _ h => by simp [coreArithmeticDef_2948, h]) (by simp)]
  congr 1
  · exact core_arithmetic_eq_of_surj_lem_4 ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩
  · simp [coreArithmeticDef_2948]

theorem core_arithmetic_mem_lem_1138 {node : A → B} {MatrixLinearNs2340 : B → Finset M} {z w x} (h : convexMeasureDef_462 node MatrixLinearNs2340 z w x ≠ 0) :
    (∀ b, z b ∈ MatrixLinearNs2340 b) ∧ ∀ a, x a = z (node a) := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem log_card_le_lem_86 (hG : 0 < G) (hF : ψ.SchemesCurvesNs66 F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  classical
  let y : Option A → P := fun o => o.elim q pos
  let S : Finset (Option A) := univ.map Function.Embedding.some
  have hS : ∀ {p : Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
  let T : ConvexMeasureNs1988 B (Fin m) Unit (Option A) fun _ => Fin m := fun z w x =>
    convexMeasureDef_462 (fun _ : A => b) (coreArithmeticDef_2948 m b) z w fun a => x (some a)
  have hT : TensorLiouvilleNs146 T y (convexMeasureDef_462 (fun _ : A => b) (coreArithmeticDef_2948 m b)) pos :=
    TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) id (CoreArithmeticClosureNs.matrix_linear_prop_of_mvpoly_poly_lem (h := some) (fun _ => rfl) fun _ => id) fun _ _ _ => rfl
  have val_fld_2864 : T ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := core_arithmetic_iff_lem_264.1 (core_arithmetic_ne_zero_lem_526 (fun _ : A => b) (log_lt_lem_18 m b))
    exact core_arithmetic_iff_lem_264.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := core_arithmetic_ne_zero_of_poly_card_lem (X := fun _ : Option A => Fin m) m S (by simp [S]) none (by simp [S])
    fun _ => id
  have mid := core_arithmetic_le_of_poly_lem_2 ψ hG (S := fun z w => IsTensorLiouvillePropPred4 S none (fun _ => id) (T z w)) (fun z w => hrel (T z w)
    fun x hx => hS.2 fun u => hS.2 fun v => by
      have := (core_arithmetic_mem_lem_1138 hx).2
      exact (this u).trans (this v).symm) y
  rw [core_arithmetic_eq_lem_2204 ψ hF val_fld_2864 (core_arithmetic_ne_zero_lem_664 _), F.tensor_liouville_prop_lem_124, Fintype.card_fin, card_map, card_univ,
    F.tensor_liouville_eq_lem_158 (y' := y) (by ext p; simp [S, y, Option.exists])] at mid
  have low : TensorLiouvilleNs146 (fun z w => tensorKronecker (convexMeasureDef_462 (fun _ : Option A => b) (coreArithmeticDef_2948 m b) z w) (core_arithmetic_prop_lem_1934 (A := Fin m) S)) y
      (fun z w => IsTensorLiouvillePropPred4 S none (fun _ => id) (T z w)) y := by
    refine TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) id (CoreArithmeticClosureNs.matrix_linear_prop_of_mvpoly_poly_lem (h := id) (fun _ => rfl)
      fun o (a : Fin m × Fin m) => o.elim (0, a.1) fun _ => a) fun z w x => ?_
    simp only [tensorKronecker, IsTensorLiouvillePropPred4, T, convexMeasureDef_462, core_arithmetic_prop_lem_1934, hS, Option.forall, Option.elim, id, Equiv.refl_apply, ← ite_and]
    refine (core_arithmetic_eq_lem_3152 ?_).symm
    refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, ?_, h4⟩, h2⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    exact (h1 a).symm.trans (h4 a)
  have coeff_exists_of_mvpoly_poly_lem_32 := tensor_liouville_le_lem_220 ψ low
  rw [core_arithmetic_eq_lem_2204 ψ hF (core_arithmetic_ne_zero_lem_526 _ (log_lt_lem_18 m b)) (core_arithmetic_ne_zero_lem_664 _), log_eq_lem_162, F.tensor_liouville_prop_lem_124,
    Fintype.card_fin, F.tensor_liouville_eq_lem_158 (y' := pos) (by ext p; simp [S, y])] at coeff_exists_of_mvpoly_poly_lem_32
  have up := tensor_liouville_le_lem_220 ψ hT
  rw [log_eq_lem_162] at up
  linarith

theorem tensor_liouville_le_lem_28 (hG : 0 < G) (hF : ψ.SchemesCurvesNs66 F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  have sqrtNormIntegralDef : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_of_mul_le_mul_right (core_arithmetic_le_lem_4450 (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) sqrtNormIntegralDef
  have h := log_card_le_lem_86 ψ hG hF b pos q (2 ^ n)
  have h1 : Real.log (2 * Fintype.card A * 2 ^ n + 1 : ℕ) ≤ Real.log (2 * Fintype.card A + 1) + n * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    push_cast; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (F.log_le_lem_16 fun o : Option A => o.elim q pos)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
  linarith

theorem move (hF : ψ.SchemesCurvesNs66 F id id) [Nonempty M] (T : ConvexMeasureNs1988 B Z W V fun _ => M) (y : V → P) (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  by_cases h0 : T = 0
  · rw [h0, ψ.zero, ψ.zero, zero_add]
    exact mul_nonneg (F.tensor_liouville_eq_zero_lem_14 ..) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let y' : Option V → P := fun o => o.elim q y
  let H : (B → Z) → (B → W) → M → (Option V → M) → ℚ := fun z w a x =>
    T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨L, -, hrel⟩ := core_arithmetic_eq_lem_22608 (X := fun _ : Option V => M) (some v) none (Option.some_ne_none v) a₀
  have core_arithmetic_le_lem_4728 : TensorLiouvilleNs146 T (Function.update y v q) (fun z w => val_iff_lem_392 none (H z w)) y' := by
    refine TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) id (g := fun x o => o.elim (a₀, x v) fun u => (Function.update x v a₀ u, a₀))
      (fun o x x' h => ?_) fun z w x => by simp [val_iff_lem_392, H]
    rcases o with _ | u
    · simp only [Option.elim, h v (Function.update_self ..)]
    · by_cases hu : u = v
      · simp [hu]
      · simp only [Option.elim, Function.update_of_ne hu, h u (Function.update_of_ne hu ..)]
  have core_arithmetic_le_lem_2850 : TensorLiouvilleNs146 (fun z w => val_iff_lem_392 (some v) (H z w) : ConvexMeasureNs1988 B Z W _ _) y' T y := by
    refine TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) id (CoreArithmeticClosureNs.matrix_linear_prop_of_mvpoly_poly_lem (h := some) (fun _ => rfl)
      fun u (a : M × M) => if u = v then a.2 else a.1) fun z w x => ?_
    refine congrArg (T z w) (funext fun u => ?_)
    by_cases hu : u = v <;> simp [hu]
  have core_arithmetic_le_lem_3670 : TensorLiouvilleNs146 (fun z w => val_iff_lem_392 none (H z w) : ConvexMeasureNs1988 B Z W _ _) y'
      (fun z w => tensorKronecker (val_iff_lem_392 (some v) (H z w)) (core_arithmetic_prop_lem_1934 (A := M) {some v, none})) y' :=
    TensorLiouvilleNs146.core_arithmetic_eq_lem_18900 ⟨_, fun z w => congrFun (hrel (H z w))⟩
  have h1 : (fun z w => val_iff_lem_392 (some v) (H z w) : ConvexMeasureNs1988 B Z W _ _) ≠ 0 := fun h => (core_arithmetic_le_lem_4728.trans core_arithmetic_le_lem_3670).matrix_linear_ne_zero_lem_18 h0 (by
    funext z w x; simp only [tensorKronecker, congrFun (congrFun h z) w, Pi.zero_apply, zero_mul])
  have := tensor_liouville_le_lem_220 ψ (core_arithmetic_le_lem_4728.trans core_arithmetic_le_lem_3670)
  rw [core_arithmetic_eq_lem_2204 ψ hF h1 (core_arithmetic_ne_zero_lem_664 _), F.tensor_liouville_prop_lem_76] at this
  exact this.trans (add_le_add_left (tensor_liouville_le_lem_220 ψ core_arithmetic_le_lem_2850) _)

theorem log_card_sum_le_lem_14 (hF : ψ.SchemesCurvesNs66 F id id) [Nonempty M] (T : ConvexMeasureNs1988 B Z W V fun _ => M) (y y' : V → P) :
    ψ.val T y' ≤ ψ.val T y + (∑ v, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
  have key : ∀ s : Finset V, ψ.val T (s.piecewise y' y) ≤
      ψ.val T y + (∑ v ∈ s, F.d (y v) (y' v)) * Real.log (Fintype.card M) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s core_arithmetic_eq_lem_15176 ih =>
      have := move ψ hF T (s.piecewise y' y) v (y' v)
      rw [piecewise_eq_of_notMem _ _ _ core_arithmetic_eq_lem_15176] at this
      rw [piecewise_insert, sum_insert core_arithmetic_eq_lem_15176]
      linarith
  simpa using key univ

theorem sum_le_lem_890 (hF : ψ.SchemesCurvesNs66 F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have sqrtNormIntegralDef : 0 < Real.log 2 := Real.log_pos one_lt_two
  have := log_card_sum_le_lem_14 ψ hF (ConvexMeasureNs1988.IsCoreArithmeticNePred26 b A) pos pos'
  rw [Fintype.card_bool, Nat.cast_ofNat] at this
  rw [TensorLiouvilleExtNs.I, TensorLiouvilleExtNs.I, div_le_iff₀ sqrtNormIntegralDef, add_mul, div_mul_cancel₀ _ sqrtNormIntegralDef.ne']
  exact this

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
