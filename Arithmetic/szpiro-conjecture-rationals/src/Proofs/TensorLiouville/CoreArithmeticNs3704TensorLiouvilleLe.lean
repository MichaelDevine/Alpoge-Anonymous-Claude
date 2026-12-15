module

public import Proofs.CoreArithmetic.CoreArithmeticNs3704CoreArithmeticExists

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : TensorLiouvilleExtNs P B G)

theorem tensor_liouville_le_lem_160 {S : ConvexMeasureNs1988 B Z' W' V' X'} {T : ConvexMeasureNs1988 B Z W V X} {y' : V' → P} {y : V → P} (h : TensorLiouvilleNs146 S y' T y)
    (h0 : S ≠ 0) : ψ.val S y' ≤ ψ.val T y := by
  classical
  obtain ⟨f, κ, c, K, hK, rfl⟩ := h.resolve_left h0
  have h1 : coreArithmeticDef_1650 f κ c T ≠ 0 := fun h => h0 (by rw [h, core_arithmetic_eq_zero_lem_622])
  obtain ⟨-, -, x₀, -⟩ := core_arithmetic_iff_lem_264.1 h1
  obtain ⟨s, α, β, L, rfl, rfl, H⟩ := hK.matrix_le_of_card_lem_2 x₀
  refine le_trans ?_ (ψ.step _ (core_arithmetic_prop_lem_2244 f κ c T) h1)
  rw [← ψ.push α _ h0, ← ψ.push β _ h1]
  refine ψ.res _ ⟨L, fun z w x => H _ x⟩ ?_
  obtain ⟨z, w, x, hx⟩ := core_arithmetic_iff_lem_264.1 h0
  exact core_arithmetic_iff_lem_264.2 ⟨z, w, fun _ => x, hx⟩

def matrix_eq_lem_1402 (B : Type) (c : ℚ) : ConvexMeasureNs1988 B Unit Unit Empty fun _ => Unit := ConvexMeasureNs1988.coreArithmeticDef_2494 B fun _ => c

theorem tensor_liouville_eq_zero_lem_90 (c : ℚ) (y : Empty → P) : ψ.val (matrix_eq_lem_1402 B c) y = 0 := ψ.matrix_linear_prop_lem_2592 _ _ fun u => u.elim

theorem tensor_liouville_prop_lem_146 (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) (y₀ : Empty → P) (z w x) :
    TensorLiouvilleNs146 (matrix_eq_lem_1402 B (T z w x)) y₀ T y := by
  classical
  refine TensorLiouvilleNs146.trans ?_ (TensorLiouvilleNs146.abelian_heights_le_lem (fun b _ => w b) fun b a => if a = z b then 1 else 0)
  refine TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) id (g := fun _ => x) (fun _ _ _ _ => rfl) fun _ _ _ => ?_
  simp only [matrix_eq_lem_1402, ConvexMeasureNs1988.coreArithmeticDef_2494, ConvexMeasureNs1988.abelian_heights_le_lem, prod_ite_zero, prod_const_one, mem_univ, forall_const, ← funext_iff]
  simp

open Classical in
def wittSubspaceDef_20 (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) : ConvexMeasureNs1988 B Z W V X :=
  fun z w x => if (z, w, x) = i then c else 0

theorem sum_eq_lem_1278 (T : ConvexMeasureNs1988 B Z W V X) : T = ∑ i, wittSubspaceDef_20 i (T i.1 i.2.1 i.2.2) := by
  funext z w x
  simp [wittSubspaceDef_20, Finset.sum_apply]

theorem tensor_liouville_prop_lem_136 (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) (y : V → P) (y₀ : Empty → P) :
    TensorLiouvilleNs146 (wittSubspaceDef_20 i c) y (matrix_eq_lem_1402 B c) y₀ := by
  classical
  obtain ⟨z, w, x⟩ := i
  refine Or.inr ⟨fun b _ => z b, fun _ _ _ => (), fun b _ a => if a = w b then 1 else 0,
    fun a _ => ∏ v, if a v = x v then 1 else 0,
    Loc.sum_prod_mem_of_mvpoly_poly_lem _ fun v _ => CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := y v) fun a a' _ _ h _ => by rw [h v rfl], ?_⟩
  funext z' w' x'
  simp only [wittSubspaceDef_20, IsCoreArithmeticEqPred1214, coreArithmeticDef_502, coreArithmeticDef_1650, matrix_eq_lem_1402, ConvexMeasureNs1988.coreArithmeticDef_2494, prod_ite_zero, prod_const_one, mem_univ, forall_const,
    ← funext_iff, Fintype.sum_unique, Prod.ext_iff, eq_comm (a := z)]
  by_cases hz : z' = z <;> by_cases hw : w' = w <;> by_cases hx : x' = x <;> simp [hz, hw, hx]

theorem tensor_liouville_le_lem_6 (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) : 0 ≤ ψ.val T y := by
  by_cases h0 : T = 0
  · rw [h0, ψ.zero]
  obtain ⟨z, w, x, h⟩ := core_arithmetic_iff_lem_264.1 h0
  rw [← tensor_liouville_eq_zero_lem_90 ψ (T z w x) Empty.elim]
  exact tensor_liouville_le_lem_160 ψ (tensor_liouville_prop_lem_146 T y _ z w x) (core_arithmetic_iff_lem_264.2 ⟨default, default, default, h⟩)

theorem tensor_liouville_le_lem_220 {S : ConvexMeasureNs1988 B Z' W' V' X'} {T : ConvexMeasureNs1988 B Z W V X} {y' : V' → P} {y : V → P} (h : TensorLiouvilleNs146 S y' T y) :
    ψ.val S y' ≤ ψ.val T y := by
  by_cases h0 : S = 0
  · rw [h0, ψ.zero]; exact tensor_liouville_le_lem_6 ψ T y
  · exact tensor_liouville_le_lem_160 ψ h h0

theorem tensor_liouville_eq_lem_710 {S : ConvexMeasureNs1988 B Z' W' V' X'} {T : ConvexMeasureNs1988 B Z W V X} {y' : V' → P} {y : V → P} (h : TensorLiouvilleNs146 S y' T y)
    (h' : TensorLiouvilleNs146 T y S y') : ψ.val S y' = ψ.val T y := le_antisymm (tensor_liouville_le_lem_220 ψ h) (tensor_liouville_le_lem_220 ψ h')

theorem tensor_liouville_le_lem_64 (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B (T.abelian_heights_le_lem u θ)) y ≤ ψ.val T y := tensor_liouville_le_lem_220 ψ (TensorLiouvilleNs146.abelian_heights_le_lem u θ)

theorem exp_sum_le_lem_30 {ι : Type} (t : Finset ι) (T : ι → ConvexMeasureNs1988 B Z W V X) (y : V → P) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i ∈ t, T i ≠ 0 → Real.exp (ψ.val (T i) y / G) ≤ e) (h0 : ∑ i ∈ t, T i ≠ 0) :
    Real.exp (ψ.val (∑ i ∈ t, T i) y / G) ≤ t.card * e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at h0
  | insert i t hi ih =>
    rw [sum_insert hi] at h0 ⊢
    rw [card_insert_of_notMem hi]
    push_cast
    have ih' := ih fun j hj => h j (mem_insert_of_mem hj)
    have hi' := h i (mem_insert_self ..)
    have ht : 0 ≤ (t.card : ℝ) * e := by positivity
    by_cases h1 : T i = 0
    · rw [h1, zero_add] at h0 ⊢; linarith [ih' h0]
    by_cases h2 : ∑ i ∈ t, T i = 0
    · rw [h2, add_zero]; linarith [hi' h1]
    linarith [ψ.add y h1 h2 h0, ih' h2, hi' h1]

theorem log_card_sum_le_lem_2 (hG : 0 < G) {ι : Type} [Fintype ι] (T : ι → ConvexMeasureNs1988 B Z W V X) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → ψ.val (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    ψ.val (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  have key := exp_sum_le_lem_30 ψ univ T y (Real.exp_pos (s / G)).le
    (fun i _ hi => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i hi) hG.le)) h0
  have hc : (0 : ℝ) < Fintype.card ι := by
    rcases isEmpty_or_nonempty ι with _ | _
    · simp at h0
    · exact_mod_cast Fintype.card_pos
  rw [card_univ, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hG, add_mul,
    div_mul_cancel₀ _ hG.ne'] at key
  linarith

theorem val_le_lem_2 (hG : 0 < G) (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) :
    ψ.val T y ≤ G * Real.log (Fintype.card ((B → Z) × (B → W) × (∀ v, X v))) := by
  by_cases h0 : T = 0
  · rw [h0, ψ.zero]; exact mul_nonneg hG.le (Real.log_natCast_nonneg _)
  have := log_card_sum_le_lem_2 ψ hG (fun i => wittSubspaceDef_20 i (T i.1 i.2.1 i.2.2)) y (s := 0)
    (fun i _ => (tensor_liouville_le_lem_220 ψ (tensor_liouville_prop_lem_136 i _ y Empty.elim)).trans (tensor_liouville_eq_zero_lem_90 ψ _ _).le) (by rwa [← sum_eq_lem_1278])
  rwa [← sum_eq_lem_1278, zero_add] at this

theorem core_arithmetic_ne_zero_lem_108 {Y : V → Type} {S : ConvexMeasureNs1988 B Z W V X} {T : ConvexMeasureNs1988 B Z' W' V Y} (hS : S ≠ 0) (hT : T ≠ 0) :
    S.tensorKronecker T ≠ 0 := by
  obtain ⟨z, w, a, ha⟩ := core_arithmetic_iff_lem_264.1 hS
  obtain ⟨z', w', b, hb⟩ := core_arithmetic_iff_lem_264.1 hT
  exact core_arithmetic_iff_lem_264.2 ⟨fun n => (z n, z' n), fun n => (w n, w' n), fun v => (a v, b v), mul_ne_zero ha hb⟩

theorem tensor_liouville_prop_lem_56 {Y : V → Type} [∀ v, Fintype (Y v)] (S : ConvexMeasureNs1988 B Z W V X) (T : ConvexMeasureNs1988 B Z' W' V Y) (y : V → P) :
    TensorLiouvilleNs146 (S.tensorKronecker T) y (IsCoreArithmeticIffPred76 S T) (Sum.elim y y) :=
  TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) id (g := fun a => core_arithmetic_exists_of_log_surj_lem (fun v => (a v).1) fun v => (a v).2)
    (fun v a a' H => by rcases v with v | v <;> simp [H v rfl]) fun _ _ _ => rfl

theorem tensor_liouville_prop_lem_174 {Y : V → Type} [∀ v, Fintype (Y v)] (S : ConvexMeasureNs1988 B Z W V X) (T : ConvexMeasureNs1988 B Z' W' V Y) (y : V → P) :
    TensorLiouvilleNs146 (IsCoreArithmeticIffPred76 S T) (Sum.elim y y) (S.tensorKronecker T) y :=
  TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) id (g := fun a v => (a (.inl v), a (.inr v)))
    (fun v a a' H => by simp only [H (.inl v) rfl, H (.inr v) rfl]) fun _ _ _ => rfl

theorem tensor_liouville_eq_lem_66 (h : V → V') (T : ConvexMeasureNs1988 B Z W V X) (y : V' → P) : TensorLiouvilleNs146 (T.push h) y T (y ∘ h) :=
  TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) id (CoreArithmeticClosureNs.matrix_linear_prop_of_mvpoly_poly_lem (h := h) (fun _ => rfl) fun v (a : ∀ v, X v) => a v) fun _ _ _ => rfl

theorem tensor_liouville_prop_lem_10 (h : V → V') (T : ConvexMeasureNs1988 B Z W V X) (y : V' → P) : TensorLiouvilleNs146 T (y ∘ h) (T.push h) y := by
  by_cases h0 : T = 0
  · exact Or.inl h0
  obtain ⟨-, -, x₀, -⟩ := core_arithmetic_iff_lem_264.1 h0
  refine TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) id (g := fun a => MatrixLinearNs2798 h x₀ a) (fun v' a a' H => funext fun v => ?_) fun _ _ _ => ?_
  · by_cases core_arithmetic_eq_lem_15176 : h v = v'
    · simp only [MatrixLinearNs2798, core_arithmetic_eq_lem_15176, ite_true]; exact H v (congrArg y core_arithmetic_eq_lem_15176)
    · simp only [MatrixLinearNs2798, core_arithmetic_eq_lem_15176, ite_false]
  · simp [ConvexMeasureNs1988.push, PlacedTensorLiouville.push, MatrixLinearNs2798]

theorem tensor_liouville_eq_lem_624 {S : ConvexMeasureNs1988 B Z W V X} {T : ConvexMeasureNs1988 B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) (y : V → P) (y' : V' → P) :
    ψ.val (IsCoreArithmeticIffPred76 S T) (Sum.elim y y') = ψ.val S y + ψ.val T y' := by
  have l := tensor_liouville_prop_lem_10 (Sum.inl : V → V ⊕ V') S (Sum.elim y y')
  have r := tensor_liouville_prop_lem_10 (Sum.inr : V' → V ⊕ V') T (Sum.elim y y')
  have := ψ.mul (Sum.elim y y') (l.matrix_linear_ne_zero_lem_18 hS) (r.matrix_linear_ne_zero_lem_18 hT)
  rw [ψ.push _ _ hS, ψ.push _ _ hT] at this
  refine Eq.trans (tensor_liouville_eq_lem_710 ψ ?_ ?_) this
  · exact (l.core_arithmetic_prop_lem_688.trans r.abs_eq_lem_612).trans (tensor_liouville_prop_lem_174 ..)
  · exact (tensor_liouville_prop_lem_56 ..).trans ((tensor_liouville_eq_lem_66 ..).core_arithmetic_prop_lem_688.trans (tensor_liouville_eq_lem_66 ..).abs_eq_lem_612)

def IsProdNeZeroPred4 {n : ℕ} (T : Fin n → ConvexMeasureNs1988 B Z W V X) : ConvexMeasureNs1988 B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x => ∏ i, T i (fun b => z b i) (fun b => w b i) fun v => x v i

theorem sum_ne_zero_lem_2 {n : ℕ} {T : Fin n → ConvexMeasureNs1988 B Z W V X} (h : ∀ i, T i ≠ 0) : IsProdNeZeroPred4 T ≠ 0 := by
  choose z w x hx using fun i => core_arithmetic_iff_lem_264.1 (h i)
  exact core_arithmetic_iff_lem_264.2 ⟨fun b i => z i b, fun b i => w i b, fun v i => x i v, prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem sum_eq_lem_1716 {n : ℕ} (T : Fin n → ConvexMeasureNs1988 B Z W V X) (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (IsProdNeZeroPred4 T) y = ∑ i, ψ.val (T i) y := by
  induction n with
  | zero =>
    refine le_antisymm ?_ (tensor_liouville_le_lem_6 ..)
    refine (tensor_liouville_le_lem_220 ψ ?_).trans (tensor_liouville_eq_zero_lem_90 ψ 1 Empty.elim).le
    exact TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
      simp [IsProdNeZeroPred4, matrix_eq_lem_1402, ConvexMeasureNs1988.coreArithmeticDef_2494]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih _ fun i => h i.succ, ← ψ.mul y (h 0) (sum_ne_zero_lem_2 fun i => h i.succ)]
    refine tensor_liouville_eq_lem_710 ψ ?_ ?_
    · refine TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Fin.consEquiv fun _ => Z).symm (fun w => (w 0, Fin.tail w))
        (CoreArithmeticClosureNs.matrix_linear_prop_of_mvpoly_poly_lem (h := id) (fun _ => rfl) fun v (a : Fin (n + 1) → X v) => (a 0, Fin.tail a)) fun _ _ _ => ?_
      simp only [IsProdNeZeroPred4, Fin.prod_univ_succ]; rfl
    · refine TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Fin.consEquiv fun _ => Z) (fun w => Fin.cons w.1 w.2)
        (CoreArithmeticClosureNs.matrix_linear_prop_of_mvpoly_poly_lem (h := id) (fun _ => rfl) fun v (a : X v × (Fin n → X v)) => Fin.cons a.1 a.2)
        fun _ _ _ => ?_
      simp only [IsProdNeZeroPred4, Fin.prod_univ_succ]; rfl

theorem pow (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.tensorPower n) y = n * ψ.val T y := by
  by_cases h0 : T = 0
  · rcases n with _ | n
    · exact (sum_eq_lem_1716 ψ (fun _ : Fin 0 => T) Fin.elim0 y).trans (by simp)
    · have : T.tensorPower (n + 1) = 0 := by funext z w x; simp [h0, ConvexMeasureNs1988.tensorPower]
      rw [this, h0, ψ.zero, ψ.zero, mul_zero]
  · exact (sum_eq_lem_1716 ψ (fun _ : Fin n => T) (fun _ => h0) y).trans (by simp)

theorem tendsto_eq_lem_416 {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → TensorLiouvilleExtNs P B G) : ∃ ψ : TensorLiouvilleExtNs P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : ConvexMeasureNs1988 B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) := by
  have lim : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
      [∀ v, Fintype (X v)] (T : ConvexMeasureNs1988 B Z W V X) (y : V → P),
      ∃ a, Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 a) := fun T y => by
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun i => (Ψ i).val T y)
      (le_principal_iff.2 (mem_map.2 (univ_mem' fun i => ⟨tensor_liouville_le_lem_6 (Ψ i) T y, val_le_lem_2 (Ψ i) hG T y⟩)))
    exact ⟨a, ha⟩
  choose val lim using @lim
  have ex : ∀ {f : ι → ℝ} {a}, Tendsto f 𝒰 (𝓝 a) →
      Tendsto (fun i => Real.exp (f i / G)) 𝒰 (𝓝 (Real.exp (a / G))) := fun h => (h.div_const G).rexp
  refine ⟨⟨@val, fun y => ?_, fun y h h0 => ?_, fun y h h0 => ?_, fun y hS hT => ?_, fun h _ y h0 => ?_,
    fun T y h => ?_, fun y hS hT h => ?_⟩, @lim⟩
  · exact tendsto_nhds_unique (lim _ y) (by simp only [TensorLiouvilleExtNs.zero]; exact tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto' (lim _ y) (lim _ y) fun i => (Ψ i).res y h h0
  · exact le_of_tendsto_of_tendsto' (lim _ y) (lim _ y) fun i => (Ψ i).step y h h0
  · exact tendsto_nhds_unique (lim _ y) (by simp only [TensorLiouvilleExtNs.mul _ y hS hT]; exact (lim _ y).add (lim _ y))
  · exact tendsto_nhds_unique (lim _ y) (by simp only [TensorLiouvilleExtNs.push _ h y h0]; exact lim _ _)
  · exact tendsto_nhds_unique (lim _ y) (by simp only [TensorLiouvilleExtNs.matrix_linear_prop_lem_2592 _ T y h]; exact tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto' (ex (lim _ y)) ((ex (lim _ y)).add (ex (lim _ y)))
      fun i => (Ψ i).add y hS hT h

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
