module

public import Proofs.CoreArithmetic.CoreArithmeticNs3704CoreArithmeticExistsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : TensorLiouvilleExtNs P B G)


private theorem core_arithmetic_ne_zero_lem_124 {T : ConvexMeasureNs1988 B Z W V X} (h : V → V') (hT : T ≠ 0) : T.push h ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := core_arithmetic_iff_lem_264.1 hT
  exact core_arithmetic_iff_lem_264.2 ⟨z, w, fun _ => x, hx⟩

theorem tensor_liouville_le_lem_160 {S : ConvexMeasureNs1988 B Z' W' V' X'} {T : ConvexMeasureNs1988 B Z W V X} {y' : V' → P} {y : V → P}
    (h : TensorLiouvilleNs146 S y' T y) (h0 : S ≠ 0) : ψ.val S y' ≤ ψ.val T y := by
  classical
  rcases h with h | ⟨f, κ, c, K, hK, rfl⟩
  · exact absurd h h0
  have hs : coreArithmeticDef_1650 f κ c T ≠ 0 := fun e => h0 (by rw [e, core_arithmetic_eq_zero_lem_622])
  obtain ⟨-, -, x₀, -⟩ := core_arithmetic_iff_lem_264.1 hs
  obtain ⟨s, α, β, L, hα, hβ, hL⟩ := hK.matrix_le_of_card_lem_2 x₀
  subst hα hβ
  exact (ψ.push α _ h0).symm.trans_le
    ((ψ.res _ (by exact ⟨L, fun _ _ x => hL _ x⟩) (core_arithmetic_ne_zero_lem_124 α h0)).trans
    ((ψ.push β _ hs).trans_le (ψ.step _ (core_arithmetic_prop_lem_2244 f κ c T) hs)))

def matrix_eq_lem_1402 (B : Type) (c : ℚ) : ConvexMeasureNs1988 B Unit Unit Empty fun _ => Unit := ConvexMeasureNs1988.coreArithmeticDef_2494 B fun _ => c

theorem tensor_liouville_eq_zero_lem_90 (c : ℚ) (y : Empty → P) : ψ.val (matrix_eq_lem_1402 B c) y = 0 :=
  ψ.matrix_linear_prop_lem_2592 _ y fun u => u.elim

theorem tensor_liouville_prop_lem_146 (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) (y₀ : Empty → P) (z w x) :
    TensorLiouvilleNs146 (matrix_eq_lem_1402 B (T z w x)) y₀ T y := by
  classical
  refine TensorLiouvilleNs146.trans (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.refl _) id (g := fun _ => x) (fun _ _ _ _ => rfl)
    fun _ _ _ => ?_)
    (TensorLiouvilleNs146.abelian_heights_le_lem (fun b _ => w b) fun b a => if a = z b then 1 else 0)
  simp [matrix_eq_lem_1402, ConvexMeasureNs1988.coreArithmeticDef_2494, ConvexMeasureNs1988.abelian_heights_le_lem, prod_ite_zero, ← funext_iff]

open Classical in
def wittSubspaceDef_20 (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) : ConvexMeasureNs1988 B Z W V X :=
  fun z w x => if (z, w, x) = i then c else 0

theorem sum_eq_lem_1278 (T : ConvexMeasureNs1988 B Z W V X) : T = ∑ i, wittSubspaceDef_20 i (T i.1 i.2.1 i.2.2) := by
  funext z w x
  simp [wittSubspaceDef_20, Finset.sum_apply]

theorem tensor_liouville_prop_lem_136 (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) (y : V → P) (y₀ : Empty → P) :
    TensorLiouvilleNs146 (wittSubspaceDef_20 i c) y (matrix_eq_lem_1402 B c) y₀ := by
  classical
  refine Or.inr ⟨fun b _ => i.1 b, fun _ _ _ => (), fun b _ a => if a = i.2.1 b then 1 else 0,
    fun a _ => ∏ v, if a v = i.2.2 v then 1 else 0,
    Loc.sum_prod_mem_of_mvpoly_poly_lem univ fun v _ => CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := y v) fun a a' _ _ ha _ => by simp only [ha v rfl], ?_⟩
  funext z w x
  obtain ⟨z₀, w₀, x₀⟩ := i
  simp only [wittSubspaceDef_20, IsCoreArithmeticEqPred1214, coreArithmeticDef_502, coreArithmeticDef_1650, matrix_eq_lem_1402, ConvexMeasureNs1988.coreArithmeticDef_2494, Fintype.sum_unique,
    prod_ite_zero, prod_const_one,
    mem_univ, forall_const, Prod.mk.injEq]
  simp only [← funext_iff]
  split_ifs <;> simp_all [eq_comm]

theorem tensor_liouville_le_lem_6 (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) : 0 ≤ ψ.val T y := by
  by_cases hT : T = 0
  · rw [hT, ψ.zero]
  obtain ⟨z, w, x, hx⟩ := core_arithmetic_iff_lem_264.1 hT
  simpa [tensor_liouville_eq_zero_lem_90] using tensor_liouville_le_lem_160 ψ (tensor_liouville_prop_lem_146 T y (fun e => e.elim) z w x)
    (core_arithmetic_iff_lem_528.2 (Function.ne_iff.2 ⟨fun e => e.elim, hx⟩))

theorem tensor_liouville_le_lem_220 {S : ConvexMeasureNs1988 B Z' W' V' X'} {T : ConvexMeasureNs1988 B Z W V X} {y' : V' → P} {y : V → P}
    (h : TensorLiouvilleNs146 S y' T y) :
    ψ.val S y' ≤ ψ.val T y := by
  by_cases hS : S = 0
  · rw [hS, ψ.zero]
    exact tensor_liouville_le_lem_6 ψ T y
  · exact tensor_liouville_le_lem_160 ψ h hS

theorem tensor_liouville_eq_lem_710 {S : ConvexMeasureNs1988 B Z' W' V' X'} {T : ConvexMeasureNs1988 B Z W V X} {y' : V' → P} {y : V → P}
    (h : TensorLiouvilleNs146 S y' T y) (h' : TensorLiouvilleNs146 T y S y') : ψ.val S y' = ψ.val T y :=
  le_antisymm (tensor_liouville_le_lem_220 ψ h) (tensor_liouville_le_lem_220 ψ h')

theorem tensor_liouville_le_lem_64 (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B (T.abelian_heights_le_lem u θ)) y ≤ ψ.val T y :=
  tensor_liouville_le_lem_220 ψ (TensorLiouvilleNs146.abelian_heights_le_lem u θ)

theorem exp_sum_le_lem_30 {ι : Type} (t : Finset ι) (T : ι → ConvexMeasureNs1988 B Z W V X) (y : V → P) {e : ℝ}
    (he : 0 ≤ e)
    (h : ∀ i ∈ t, T i ≠ 0 → Real.exp (ψ.val (T i) y / G) ≤ e) (h0 : ∑ i ∈ t, T i ≠ 0) :
    Real.exp (ψ.val (∑ i ∈ t, T i) y / G) ≤ t.card * e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at h0
  | insert a s ha ih =>
    have ih := fun h0 => ih (fun i hi => h i (mem_insert_of_mem hi)) h0
    rw [sum_insert ha] at h0 ⊢
    rw [card_insert_of_notMem ha, Nat.cast_succ]
    by_cases hA : T a = 0
    · rw [hA, zero_add] at h0 ⊢
      linarith [ih h0]
    by_cases hR : ∑ i ∈ s, T i = 0
    · rw [hR, add_zero]
      linarith [h a (mem_insert_self a s) hA, mul_nonneg s.card.cast_nonneg he]
    linarith [ψ.add y hA hR h0, h a (mem_insert_self a s) hA, ih hR]

theorem log_card_sum_le_lem_2 (hG : 0 < G) {ι : Type} [Fintype ι] (T : ι → ConvexMeasureNs1988 B Z W V X) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → ψ.val (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    ψ.val (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have := exp_sum_le_lem_30 ψ univ T y (Real.exp_pos (s / G)).le
    (fun i _ hi => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i hi) hG.le)) h0
  rw [card_univ, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hG, add_mul,
    div_mul_cancel₀ s hG.ne'] at this
  linarith

theorem val_le_lem_2 (hG : 0 < G) (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) :
    ψ.val T y ≤ G * Real.log (Fintype.card ((B → Z) × (B → W) × (∀ v, X v))) := by
  by_cases hT : T = 0
  · rw [hT, ψ.zero]
    exact mul_nonneg hG.le (Real.log_natCast_nonneg _)
  rw [sum_eq_lem_1278 T] at hT ⊢
  simpa using log_card_sum_le_lem_2 ψ hG _ y (s := 0)
    (fun i _ => (tensor_liouville_le_lem_220 ψ (tensor_liouville_prop_lem_136 i _ y fun e => e.elim)).trans (tensor_liouville_eq_zero_lem_90 ψ _ _).le) hT

theorem core_arithmetic_ne_zero_lem_108 {Y : V → Type} {S : ConvexMeasureNs1988 B Z W V X} {T : ConvexMeasureNs1988 B Z' W' V Y}
    (hS : S ≠ 0) (hT : T ≠ 0) : S.tensorKronecker T ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := core_arithmetic_iff_lem_264.1 hS
  obtain ⟨z', w', x', hx'⟩ := core_arithmetic_iff_lem_264.1 hT
  exact core_arithmetic_iff_lem_264.2 ⟨fun b => (z b, z' b), fun b => (w b, w' b), fun v => (x v, x' v),
    mul_ne_zero hx hx'⟩

theorem tensor_liouville_prop_lem_56 {Y : V → Type} [∀ v, Fintype (Y v)] (S : ConvexMeasureNs1988 B Z W V X) (T : ConvexMeasureNs1988 B Z' W' V Y)
    (y : V → P) :
    TensorLiouvilleNs146 (S.tensorKronecker T) y (IsCoreArithmeticIffPred76 S T) (Sum.elim y y) :=
  TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.refl _) id (g := fun a => core_arithmetic_exists_of_log_surj_lem (fun v => (a v).1) fun v => (a v).2)
    (by rintro (v | v) a a' H <;> simp only [core_arithmetic_exists_of_log_surj_lem, H v rfl]) fun _ _ _ => rfl

theorem tensor_liouville_prop_lem_174 {Y : V → Type} [∀ v, Fintype (Y v)] (S : ConvexMeasureNs1988 B Z W V X) (T : ConvexMeasureNs1988 B Z' W' V Y)
    (y : V → P) :
    TensorLiouvilleNs146 (IsCoreArithmeticIffPred76 S T) (Sum.elim y y) (S.tensorKronecker T) y :=
  TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.refl _) id (g := fun a v => (a (.inl v), a (.inr v)))
    (fun v _ _ H => Prod.ext (H (.inl v) rfl) (H (.inr v) rfl)) fun _ _ _ => rfl

theorem tensor_liouville_eq_lem_66 (h : V → V') (T : ConvexMeasureNs1988 B Z W V X) (y : V' → P) : TensorLiouvilleNs146 (T.push h) y T (y ∘ h) :=
  TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.refl _) id (CoreArithmeticClosureNs.matrix_linear_prop_of_mvpoly_poly_lem (fun _ => rfl) fun v (a : ∀ v, X v) => a v)
    fun _ _ _ => rfl

theorem tensor_liouville_prop_lem_10 (h : V → V') (T : ConvexMeasureNs1988 B Z W V X) (y : V' → P) : TensorLiouvilleNs146 T (y ∘ h) (T.push h) y := by
  by_cases hT : T = 0
  · exact Or.inl hT
  obtain ⟨-, -, x₀, -⟩ := core_arithmetic_iff_lem_264.1 hT
  refine TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.refl _) id (g := MatrixLinearNs2798 h x₀) (fun v a a' H => funext fun u => ?_)
    fun _ _ x => ?_
  · unfold MatrixLinearNs2798
    split_ifs with e
    exacts [H u (by simp [e]), rfl]
  · simp [ConvexMeasureNs1988.push, PlacedTensorLiouville.push, MatrixLinearNs2798]

theorem tensor_liouville_eq_lem_624 {S : ConvexMeasureNs1988 B Z W V X} {T : ConvexMeasureNs1988 B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0)
    (y : V → P) (y' : V' → P) : ψ.val (IsCoreArithmeticIffPred76 S T) (Sum.elim y y') = ψ.val S y + ψ.val T y' := by
  have := ψ.mul (Sum.elim y y') (core_arithmetic_ne_zero_lem_124 Sum.inl hS) (core_arithmetic_ne_zero_lem_124 Sum.inr hT)
  rw [ψ.push _ _ hS, ψ.push _ _ hT] at this
  exact (tensor_liouville_eq_lem_710 ψ (((tensor_liouville_prop_lem_10 Sum.inl S _).core_arithmetic_prop_lem_688.trans
    (tensor_liouville_prop_lem_10 Sum.inr T _).abs_eq_lem_612).trans
    (tensor_liouville_prop_lem_174 _ _ _)) ((tensor_liouville_prop_lem_56 _ _ _).trans ((tensor_liouville_eq_lem_66 Sum.inr T _).abs_eq_lem_612.trans
    (tensor_liouville_eq_lem_66 Sum.inl S _).core_arithmetic_prop_lem_688))).trans this

def IsProdNeZeroPred4 {n : ℕ} (T : Fin n → ConvexMeasureNs1988 B Z W V X) :
    ConvexMeasureNs1988 B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x => ∏ i, T i (fun b => z b i) (fun b => w b i) fun v => x v i

theorem sum_ne_zero_lem_2 {n : ℕ} {T : Fin n → ConvexMeasureNs1988 B Z W V X} (h : ∀ i, T i ≠ 0) : IsProdNeZeroPred4 T ≠ 0 := by
  choose z w x hx using fun i => core_arithmetic_iff_lem_264.1 (h i)
  exact core_arithmetic_iff_lem_264.2 ⟨fun b i => z i b, fun b i => w i b, fun v i => x i v,
    prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem sum_eq_lem_1716 {n : ℕ} (T : Fin n → ConvexMeasureNs1988 B Z W V X) (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (IsProdNeZeroPred4 T) y = ∑ i, ψ.val (T i) y := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    refine le_antisymm ((tensor_liouville_le_lem_220 ψ (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.ofUnique _ Unit) (fun _ => ())
      (g := fun _ e => e.elim) (fun v => v.elim) fun _ _ _ => ?_
      : TensorLiouvilleNs146 _ _ (matrix_eq_lem_1402 B 1) fun e => e.elim)).trans
      (tensor_liouville_eq_zero_lem_90 ψ 1 _).le) (tensor_liouville_le_lem_6 ψ _ y)
    simp [IsProdNeZeroPred4, matrix_eq_lem_1402, ConvexMeasureNs1988.coreArithmeticDef_2494]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih _ fun i => h _, ← ψ.mul y (h 0) (sum_ne_zero_lem_2 fun i => h _)]
    refine tensor_liouville_eq_lem_710 ψ (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Fin.consEquiv fun _ => Z).symm (fun a => (a 0, Fin.tail a))
      (CoreArithmeticClosureNs.matrix_linear_prop_of_mvpoly_poly_lem (h := id) (fun _ => rfl) fun v (a : Fin (n + 1) → X v) => (a 0, Fin.tail a))
      fun _ _ _ => ?_)
      (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Fin.consEquiv fun _ => Z) (fun a => Fin.cons a.1 a.2)
      (CoreArithmeticClosureNs.matrix_linear_prop_of_mvpoly_poly_lem (h := id) (fun _ => rfl) fun v (a : X v × (Fin n → X v)) =>
        (Fin.cons a.1 a.2 : Fin (n + 1) → X v)) fun _ _ _ => ?_) <;>
    simp [IsProdNeZeroPred4, ConvexMeasureNs1988.tensorKronecker, PlacedTensorLiouville.tensorKronecker, Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]

theorem pow (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.tensorPower n) y = n * ψ.val T y := by
  by_cases hT : T = 0
  · subst hT
    rcases n with _ | n
    · exact (sum_eq_lem_1716 ψ (fun _ => (0 : ConvexMeasureNs1988 B Z W V X)) Fin.elim0 y).trans (by simp)
    · have : (0 : ConvexMeasureNs1988 B Z W V X).tensorPower (n + 1) = 0 := by
        funext z w x
        simp [ConvexMeasureNs1988.tensorPower, Fin.prod_univ_succ]
      simp [this, ψ.zero]
  · rw [show T.tensorPower n = IsProdNeZeroPred4 fun _ => T from rfl, sum_eq_lem_1716 ψ _ fun _ => hT]
    simp

theorem tendsto_eq_lem_416 {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → TensorLiouvilleExtNs P B G) :
    ∃ ψ : TensorLiouvilleExtNs P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : ConvexMeasureNs1988 B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) := by
  have key : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
      [∀ v, Fintype (X v)] (T : ConvexMeasureNs1988 B Z W V X) (y : V → P),
      Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (limUnder 𝒰 fun i => (Ψ i).val T y)) := fun T y => by
    obtain ⟨L, -, hL⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun i => (Ψ i).val T y)
      (Ultrafilter.mem_map.2 (Filter.univ_mem' fun i => ⟨tensor_liouville_le_lem_6 (Ψ i) T y, val_le_lem_2 (Ψ i) hG T y⟩))
    exact tendsto_nhds_limUnder ⟨L, by rwa [Ultrafilter.coe_map] at hL⟩
  refine ⟨⟨fun T y => limUnder 𝒰 fun i => (Ψ i).val T y, fun y => ?_, fun y hr h0 => ?_,
    fun y hr h0 => ?_, fun y hS hT => ?_, fun h T y hT => ?_, fun T y hy => ?_,
    fun y hS hT h0 => ?_⟩, key⟩
  · exact tendsto_nhds_unique (key 0 y) (tendsto_const_nhds.congr fun i => ((Ψ i).zero y).symm)
  · exact le_of_tendsto_of_tendsto' (key _ y) (key _ y) fun i => (Ψ i).res y hr h0
  · exact le_of_tendsto_of_tendsto' (key _ y) (key _ y) fun i => (Ψ i).step y hr h0
  · exact tendsto_nhds_unique (key _ y)
      (((key _ y).add (key _ y)).congr fun i => ((Ψ i).mul y hS hT).symm)
  · exact tendsto_nhds_unique (key _ y)
      ((key _ (y ∘ h)).congr fun i => ((Ψ i).push h y hT).symm)
  · exact tendsto_nhds_unique (key _ y)
      (tendsto_const_nhds.congr fun i => ((Ψ i).matrix_linear_prop_lem_2592 T y hy).symm)
  · exact le_of_tendsto_of_tendsto' ((key _ y).div_const G).rexp
      (((key _ y).div_const G).rexp.add ((key _ y).div_const G).rexp)
      fun i => (Ψ i).add y hS hT h0

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
