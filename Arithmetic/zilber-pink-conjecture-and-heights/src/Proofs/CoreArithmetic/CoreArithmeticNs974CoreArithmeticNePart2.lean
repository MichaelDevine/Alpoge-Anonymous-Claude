module

public import Proofs.CoreArithmetic.CoreArithmeticNs974CompressCoreArithmeticEqPart2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs974CombinatoricsGraph1496Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
open CoreArithmeticNs3752
open Flat (PolynomialRingsNs1990)
variable (F : Flat) (a : CoreArithmeticNs3752) {M : Type} (v₀ : a.V) (c : a.X v₀ → M)

open Classical in
theorem core_arithmetic_ne_zero_lem_740 {a : CoreArithmeticNs3752} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ}
    {z : ∀ v, Fin n → a.X v} (hz : (convexMeasureDef_462 a v₀ c n k).T z ≠ 0) : card_le_of_mvpoly_poly_lem_20 c (z v₀) = k ∧ tensorPower n a.T z ≠ 0 :=
        by
  dsimp only [convexMeasureDef_462] at hz
  split_ifs at hz with h
  exacts [⟨h, hz⟩, absurd rfl hz]

theorem core_arithmetic_le_lem_4756 (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (convexMeasureDef_462 a v₀ c n k).T ≠ 0) :
    (convexMeasureDef_462 a v₀ c n k).IsMatrixDetNeZeroPred8 F ≤ n * a.IsMatrixDetNeZeroPred8 F :=
  (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F (CoreArithmeticNs24.convex_measure_prop_lem_1706 (a := convexMeasureDef_462 a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h : v = v₀, card_le_of_mvpoly_poly_lem_20 c (h ▸ x) = k) (fun _ x => x) (fun _ hz => ite_eq_left (hz v₀
        rfl))
    (fun _ hz v core_arithmetic_eq_lem_15176 => by subst v; exact (core_arithmetic_ne_zero_lem_740 hz).1) fun _ _ => le_rfl) h).trans (sum_eq_lem_1736 F
        ha n).le

theorem sum_eq_lem_1388 (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.coreArithmeticDef_2944 v₀ g).witt_subspace_eq_lem_40 x = a.witt_subspace_eq_lem_40 x + g (x v₀) :=
    by
  show ∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.polynomial_rings_lt_lem_158 = ∑ v, a.wt v (x v) +
      a.polynomial_rings_lt_lem_158 + _
  rw [sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _)]
  ring

variable [Fintype M]

theorem sum_eq_lem_220 (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (convexMeasureDef_462 a v₀ c n k).T ≠ 0) :
    (convexMeasureDef_462 (a.coreArithmeticDef_2944 v₀ fun x => g (c x)) v₀ c n k).IsMatrixDetNeZeroPred8 F = (convexMeasureDef_462 a v₀ c n k).IsMatrixDetNeZeroPred8 F + ∑ m, k m * g m := by
  have e (z : ∀ v, Fin n → a.X v) (hz : (convexMeasureDef_462 a v₀ c n k).T z ≠ 0) :
      (convexMeasureDef_462 (a.coreArithmeticDef_2944 v₀ fun x => g (c x)) v₀ c n k).witt_subspace_eq_lem_40 z = ((convexMeasureDef_462 a v₀ c n k).up (∑ m, k m * g
          m)).witt_subspace_eq_lem_40 z := by
    rw [show ((convexMeasureDef_462 a v₀ c n k).up _).witt_subspace_eq_lem_40 z = (pow a n).witt_subspace_eq_lem_40 z + _ from (add_assoc _ _ _).symm]
    change (pow (a.coreArithmeticDef_2944 v₀ fun x => g (c x)) n).witt_subspace_eq_lem_40 z = _
    rw [sum_eq_lem_1304]
    refine (sum_eq_lem_1304 (a.coreArithmeticDef_2944 v₀ fun x => g (c x)) n z).trans ?_
    refine (sum_congr rfl fun i _ => sum_eq_lem_1388 a v₀ (fun x => g (c x)) fun v => z v i).trans ?_
    rw [sum_add_distrib, sum_eq_lem_1362 c (z v₀) g, (core_arithmetic_ne_zero_lem_740 hz).1]
    simp only [mul_comm]
  have s₁ : (convexMeasureDef_462 (a.coreArithmeticDef_2944 v₀ fun x => g (c x)) v₀ c n k).CoreArithmeticNs24 ((convexMeasureDef_462 a v₀ c n k).up (∑ m, k m * g
      m)) :=
    CoreArithmeticNs24.convex_measure_prop_lem_1706 id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
        ⟨⟩)
      fun z hz => (e z hz).le
  have s₂ : ((convexMeasureDef_462 a v₀ c n k).up (∑ m, k m * g m)).CoreArithmeticNs24 (convexMeasureDef_462 (a.coreArithmeticDef_2944 v₀ fun x => g (c x)) v₀ c n
      k) :=
    CoreArithmeticNs24.convex_measure_prop_lem_1706 id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
        ⟨⟩)
      fun z hz => (e z hz).ge
  exact le_antisymm ((CoreArithmeticNs24.combinatorics_graph_le_lem_76 F s₁ h).trans_eq (add_assoc _ _ _).symm)
    ((add_assoc _ _ _).trans_le (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F s₂ h))

variable (Y : M → CoreArithmeticNs3752)

theorem sum_eq_lem_484 (z : ∀ v, (a.coreArithmeticDef_46 v₀ c Y).X v) : (a.coreArithmeticDef_46 v₀ c Y).witt_subspace_eq_lem_40 z =
    a.witt_subspace_eq_lem_40 (fun v => z (.inl v)) +
      ((Y (c (z (.inl v₀)))).polynomial_rings_lt_lem_158 + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have e := sum_eq_lem_1388 a v₀ (fun x => (Y (c x)).polynomial_rings_lt_lem_158) fun v => z (.inl v)
  refine (congrArg (· + a.polynomial_rings_lt_lem_158) (Fintype.sum_sum_type fun v => (a.coreArithmeticDef_46 v₀ c Y).wt v (z v))).trans ?_
  exact (add_right_comm _ _ _).trans ((congrArg (· + _) e).trans (add_assoc _ _ _))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.coreArithmeticDef_46 v₀ c Y).X v}

theorem pattern (hz : (convexMeasureDef_462 (a.coreArithmeticDef_46 v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(convex_measure_eq_lem_120 (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ convex_measure_eq_lem_120 (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := core_arithmetic_ne_zero_lem_740 hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  exact (core_arithmetic_iff_lem_710 (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ _)))
      p).trans
    (prod_iff_lem (ω := fun i => c (z (.inl v₀) i))).symm

private theorem core_arithmetic_prop_lem_6 {A n k} {P P' : Finset (Fin n)} {h : #P = k} {h' : #P' = k} {η : _ →
    Option A}
    {ξ} (e : P = P') (hc : Comp2 P h η ξ) : Comp2 P' h' η ξ := by
  subst e; exact hc

private theorem convex_measure_prop_of_coprime_lem (hz : (convexMeasureDef_462 (a.coreArithmeticDef_46 v₀ c Y) (.inl v₀) c n k).T z ≠ 0) {ω : Fin n → M}
    (hω : ∀ i, c (z (.inl v₀) i) = ω i) {p P} {hP : #P = k p.1} {ξ}
    (hc : Comp2 P hP (z (.inr p)) ξ) : P = convex_measure_eq_lem_120 ω p.1 := by
  ext i
  exact (hc.core_arithmetic_iff_lem_24 i).symm.trans (((pattern hz).2 p i).trans (by simp only [prod_iff_lem, hω]))

variable (h : ∀ m, #(convex_measure_eq_lem_120 (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, Comp2 (convex_measure_eq_lem_120 (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem core_arithmetic_eq_lem_1068 : (convexMeasureDef_462 (a.coreArithmeticDef_46 v₀ c Y) (.inl v₀) c n k).T z =
    (convexMeasureDef_462 a v₀ c n k).T (fun v => z (.inl v)) * (coreArithmeticDef_34 fun m => pow (Y m) (k m)).T ξ := by
  have hk : card_le_of_mvpoly_poly_lem_20 c (z (.inl v₀)) = k := funext h
  simp only [tensorPower, ite_eq_left hk, CoreArithmeticNs3752.coreArithmeticDef_46, prod_mul_distrib]
  congr 1
  exact prod_eq_lem_44 Y h hc

theorem core_arithmetic_eq_lem_18378 : (convexMeasureDef_462 (a.coreArithmeticDef_46 v₀ c Y) (.inl v₀) c n k).witt_subspace_eq_lem_40 z =
    (convexMeasureDef_462 a v₀ c n k).witt_subspace_eq_lem_40 (fun v => z (.inl v)) + (coreArithmeticDef_34 fun m => pow (Y m) (k m)).witt_subspace_eq_lem_40 ξ := by
  refine (sum_eq_lem_1304 (a.coreArithmeticDef_46 v₀ c Y) n z).trans ((sum_congr rfl fun i _ => sum_eq_lem_484 a v₀ c Y
      _).trans ?_)
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (sum_eq_lem_1304 a n _).symm (sum_eq_lem_1414 Y h hc))

omit hc
variable (a v₀ c Y n k)

theorem core_arithmetic_eq_lem_5456 :
    ((convexMeasureDef_462 a v₀ c n k).mul (coreArithmeticDef_34 fun m => pow (Y m) (k m))).CoreArithmeticNs24 (convexMeasureDef_462 (a.coreArithmeticDef_46 v₀ c Y) (.inl v₀) c n
        k) := by
  refine CoreArithmeticNs24.core_arithmetic_prop_lem_1686 ⟨(a.coreArithmeticDef_46 v₀ c Y).V, (a.coreArithmeticDef_46 v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    fun s x x' => match s with
      | .inl v => x (.inl v) = x' (.inl v)
      | .inr p => ∃ P h, Comp2 P h (x' (.inr p)) (x (.inr p)),
    by rintro (v | p) x₁ x₂ x₁' x₂' h h' <;> dsimp only <;> rw [h _ rfl, h' _ rfl]⟩ ?_ ?_ ?_
  · intro x x' hx' hA
    have hc p : Comp2 (convex_measure_eq_lem_120 (fun i => c (x' (.inl v₀) i)) p.1) ((pattern hx').1 p.1) (x' (.inr p)) (x
        (.inr p)) := by
      obtain ⟨P, hP, hc⟩ := hA (.inr p)
      exact core_arithmetic_prop_lem_6 (convex_measure_prop_of_coprime_lem hx' (fun _ => rfl) hc) hc
    have e : (fun v => x' (.inl v)) = fun v => x (.inl v) := funext fun v => (hA (.inl v)).symm
    rw [core_arithmetic_eq_lem_1068 _ hc, core_arithmetic_eq_lem_18378 _ hc, e, core_arithmetic_eq_lem_25208]
    exact ⟨rfl, le_rfl⟩
  · intro x x₁ x₂ h₁ h₂ hA₁ hA₂
    have e₁ : ∀ v, x (.inl v) = x₁ (.inl v) := fun v => hA₁ (.inl v)
    have e₂ : ∀ v, x (.inl v) = x₂ (.inl v) := fun v => hA₂ (.inl v)
    funext v
    rcases v with v | p
    · rw [← e₁, ← e₂]
    · obtain ⟨P₁, hP₁, hc₁⟩ := hA₁ (.inr p)
      obtain ⟨P₂, hP₂, hc₂⟩ := hA₂ (.inr p)
      obtain rfl := convex_measure_prop_of_coprime_lem (ω := fun i => c (x (.inl v₀) i)) h₁ (fun i => by rw [e₁]) hc₁
      obtain rfl := convex_measure_prop_of_coprime_lem (ω := fun i => c (x (.inl v₀) i)) h₂ (fun i => by rw [e₂]) hc₂
      exact hc₁.core_arithmetic_mem_lem_30 hc₂
  · intro x hx
    have hk : ∀ m, #(convex_measure_eq_lem_120 (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (core_arithmetic_ne_zero_lem_740 (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V => core_arithmetic_iff_lem_1028 (hk p.1) (x (.inr p))
    let x' : ∀ v, Fin n → (a.coreArithmeticDef_46 v₀ c Y).X v := fun s => match s with
      | .inl v => x (.inl v)
      | .inr p => η p
    refine ⟨x', ?_, fun s => ?_⟩
    · rw [core_arithmetic_eq_lem_1068 (z := x') hk hη]; exact hx
    · rcases s with v | p
      exacts [rfl, ⟨_, _, hη p⟩]

open Classical in
def IsCoreArithmeticNeZeroPred30 : CoreArithmeticNs3752 := a.IsTensorLiouvillePropPred4 v₀ c fun p : Σ m, (Y m).V => (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem core_arithmetic_eq_lem_2546 {x : ∀ v, Fin n → (IsCoreArithmeticNeZeroPred30 a v₀ c Y).X v}
    (hx : (convexMeasureDef_462 (IsCoreArithmeticNeZeroPred30 a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p : Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  funext i
  by_contra coeff_ne_zero_of_val_lem
  exact prod_ne_zero_iff.1 (core_arithmetic_ne_zero_lem_740 hx).2 i (mem_univ _) (ite_eq_right fun h' => coeff_ne_zero_of_val_lem (h' p))

variable {a v₀ c Y n k} in
theorem core_arithmetic_eq_lem_4672 {x : ∀ v, Fin n → (IsCoreArithmeticNeZeroPred30 a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (convexMeasureDef_462 (IsCoreArithmeticNeZeroPred30 a v₀ c Y) (.inl v₀) c n k).T x = (convexMeasureDef_462 a v₀ c n k).T fun v => x (.inl v) := by
  dsimp only [convexMeasureDef_462]
  congr 1
  exact prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i

open Classical in
theorem core_arithmetic_eq_lem_1270 (x : ∀ v, Fin n → (IsCoreArithmeticNeZeroPred30 a v₀ c Y).X v) :
    (convexMeasureDef_462 (IsCoreArithmeticNeZeroPred30 a v₀ c Y) (.inl v₀) c n k).witt_subspace_eq_lem_40 x = (convexMeasureDef_462 a v₀ c n k).witt_subspace_eq_lem_40 fun v => x (.inl v) :=
  (sum_eq_lem_1304 (IsCoreArithmeticNeZeroPred30 a v₀ c Y) n x).trans ((sum_congr rfl fun _ _ => sum_eq_lem_1594 a v₀ c _ _).trans
    (sum_eq_lem_1304 a n _).symm)

theorem core_arithmetic_eq_lem_12552 : (convexMeasureDef_462 (a.coreArithmeticDef_46 v₀ c Y) (.inl v₀) c n k).CoreArithmeticNs24
    ((convexMeasureDef_462 (IsCoreArithmeticNeZeroPred30 a v₀ c Y) (.inl v₀) c n k).mul (coreArithmeticDef_34 fun m => pow (Y m) (k m))) := by
  refine CoreArithmeticNs24.core_arithmetic_prop_lem_1686 ⟨(a.coreArithmeticDef_46 v₀ c Y).V, (a.coreArithmeticDef_46 v₀ c Y).y, id, Sum.elim id Sum.inr, fun _ =>
      rfl,
    by rintro ((v | p) | p) <;> rfl,
    fun s x x' => match s with
      | .inl v => x (.inl v) = x' (.inl (.inl v))
      | .inr p => ∃ h, Comp2 (convex_measure_eq_lem_120 (x' (.inl (.inr p))) p.1) h (x (.inr p)) (x' (.inr p)),
    by
      rintro (v | p) x₁ x₂ x₁' x₂' h h' <;> dsimp only
      · rw [h _ rfl, h' (.inl (.inl v)) rfl]
      · rw [h _ rfl, h' (.inl (.inr p)) rfl, h' (.inr p) rfl]⟩ ?_ ?_ ?_
  · intro x x' hx' hA
    have e : ∀ v, x (.inl v) = x' (.inl (.inl v)) := fun v => hA (.inl v)
    have hs := core_arithmetic_eq_lem_2546 (left_ne_zero_of_mul hx')
    have hk : ∀ m, #(convex_measure_eq_lem_120 (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun ((e v₀).symm ▸ (core_arithmetic_ne_zero_lem_740 (left_ne_zero_of_mul hx')).1)
    have hc p : Comp2 (convex_measure_eq_lem_120 (fun i => c (x (.inl v₀) i)) p.1) (hk p.1) (x (.inr p)) (x' (.inr p)) :=
        by
      obtain ⟨h, hc⟩ := hA (.inr p)
      refine core_arithmetic_prop_lem_6 ?_ hc
      rw [hs p, ← e]
      rfl
    have e' := funext e
    refine ⟨?_, ?_⟩
    · rw [core_arithmetic_eq_lem_1068 hk hc, e']
      exact congrArg (· * _) (core_arithmetic_eq_lem_4672 (x := fun v => x' (.inl v)) hs).symm
    · rw [core_arithmetic_eq_lem_18378 hk hc, core_arithmetic_eq_lem_25208, e']
      exact (congrArg (· + _) (core_arithmetic_eq_lem_1270 a v₀ c Y n k fun v => x' (.inl v)).symm).le
  · intro x x₁ x₂ h₁ h₂ hA₁ hA₂
    have e₁ : ∀ v, x (.inl v) = x₁ (.inl (.inl v)) := fun v => hA₁ (.inl v)
    have e₂ : ∀ v, x (.inl v) = x₂ (.inl (.inl v)) := fun v => hA₂ (.inl v)
    have s₁ := core_arithmetic_eq_lem_2546 (left_ne_zero_of_mul h₁)
    have s₂ := core_arithmetic_eq_lem_2546 (left_ne_zero_of_mul h₂)
    funext v
    rcases v with (v | p) | p
    · rw [← e₁, ← e₂]
    · rw [s₁, s₂, ← e₁, ← e₂]
    · obtain ⟨h₁', hc₁⟩ := hA₁ (.inr p)
      obtain ⟨h₂', hc₂⟩ := hA₂ (.inr p)
      have coreArithmeticDef_660 : convex_measure_eq_lem_120 (x₁ (.inl (.inr p))) p.1 = convex_measure_eq_lem_120 (x₂ (.inl (.inr p))) p.1 := by
        rw [s₁ p, s₂ p, ← e₁, ← e₂]
      exact (core_arithmetic_prop_lem_6 coreArithmeticDef_660 hc₁).core_arithmetic_exists_lem_10 hc₂
  · intro x hx
    obtain ⟨hk, hpat⟩ := pattern hx
    choose ξ hξ using fun p : Σ m, (Y m).V => prod_exists_lem_26 (hk p.1) (hpat p)
    let x' : ∀ v, ((convexMeasureDef_462 (IsCoreArithmeticNeZeroPred30 a v₀ c Y) (.inl v₀) c n k).mul (coreArithmeticDef_34 fun m => pow (Y m) (k m))).X v
        :=
      fun s => match s with
        | .inl (.inl v) => x (.inl v)
        | .inl (.inr _) => fun i => c (x (.inl v₀) i)
        | .inr p => ξ p
    refine ⟨x', ?_, fun s => ?_⟩
    · have := core_arithmetic_eq_lem_1068 hk hξ ▸ hx
      exact (congrArg (· * _) (core_arithmetic_eq_lem_4672 (x := fun v => x' (.inl v)) fun _ => rfl)).trans_ne this
    · rcases s with v | p
      exacts [rfl, ⟨hk p.1, hξ p⟩]

private theorem core_arithmetic_ne_zero_lem_326 {b : CoreArithmeticNs3752} (hb : b.T ≠ 0) (m : ℕ) : (pow b m).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨fun v _ => x v, by simp only [tensorPower, prod_const]; exact pow_ne_zero _ hx⟩

private theorem core_arithmetic_ne_zero_lem_278 {b b' : CoreArithmeticNs3752} (h : (b.mul b').T ≠ 0) : b.T ≠ 0 := fun h0 =>
  h (funext fun x => show b.T _ * _ = 0 by rw [h0]; exact zero_mul _)

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem sum_ne_zero_lem_36 : (coreArithmeticDef_34 fun m => pow (Y m) (k m)).T ≠ 0 :=
  core_arithmetic_ne_zero_lem_10 fun m => core_arithmetic_ne_zero_lem_326 (hY m) _

theorem sum_ne_zero_lem_50 : (coreArithmeticDef_34 fun m => pow (Y m) (k m)).IsMatrixDetNeZeroPred8 F = ∑ m, k m * (Y m).IsMatrixDetNeZeroPred8 F :=
  (sum_eq_lem_1552 F _ fun m => core_arithmetic_ne_zero_lem_326 (hY m) _).trans (sum_congr rfl fun m _ => sum_eq_lem_1736 F (hY m) _)

include ha

theorem core_arithmetic_ne_zero_lem_756 : (a.coreArithmeticDef_46 v₀ c Y).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose y hy using fun m => Function.ne_iff.1 (hY m)
  classical
  refine Function.ne_iff.2 ⟨fun s => match s with
    | .inl v => x v
    | .inr p => if p.1 = c (x v₀) then some (y p.1 p.2) else none, ?_⟩
  exact (congrArg (a.T x * ·) (core_arithmetic_eq_lem_21938 (x := y _) (fun j l hj => ite_eq_right hj)
    fun l => ite_eq_left rfl)).trans_ne (_root_.mul_ne_zero hx (hy _))

theorem core_arithmetic_le_lem_480 : (a.coreArithmeticDef_2944 v₀ fun x => (Y (c x)).IsMatrixDetNeZeroPred8 F).IsMatrixDetNeZeroPred8 F ≤ (a.coreArithmeticDef_46 v₀ c Y).IsMatrixDetNeZeroPred8 F := by
  refine core_arithmetic_le_lem_6244 F (a := a.coreArithmeticDef_2944 v₀ fun x => (Y (c x)).IsMatrixDetNeZeroPred8 F) ha v₀ c fun n k h => ?_
  replace h : (convexMeasureDef_462 a v₀ c n k).T ≠ 0 := h
  have hm := CoreArithmeticNs974.core_arithmetic_ne_zero_lem_12 h (sum_ne_zero_lem_36 k hY)
  have hs := core_arithmetic_eq_lem_5456 a v₀ c Y n k
  refine (sum_eq_lem_220 F a v₀ c (fun m => (Y m).IsMatrixDetNeZeroPred8 F) h).trans_le ?_
  rw [← sum_ne_zero_lem_50 F k hY, ← core_arithmetic_eq_lem_13226 F h (sum_ne_zero_lem_36 k hY)]
  exact (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F hs hm).trans
    (core_arithmetic_le_lem_4756 F (a.coreArithmeticDef_46 v₀ c Y) (.inl v₀) c (core_arithmetic_ne_zero_lem_756 v₀ c ha hY) (CoreArithmeticNs24.matrix_linear_ne_zero_lem_18 hs hm))

theorem core_arithmetic_le_lem_1450 :
    (a.coreArithmeticDef_46 v₀ c Y).IsMatrixDetNeZeroPred8 F ≤ ((IsCoreArithmeticNeZeroPred30 a v₀ c Y).coreArithmeticDef_2944 (.inl v₀) fun x => (Y (c x)).IsMatrixDetNeZeroPred8 F).IsMatrixDetNeZeroPred8 F := by
  refine core_arithmetic_le_lem_6244 F (core_arithmetic_ne_zero_lem_756 v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := core_arithmetic_eq_lem_12552 a v₀ c Y n k
  have hl := core_arithmetic_ne_zero_lem_278 (CoreArithmeticNs24.matrix_linear_ne_zero_lem_18 hs h)
  refine (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F hs h).trans ?_
  rw [core_arithmetic_eq_lem_13226 F hl (sum_ne_zero_lem_36 k hY), sum_ne_zero_lem_50 F k hY, ← sum_eq_lem_220 F (IsCoreArithmeticNeZeroPred30 a v₀ c Y)
      (.inl v₀) c (fun m => (Y m).IsMatrixDetNeZeroPred8 F) hl]
  have ht : (IsCoreArithmeticNeZeroPred30 a v₀ c Y).T ≠ 0 := by classical exact CoreArithmeticNs24.matrix_linear_ne_zero_lem_18 (combinatorics_graph_eq_lem_3322 a v₀ c _) ha
  exact core_arithmetic_le_lem_4756 F ((IsCoreArithmeticNeZeroPred30 a v₀ c Y).coreArithmeticDef_2944 (.inl v₀) fun x => (Y (c x)).IsMatrixDetNeZeroPred8 F) (.inl v₀) c ht hl

omit ha hY in
theorem core_arithmetic_prop_lem_2954 {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → EuclideanPlaneR2) (g : a.X v₀ → ℝ) :
    ((a.IsTensorLiouvillePropPred4 v₀ c q).coreArithmeticDef_2944 (.inl v₀) g).CoreArithmeticNs24 ((a.coreArithmeticDef_2944 v₀ g).IsTensorLiouvillePropPred4 v₀ c q) :=
  CoreArithmeticNs24.convex_measure_prop_lem_1706 id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
      trivial)
    fun z _ => ((sum_eq_lem_1388 (a.IsTensorLiouvillePropPred4 v₀ c q) (.inl v₀) g z).trans ((congrArg (· + _) (sum_eq_lem_1594 a v₀ c
        q z)).trans
      ((sum_eq_lem_1388 a v₀ g _).symm.trans (sum_eq_lem_1594 (a.coreArithmeticDef_2944 v₀ g) v₀ c q z).symm))).le

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
