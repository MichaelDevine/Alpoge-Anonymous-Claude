module

public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart6
public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart19
import Proofs.ConvexMeasure.ConvexMeasureNs1616AbsEventually34Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

namespace ConvexMeasureNs1562
open ConvexMeasureNs2052 ConvexMeasureNs1616 L2
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R)

private theorem convex_measure_exists_lem_112 {σ : Type} [Fintype σ] {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) {m : ℕ}
    (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) :
    ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : ConvexMeasureNs994 W.X _ Γ),
      Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.convex_measure_eq_lem_1290 Z h.1 h.2
  obtain ⟨c', hc', hs⟩ := c.sum_eq_lem_274 fun o : Option (Fin m) => o.elim a b
  refine ⟨_, c', ?_, (hs none).trans (congrFun hc a),
    fun l => (hs (some l)).trans (congrFun hc (b l))⟩
  rintro _ ⟨w, rfl⟩
  exact ⟨_, (congrFun hc _).symm.trans (hc' w).symm⟩
theorem convex_measure_prop_lem_412 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → convexMeasureDef_416) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), ConvexMeasureNs1988 R Z ∧ ConvexMeasureNs1988 R Z' ∧ W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z)) ∧
      W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧
      (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, norm_integral_eq_of_measurable_lem (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => tensorLiouvilleDef_126 (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.convex_measure_prop_lem_632 h_step_hyp_14842 x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', IsConvexMeasureExistsPred82, hZ', hc, hc', rfl, rfl, hb, hN, ho, hd⟩ := h m
  obtain ⟨Γ, c, h_mem_hyp_1054, hca, hcb⟩ := W.convex_measure_exists_lem_112 IsConvexMeasureExistsPred82 a b
  obtain ⟨Γ', c', h_mem_hyp_1532, h_step_hyp_29766, h_le_hyp_12374⟩ := W.convex_measure_exists_lem_112 hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho, ⟨Γ, Γ', c, c', h_mem_hyp_1054, h_mem_hyp_1532, hca, h_step_hyp_29766,
    fun l => ⟨hcb l, (h_le_hyp_12374 l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  simpa only [W.convex_measure_eq_lem_4970 IsConvexMeasureExistsPred82, W.convex_measure_eq_lem_4970 hZ', hb l] using hd l
private def convexMeasureDef_622 (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2

private theorem convex_measure_le_lem_1614 {X Y : convexMeasureDef_416} {x y} (h : R.ConvexMeasureNs52 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (convexMeasureDef_622 R.n r)) (W.ζ r X) ≤ R.n * √W.matrix_linear_ne_zero_lem_38 := by
  have hF := ConvexMeasureNs1988.convex_measure_eq_lem_6540 h
  have := W.val_fld_4552
  have t₀ := mul_le_mul_of_nonneg_right (convex_measure_le_of_sum_lem_24 R.n r) W.val_fld_4552.le
  have t₁ := mul_le_mul_of_nonneg_right (convex_measure_le_of_sum_lem_24 R.n 0) W.val_fld_4552.le
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [show W.ζ r X = _ from (W.convex_measure_eq_lem_376 hF 0 (top R.n r)).symm, W.convex_measure_prop_of_sum_lem_40 hF, Fin.sum_univ_two,
    mul_pow, Real.sq_sqrt (by unfold matrix_linear_ne_zero_lem_38; positivity), matrix_linear_ne_zero_lem_38]
  simp [convexMeasureDef_622, top, Finset.sum_mul, mul_assoc] at t₀ t₁ ⊢
  nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg R.n : (0 : ℝ) ≤ R.n) 3) W.val_fld_4552.le]
private def IsConvexMeasureEqZeroPred14 {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def convexMeasureDef_554 (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0

private def convexMeasureDef_70 (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => convexMeasureDef_622 n r (α, p.2)) 0

private def core_arithmetic_le_lem_104 (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem abs_lt_lem_514 {𝔭 : CoreArithmeticNs226} {𝔖 r z} (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) (m : ℕ) :
    ∀ δ, core_arithmetic_le_lem_104 z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 (Nat.zero_le r)).1, (hl.1 r le_rfl).1]
  · exact (hl.1 q.2 q.2.2.le).1
private theorem convex_measure_prop_lem_964 {𝔭 : CoreArithmeticNs226} {𝔖 r z} (hr : 0 < r) (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) {m : ℕ}
    (l : Fin m) :
    WittSubspacePointsNs4 W 𝔭 (core_arithmetic_le_lem_104 z r m) (convexMeasureDef_70 R.n r m + convexMeasureDef_554 R.n r l) (.inl 0) (.inl 1) (𝔭.sumDef_10 ^ r) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have key := ConvexMeasureNs1616.convex_measure_prop_lem_1012 (a := convexMeasureDef_70 R.n (k + 1) m + convexMeasureDef_554 R.n (k + 1) l) hl
    (W.abs_lt_lem_514 hl m) (IsConvexMeasureEqZeroPred14 (k + 1) l) (fun _ _ _ _ e => by
      simp only [IsConvexMeasureEqZeroPred14] at e; split_ifs at e <;> (try simp_all [Fin.ext_iff]) <;> omega)
    (fun k' _ => by unfold IsConvexMeasureEqZeroPred14; split_ifs <;> simp_all [core_arithmetic_le_lem_104] <;> congr 1 <;> omega)
    (fun k' _ => by
      funext j; unfold IsConvexMeasureEqZeroPred14; split_ifs <;> simp_all [convexMeasureDef_70, convexMeasureDef_554, convexMeasureDef_622] <;> congr 1 <;> omega)
    k k.lt_succ_self
  simpa [IsConvexMeasureEqZeroPred14] using key.1
private theorem convex_measure_prop_of_sum_lem_58 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) (l l' : Fin m) :
    tensorLiouvilleDef_126 (W.K Z (convexMeasureDef_554 R.n r l)) (W.K Z (convexMeasureDef_554 R.n r l')) =
      if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.convex_measure_prop_of_sum_lem_8 h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [convexMeasureDef_554, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, NNReal.coe_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single l (fun x _ hx => by simp [hx]) (by simp)]
  by_cases hll : l = l'
  · subst hll
    simp
  · simp [hll]
private theorem convex_measure_eq_lem_3288 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) :
    W.K Z (convexMeasureDef_70 R.n r m) = W.K (Z ∘ .inl) (convexMeasureDef_622 R.n r) := by
  refine (W.convex_measure_eq_lem_2208 Z Function.Embedding.inl _ h.1 h.2 ?_).trans rfl
  rintro ⟨α | q, j⟩ hp
  · exact absurd ⟨α, rfl⟩ hp
  · rfl
private theorem convex_measure_eq_lem_6980 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {𝔖} (hc : W.ConvexMeasureStruct78 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) {Z Y : convexMeasureDef_416} (h : R.ConvexMeasureNs52 ![Z, Y] ![z 0, z r]) :
    R.ConvexMeasureNs52 ![Z + (𝔭.sumDef_10 ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (convexMeasureDef_622 R.n r)) = W.ν 𝔭 (W.K ![Z + (𝔭.sumDef_10 ^ r) • Y, Y] (convexMeasureDef_622 R.n r)) := by
  have h_coeff_eq_hyp_48 {m} (V : Fin m × Fin r → convexMeasureDef_416) :
      ConvexMeasureNs1616.wittSubspaceDef_454 (.inl 0) (.inl 1) (𝔭.sumDef_10 ^ r) (Sum.elim ![Z, Y] V) =
        Sum.elim ![Z + (𝔭.sumDef_10 ^ r) • Y, Y] V := by
    ext (α | q) : 1
    · fin_cases α <;> simp [ConvexMeasureNs1616.wittSubspaceDef_454]
    · simp [ConvexMeasureNs1616.wittSubspaceDef_454]
  have build m : ∃ V : Fin (m + 1) × Fin r → convexMeasureDef_416, R.ConvexMeasureNs52 (Sum.elim ![Z, Y] V) (core_arithmetic_le_lem_104 z r _) ∧
      R.ConvexMeasureNs52 (Sum.elim ![Z + (𝔭.sumDef_10 ^ r) • Y, Y] V) (core_arithmetic_le_lem_104 z r (m + 1)) := by
    obtain ⟨V, -, -, hV⟩ := convex_measure_eq_lem_696 h.1 (w := fun q : Fin (m + 1) × Fin r => z q.2)
      fun q => (hl.1 q.2 q.2.2.le).2
    have hV := hV (fun γ _ x => x γ) ![z 0, z r] h
    exact ⟨V, hV, h_coeff_eq_hyp_48 V ▸ (W.convex_measure_prop_lem_964 hr hl (Fin.last m) _ hV).1⟩
  refine ⟨(build 0).choose_spec.2.comp Function.Embedding.inl, dist_le_zero.1 (W.convex_measure_prop_lem_412 h_step_hyp_14842 _ _ 0
    √(∑ k : Fin r, ∑ j, ∑ j', (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' *
      ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)⟩
  obtain ⟨V, hV, hV'⟩ := build m
  have hF := ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV
  have hF' := ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV'
  refine ⟨_, inferInstance, _, _, _, _, fun l => convexMeasureDef_554 R.n r l.castSucc, _, hF, hF',
    hc _ _ hV (W.abs_lt_lem_514 hl _), hc _ _ hV' (W.abs_lt_lem_514 hl _), W.convex_measure_eq_lem_3288 hF, W.convex_measure_eq_lem_3288 hF',
    fun l => W.convex_measure_eq_lem_6172 hF hF' _ fun α ⟨_, hj⟩ => by cases α; exacts [(hj rfl).elim, rfl],
    fun l => Real.le_sqrt_of_sq_le ((ConvexMeasureNs1358.finrank_abs_zmod_eq_lem _).trans ((W.convex_measure_prop_of_sum_lem_58 hF _ _).trans
      (if_pos rfl))).le,
    fun l l' hll => (W.convex_measure_prop_of_sum_lem_58 hF _ _).trans (if_neg ((Fin.castSucc_injective _).ne hll)),
    fun l => ?_⟩
  rw [← h_coeff_eq_hyp_48 V, (W.convex_measure_prop_lem_964 hr hl l.castSucc _ hV).2, dist_self]
theorem convex_measure_le_lem_114 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {𝔖} (hc : W.ConvexMeasureStruct78 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) {Z Y : convexMeasureDef_416} (h : R.ConvexMeasureNs52 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.sumDef_10 ^ r) • Y))) ≤ 2 * R.n * √W.matrix_linear_ne_zero_lem_38 := by
  obtain ⟨h', he⟩ := W.convex_measure_eq_lem_6980 h_step_hyp_14842 hc hr hl h
  have := add_le_add ((W.prop_fld_1490 𝔭 _ _ h_step_hyp_14842).trans ((dist_comm _ _).trans_le (W.convex_measure_le_lem_1614 h r)))
    ((W.prop_fld_1490 𝔭 _ _ h_step_hyp_14842).trans (W.convex_measure_le_lem_1614 h' r))
  rw [← he] at this
  exact (dist_triangle _ _ _).trans (this.trans_eq (by ring))
private theorem convex_measure_eq_lem_5544 {Z Y : convexMeasureDef_416} (IsConvexMeasureExistsPred82 : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i =>
      absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i)))) :
    R.ConvexMeasureNs492 Z fun _ : Unit => Y := by
  refine ConvexMeasureNs178.mono hi (fun _ => convex_measure_le_lem_3812 _ _) fun i => ?_
  have := discr_measurable_le_lem (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete
      ((measurable_eq_lem_70 (IsConvexMeasureExistsPred82 i)).prodMk (measurable_eq_lem_70 (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_eq_lem_70 (hY i))] at this
private theorem convex_measure_prop_lem_244 {X Y : convexMeasureDef_416} {x y} (hX : R.ConvexMeasureNs40 X x) (hY : R.ConvexMeasureNs40 Y y)
    (h : R.ConvexMeasureNs492 Y fun _ : Unit => X) : R.ConvexMeasureNs52 ![X, Y] ![x, y] := by
  have c := ConvexMeasureNs52.option (V := fun _ : Unit => X) hX hY h
  let e : Fin 2 ↪ Option Unit :=
    ⟨![some (), none], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all⟩
  convert c.comp e using 1 <;> funext α <;> fin_cases α <;> rfl
theorem convex_measure_le_of_exp_lem {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {𝔖} (hc : W.ConvexMeasureStruct78 𝔭 𝔖) {r z} (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z)
    {Z Y : convexMeasureDef_416} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs40 Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i))))
    (hb : R.Below Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.sumDef_10 ^ r) • Y))) ≤ 4 * R.n * √W.matrix_linear_ne_zero_lem_38 := by
  have h_zmod_ne_zero_hyp_6 i : Loc (Z i) := IsConvexMeasureExistsPred82.1 () i
  have h_le_hyp_10594 : ∀ᶠ i in (R.U : Filter ℕ),
      |((𝔭.sumDef_10 ^ r) i : ℝ)| * (Real.exp (z r i) / R.J i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
    filter_upwards [ConvexMeasureNs1616.exp_le_lem_118 hl r le_rfl, tendsto_abs_eventually_lem_2.eventually_ge_atTop 0]
      with i h₁ matrix_eq_zero_lem_168
    rw [Pi.pow_apply, Int.cast_pow, abs_pow,
      abs_of_nonneg (by exact_mod_cast ConvexMeasureNs1616.abs_eventually_lem_34 𝔭 i), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h₁ matrix_eq_zero_lem_168
  have hZ' : R.ConvexMeasureNs40 (Z + (𝔭.sumDef_10 ^ r) • Y) (z 0) :=
    (convex_measure_eq_of_exp_lem_10 IsConvexMeasureExistsPred82 (V := fun _ : Unit => Y) (fun _ => hY) (convex_measure_eq_lem_5544 h_zmod_ne_zero_hyp_6 hY hi)
      (fun i v => (𝔭.sumDef_10 ^ r) i * v ()) ⟨1, ConvexMeasureNs1616.convex_measure_prop_of_abs_lem_28 hb _ h_le_hyp_10594⟩).1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [Nat.cast_zero, W.convex_measure_eq_lem_1530 IsConvexMeasureExistsPred82 0, W.convex_measure_eq_lem_1530 hZ' 0, ConvexMeasureNs1358.zero_smul', dist_self]
    positivity
  have h_le_hyp_14946 : ∀ α i, Loc (![Z, Y] α i) := Fin.forall_fin_two.2 ⟨h_zmod_ne_zero_hyp_6, hY⟩
  obtain ⟨X, hX, h_step_hyp_38152⟩ := core_arithmetic_eq_lem_5888 h_le_hyp_14946 (hl.1 r le_rfl).2
  have h_step_hyp_5732 : R.ConvexMeasureNs492 X ![Z, Y] := convex_measure_prop_lem_768 (hX.1 ()) h_le_hyp_14946 h_step_hyp_38152
  obtain ⟨hXY, h_step_hyp_136⟩ : R.ConvexMeasureNs40 (X + Y) (z r) ∧ R.ConvexMeasureNs492 (X + Y) ![Z, Y] :=
    convex_measure_eq_of_exp_lem_10 hX h_le_hyp_14946 h_step_hyp_5732 (fun _ v => v 1) ⟨1, by simpa using hb⟩
  have d₁ := W.convex_measure_le_lem_114 h_step_hyp_14842 hc hr hl
    (convex_measure_prop_lem_244 hZ' hX (h_step_hyp_5732.comp (hX.1 ()) h_le_hyp_14946 fun _ i v => v 0 + (𝔭.sumDef_10 ^ r) i * v 1))
  have d₂ := W.convex_measure_le_lem_114 h_step_hyp_14842 hc hr hl
    (convex_measure_prop_lem_244 IsConvexMeasureExistsPred82 hXY (h_step_hyp_136.comp (hXY.1 ()) h_le_hyp_14946 fun _ _ v => v 0))
  rw [smul_add, ← add_assoc, add_right_comm] at d₂
  exact ((dist_triangle_right _ _ _).trans (add_le_add d₂ d₁)).trans_eq (by ring)
end ConvexMeasureNs1562

end PlacedTensorLiouville.Heights
