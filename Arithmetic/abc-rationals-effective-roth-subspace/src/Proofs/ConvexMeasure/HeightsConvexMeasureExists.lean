module

public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart3
public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart9
import Proofs.ConvexMeasure.ConvexMeasureNs1616AbsEventually34

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

namespace ConvexMeasureNs1562
open ConvexMeasureNs2052 ConvexMeasureNs1616 L2
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R)

private theorem convex_measure_exists_lem_112 {σ : Type} [Fintype σ] {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) {m : ℕ} (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) :
    ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : ConvexMeasureNs994 W.X _ Γ), Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.convex_measure_eq_lem_1290 Z h.1 h.2
  obtain ⟨c', h₁, h₂⟩ := c.sum_eq_lem_274 fun o : Option (Fin m) => o.elim a b
  rw [← hc]
  exact ⟨_, c', Set.range_subset_iff.2 fun t => ⟨_, (h₁ t).symm⟩, h₂ none, fun l => h₂ (some l)⟩

theorem convex_measure_prop_lem_412 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → convexMeasureDef_416) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), ConvexMeasureNs1988 R Z ∧ ConvexMeasureNs1988 R Z' ∧ W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z)) ∧
      W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧ (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, norm_integral_eq_of_measurable_lem (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => tensorLiouvilleDef_126 (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.convex_measure_prop_lem_632 h_step_hyp_14842 x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', IsConvexMeasureExistsPred82, hZ', hc, hc', rfl, rfl, hb, hN, ho, he⟩ := h m
  obtain ⟨Γ, c, s, ha, hy⟩ := W.convex_measure_exists_lem_112 IsConvexMeasureExistsPred82 a b
  obtain ⟨Γ', c', s', ha', hy'⟩ := W.convex_measure_exists_lem_112 hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho,
    ⟨Γ, Γ', c, c', s, s', ha, ha', fun l => ⟨hy l, (hy' l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  have := he l
  rwa [W.convex_measure_eq_lem_4970 IsConvexMeasureExistsPred82, W.convex_measure_eq_lem_4970 hZ', ← hb] at this

private def convexMeasureDef_622 (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2

private theorem convex_measure_le_lem_1614 {X Y : convexMeasureDef_416} {x y} (h : R.ConvexMeasureNs52 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (convexMeasureDef_622 R.n r)) (W.ζ r X) ≤ R.n * √W.matrix_linear_ne_zero_lem_38 := by
  have hF := ConvexMeasureNs1988.convex_measure_eq_lem_6540 h
  have hζ : W.ζ r X = W.K ![X, Y] fun p => top R.n (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.convex_measure_eq_lem_376 hF 0 (top R.n r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [top]
  have hκ := W.val_fld_4552.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.convex_measure_prop_of_sum_lem_40 hF, mul_pow, Real.sq_sqrt (by unfold matrix_linear_ne_zero_lem_38; positivity)]
  simp only [convexMeasureDef_622, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => convex_measure_le_of_sum_lem_24 R.n _) hκ).trans ?_
  have : 0 ≤ (R.n : ℝ) ^ 3 * W.κ := by positivity
  rw [Fin.sum_univ_two, matrix_linear_ne_zero_lem_38]
  linarith

private def IsConvexMeasureEqZeroPred14 {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def convexMeasureDef_554 (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0

private def convexMeasureDef_70 (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => convexMeasureDef_622 n r (α, p.2)) 0

private def core_arithmetic_le_lem_104 (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem abs_lt_lem_514 {𝔭 : CoreArithmeticNs226} {𝔖 r z} (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, core_arithmetic_le_lem_104 z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem convex_measure_prop_lem_964 {𝔭 : CoreArithmeticNs226} {𝔖 r z} (hr : 0 < r) (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    WittSubspacePointsNs4 W 𝔭 (core_arithmetic_le_lem_104 z r m) (convexMeasureDef_70 R.n r m + convexMeasureDef_554 R.n r l) (.inl 0) (.inl 1) (𝔭.sumDef_10 ^ r) := by
  have h := convex_measure_prop_lem_1012 (a := convexMeasureDef_70 R.n r m + convexMeasureDef_554 R.n r l) hl (W.abs_lt_lem_514 hl m) (IsConvexMeasureEqZeroPred14 r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [IsConvexMeasureEqZeroPred14, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold IsConvexMeasureEqZeroPred14
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold IsConvexMeasureEqZeroPred14
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold IsConvexMeasureEqZeroPred14
    split_ifs with h₀ h₁
    · simp [convexMeasureDef_70, convexMeasureDef_554, convexMeasureDef_622, h₀]
    · simp [convexMeasureDef_70, convexMeasureDef_554]
    · simp [convexMeasureDef_70, convexMeasureDef_554, convexMeasureDef_622, show k = r by omega]

private theorem convex_measure_prop_of_sum_lem_58 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) (l l' : Fin m) :
    tensorLiouvilleDef_126 (W.K Z (convexMeasureDef_554 R.n r l)) (W.K Z (convexMeasureDef_554 R.n r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.convex_measure_prop_of_sum_lem_8 h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ coeff_ne_zero_of_val_lem => by simp [convexMeasureDef_554, coeff_ne_zero_of_val_lem]) (by simp)]
  split_ifs with hl <;> simp [convexMeasureDef_554, hl]

private theorem convex_measure_eq_lem_3288 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) :
    W.K Z (convexMeasureDef_70 R.n r m) = W.K (Z ∘ .inl) (convexMeasureDef_622 R.n r) :=
  W.convex_measure_eq_lem_2208 Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [convexMeasureDef_70])

private theorem convex_measure_eq_lem_6980 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {𝔖} (hc : W.ConvexMeasureStruct78 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) {Z Y : convexMeasureDef_416} (h : R.ConvexMeasureNs52 ![Z, Y] ![z 0, z r]) :
    R.ConvexMeasureNs52 ![Z + (𝔭.sumDef_10 ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (convexMeasureDef_622 R.n r)) = W.ν 𝔭 (W.K ![Z + (𝔭.sumDef_10 ^ r) • Y, Y] (convexMeasureDef_622 R.n r)) := by
  have card_eq_lem_300 : ∀ m : ℕ, ∃ V : Fin m × Fin r → convexMeasureDef_416, R.ConvexMeasureNs52 (Sum.elim ![Z, Y] V) (core_arithmetic_le_lem_104 z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := convex_measure_eq_lem_696 h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have ncard_abs_lt_of_card_lem : ∀ {m : ℕ} (V : Fin m × Fin r → convexMeasureDef_416),
      wittSubspaceDef_454 (.inl 0) (.inl 1) (𝔭.sumDef_10 ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.sumDef_10 ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := card_eq_lem_300 1
    exact ncard_abs_lt_of_card_lem V ▸ (W.convex_measure_prop_lem_964 hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.convex_measure_prop_lem_412 h_step_hyp_14842 _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := card_eq_lem_300 (m + 1)
  have hV' := (W.convex_measure_prop_lem_964 hr hl 0 _ hV).1
  have hF := ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV
  have hF' := ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV'
  refine ⟨_, inferInstance, _, _, convexMeasureDef_70 R.n r (m + 1), convexMeasureDef_70 R.n r (m + 1), fun l => convexMeasureDef_554 R.n r l.succ,
    fun l => convexMeasureDef_554 R.n r l.succ, hF, hF', hc _ _ hV (W.abs_lt_lem_514 hl _), hc _ _ hV' (W.abs_lt_lem_514 hl _),
    W.convex_measure_eq_lem_3288 hF, by rw [W.convex_measure_eq_lem_3288 hF', ncard_abs_lt_of_card_lem], fun l => W.convex_measure_eq_lem_6172 hF hF' _ ?_, fun l => ?_, fun l l' coeff_ne_zero_of_val_lem => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [wittSubspaceDef_454]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, W.convex_measure_prop_of_sum_lem_58 hF, ite_eq_left rfl]
  · exact (W.convex_measure_prop_of_sum_lem_58 hF _ _).trans (ite_eq_right fun e => coeff_ne_zero_of_val_lem (Fin.succ_injective _ e))
  · rw [(W.convex_measure_prop_lem_964 hr hl l.succ _ hV).2, dist_self]

theorem convex_measure_le_lem_114 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {𝔖} (hc : W.ConvexMeasureStruct78 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z)
    {Z Y : convexMeasureDef_416} (h : R.ConvexMeasureNs52 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.sumDef_10 ^ r) • Y))) ≤ 2 * R.n * √W.matrix_linear_ne_zero_lem_38 := by
  obtain ⟨h', e⟩ := W.convex_measure_eq_lem_6980 h_step_hyp_14842 hc hr hl h
  have d := (W.prop_fld_1490 𝔭 _ _ h_step_hyp_14842).trans (W.convex_measure_le_lem_1614 h r)
  have d' := (W.prop_fld_1490 𝔭 _ _ h_step_hyp_14842).trans (W.convex_measure_le_lem_1614 h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.sumDef_10 ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (convexMeasureDef_622 R.n r)))]

private theorem convex_measure_eq_lem_5544 {Z Y : convexMeasureDef_416} (IsConvexMeasureExistsPred82 : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i)))) :
    R.ConvexMeasureNs492 Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => convex_measure_le_lem_3812 _ _) fun i => ?_
  have := discr_measurable_le_lem (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((measurable_eq_lem_70 (IsConvexMeasureExistsPred82 i)).prodMk (measurable_eq_lem_70 (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_eq_lem_70 (hY i))] at this

private theorem convex_measure_prop_lem_244 {X Y : convexMeasureDef_416} {x y} (hX : R.ConvexMeasureNs40 X x) (hY : R.ConvexMeasureNs40 Y y)
    (h : R.ConvexMeasureNs492 Y fun _ : Unit => X) : R.ConvexMeasureNs52 ![X, Y] ![x, y] := by
  have := (ConvexMeasureNs52.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem convex_measure_le_of_exp_lem {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {𝔖} (hc : W.ConvexMeasureStruct78 𝔭 𝔖) {r z} (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) {Z Y : convexMeasureDef_416}
    (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs40 Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i))))
    (hb : R.Below Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.sumDef_10 ^ r) • Y))) ≤ 4 * R.n * √W.matrix_linear_ne_zero_lem_38 := by
  have small : R.Below ((𝔭.sumDef_10 ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine convex_measure_prop_of_abs_lem_28 hb _ ?_
    filter_upwards [exp_le_lem_118 hl r le_rfl, ConvexMeasureIndexNs.exp_eventually_lem_2] with i h matrix_eq_zero_lem_168
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (abs_eventually_lem_34 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) matrix_eq_zero_lem_168.le
  have hZ' : R.ConvexMeasureNs40 (Z + (𝔭.sumDef_10 ^ r) • Y) (z 0) :=
    (convex_measure_eq_of_exp_lem_10 IsConvexMeasureExistsPred82 (fun _ => hY) (convex_measure_eq_lem_5544 (IsConvexMeasureExistsPred82.1 ()) hY hi) (fun i y => (𝔭.sumDef_10 ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [W.convex_measure_eq_lem_1530 IsConvexMeasureExistsPred82, W.convex_measure_eq_lem_1530 hZ', Nat.cast_zero, ConvexMeasureNs1358.zero_smul', ConvexMeasureNs1358.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [IsConvexMeasureExistsPred82.1 (), hY]
  obtain ⟨T, hT, hind⟩ := core_arithmetic_eq_lem_5888 l (hl.1 r le_rfl).2
  have hTi := convex_measure_prop_lem_768 (R := R) (hT.1 ()) l hind
  obtain ⟨hT', h_step_hyp_40334⟩ := convex_measure_eq_of_exp_lem_10 hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.ConvexMeasureNs52 ![Z, T + Y] ![z 0, z r] :=
    convex_measure_prop_lem_244 IsConvexMeasureExistsPred82 hT' (h_step_hyp_40334.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.ConvexMeasureNs52 ![Z + (𝔭.sumDef_10 ^ r) • Y, T] ![z 0, z r] :=
    convex_measure_prop_lem_244 hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.sumDef_10 ^ r) i * x 1)
  have d₁ := W.convex_measure_le_lem_114 h_step_hyp_14842 hc hr hl c₁
  have d₂ := W.convex_measure_le_lem_114 h_step_hyp_14842 hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.sumDef_10 ^ r) • Y)))
    (W.ν 𝔭 (W.ζ r (Z + (𝔭.sumDef_10 ^ r) • Y + (𝔭.sumDef_10 ^ r) • T)))]
end ConvexMeasureNs1562

end PlacedTensorLiouville.Heights
