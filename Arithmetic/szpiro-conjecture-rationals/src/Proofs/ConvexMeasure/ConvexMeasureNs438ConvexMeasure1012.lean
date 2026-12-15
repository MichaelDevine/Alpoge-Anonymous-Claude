module

public import Proofs.ConvexMeasure.HeightsConvexMeasureExists
public import Proofs.ConvexMeasure.ConvexMeasureNs1616AbsEventually34

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs438
open ConvexMeasureNs2052 ConvexMeasureNs1562 ConvexMeasureNs1616 L2

variable {R : ConvexMeasureNs2052} {W : ConvexMeasureNs1562 R} {w : ℕ → Fin R.n → ℝ≥0}

theorem convex_measure_prop_lem_1012 (hw : ∀ i, IsConvexMeasureLePred8 (w (i + 1)) (w i)) {σ : Type} [Fintype σ] [DecidableEq σ] {𝔭 : CoreArithmeticNs226}
    {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z} (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    WittSubspacePointsNs4 W 𝔭 s a (e 0) (e (k + 1)) (𝔭.sumDef_10 ^ (k + 1)) ∧ WittSubspacePointsNs4 W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.sumDef_10 ^ (k + 1)) := by
  have step : ∀ k < r, WittSubspacePointsNs4 W 𝔭 s a (e k) (e (k + 1)) 𝔭.sumDef_10 ∧ WittSubspacePointsNs4 W 𝔭 s a (e k) (e (k + 1)) (-𝔭.sumDef_10) := by
    intro k hk
    refine convex_measure_prop_of_exp_lem_4 hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact hw _
  induction k with
  | zero => simpa only [zero_add, pow_one] using step 0 hk
  | succ k ih =>
    obtain ⟨p, p'⟩ := ih (by omega)
    obtain ⟨q, q'⟩ := step (k + 1) hk
    have h₁ := he 0 (k + 1) (by omega) (by omega)
    have h₂ := he (k + 1) (k + 1 + 1) (by omega) (by omega)
    have h₃ := he 0 (k + 1 + 1) (by omega) (by omega)
    rw [pow_succ _ (k + 1), ← neg_mul]
    exact ⟨p.convex_measure_prop_lem_24 h₁ h₂ h₃ p' q q', p'.convex_measure_prop_lem_24 h₁ h₂ h₃ (by rwa [neg_neg]) q q'⟩

def convexMeasureDef_622 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := w (![r, 0] p.1) p.2

private def IsConvexMeasureEqZeroPred14 {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def convexMeasureDef_554 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0

private def convexMeasureDef_70 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => convexMeasureDef_622 w r (α, p.2)) 0

private def core_arithmetic_le_lem_104 (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem abs_lt_lem_514 {𝔭 : CoreArithmeticNs226} {𝔖 r z} (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, core_arithmetic_le_lem_104 z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem convex_measure_prop_lem_964 (hw : ∀ i, IsConvexMeasureLePred8 (w (i + 1)) (w i)) {𝔭 : CoreArithmeticNs226} {𝔖 r z} (hr : 0 < r)
    (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    WittSubspacePointsNs4 W 𝔭 (core_arithmetic_le_lem_104 z r m) (convexMeasureDef_70 w r m + convexMeasureDef_554 w r l) (.inl 0) (.inl 1) (𝔭.sumDef_10 ^ r) := by
  have h := convex_measure_prop_lem_1012 hw (a := convexMeasureDef_70 w r m + convexMeasureDef_554 w r l) hl (abs_lt_lem_514 hl m) (IsConvexMeasureEqZeroPred14 r l) ?_ ?_ ?_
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
    tensorLiouvilleDef_126 (W.K Z (convexMeasureDef_554 w r l)) (W.K Z (convexMeasureDef_554 w r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.convex_measure_prop_of_sum_lem_8 h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ coeff_ne_zero_of_val_lem => by simp [convexMeasureDef_554, coeff_ne_zero_of_val_lem]) (by simp)]
  split_ifs with hl <;> simp [convexMeasureDef_554, hl]

private theorem convex_measure_eq_lem_3288 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) :
    W.K Z (convexMeasureDef_70 w r m) = W.K (Z ∘ .inl) (convexMeasureDef_622 w r) :=
  W.convex_measure_eq_lem_2208 Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [convexMeasureDef_70])

theorem convex_measure_eq_lem_6980 (hw : ∀ i, IsConvexMeasureLePred8 (w (i + 1)) (w i)) {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {𝔖} (hc : W.ConvexMeasureStruct78 𝔭 𝔖) {r z}
    (hr : 0 < r) (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) {Z Y : convexMeasureDef_416} (h : R.ConvexMeasureNs52 ![Z, Y] ![z 0, z r]) :
    R.ConvexMeasureNs52 ![Z + (𝔭.sumDef_10 ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (convexMeasureDef_622 w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.sumDef_10 ^ r) • Y, Y] (convexMeasureDef_622 w r)) := by
  have card_eq_lem_300 : ∀ m : ℕ, ∃ V : Fin m × Fin r → convexMeasureDef_416, R.ConvexMeasureNs52 (Sum.elim ![Z, Y] V) (core_arithmetic_le_lem_104 z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := convex_measure_eq_lem_696 h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have ncard_abs_lt_of_card_lem : ∀ {m : ℕ} (V : Fin m × Fin r → convexMeasureDef_416),
      wittSubspaceDef_454 (.inl 0) (.inl 1) (𝔭.sumDef_10 ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.sumDef_10 ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := card_eq_lem_300 1
    exact ncard_abs_lt_of_card_lem V ▸ (convex_measure_prop_lem_964 hw hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.convex_measure_prop_lem_412 h_step_hyp_14842 _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := card_eq_lem_300 (m + 1)
  have hV' := (convex_measure_prop_lem_964 hw hr hl 0 _ hV).1
  have hF := ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV
  have hF' := ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV'
  refine ⟨_, inferInstance, _, _, convexMeasureDef_70 w r (m + 1), convexMeasureDef_70 w r (m + 1), fun l => convexMeasureDef_554 w r l.succ,
    fun l => convexMeasureDef_554 w r l.succ, hF, hF', hc _ _ hV (abs_lt_lem_514 hl _), hc _ _ hV' (abs_lt_lem_514 hl _),
    convex_measure_eq_lem_3288 hF, by rw [convex_measure_eq_lem_3288 hF', ncard_abs_lt_of_card_lem], fun l => W.convex_measure_eq_lem_6172 hF hF' _ ?_, fun l => ?_, fun l l' coeff_ne_zero_of_val_lem => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [wittSubspaceDef_454]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, convex_measure_prop_of_sum_lem_58 hF, ite_eq_left rfl]
  · exact (convex_measure_prop_of_sum_lem_58 hF _ _).trans (ite_eq_right fun e => coeff_ne_zero_of_val_lem (Fin.succ_injective _ e))
  · rw [(convex_measure_prop_lem_964 hw hr hl l.succ _ hV).2, dist_self]

theorem convex_measure_eq_lem_5544 {Z Y : convexMeasureDef_416} (IsConvexMeasureExistsPred82 : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i)))) :
    R.ConvexMeasureNs492 Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => convex_measure_le_lem_3812 _ _) fun i => ?_
  have := discr_measurable_le_lem (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((measurable_eq_lem_70 (IsConvexMeasureExistsPred82 i)).prodMk (measurable_eq_lem_70 (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_eq_lem_70 (hY i))] at this

theorem convex_measure_prop_lem_244 {X Y : convexMeasureDef_416} {x y} (hX : R.ConvexMeasureNs40 X x) (hY : R.ConvexMeasureNs40 Y y)
    (h : R.ConvexMeasureNs492 Y fun _ : Unit => X) : R.ConvexMeasureNs52 ![X, Y] ![x, y] := by
  have := (ConvexMeasureNs52.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

end PlacedTensorLiouville.Heights.ConvexMeasureNs438
