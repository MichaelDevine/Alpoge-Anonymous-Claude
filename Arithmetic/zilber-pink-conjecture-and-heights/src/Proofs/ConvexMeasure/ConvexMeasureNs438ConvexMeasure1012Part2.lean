module

public import Proofs.ConvexMeasure.HeightsConvexMeasureExistsPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs1616AbsEventually34Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs438
open ConvexMeasureNs2052 ConvexMeasureNs1562 ConvexMeasureNs1616 L2

variable {R : ConvexMeasureNs2052} {W : ConvexMeasureNs1562 R} {w : ℕ → Fin R.n → ℝ≥0}

theorem convex_measure_prop_lem_1012 (hw : ∀ i, IsConvexMeasureLePred8 (w (i + 1)) (w i)) {σ : Type} [Fintype σ]
    [DecidableEq σ] {𝔭 : CoreArithmeticNs226} {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z}
    (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    WittSubspacePointsNs4 W 𝔭 s a (e 0) (e (k + 1)) (𝔭.sumDef_10 ^ (k + 1)) ∧
      WittSubspacePointsNs4 W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.sumDef_10 ^ (k + 1)) := by
  have step : ∀ j < r, WittSubspacePointsNs4 W 𝔭 s a (e j) (e (j + 1)) 𝔭.sumDef_10 ∧
      WittSubspacePointsNs4 W 𝔭 s a (e j) (e (j + 1)) (-𝔭.sumDef_10) := fun j hj => by
    have hi := hw (r - (j + 1))
    rw [show r - (j + 1) + 1 = r - j by omega, ← ha j hj.le, ← ha _ hj] at hi
    exact convex_measure_prop_of_exp_lem_4 hs (he j _ (by omega) hj) (by rw [hz j hj.le, hz _ hj]; exact (hl.2 j hj).1)
      (by rw [hz j hj.le, hz _ hj]; exact (hl.2 j hj).2) hi
  induction k with
  | zero => simpa using step 0 hk
  | succ k ih =>
    obtain ⟨hu, hu'⟩ := ih (by omega)
    obtain ⟨core_arithmetic_eq_lem_15176, hv'⟩ := step (k + 1) hk
    have h0 := he 0 (k + 1) (by omega) (by omega)
    have h1 := he (k + 1) (k + 2) (by omega) hk
    have h2 := he 0 (k + 2) (by omega) hk
    exact ⟨by simpa [← pow_succ] using WittSubspacePointsNs4.convex_measure_prop_lem_24 h0 h1 h2 hu hu' core_arithmetic_eq_lem_15176 hv',
      by simpa [← pow_succ] using WittSubspacePointsNs4.convex_measure_prop_lem_24 h0 h1 h2 hu hu' hv' (by rwa [neg_neg])⟩

def convexMeasureDef_622 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 :=
  w (![r, 0] p.1) p.2

private def IsConvexMeasureEqZeroPred14 {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def convexMeasureDef_554 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0

private def convexMeasureDef_70 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) :
    ℝ≥0 :=
  p.1.elim (fun α => convexMeasureDef_622 w r (α, p.2)) 0

private def core_arithmetic_le_lem_104 (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem abs_lt_lem_514 {𝔭 : CoreArithmeticNs226} {𝔖 r z} (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) (m : ℕ) :
    ∀ δ, core_arithmetic_le_lem_104 z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 (Nat.zero_le _)).1, (hl.1 r le_rfl).1]
  · exact (hl.1 q.2 q.2.2.le).1

private theorem convex_measure_prop_lem_964 (hw : ∀ i, IsConvexMeasureLePred8 (w (i + 1)) (w i)) {𝔭 : CoreArithmeticNs226} {𝔖 r z}
    (hr : 0 < r) (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    WittSubspacePointsNs4 W 𝔭 (core_arithmetic_le_lem_104 z r m) (convexMeasureDef_70 w r m + convexMeasureDef_554 w r l) (.inl 0) (.inl 1) (𝔭.sumDef_10 ^ r) := by
  have he : ∀ k k', k < k' → k' ≤ r → IsConvexMeasureEqZeroPred14 r l k ≠ IsConvexMeasureEqZeroPred14 r l k' := fun k k' _ _ => by
    unfold IsConvexMeasureEqZeroPred14; split_ifs <;> simp <;> omega
  have key := convex_measure_prop_lem_1012 (a := convexMeasureDef_70 w r m + convexMeasureDef_554 w r l) hw hl (abs_lt_lem_514 hl m) (IsConvexMeasureEqZeroPred14 r l)
    he
    (fun k hk => by unfold IsConvexMeasureEqZeroPred14; split_ifs <;> simp [core_arithmetic_le_lem_104, *]; congr; omega)
    (fun k hk => by
      funext j; unfold IsConvexMeasureEqZeroPred14
      by_cases core_arithmetic_exists_lem_758 : k = 0
      · simp [core_arithmetic_exists_lem_758, convexMeasureDef_70, convexMeasureDef_554, convexMeasureDef_622]
      by_cases h_le_hyp_5810 : k < r
      · simp [core_arithmetic_exists_lem_758, h_le_hyp_5810, convexMeasureDef_70, convexMeasureDef_554]
      obtain rfl : k = r := by omega
      simp [convexMeasureDef_70, convexMeasureDef_554, convexMeasureDef_622, hr.ne'])
    (r - 1) (by omega)
  rw [Nat.sub_add_cancel hr] at key
  simpa [IsConvexMeasureEqZeroPred14, hr.ne'] using key.1

private theorem convex_measure_prop_of_sum_lem_58 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z)
    (l l' : Fin m) : tensorLiouvilleDef_126 (W.K Z (convexMeasureDef_554 w r l)) (W.K Z (convexMeasureDef_554 w r l')) = if l = l' then
      ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
        (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.convex_measure_prop_of_sum_lem_8 h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [convexMeasureDef_554, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, NNReal.coe_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  split_ifs with hll
  · subst hll
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero
      fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    by_cases hb : b = l
    · subst hb; simp [hll]
    · simp [hb]

private theorem convex_measure_eq_lem_3288 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) :
    W.K Z (convexMeasureDef_70 w r m) = W.K (Z ∘ .inl) (convexMeasureDef_622 w r) := by
  rw [W.convex_measure_eq_lem_2208 Z Function.Embedding.inl (convexMeasureDef_70 w r m) h.1 h.2]
  · rfl
  · rintro ⟨α | q, j⟩ hp
    · exact absurd ⟨α, rfl⟩ hp
    · rfl

theorem convex_measure_eq_lem_6980 (hw : ∀ i, IsConvexMeasureLePred8 (w (i + 1)) (w i)) {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {𝔖}
    (hc : W.ConvexMeasureStruct78 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) {Z Y : convexMeasureDef_416}
    (h : R.ConvexMeasureNs52 ![Z, Y] ![z 0, z r]) :
    R.ConvexMeasureNs52 ![Z + (𝔭.sumDef_10 ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (convexMeasureDef_622 w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.sumDef_10 ^ r) • Y, Y] (convexMeasureDef_622 w r)) := by
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ m : ℕ, ∃ V : Fin m × Fin r → convexMeasureDef_416,
      R.ConvexMeasureNs52 (Sum.elim ![Z, Y] V) (core_arithmetic_le_lem_104 z r m) ∧
      (R.ConvexMeasureNs52 ![Z + (𝔭.sumDef_10 ^ r) • Y, Y] ![z 0, z r] →
        R.ConvexMeasureNs52 (Sum.elim ![Z + (𝔭.sumDef_10 ^ r) • Y, Y] V) (core_arithmetic_le_lem_104 z r m)) := by
    intro m
    obtain ⟨V, -, -, hV⟩ := R.convex_measure_eq_lem_696 h.1 (w := fun q : Fin m × Fin r => z q.2)
      fun q => (hl.1 q.2 q.2.2.le).2
    refine ⟨V, hV (fun γ _ v => v γ) ![z 0, z r] h, fun h' => ?_⟩
    have hf : (fun (γ : Fin 2) i ω => ![Z i ω + 𝔭.sumDef_10 i ^ r * Y i ω, Y i ω] γ) =
        ![Z + (𝔭.sumDef_10 ^ r) • Y, Y] := by
      funext γ i ω; fin_cases γ <;> simp
    have := hV (fun γ i v => ![v 0 + 𝔭.sumDef_10 i ^ r * v 1, v 1] γ) ![z 0, z r] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hf]; exact h')
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rwa [hf] at this
  have h_step_hyp_14600 : ∀ {m : ℕ} (V : Fin m × Fin r → convexMeasureDef_416),
      wittSubspaceDef_454 (.inl 0) (.inl 1) (𝔭.sumDef_10 ^ r) (Sum.elim ![Z, Y] V) =
        Sum.elim ![Z + (𝔭.sumDef_10 ^ r) • Y, Y] V := by
    intro m V
    funext α
    rcases α with α | q
    · fin_cases α <;> simp [wittSubspaceDef_454, Function.update]
    · simp [wittSubspaceDef_454]
  have h_step_hyp_41566 : R.ConvexMeasureNs52 ![Z + (𝔭.sumDef_10 ^ r) • Y, Y] ![z 0, z r] := by
    obtain ⟨V, hV, -⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 1
    have := ((convex_measure_prop_lem_964 hw hr hl (m := 1) 0) _ hV).1
    rw [h_step_hyp_14600] at this
    exact this.comp Function.Embedding.inl
  refine ⟨h_step_hyp_41566, dist_le_zero.mp ?_⟩
  refine W.convex_measure_prop_lem_412 h_step_hyp_14842 _ _ 0 (√(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_
  obtain ⟨V, hV, hV'⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 m
  have hV' := hV' h_step_hyp_41566
  have hF := ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV
  have hF' := ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV'
  refine ⟨Fin 2 ⊕ Fin m × Fin r, inferInstance, _, _, convexMeasureDef_70 w r m, convexMeasureDef_70 w r m,
    fun l => convexMeasureDef_554 w r l, fun l => convexMeasureDef_554 w r l, hF, hF', hc _ _ hV (abs_lt_lem_514 hl m),
    hc _ _ hV' (abs_lt_lem_514 hl m), by rw [convex_measure_eq_lem_3288 hF]; rfl, by rw [convex_measure_eq_lem_3288 hF']; rfl, fun l => ?_,
    fun l => ?_, fun l l' hll => ?_, fun l => ?_⟩
  · refine W.convex_measure_eq_lem_6172 hF hF' _ fun α hα => ?_
    rcases α with α | q
    · simp [convexMeasureDef_554] at hα
    · rfl
  · beta_reduce
    calc norm_integral_eq_of_measurable_lem (W.K _ (convexMeasureDef_554 w r l)) = √(norm_integral_eq_of_measurable_lem (W.K _ (convexMeasureDef_554 w r l)) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ _ := by rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, convex_measure_prop_of_sum_lem_58 hF]; simp
  · simp only [convex_measure_prop_of_sum_lem_58 hF, hll, ite_false]
  · rw [← h_step_hyp_14600, ((convex_measure_prop_lem_964 hw hr hl l) _ hV).2, dist_self]

theorem convex_measure_eq_lem_5544 {Z Y : convexMeasureDef_416} (IsConvexMeasureExistsPred82 : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i =>
      absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i)))) :
    R.ConvexMeasureNs492 Z fun _ : Unit => Y := by
  have measurable_exp_eq_of_cont_lem_2 : ∀ {Γ : Type} [MeasurableSpace Γ] [Countable Γ] [MeasurableSingletonClass Γ]
      (f : towerBound → Γ), Loc f → Measurable f := fun f hf => measurable_to_countable' fun x =>
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.measurable_abs_eq_lem_6 (hf.comp fun g => g = x)
  unfold ConvexMeasureNs2052.ConvexMeasureNs492
  refine hi.mono (fun i => convex_measure_le_lem_3812 _ _) fun i => ?_
  have hZ' := measurable_exp_eq_of_cont_lem_2 _ (IsConvexMeasureExistsPred82 i)
  have hY' := measurable_exp_eq_of_cont_lem_2 _ (hY i)
  have hg : Measurable fun y : ℤ => fun _ : Unit => y :=
    measurable_pi_iff.mpr fun _ => measurable_id
  have e1 : CoreArithmeticInjNs2.map (fun ω => (Z i ω, fun _ : Unit => Y i ω)) =
      (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)).map (Prod.map id fun y _ => y) := by
    rw [Measure.map_map (measurable_id.prodMap hg) (hZ'.prodMk hY')]; rfl
  have e2 : (CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map fun ω (_ : Unit) => Y i ω) =
      ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i))).map (Prod.map id fun y _ => y) := by
    rw [← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id, Measure.map_map hg hY']; rfl
  beta_reduce
  rw [e1, e2]
  exact discr_measurable_le_lem _ _ (Prod.map (id : ℤ → ℤ) fun (y : ℤ) (_ : Unit) => y)

theorem convex_measure_prop_lem_244 {X Y : convexMeasureDef_416} {x y} (hX : R.ConvexMeasureNs40 X x) (hY : R.ConvexMeasureNs40 Y y)
    (h : R.ConvexMeasureNs492 Y fun _ : Unit => X) : R.ConvexMeasureNs52 ![X, Y] ![x, y] := by
  have hC := hX.option hY h
  let e : Fin 2 ↪ Option Unit := ⟨![some (), none], by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  convert hC.comp e using 1 <;> funext i <;> fin_cases i <;> rfl

end PlacedTensorLiouville.Heights.ConvexMeasureNs438
