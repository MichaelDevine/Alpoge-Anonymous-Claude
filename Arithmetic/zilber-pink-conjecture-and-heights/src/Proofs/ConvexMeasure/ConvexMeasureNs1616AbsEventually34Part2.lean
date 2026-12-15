module

public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart6

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs1616
open ConvexMeasureNs2052 Function

variable {R : ConvexMeasureNs2052} {σ : Type}

theorem abs_eventually_lem_34 (𝔭 : CoreArithmeticNs226) (i : ℕ) : 0 ≤ 𝔭.sumDef_10 i := by
  cases 𝔭 <;> simp [CoreArithmeticNs226.sumDef_10]
theorem convex_measure_prop_of_abs_lem_28 {Y : convexMeasureDef_416} {N N' : ℕ → ℝ} (h : R.Below Y N) (u : convexMeasureDef_58)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.Below (u • Y) N' := by
  unfold ConvexMeasureNs2052.Below at h ⊢
  refine h.mono' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hu] with i hi
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_setOf_eq, convex_measure_eq_lem_7034, Int.cast_mul, abs_mul] at hω ⊢
  nlinarith [abs_nonneg (u i : ℝ)]
def wittSubspaceDef_454 [DecidableEq σ] (α γ : σ) (u : convexMeasureDef_58) (Z : σ → convexMeasureDef_416) : σ → convexMeasureDef_416 :=
  update Z α (Z α + u • Z γ)

section CoreArithmeticNs502
variable [DecidableEq σ] {α β γ : σ}

theorem convex_measure_ne_lem_48 (coeff_ne_zero_of_val_lem : α ≠ γ) (u : convexMeasureDef_58) (Z : σ → convexMeasureDef_416) :
    wittSubspaceDef_454 α γ u (wittSubspaceDef_454 α γ (-u) Z) = Z := by
  simp [wittSubspaceDef_454, coeff_ne_zero_of_val_lem.symm]
theorem convex_measure_eq_lem_4496 (hαβ : α ≠ β) (h_ne_hyp_96 : β ≠ γ) (hαγ : α ≠ γ) (u v : convexMeasureDef_58)
    (Z : σ → convexMeasureDef_416) :
    wittSubspaceDef_454 α β (-u) (wittSubspaceDef_454 β γ (-v) (wittSubspaceDef_454 α β u (wittSubspaceDef_454 β γ v Z))) = wittSubspaceDef_454 α γ (u * v) Z := by
  funext δ i ω
  simp only [wittSubspaceDef_454, update_apply, hαβ, h_ne_hyp_96, hαγ, hαβ.symm, h_ne_hyp_96.symm, hαγ.symm, if_false]
  split_ifs <;> subst_vars <;> simp <;> ring
variable [Fintype σ]

theorem convex_measure_prop_of_exp_abs_lem_4 {Z : σ → convexMeasureDef_416} {s} (h : R.ConvexMeasureNs52 Z s) (coeff_ne_zero_of_val_lem : α ≠ γ) {u : convexMeasureDef_58}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.ConvexMeasureNs52 (wittSubspaceDef_454 α γ u Z) s := by
  refine (convex_measure_eq_of_exp_lem_6 h α (fun i v => u i * v γ) (fun i x y e => by
    simp only [e γ coeff_ne_zero_of_val_lem.symm]) ⟨1, convex_measure_prop_of_abs_lem_28 (h.core_arithmetic_prop_lem_3572 γ).IsPolynomialRingsLePred u ?_⟩).1
  filter_upwards [hu, R.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi hj
  rw [one_mul, le_div_iff₀ hj]
  linarith
variable (W : ConvexMeasureNs1562 R) (𝔭 : CoreArithmeticNs226) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)

def WittSubspacePointsNs4 (α γ : σ) (u : convexMeasureDef_58) : Prop := ∀ Z : σ → convexMeasureDef_416, R.ConvexMeasureNs52 Z s →
  R.ConvexMeasureNs52 (wittSubspaceDef_454 α γ u Z) s ∧ W.ν 𝔭 (W.K (wittSubspaceDef_454 α γ u Z) a) = W.ν 𝔭 (W.K Z a)

variable {W 𝔭 s a}

theorem WittSubspacePointsNs4.convex_measure_prop_lem_24 (hαβ : α ≠ β) (h_ne_hyp_96 : β ≠ γ) (hαγ : α ≠ γ) {u v : convexMeasureDef_58}
    (hu : WittSubspacePointsNs4 W 𝔭 s a α β u) (hu' : WittSubspacePointsNs4 W 𝔭 s a α β (-u)) (core_arithmetic_eq_lem_15176 : WittSubspacePointsNs4 W 𝔭 s a β γ v)
    (hv' : WittSubspacePointsNs4 W 𝔭 s a β γ (-v)) :
    WittSubspacePointsNs4 W 𝔭 s a α γ (u * v) := by
  intro Z IsConvexMeasureExistsPred82
  obtain ⟨h1, e1⟩ := core_arithmetic_eq_lem_15176 Z IsConvexMeasureExistsPred82
  obtain ⟨h2, e2⟩ := hu _ h1
  obtain ⟨h3, matrix_linear_eq_lem_9940⟩ := hv' _ h2
  obtain ⟨h4, matrix_linear_eq_lem_662⟩ := hu' _ h3
  rw [← convex_measure_eq_lem_4496 hαβ h_ne_hyp_96 hαγ u v Z]
  exact ⟨h4, matrix_linear_eq_lem_662.trans (matrix_linear_eq_lem_9940.trans (e2.trans e1))⟩
theorem convex_measure_prop_of_exp_lem_4 {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (coeff_ne_zero_of_val_lem : α ≠ γ) (hE : W.CoreArithmeticNs24 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.sumDef_10 i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : IsConvexMeasureLePred8 (fun j => a (α, j)) fun j => a (γ, j)) :
    WittSubspacePointsNs4 W 𝔭 s a α γ 𝔭.sumDef_10 ∧ WittSubspacePointsNs4 W 𝔭 s a α γ (-𝔭.sumDef_10) := by
  have hc : ∀ {Z : σ → convexMeasureDef_416}, R.ConvexMeasureNs52 Z s → ∀ u : convexMeasureDef_58, (u = 𝔭.sumDef_10 ∨ u = -𝔭.sumDef_10) →
      R.ConvexMeasureNs52 (wittSubspaceDef_454 α γ u Z) s := fun IsConvexMeasureExistsPred82 u hu' => convex_measure_prop_of_exp_abs_lem_4 IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem (by
    filter_upwards [hu] with i hi
    rcases hu' with rfl | rfl <;> simpa [abs_of_nonneg, abs_eventually_lem_34] using hi)
  have key : ∀ Z, R.ConvexMeasureNs52 Z s → W.ν 𝔭 (W.K (wittSubspaceDef_454 α γ 𝔭.sumDef_10 Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z IsConvexMeasureExistsPred82 => hE Z s α γ a coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z IsConvexMeasureExistsPred82 => ⟨hc IsConvexMeasureExistsPred82 _ (.inl rfl), key Z IsConvexMeasureExistsPred82⟩, fun Z IsConvexMeasureExistsPred82 => ⟨hc IsConvexMeasureExistsPred82 _ (.inr rfl), ?_⟩⟩
  have := key _ (hc IsConvexMeasureExistsPred82 _ (.inr rfl))
  rwa [convex_measure_ne_lem_48 coeff_ne_zero_of_val_lem, eq_comm] at this
theorem convex_measure_prop_lem_1012 {𝔖 r z} (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    WittSubspacePointsNs4 W 𝔭 s a (e 0) (e (k + 1)) (𝔭.sumDef_10 ^ (k + 1)) ∧
      WittSubspacePointsNs4 W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.sumDef_10 ^ (k + 1)) := by
  have st : ∀ k < r, WittSubspacePointsNs4 W 𝔭 s a (e k) (e (k + 1)) 𝔭.sumDef_10 ∧
      WittSubspacePointsNs4 W 𝔭 s a (e k) (e (k + 1)) (-𝔭.sumDef_10) := fun k hk => by
    refine convex_measure_prop_of_exp_lem_4 hs (he _ _ (by omega) hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz (k + 1) hk]; exact ((hl.2 k hk).1)
    · rw [hz k hk.le, hz (k + 1) hk]; exact ((hl.2 k hk).2)
    · rw [ha k hk.le, ha (k + 1) hk, show r - k = r - (k + 1) + 1 by omega]
      exact convex_measure_le_lem_936 _ _
  induction k with
  | zero => simpa using st 0 hk
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := st (k + 1) hk
    have d1 := he 0 (k + 1) (by omega) (by omega)
    have d2 := he (k + 1) (k + 2) (by omega) hk
    have d3 := he 0 (k + 2) (by omega) hk
    rw [pow_succ, ← neg_mul]
    exact ⟨h1.convex_measure_prop_lem_24 d1 d2 d3 h2 h3 h4, h2.convex_measure_prop_lem_24 d1 d2 d3 (by rwa [neg_neg]) h3 h4⟩
end CoreArithmeticNs502

theorem exp_le_lem_118 {W : ConvexMeasureNs1562 R} {𝔭 : CoreArithmeticNs226} {𝔖 r z} (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) (k : ℕ)
    (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.sumDef_10 i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, R.tendsto_abs_eventually_lem_2.eventually_ge_atTop 1]
      with i h1 h2 h3
    have hm : (0 : ℝ) ≤ 𝔭.sumDef_10 i := by exact_mod_cast abs_eventually_lem_34 𝔭 i
    rw [pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hm k)).trans h1
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (mul_nonneg hm (Real.exp_pos (z (k + 1) i)).le)]
end PlacedTensorLiouville.Heights.ConvexMeasureNs1616
