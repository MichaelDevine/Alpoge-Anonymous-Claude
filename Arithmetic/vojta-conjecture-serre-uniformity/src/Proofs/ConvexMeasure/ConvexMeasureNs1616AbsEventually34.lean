module

public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart3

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
  refine ConvexMeasureNs178.mono' h (Eventually.of_forall fun _ => measureReal_nonneg)
    (hu.mono fun i hi => measureReal_mono fun ω hω => ?_)
  rw [Set.mem_ofPred_eq, convex_measure_eq_lem_7034, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)

def wittSubspaceDef_454 [DecidableEq σ] (α γ : σ) (u : convexMeasureDef_58) (Z : σ → convexMeasureDef_416) : σ → convexMeasureDef_416 := update Z α (Z α + u • Z γ)

section CoreArithmeticNs502
variable [DecidableEq σ] {α β γ : σ}

theorem convex_measure_ne_lem_48 (coeff_ne_zero_of_val_lem : α ≠ γ) (u : convexMeasureDef_58) (Z : σ → convexMeasureDef_416) : wittSubspaceDef_454 α γ u (wittSubspaceDef_454 α γ (-u) Z) = Z := by
  simp [wittSubspaceDef_454, coeff_ne_zero_of_val_lem.symm]

theorem convex_measure_eq_lem_4496 (hαβ : α ≠ β) (h_ne_hyp_96 : β ≠ γ) (hαγ : α ≠ γ) (u v : convexMeasureDef_58) (Z : σ → convexMeasureDef_416) :
    wittSubspaceDef_454 α β (-u) (wittSubspaceDef_454 β γ (-v) (wittSubspaceDef_454 α β u (wittSubspaceDef_454 β γ v Z))) = wittSubspaceDef_454 α γ (u * v) Z := by
  funext δ
  by_cases hα : δ = α
  · simp only [hα, wittSubspaceDef_454, update_self, update_of_ne hαβ, update_of_ne hαβ.symm, update_of_ne h_ne_hyp_96.symm,
      update_of_ne hαγ.symm]
    module
  · by_cases hβ : δ = β
    · simp only [hβ, wittSubspaceDef_454, update_self, update_of_ne hαβ.symm, update_of_ne h_ne_hyp_96.symm, update_of_ne hαγ.symm]
      module
    · simp only [wittSubspaceDef_454, update_of_ne hα, update_of_ne hβ]

variable [Fintype σ]

theorem convex_measure_prop_of_exp_abs_lem_4 {Z : σ → convexMeasureDef_416} {s} (h : R.ConvexMeasureNs52 Z s) (coeff_ne_zero_of_val_lem : α ≠ γ) {u : convexMeasureDef_58}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.ConvexMeasureNs52 (wittSubspaceDef_454 α γ u Z) s := by
  refine (convex_measure_eq_of_exp_lem_6 h α (fun i x => u i * x γ) (fun i x y hxy => congrArg (u i * ·) (hxy γ coeff_ne_zero_of_val_lem.symm)) ⟨1, ?_⟩).1
  refine convex_measure_prop_of_abs_lem_28 (h.core_arithmetic_prop_lem_3572 γ).IsPolynomialRingsLePred u ?_
  filter_upwards [hu, ConvexMeasureIndexNs.exp_eventually_lem_2] with i hi matrix_eq_zero_lem_168
  rw [le_div_iff₀ matrix_eq_zero_lem_168]
  linarith

variable (W : ConvexMeasureNs1562 R) (𝔭 : CoreArithmeticNs226) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)

def WittSubspacePointsNs4 (α γ : σ) (u : convexMeasureDef_58) : Prop := ∀ Z : σ → convexMeasureDef_416, R.ConvexMeasureNs52 Z s →
  R.ConvexMeasureNs52 (wittSubspaceDef_454 α γ u Z) s ∧ W.ν 𝔭 (W.K (wittSubspaceDef_454 α γ u Z) a) = W.ν 𝔭 (W.K Z a)

variable {W 𝔭 s a}

theorem WittSubspacePointsNs4.convex_measure_prop_lem_24 (hαβ : α ≠ β) (h_ne_hyp_96 : β ≠ γ) (hαγ : α ≠ γ) {u v : convexMeasureDef_58} (hu : WittSubspacePointsNs4 W 𝔭 s a α β u)
    (hu' : WittSubspacePointsNs4 W 𝔭 s a α β (-u)) (core_arithmetic_eq_lem_15176 : WittSubspacePointsNs4 W 𝔭 s a β γ v) (hv' : WittSubspacePointsNs4 W 𝔭 s a β γ (-v)) :
    WittSubspacePointsNs4 W 𝔭 s a α γ (u * v) := fun Z h => by
  obtain ⟨c₁, e₁⟩ := core_arithmetic_eq_lem_15176 Z h
  obtain ⟨c₂, e₂⟩ := hu _ c₁
  obtain ⟨c₃, e₃⟩ := hv' _ c₂
  obtain ⟨c₄, e₄⟩ := hu' _ c₃
  rw [← convex_measure_eq_lem_4496 hαβ h_ne_hyp_96 hαγ]
  exact ⟨c₄, e₄.trans (e₃.trans (e₂.trans e₁))⟩

theorem convex_measure_prop_of_exp_lem_4 {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (coeff_ne_zero_of_val_lem : α ≠ γ) (hE : W.CoreArithmeticNs24 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.sumDef_10 i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : IsConvexMeasureLePred8 (fun j => a (α, j)) fun j => a (γ, j)) :
    WittSubspacePointsNs4 W 𝔭 s a α γ 𝔭.sumDef_10 ∧ WittSubspacePointsNs4 W 𝔭 s a α γ (-𝔭.sumDef_10) := by
  have habs : ∀ i, |(𝔭.sumDef_10 i : ℝ)| = 𝔭.sumDef_10 i := fun i => abs_of_nonneg (by exact_mod_cast abs_eventually_lem_34 𝔭 i)
  have step : ∀ Z, R.ConvexMeasureNs52 Z s → W.ν 𝔭 (W.K (wittSubspaceDef_454 α γ 𝔭.sumDef_10 Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z h => hE Z s α γ a coeff_ne_zero_of_val_lem h rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z h => ⟨convex_measure_prop_of_exp_abs_lem_4 h coeff_ne_zero_of_val_lem (by simpa only [habs] using hu), step Z h⟩, fun Z h => ?_⟩
  have h' : R.ConvexMeasureNs52 (wittSubspaceDef_454 α γ (-𝔭.sumDef_10) Z) s :=
    convex_measure_prop_of_exp_abs_lem_4 h coeff_ne_zero_of_val_lem (by simpa only [Pi.neg_apply, Int.cast_neg, abs_neg, habs] using hu)
  exact ⟨h', by rw [← step _ h', convex_measure_ne_lem_48 coeff_ne_zero_of_val_lem]⟩

theorem convex_measure_prop_lem_1012 {𝔖 r z} (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    WittSubspacePointsNs4 W 𝔭 s a (e 0) (e (k + 1)) (𝔭.sumDef_10 ^ (k + 1)) ∧ WittSubspacePointsNs4 W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.sumDef_10 ^ (k + 1)) := by
  have step : ∀ k < r, WittSubspacePointsNs4 W 𝔭 s a (e k) (e (k + 1)) 𝔭.sumDef_10 ∧ WittSubspacePointsNs4 W 𝔭 s a (e k) (e (k + 1)) (-𝔭.sumDef_10) := by
    intro k hk
    refine convex_measure_prop_of_exp_lem_4 hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact convex_measure_le_lem_936 _ _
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
end CoreArithmeticNs502

theorem exp_le_lem_118 {W : ConvexMeasureNs1562 R} {𝔭 : CoreArithmeticNs226} {𝔖 r z} (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) (k : ℕ) (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.sumDef_10 i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i h₁ h₂ matrix_eq_zero_lem_168
    have h0 : (0 : ℝ) ≤ 𝔭.sumDef_10 i := by exact_mod_cast abs_eventually_lem_34 𝔭 i
    have h₃ : 𝔭.sumDef_10 i * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) matrix_eq_zero_lem_168
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

end PlacedTensorLiouville.Heights.ConvexMeasureNs1616
