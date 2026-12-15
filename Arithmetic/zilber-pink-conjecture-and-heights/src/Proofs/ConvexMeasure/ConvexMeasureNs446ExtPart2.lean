module
public import Proofs.ConvexMeasure.ConvexMeasureNs446ConvexMeasureEqPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs446
open Function (update update_of_ne)

variable {R : ConvexMeasureNs2052} {σ : Type} [Fintype σ] {m : ℕ}

def ext {n : ℕ} (m : ℕ) (a : σ × Fin n → ℝ≥0) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim (fun β => a (β, p.2)) 0 p.1

def IsSumEqPred {n : ℕ} (σ : Type) (y : Fin 2 → Fin n → ℝ≥0) (l : Fin m) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim 0 (fun k => if k.1 = l then y k.2 p.2 else 0) p.1

variable (W : ConvexMeasureNs1562 R) {V : σ ⊕ Fin m × Fin 2 → convexMeasureDef_416}

theorem abs_sum_lt_lem_4 (h : ConvexMeasureNs1562.ConvexMeasureNs1988 R V) (a : σ × Fin R.n → ℝ≥0) : W.K V (ext m a) = W.K (V ∘ Sum.inl) a := by
  rw [W.convex_measure_eq_lem_2208 V Function.Embedding.inl _ h.1 h.2 (by rintro ⟨β | k, j⟩ hp <;> simp_all [ext])]
  rfl

theorem convex_measure_prop_of_sum_lem_28 (h : ConvexMeasureNs1562.ConvexMeasureNs1988 R V) (y : Fin 2 → Fin R.n → ℝ≥0) (l l' : Fin m) :
    tensorLiouvilleDef_126 (W.K V (IsSumEqPred σ y l)) (W.K V (IsSumEqPred σ y l')) = if l = l' then
      ∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.convex_measure_prop_of_sum_lem_8 h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ coeff_ne_zero_of_val_lem => by simp [IsSumEqPred, coeff_ne_zero_of_val_lem]) (by simp)]
  split_ifs with hl <;> simp [IsSumEqPred, hl]

theorem convex_measure_eq_lem_6508 [DecidableEq σ] {α : σ} {Z : convexMeasureDef_416} (h : ConvexMeasureNs1562.ConvexMeasureNs1988 R V) (h' : ConvexMeasureNs1562.ConvexMeasureNs1988 R (update V (.inl α) Z))
    (y : Fin 2 → Fin R.n → ℝ≥0) (l : Fin m) : W.K (update V (.inl α) Z) (IsSumEqPred σ y l) = W.K V (IsSumEqPred σ y l) :=
  W.convex_measure_eq_lem_6172 h' h _ fun β hβ => by
    rcases β with β | k
    · simp [IsSumEqPred] at hβ
    · exact update_of_ne (by simp) _ _

noncomputable def IsLogEventuallyPred (R : ConvexMeasureNs2052) (w' : ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  ![fun i => w' i + 3 * Real.log (R.J i), fun i => w' i + Real.log (R.J i)]

theorem convex_measure_prop_of_log_lem_76 {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hw : R.ConvexMeasureNs764 w) (hw' : R.ConvexMeasureNs764 w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) (b : Fin 2) :
    R.ConvexMeasureNs764 (IsLogEventuallyPred R w' b) := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨(hw'.1.and (log_eventually_lem_4 (R := R))).mono fun i ⟨h, matrix_eq_zero_lem_168⟩ => ?_, c, hc,
    ((h2.and (log_eventually_lem_4 (R := R))).and hwc).mono fun i ⟨⟨h, matrix_eq_zero_lem_168⟩, h'⟩ => ?_⟩
  · fin_cases b <;> simp [IsLogEventuallyPred] <;> linarith
  · have := Real.log_natCast_nonneg (u i)
    fin_cases b <;> simp [IsLogEventuallyPred] <;> linarith

omit [Fintype σ] in
theorem convex_measure_eq_of_log_lem_2 {u : ℕ → ℕ} {z : σ → ℕ → ℝ} {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ z α i) (l : Fin m) :
    ConvexMeasureNs2232 R u (Sum.elim z fun k : Fin m × Fin 2 => IsLogEventuallyPred R (z γ) k.2) (.inl α) (.inr (l, 0)) (.inr (l, 1))
      (.inl γ) := by
  refine ⟨by simp, by simp, by simpa using coeff_ne_zero_of_val_lem, by simp, by simp, ?_, ?_, ?_⟩
  · filter_upwards [h1, log_eventually_lem_4 (R := R)] with i h matrix_eq_zero_lem_168
    simp [IsLogEventuallyPred]
    constructor <;> linarith
  · filter_upwards [h2, log_eventually_lem_4 (R := R)] with i h matrix_eq_zero_lem_168
    simp [IsLogEventuallyPred]
    linarith
  · exact Filter.Eventually.of_forall fun i => by simp [IsLogEventuallyPred]

end PlacedTensorLiouville.Heights.ConvexMeasureNs446
