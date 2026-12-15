module

public import Proofs.ConvexMeasure.ConvexMeasureNs446ConvexMeasureEq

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

theorem abs_sum_lt_lem_4 (h : ConvexMeasureNs1562.ConvexMeasureNs1988 R V) (a : σ × Fin R.n → ℝ≥0) : W.K V (ext m a) = W.K (V ∘ Sum.inl) a :=
  W.convex_measure_eq_lem_2208 V Function.Embedding.inl _ h.1 h.2 (by rintro ⟨β | k, j⟩ hp <;> simp_all [ext])

theorem convex_measure_prop_of_sum_lem_28 (h : ConvexMeasureNs1562.ConvexMeasureNs1988 R V) (y : Fin 2 → Fin R.n → ℝ≥0) (l l' : Fin m) :
    tensorLiouvilleDef_126 (W.K V (IsSumEqPred σ y l)) (W.K V (IsSumEqPred σ y l')) = if l = l' then
      ∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.convex_measure_prop_of_sum_lem_8 h, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single l (fun k _ hk => by simp [IsSumEqPred, hk])
    (by simp)]
  by_cases e : l = l' <;> simp [IsSumEqPred, e]

theorem convex_measure_eq_lem_6508 [DecidableEq σ] {α : σ} {Z : convexMeasureDef_416} (h : ConvexMeasureNs1562.ConvexMeasureNs1988 R V) (h' : ConvexMeasureNs1562.ConvexMeasureNs1988 R (update V (.inl α) Z))
    (y : Fin 2 → Fin R.n → ℝ≥0) (l : Fin m) : W.K (update V (.inl α) Z) (IsSumEqPred σ y l) = W.K V (IsSumEqPred σ y l) :=
  W.convex_measure_eq_lem_6172 h' h _ (by
    rintro (β | k) ⟨j, hj⟩
    exacts [absurd rfl hj, update_of_ne Sum.inr_ne_inl _ _])

noncomputable def IsLogEventuallyPred (R : ConvexMeasureNs2052) (w' : ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  ![fun i => w' i + 3 * Real.log (R.J i), fun i => w' i + Real.log (R.J i)]

theorem convex_measure_prop_of_log_lem_76 {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hw : R.ConvexMeasureNs764 w) (hw' : R.ConvexMeasureNs764 w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) (b : Fin 2) :
    R.ConvexMeasureNs764 (IsLogEventuallyPred R w' b) := by
  refine convex_measure_prop_lem_1364 hw' hw ?_
  filter_upwards [h2, log_eventually_lem_4] with i h₁ h₂
  have h₃ := Real.log_natCast_nonneg (u i)
  fin_cases b <;> simp only [IsLogEventuallyPred, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    constructor <;> linarith

omit [Fintype σ] in
theorem convex_measure_eq_of_log_lem_2 {u : ℕ → ℕ} {z : σ → ℕ → ℝ} {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ z α i) (l : Fin m) :
    ConvexMeasureNs2232 R u (Sum.elim z fun k : Fin m × Fin 2 => IsLogEventuallyPred R (z γ) k.2) (.inl α) (.inr (l, 0)) (.inr (l, 1))
      (.inl γ) where
  val_fld_3964 := Sum.inl_ne_inr
  val_fld_2426 := Sum.inl_ne_inr
  val_fld_5676 := Sum.inl_injective.ne coeff_ne_zero_of_val_lem
  polynomialRingsDef_1072 := by simp
  val_fld_110 := Sum.inr_ne_inl
  pair := by
    filter_upwards [h1, log_eventually_lem_4] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) = z γ i + Real.log (R.J i) + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i + Real.log (R.J i)
    constructor <;> linarith
  top := by
    filter_upwards [h2, log_eventually_lem_4] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) + Real.log (u i) + Real.log (R.J i) ≤ z α i
    linarith
  low := Eventually.of_forall fun _ => le_rfl

end PlacedTensorLiouville.Heights.ConvexMeasureNs446
