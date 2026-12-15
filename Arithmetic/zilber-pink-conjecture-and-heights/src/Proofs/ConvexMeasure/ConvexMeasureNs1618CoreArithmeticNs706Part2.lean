module
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs564Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs1618

variable {R : ConvexMeasureNs2052} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_416} {z : σ → ℕ → ℝ} {α γ : σ}

abbrev CoreArithmeticNs706 (α γ : σ) : Type := {δ // δ ≠ α ∧ δ ≠ γ}

def split (coeff_ne_zero_of_val_lem : α ≠ γ) : Unit ⊕ Unit ⊕ CoreArithmeticNs706 α γ ≃ σ where
  toFun := Sum.elim (fun _ => α) (Sum.elim (fun _ => γ) Subtype.val)
  invFun δ := if h : δ = α then .inl () else if h' : δ = γ then .inr (.inl ()) else .inr (.inr ⟨δ, h, h'⟩)
  left_inv := by
    rintro (_ | _ | ⟨δ, h, h'⟩) <;> simp [*, coeff_ne_zero_of_val_lem.symm]
  right_inv δ := by
    by_cases h : δ = α
    · simp [h]
    · by_cases h' : δ = γ <;> simp [h, h', coeff_ne_zero_of_val_lem.symm]

omit [Fintype σ] in
theorem convex_measure_eq_lem_1790 {β : Type} (coeff_ne_zero_of_val_lem : α ≠ γ) (p q : β) (f : σ → β) :
    Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ : CoreArithmeticNs706 α γ => f δ) ∘ (split coeff_ne_zero_of_val_lem).symm.toEmbedding =
      Function.update (Function.update f γ q) α p := by
  funext δ
  rcases eq_or_ne δ α with rfl | h
  · simp [split]
  rcases eq_or_ne δ γ with rfl | h' <;> simp [split, *]

theorem sum_eq_lem_2088 (coeff_ne_zero_of_val_lem : α ≠ γ) (s m : σ → ℝ) (d : ℝ) (hs : s α = s γ) :
    ∑ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      ∑ δ, m δ * s δ + d * (m α - m γ) := by
  have key : ∀ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      m δ * s δ + d * ((if δ = α then m δ else 0) - if δ = γ then m δ else 0) := by
    intro δ
    rcases eq_or_ne δ α with rfl | h
    · simp [coeff_ne_zero_of_val_lem, hs]
      ring
    rcases eq_or_ne δ γ with rfl | h'
    · simp [h]
      ring
    · simp [h, h', mul_comm]
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem convex_measure_eq_of_log_lem_12 (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ) {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hd : 0 < R.matrix_linear_le_lem_4 fun i => Real.log (u i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.ConvexMeasureNs764 fun i => z α i + Real.log (u i)) :
    R.ConvexMeasureNs564 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : CoreArithmeticNs706 α γ => Z δ) (z α) (z γ) (fun δ => z δ) u := by
  refine ⟨?_, h1.mono fun i hi => hi.1, (hu.and h1).mono fun i hi => ⟨hi.1, hi.2.2⟩, hd, IsConvexMeasureExistsPred82.2.1 γ, h2⟩
  convert IsConvexMeasureExistsPred82.comp (split coeff_ne_zero_of_val_lem).toEmbedding using 1 <;> funext s <;> rcases s with ⟨⟩ | ⟨⟩ | δ <;> rfl

theorem convex_measure_prop_lem_92 {w w' y : ℕ → ℝ} (hw : R.ConvexMeasureNs764 w) (hw' : R.ConvexMeasureNs764 w')
    (h : ∀ᶠ i in (R.U : Filter ℕ), w' i ≤ y i ∧ y i ≤ w i) : R.ConvexMeasureNs764 y := by
  obtain ⟨c, norm_le_lem_26, hc⟩ := hw.2
  refine ⟨?_, c, norm_le_lem_26, ?_⟩
  · filter_upwards [hw'.1, h] with i h1 h2 using h1.trans h2.1
  · filter_upwards [hc, h] with i h1 h2 using h2.2.trans h1

theorem convex_measure_prop_of_exp_abs_lem_4 (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ) {χ : convexMeasureDef_58}
    (hχ : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.ConvexMeasureNs52 (Function.update Z α (Z α + χ • Z γ)) z := by
  refine (ConvexMeasureNs2052.convex_measure_eq_of_exp_lem_6 IsConvexMeasureExistsPred82 α (fun i v => χ i * v γ)
    (fun i v v' core_arithmetic_eq_lem_15176 => by simp only [core_arithmetic_eq_lem_15176 γ (Set.mem_compl_singleton_iff.2 coeff_ne_zero_of_val_lem.symm)]) ⟨1, ?_⟩).1
  refine (IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 γ).IsPolynomialRingsLePred.mono' (Eventually.of_forall fun i => measureReal_nonneg) ?_
  filter_upwards [hχ, ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi matrix_eq_zero_lem_168
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Int.cast_mul, abs_mul, one_mul] at hω ⊢
  by_contra hle
  have h2 : |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i) / R.J i := by
    rw [le_div_iff₀ matrix_eq_zero_lem_168]
    linarith
  linarith [mul_le_mul_of_nonneg_left (not_lt.1 hle) (abs_nonneg (χ i : ℝ))]

end PlacedTensorLiouville.Heights.ConvexMeasureNs1618
