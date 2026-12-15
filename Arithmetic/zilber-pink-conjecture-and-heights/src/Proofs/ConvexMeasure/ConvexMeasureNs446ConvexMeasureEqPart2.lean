module
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart9

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs446
open Function (update update_self update_of_ne update_idem update_comm)

variable {R : ConvexMeasureNs2052} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → convexMeasureDef_416} {z : ρ → ℕ → ℝ}

theorem convex_measure_eq_of_log_lem_10 (h : R.ConvexMeasureNs52 V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i,
    DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.ConvexMeasureNs40 (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.ConvexMeasureNs52 (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (ConvexMeasureNs2052.convex_measure_eq_of_exp_lem_6 h α f hf ⟨1, ConvexMeasureNs2052.ConvexMeasureNs178.mono'
    (ConvexMeasureNs2052.ConvexMeasureNs40.IsPolynomialRingsLePred hs) (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi matrix_eq_zero_lem_168
  have : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ matrix_eq_zero_lem_168, ← Real.exp_log matrix_eq_zero_lem_168, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun _ hω => lt_of_le_of_lt this hω

theorem convex_measure_prop_of_log_lem_26 (h : R.ConvexMeasureNs52 V z) {α γ : ρ} (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.ConvexMeasureNs52 (update V α (V α +
        V γ)) z :=
  convex_measure_eq_of_log_lem_10 h α (fun _ x => x γ) (fun _ _ _ hx => hx γ coeff_ne_zero_of_val_lem.symm) (ConvexMeasureNs2052.ConvexMeasureNs52.core_arithmetic_prop_lem_3572 h γ)
      hle

theorem convex_measure_eq_lem_4514 (W : ConvexMeasureNs1562 R) (h : ConvexMeasureNs1562.ConvexMeasureNs1988 R V) {α γ : ρ} (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hs : ∃ s, R.ConvexMeasureNs40 (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, core_arithmetic_eq_of_matrix_lem_476 (fun j => b (α, j)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  simpa only [one_smul] using W.convex_measure_eq_lem_7280 V α γ 1 1 b coeff_ne_zero_of_val_lem h.1 h.2 (ConvexMeasureNs2052.abs_eq_lem_138 1)
    (ConvexMeasureNs2052.abs_eq_lem_138 1) (.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb

structure ConvexMeasureNs2232 (R : ConvexMeasureNs2052) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  val_fld_3964 : α ≠ p
  val_fld_2426 : α ≠ q
  val_fld_5676 : α ≠ γ
  polynomialRingsDef_1072 : p ≠ q
  val_fld_110 : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) +
      Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i

variable {u : ℕ → ℕ} {α p q γ : ρ}

theorem log_eventually_lem_4 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_ge_atTop 1).mono fun _ hi => Real.log_nonneg hi

theorem convex_measure_prop_lem_1364 {x y w : ℕ → ℝ} (hy : R.ConvexMeasureNs764 y) (hw : R.ConvexMeasureNs764 w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.ConvexMeasureNs764 x := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h1 h2 using h1.trans h2.1
  · filter_upwards [hwc, h] with i h1 h2 using h2.2.trans h1

omit [DecidableEq ρ] in
theorem ConvexMeasureNs2232.log_eventually_lem_30 (s : ConvexMeasureNs2232 R u z α p q γ) (h : R.ConvexMeasureNs52 V z) : R.ConvexMeasureNs764 fun i => z p i +
    Real.log (u i) := by
  refine convex_measure_prop_lem_1364 (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, log_eventually_lem_4 (R := R)] with i h1 matrix_eq_zero_lem_168
  have hu : 0 ≤ Real.log (u i) := Real.log_natCast_nonneg _
  constructor <;> linarith

omit [Fintype ρ] [DecidableEq ρ] in
theorem ConvexMeasureNs2232.log_eventually_lem_8 (s : ConvexMeasureNs2232 R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤
    z α i := by
  filter_upwards [s.pair, s.top, s.low, log_eventually_lem_4 (R := R)] with i h1 h2 h3 matrix_eq_zero_lem_168
  have hu : 0 ≤ Real.log (u i) := Real.log_natCast_nonneg _
  linarith [h1.1]

omit [DecidableEq ρ] in
theorem ConvexMeasureNs2232.core_arithmetic_prop_lem_3572 (s : ConvexMeasureNs2232 R u z α p q γ) (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) (h : R.ConvexMeasureNs52 V z) :
    R.ConvexMeasureNs40 (IsAbelianHeightsLePred24 u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ (Unit ⊕ Empty) ↪ ρ :=
    ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
      rintro (_ | _ | x) (_ | _ | y) hx <;>
        first | rfl | exact absurd hx s.polynomialRingsDef_1072 | exact absurd hx.symm s.polynomialRingsDef_1072 | exact x.elim | exact
            y.elim⟩
  have hc := h.comp e
  have hP : R.ConvexMeasureNs564 (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty →
      convexMeasureDef_416) (z p) (z q) Empty.elim u :=
    { val_fld_160 := by
        convert hc using 1 <;> funext x <;> rcases x with _ | _ | x <;> first | rfl | exact x.elim
      idealDef_14 := s.pair.mono fun _ hi => hi.1
      log_eventually_fld := by filter_upwards [hu.1, s.pair] with i h1 h2 using ⟨h1, h2.2⟩
      depth := hu.2.2 u rfl
      val_fld_2912 := h.2.1 q
      size := s.log_eventually_lem_30 h }
  exact hP.log_eq_lem_22 ()

theorem ConvexMeasureNs2232.convex_measure_prop_lem_1754 (s : ConvexMeasureNs2232 R u z α p q γ) (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) (h : R.ConvexMeasureNs52 V z) :
    R.ConvexMeasureNs52 (update V α (V α + (IsAbelianHeightsLePred24 u • V p + V q))) z :=
  convex_measure_eq_of_log_lem_10 h α (fun i x => (u i : ℤ) * x p + x q)
    (fun _ _ _ hx => by simp only [hx p s.val_fld_3964.symm, hx q s.val_fld_2426.symm]) (s.core_arithmetic_prop_lem_3572 hu h) s.top

variable {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c) {w : ρ × Fin R.n → ℝ≥0}

theorem convex_measure_eq_lem_3808 (hn : 0 < R.n) (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) (s : ConvexMeasureNs2232 R u z α p q γ) (h : R.ConvexMeasureNs52 V z)
    (hpq : IsConvexMeasureLePred8 (fun j => w (p, j)) fun j => w (q, j)) (h_step_hyp_4492 : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (IsAbelianHeightsLePred24 u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have hV' := s.convex_measure_prop_lem_1754 hu h
  have e1 := ConvexMeasureNs908.convex_measure_eq_of_log_lem_18 W hn hu (hu.2.2 u rfl) h s.polynomialRingsDef_1072 s.pair (s.log_eventually_lem_30 h) w hpq
  have e2 := ConvexMeasureNs908.convex_measure_eq_of_log_lem_18 W hn hu (hu.2.2 u rfl) hV' s.polynomialRingsDef_1072 s.pair (s.log_eventually_lem_30 h) w hpq
  rw [update_of_ne s.val_fld_3964.symm, update_of_ne s.val_fld_2426.symm] at e2
  change W.ν _ (W.K (update V p (IsAbelianHeightsLePred24 u • V p + V q)) w) = _ at e1
  change W.ν _ (W.K (update _ p (IsAbelianHeightsLePred24 u • V p + V q)) w) = _ at e2
  have hG : ConvexMeasureNs1562.ConvexMeasureNs1988 R (update V p (IsAbelianHeightsLePred24 u • V p + V q)) := by
    simpa only [one_smul] using ConvexMeasureNs1562.ConvexMeasureNs1988.wittSubspaceDef_454 (ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 h) s.polynomialRingsDef_1072 (β := IsAbelianHeightsLePred24 u) (χ :=
        1)
      hu.2.1 (hu.1.mono fun i (hi : 2 ≤ u i) => by simp only [IsAbelianHeightsLePred24]; omega) ⟨_,
          by rw [one_smul]; exact s.core_arithmetic_prop_lem_3572 hu h⟩
  have matrix_linear_eq_lem_9940 := convex_measure_eq_lem_4514 W.toConvexMeasureNs1562 hG s.val_fld_3964 ⟨z α, by
    rw [update_of_ne s.val_fld_3964, update_self]
    simpa using ConvexMeasureNs2052.ConvexMeasureNs52.core_arithmetic_prop_lem_3572 hV' α⟩
    (b := w) (fun l => by simp only [h_step_hyp_4492, le_refl])
  rw [update_of_ne s.val_fld_3964, update_self, update_comm s.val_fld_3964.symm] at matrix_linear_eq_lem_9940
  rw [← e2, matrix_linear_eq_lem_9940, e1]

theorem convex_measure_eq_lem_2730 (hn : 0 < R.n) (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) (s : ConvexMeasureNs2232 R u z α p q γ) (h : R.ConvexMeasureNs52 V z)
    (hpq : IsConvexMeasureLePred8 (fun j => w (p, j)) fun j => w (q, j)) (h_step_hyp_4492 : ∀ j, w (α, j) = w (p, j))
    (h_step_hyp_14984 : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have hA := convex_measure_prop_of_log_lem_26 h s.val_fld_5676 s.log_eventually_lem_8
  have hV₁ := convex_measure_prop_of_log_lem_26 h s.val_fld_110 s.low
  have hsq : R.ConvexMeasureNs40 (V q + V γ) (z q) := by simpa using ConvexMeasureNs2052.ConvexMeasureNs52.core_arithmetic_prop_lem_3572 hV₁ q
  rw [← convex_measure_eq_lem_3808 W hn hu s hA hpq h_step_hyp_4492,
    ← convex_measure_eq_lem_4514 W.toConvexMeasureNs1562 (ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 (s.convex_measure_prop_lem_1754 hu hA)) s.val_fld_110
      ⟨z q, by simpa [update_of_ne s.val_fld_2426.symm, update_of_ne s.val_fld_5676.symm] using hsq⟩ (fun l => by simp
          only [h_step_hyp_14984, le_refl]),
    ← convex_measure_eq_lem_4514 W.toConvexMeasureNs1562 (ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 h) s.val_fld_110 ⟨z q, hsq⟩ (fun l => by simp only [h_step_hyp_14984,
        le_refl]),
    ← convex_measure_eq_lem_3808 W hn hu s hV₁ hpq h_step_hyp_4492]
  congr 2
  funext δ i ω
  by_cases h_val_hyp_192 : δ = α
  · subst h_val_hyp_192
    simp [update_of_ne, s.val_fld_2426, s.polynomialRingsDef_1072, s.val_fld_2426.symm, s.val_fld_3964.symm]
    ring
  by_cases h_le_hyp_8056 : δ = q
  · subst h_le_hyp_8056
    simp [update_of_ne, s.val_fld_2426, s.val_fld_2426.symm, s.val_fld_5676.symm]
  simp [update_of_ne, h_val_hyp_192, h_le_hyp_8056]

end PlacedTensorLiouville.Heights.ConvexMeasureNs446
