module

public import Proofs.ConvexMeasure.HeightsLogExpEventually

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs446
open Function (update update_self update_of_ne update_idem update_comm)

variable {R : ConvexMeasureNs2052} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → convexMeasureDef_416} {z : ρ → ℕ → ℝ}

theorem convex_measure_eq_of_log_lem_10 (h : R.ConvexMeasureNs52 V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.ConvexMeasureNs40 (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.ConvexMeasureNs52 (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (ConvexMeasureNs2052.convex_measure_eq_of_exp_lem_6 h α f hf ⟨1, ConvexMeasureNs2052.ConvexMeasureNs178.mono' hs.IsPolynomialRingsLePred (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi matrix_eq_zero_lem_168
  have small : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ matrix_eq_zero_lem_168, ← Real.exp_log matrix_eq_zero_lem_168, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun ω hω => small.trans_lt hω

theorem convex_measure_prop_of_log_lem_26 (h : R.ConvexMeasureNs52 V z) {α γ : ρ} (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.ConvexMeasureNs52 (update V α (V α + V γ)) z :=
  convex_measure_eq_of_log_lem_10 h α (fun _ x => x γ) (fun _ _ _ e => e γ coeff_ne_zero_of_val_lem.symm) (h.core_arithmetic_prop_lem_3572 γ) hle

theorem convex_measure_eq_lem_4514 (W : ConvexMeasureNs1562 R) (h : ConvexMeasureNs1562.ConvexMeasureNs1988 R V) {α γ : ρ} (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hs : ∃ s, R.ConvexMeasureNs40 (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, core_arithmetic_eq_of_matrix_lem_476 (fun j => b (α, j)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  have := W.convex_measure_eq_lem_7280 V α γ 1 1 b coeff_ne_zero_of_val_lem h.1 h.2 (ConvexMeasureNs2052.abs_eq_lem_138 1) (ConvexMeasureNs2052.abs_eq_lem_138 1)
    (Eventually.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb
  simpa only [one_smul] using this

structure ConvexMeasureNs2232 (R : ConvexMeasureNs2052) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  val_fld_3964 : α ≠ p
  val_fld_2426 : α ≠ q
  val_fld_5676 : α ≠ γ
  polynomialRingsDef_1072 : p ≠ q
  val_fld_110 : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) + Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i

variable {u : ℕ → ℕ} {α p q γ : ρ}

theorem log_eventually_lem_4 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_ge_atTop 1).mono fun _ matrix_eq_zero_lem_168 => Real.log_nonneg matrix_eq_zero_lem_168

theorem convex_measure_prop_lem_1364 {x y w : ℕ → ℝ} (hy : R.ConvexMeasureNs764 y) (hw : R.ConvexMeasureNs764 w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.ConvexMeasureNs764 x := by
  obtain ⟨c, hc, hw⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h₁ h₂ using h₁.trans h₂.1
  · filter_upwards [hw, h] with i h₁ h₂ using h₂.2.trans h₁

omit [DecidableEq ρ] in
theorem ConvexMeasureNs2232.log_eventually_lem_30 (s : ConvexMeasureNs2232 R u z α p q γ) (h : R.ConvexMeasureNs52 V z) : R.ConvexMeasureNs764 fun i => z p i + Real.log (u i) := by
  refine convex_measure_prop_lem_1364 (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, log_eventually_lem_4] with i h₁ h₂
  exact ⟨le_add_of_nonneg_right (Real.log_natCast_nonneg _), by linarith⟩

omit [Fintype ρ] [DecidableEq ρ] in
theorem ConvexMeasureNs2232.log_eventually_lem_8 (s : ConvexMeasureNs2232 R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
  filter_upwards [s.pair, s.top, s.low, log_eventually_lem_4] with i h₁ h₂ h₃ h₄
  linarith [h₁.1, Real.log_natCast_nonneg (u i)]

omit [DecidableEq ρ] in
theorem ConvexMeasureNs2232.core_arithmetic_prop_lem_3572 (s : ConvexMeasureNs2232 R u z α p q γ) (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) (h : R.ConvexMeasureNs52 V z) :
    R.ConvexMeasureNs40 (IsAbelianHeightsLePred24 u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ Unit ⊕ Empty ↪ ρ := ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
    rintro (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩) e
    exacts [rfl, absurd e s.polynomialRingsDef_1072, absurd e.symm s.polynomialRingsDef_1072, rfl]⟩
  have absDef_100 : R.ConvexMeasureNs564 (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty → convexMeasureDef_416) (z p) (z q) Empty.elim u :=
    { val_fld_160 := by
        convert h.comp e using 1 <;> funext k <;> rcases k with _ | _ | ⟨⟨⟩⟩ <;> rfl
      idealDef_14 := s.pair.mono fun _ h => h.1
      log_eventually_fld := hu.1.and (s.pair.mono fun _ h => h.2)
      depth := hu.2.2 u rfl
      val_fld_2912 := h.2.1 q
      size := s.log_eventually_lem_30 h }
  exact absDef_100.log_eq_lem_22 ()

theorem ConvexMeasureNs2232.convex_measure_prop_lem_1754 (s : ConvexMeasureNs2232 R u z α p q γ) (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) (h : R.ConvexMeasureNs52 V z) :
    R.ConvexMeasureNs52 (update V α (V α + (IsAbelianHeightsLePred24 u • V p + V q))) z :=
  convex_measure_eq_of_log_lem_10 h α (fun i x => u i * x p + x q) (fun _ _ _ e => by simp only [e p s.val_fld_3964.symm, e q s.val_fld_2426.symm])
    (s.core_arithmetic_prop_lem_3572 hu h) s.top

variable {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c) {w : ρ × Fin R.n → ℝ≥0}

theorem convex_measure_eq_lem_3808 (hn : 0 < R.n) (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) (s : ConvexMeasureNs2232 R u z α p q γ) (h : R.ConvexMeasureNs52 V z)
    (hpq : IsConvexMeasureLePred8 (fun j => w (p, j)) fun j => w (q, j)) (h_step_hyp_4492 : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (IsAbelianHeightsLePred24 u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have h' := s.convex_measure_prop_lem_1754 hu h
  have coreArithmeticDef_2112 := W.convex_measure_eq_of_log_lem_18 hn hu (hu.2.2 u rfl) h s.polynomialRingsDef_1072 s.pair (s.log_eventually_lem_30 h) w hpq
  have back := W.convex_measure_eq_of_log_lem_18 hn hu (hu.2.2 u rfl) h' s.polynomialRingsDef_1072 s.pair (s.log_eventually_lem_30 h) w hpq
  have lin_indep_exists_lem : ConvexMeasureNs1562.ConvexMeasureNs1988 R (update V p (IsAbelianHeightsLePred24 u • V p + V q)) := by
    have := (ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 h).wittSubspaceDef_454 s.polynomialRingsDef_1072 (β := IsAbelianHeightsLePred24 u) (χ := 1) hu.2.1
      (hu.1.mono fun i hi => Int.natCast_ne_zero.2 (two_pos.trans_le hi).ne')
      ⟨_, by simpa only [one_smul] using s.core_arithmetic_prop_lem_3572 hu h⟩
    simpa only [one_smul] using this
  have flat := convex_measure_eq_lem_4514 W.toConvexMeasureNs1562 lin_indep_exists_lem s.val_fld_3964 (b := w)
    ⟨_, by simpa only [update_self, update_of_ne s.val_fld_3964] using h'.core_arithmetic_prop_lem_3572 α⟩ fun l => by simp only [h_step_hyp_4492, le_refl]
  simp only [CoreArithmeticNs226.sum_eq_lem_32, update_of_ne s.val_fld_3964.symm, update_of_ne s.val_fld_2426.symm] at coreArithmeticDef_2112 back
  rw [update_self, update_of_ne s.val_fld_3964, update_comm s.val_fld_3964.symm] at flat
  rw [← back, flat, coreArithmeticDef_2112]

theorem convex_measure_eq_lem_2730 (hn : 0 < R.n) (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) (s : ConvexMeasureNs2232 R u z α p q γ) (h : R.ConvexMeasureNs52 V z)
    (hpq : IsConvexMeasureLePred8 (fun j => w (p, j)) fun j => w (q, j)) (h_step_hyp_4492 : ∀ j, w (α, j) = w (p, j))
    (h_step_hyp_14984 : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have low : ∀ {V' : ρ → convexMeasureDef_416}, R.ConvexMeasureNs52 V' z → W.K (update V' q (V' q + V' γ)) w = W.K V' w := fun h' =>
    convex_measure_eq_lem_4514 W.toConvexMeasureNs1562 (.convex_measure_eq_lem_6540 h') s.val_fld_110
      ⟨_, by simpa only [update_self] using (convex_measure_prop_of_log_lem_26 h' s.val_fld_110 s.low).core_arithmetic_prop_lem_3572 q⟩ fun l => by simp only [h_step_hyp_14984, le_refl]
  have h' := convex_measure_prop_of_log_lem_26 h s.val_fld_5676 s.log_eventually_lem_8
  rw [← convex_measure_eq_lem_3808 W hn hu s h' hpq h_step_hyp_4492, ← low (s.convex_measure_prop_lem_1754 hu h'), ← low h,
    ← convex_measure_eq_lem_3808 W hn hu s (convex_measure_prop_of_log_lem_26 h s.val_fld_110 s.low) hpq h_step_hyp_4492]
  congr 2
  simp only [update_self, update_idem, update_of_ne s.val_fld_3964.symm, update_of_ne s.val_fld_2426.symm, update_of_ne s.val_fld_5676.symm,
    update_of_ne s.val_fld_2426, update_of_ne s.polynomialRingsDef_1072, update_comm s.val_fld_2426]
  congr 1
  abel

end PlacedTensorLiouville.Heights.ConvexMeasureNs446
