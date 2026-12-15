module

public import Proofs.ConvexMeasure.ConvexMeasureNs182ConvexMeasure494

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs182
open ConvexMeasureNs2052 ConvexMeasureNs1562 ConvexMeasureNs678

variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R) {σ : Type} [Fintype σ]

theorem card_le_lem_20 {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) (o : σ → Fin R.n) {t : σ → ℝ≥0} {b : ℝ}
    (ht : ∀ α, (t α : ℝ) ≤ b) : norm_integral_eq_of_measurable_lem (W.K Z (convexMeasureDef_292 o t)) ^ 2 ≤ Fintype.card σ * (b ^ 2 * W.matrix_linear_ne_zero_lem_38) := by
  rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, W.convex_measure_prop_of_sum_lem_8 h, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => ?_
  have block : ∑ j : Fin R.n, ∑ j' : Fin R.n, (convexMeasureDef_292 o t (α, j) : ℝ) * convexMeasureDef_292 o t (α, j') *
      ((min (j : ℕ) j' + 1) * W.κ) = t α ^ 2 * ((((o α : ℕ) + 1 : ℕ) : ℝ) * W.κ) := by
    simp [convexMeasureDef_292, artinGaloisDef_1548, apply_ite NNReal.toReal, sq]
  have hκ := W.val_fld_4552.le
  have hb : 0 ≤ b := (t α).coe_nonneg.trans (ht α)
  rw [block, matrix_linear_ne_zero_lem_38]
  gcongr
  exacts [ht α, (o α).2]

variable [DecidableEq σ] {𝔖 : Set (ℕ → ℝ)} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {A C : σ → convexMeasureDef_416}

theorem convex_measure_eq_lem_1332 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) (hg : W.CoreArithmeticNs3170 𝔖 P) (hz : ∀ α, TowerConstants R 𝔖 (z α))
    (o : σ → Fin R.n) (k : σ → ℕ) (h : R.ConvexMeasureNs52 A z) {α : σ} {X : convexMeasureDef_416} (h' : R.ConvexMeasureNs52 (Function.update A α X) z)
    (hc : R.IsAbsEqPred2 (fun i => P i ^ k α) (A α) X) {δ N : ℝ} (prop_fld_1244 : 0 ≤ δ)
    (hδ : (32 * R.n * k α + 64 * R.n ^ 2) * W.matrix_linear_ne_zero_lem_38 ≤ δ ^ 2) (hN : norm_integral_eq_of_measurable_lem (W.K A (convexMeasureDef_292 o fun α => k α)) ≤ N) :
    dist (W.ν (.fin P) (W.K A (convexMeasureDef_292 o fun α => k α)))
      (W.ν (.fin P) (W.K (Function.update A α X) (convexMeasureDef_292 o fun α => k α))) ^ 2 ≤ 8 * δ * N + 4 * δ ^ 2 := by
  have hX : R.ConvexMeasureNs40 X (z α) := by simpa only [Function.update_self] using h'.core_arithmetic_prop_lem_3572 α
  have h_dvd_hyp_98 := (convex_measure_le_lem_3890 W (o α) hP hg (hz α) (h.core_arithmetic_prop_lem_3572 α) hX (k α) hc).trans hδ
  refine (W.convex_measure_le_lem_4346 (o := o α) (core_arithmetic_eq_lem_7640 hP) hg.1 (fun β => convex_measure_eventually_lem_12 (hz β)) α h h' _ (fun _ => rfl)
    (le_of_sq_le_sq h_dvd_hyp_98 prop_fld_1244)).trans ?_
  gcongr

theorem card_le_lem_856 {𝔭 : CoreArithmeticNs226} (a : σ × Fin R.n → ℝ≥0) {e : ℝ}
    (step : ∀ (s : Finset σ) (α : σ), α ∉ s →
      dist (W.ν 𝔭 (W.K (s.piecewise C A) a)) (W.ν 𝔭 (W.K ((insert α s).piecewise C A) a)) ≤ e) :
    dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K C a)) ≤ Fintype.card σ * e := by
  have chain : ∀ s : Finset σ, dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K (s.piecewise C A) a)) ≤ s.card * e := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      rw [Finset.card_insert_of_notMem hα, Nat.cast_succ, add_one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add ih (step s α hα))
  simpa only [Finset.piecewise_univ, Finset.card_univ] using chain Finset.univ

theorem convex_measure_prop_of_card_lem_24 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) (hg : W.CoreArithmeticNs3170 𝔖 P)
    (hz : ∀ α, TowerConstants R 𝔖 (z α)) (o : σ → Fin R.n) (k : σ → ℕ) (h : ∀ s : Finset σ, R.ConvexMeasureNs52 (s.piecewise C A) z)
    (hc : ∀ α, R.IsAbsEqPred2 (fun i => P i ^ k α) (A α) (C α)) {b δ e : ℝ} (hk : ∀ α, (k α : ℝ) ≤ b) (prop_fld_1244 : 0 ≤ δ)
    (hδ : (32 * R.n * b + 64 * R.n ^ 2) * W.matrix_linear_ne_zero_lem_38 ≤ δ ^ 2) (he0 : 0 ≤ e)
    (he : 8 * δ * √(Fintype.card σ * (b ^ 2 * W.matrix_linear_ne_zero_lem_38)) + 4 * δ ^ 2 ≤ e ^ 2) :
    dist (W.ν (.fin P) (W.K A (convexMeasureDef_292 o fun α => k α))) (W.ν (.fin P) (W.K C (convexMeasureDef_292 o fun α => k α))) ≤
      Fintype.card σ * e := by
  refine card_le_lem_856 W _ fun s α hα => le_of_sq_le_sq (le_trans ?_ he) he0
  have h' := h (insert α s)
  rw [Finset.piecewise_insert] at h' ⊢
  refine convex_measure_eq_lem_1332 W hP hg hz o k (h s) h' ?_ prop_fld_1244 (le_trans ?_ hδ)
    (Real.le_sqrt_of_sq_le (card_le_lem_20 W (.convex_measure_eq_lem_6540 (h s)) o hk))
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hα]
    exact hc α
  · have := convex_measure_eventually_lem_64 W
    gcongr
    exact hk α

theorem convex_measure_exists_lem_80 (c c' : ℝ) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∃ δ, 0 ≤ δ ∧ c * r + c' ≤ δ ^ 2 ∧ 8 * δ * (M * r) + 4 * δ ^ 2 ≤ (η * r) ^ 2 := by
  set θ := min 1 (η ^ 2 / (8 * M + 4)) with hθ
  have core_arithmetic_exists_lem_50 : 0 < θ := by positivity
  have h_le_hyp_7984 : θ ≤ 1 := min_le_left _ _
  have h_step_hyp_59686 : θ * (8 * M + 4) ≤ η ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((|c| + |c'|) / θ ^ 2)] with r h1 hr
  rw [div_le_iff₀ (by positivity)] at hr
  refine ⟨θ * r, by positivity, ?_, ?_⟩
  · have hc' : c' ≤ |c'| * r := (le_abs_self c').trans (le_mul_of_one_le_right (abs_nonneg _) h1)
    calc c * r + c' ≤ |c| * r + |c'| * r := add_le_add (by gcongr; exact le_abs_self c) hc'
      _ = (|c| + |c'|) * r := by ring
      _ ≤ r * θ ^ 2 * r := by gcongr
      _ = (θ * r) ^ 2 := by ring
  · calc 8 * (θ * r) * (M * r) + 4 * (θ * r) ^ 2 = θ * (8 * M + 4 * θ) * r ^ 2 := by ring
      _ ≤ θ * (8 * M + 4 * 1) * r ^ 2 := by gcongr
      _ ≤ η ^ 2 * r ^ 2 := by rw [mul_one]; gcongr
      _ = (η * r) ^ 2 := by ring

end PlacedTensorLiouville.Heights.ConvexMeasureNs182
