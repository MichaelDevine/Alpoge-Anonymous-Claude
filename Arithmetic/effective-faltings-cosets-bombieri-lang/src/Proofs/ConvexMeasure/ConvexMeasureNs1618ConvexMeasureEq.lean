module

public import Proofs.ConvexMeasure.ConvexMeasureNs1618AbsExists384

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs1618

open ConvexMeasureNs1562

variable {R : ConvexMeasureNs2052} {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_416} {z : σ → ℕ → ℝ} {α γ : σ} {u : ℕ → ℕ}

theorem convex_measure_eq_lem_1130 (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ) {L Y : convexMeasureDef_416} (hL : ∀ i, Loc (L i)) (hY : ∀ i, Loc (Y i))
    {p q : ℝ} (h : R.CoreArithmeticNs1252 (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : CoreArithmeticNs706 α γ => Z δ))
      (Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ => R.matrix_linear_le_lem_4 (z δ)))) :
    R.CoreArithmeticNs1252 (Function.update (Function.update Z γ Y) α L)
      (Function.update (Function.update (fun δ => R.matrix_linear_le_lem_4 (z δ)) γ q) α p) := by
  rw [← convex_measure_eq_lem_1790 coeff_ne_zero_of_val_lem, ← convex_measure_eq_lem_1790 coeff_ne_zero_of_val_lem]
  refine h.comp ?_ _
  rintro (_ | _ | δ)
  exacts [hL, hY, IsConvexMeasureExistsPred82.1 δ]

theorem convex_measure_eq_lem_6752 (hn : 0 < R.n) (h : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hP : R.ConvexMeasureNs564 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : CoreArithmeticNs706 α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + IsAbelianHeightsLePred24 u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, log_height_finrank_log_le_lem_8, -, h_mem_hyp_3538⟩ := hP.log_le_lem_564
  have hL := hP.log_eq_lem_48 ()
  have lin_indep_exists_lem := (ConvexMeasureNs1988.convex_measure_eq_lem_6540 IsConvexMeasureExistsPred82).wittSubspaceDef_454 coeff_ne_zero_of_val_lem (β := 1) (χ := IsAbelianHeightsLePred24 u) (ConvexMeasureNs2052.abs_eq_lem_138 1) (by simp)
    ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at lin_indep_exists_lem
  refine convex_measure_prop_of_log_lem_30 W hn h hP.depth IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem (hP.idealDef_14.mono fun _ h => h.ge) log_height_finrank_log_le_lem_8 hdt hw hL h_mem_hyp_3538 (IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 γ) rfl
    (by rw [Function.update_eq_self]; rfl) lin_indep_exists_lem.2 ?_ rfl
  have un := convex_measure_eq_lem_1130 IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem (hL.1 ()) (IsConvexMeasureExistsPred82.1 γ) hP.log_eq_lem_64
  rwa [Function.update_eq_self] at un

theorem convex_measure_eq_lem_2506 (hn : 0 < R.n) (h : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hP : R.ConvexMeasureNs564 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : CoreArithmeticNs706 α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (IsAbelianHeightsLePred24 u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, log_height_finrank_log_le_lem_8, h_mem_hyp_3538, -⟩ := hP.log_le_lem_564
  have hL := hP.log_eq_lem_22 ()
  have lin_indep_exists_lem : ConvexMeasureNs1988 R (Function.update (Function.update Z γ (Z α)) α (IsAbelianHeightsLePred24 u • Z α + Z γ)) := by
    have mvpolyPolyMvpolyDef_272 := ((ConvexMeasureNs1988.convex_measure_eq_lem_6540 IsConvexMeasureExistsPred82).comp (Equiv.swap α γ).toEmbedding).wittSubspaceDef_454 coeff_ne_zero_of_val_lem (β := 1) (χ := IsAbelianHeightsLePred24 u)
      (ConvexMeasureNs2052.abs_eq_lem_138 1) (by simp) ⟨_, by simpa [add_comm] using hL⟩
    convert mvpolyPolyMvpolyDef_272 using 1
    funext δ
    by_cases h₁ : δ = α
    · simp [h₁, add_comm]
    · by_cases h₂ : δ = γ
      · simp [h₂, coeff_ne_zero_of_val_lem.symm]
      · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne]
  refine convex_measure_prop_of_log_lem_30 W hn h hP.depth IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem (hP.idealDef_14.mono fun _ h => h.ge) log_height_finrank_log_le_lem_8 hdt hw hL h_mem_hyp_3538 (IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 α) log_height_finrank_log_le_lem_8
    rfl lin_indep_exists_lem.2 (convex_measure_eq_lem_1130 IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem (hL.1 ()) (IsConvexMeasureExistsPred82.1 α) hP.log_eq_lem_222) ?_
  have wittSubspaceDef_454 := W.convex_measure_eq_lem_7280 _ γ α (-IsAbelianHeightsLePred24 u) 1 w coeff_ne_zero_of_val_lem.symm lin_indep_exists_lem.1 lin_indep_exists_lem.2 h.2.1.mvpoly_poly_eq_lem_14 (ConvexMeasureNs2052.abs_eq_lem_138 1)
    (h.1.mono fun i (hi : 2 ≤ u i) => by simp; omega) ⟨_, by simpa [coeff_ne_zero_of_val_lem.symm] using IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 γ⟩ fun l => (hw l).1
  refine Eq.trans (congrArg (W.K · w) ?_) wittSubspaceDef_454
  rw [Function.update_comm coeff_ne_zero_of_val_lem, Function.update_idem]
  simp [coeff_ne_zero_of_val_lem.symm, CoreArithmeticNs226.sum_eq_lem_32]

end PlacedTensorLiouville.Heights.ConvexMeasureNs1618
