module
public import Proofs.ConvexMeasure.ConvexMeasureNs1618AbsExists384Part2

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
  have hl : ∀ (δ : Unit ⊕ Unit ⊕ CoreArithmeticNs706 α γ) i,
      Loc (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : CoreArithmeticNs706 α γ => Z δ) δ i) := by
    rintro (_ | _ | δ) i
    exacts [hL i, hY i, IsConvexMeasureExistsPred82.1 δ i]
  have hc := h.comp hl (split coeff_ne_zero_of_val_lem).symm.toEmbedding
  rwa [convex_measure_eq_lem_1790 coeff_ne_zero_of_val_lem L Y Z, convex_measure_eq_lem_1790 coeff_ne_zero_of_val_lem p q fun δ => R.matrix_linear_le_lem_4 (z δ)] at hc

theorem convex_measure_eq_lem_6752 (hn : 0 < R.n) (h : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hP : R.ConvexMeasureNs564 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : CoreArithmeticNs706 α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + IsAbelianHeightsLePred24 u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, log_height_finrank_log_le_lem_8, -, h_mem_hyp_3538⟩ := hP.log_le_lem_564
  have hi : R.ConvexMeasureNs588 (Function.update (Function.update Z γ (Z γ)) α (Z α + IsAbelianHeightsLePred24 u • Z γ)) := by
    have hs := IsConvexMeasureExistsPred82.convex_measure_eq_lem_3992.wittSubspaceDef_454 IsConvexMeasureExistsPred82.1 coeff_ne_zero_of_val_lem (β := 1) (χ := IsAbelianHeightsLePred24 u) (ConvexMeasureNs2052.abs_eq_lem_138 1)
      (Filter.Eventually.of_forall fun i => by simp)
    rw [one_smul] at hs
    rwa [Function.update_eq_self]
  have hu := convex_measure_eq_lem_1130 IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem ((hP.log_eq_lem_48 ()).1 ()) (IsConvexMeasureExistsPred82.1 γ) hP.log_eq_lem_64
  exact convex_measure_prop_of_log_lem_30 W hn h hP.depth IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem (hP.idealDef_14.mono fun i hi => hi.ge) log_height_finrank_log_le_lem_8 hdt hw
    (hP.log_eq_lem_48 ()) h_mem_hyp_3538 (IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 γ) rfl rfl hi hu (by rw [Function.update_eq_self])

theorem convex_measure_eq_lem_2506 (hn : 0 < R.n) (h : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hP : R.ConvexMeasureNs564 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : CoreArithmeticNs706 α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (IsAbelianHeightsLePred24 u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, log_height_finrank_log_le_lem_8, h_mem_hyp_3538, -⟩ := hP.log_le_lem_564
  have hL := hP.log_eq_lem_22 ()
  set F := Function.update (Function.update Z γ (Z α)) α (IsAbelianHeightsLePred24 u • Z α + Z γ) with h_step_hyp_33128
  have hswap : Z ∘ (Equiv.swap α γ).toEmbedding = Function.update (Function.update Z γ (Z α)) α (Z γ) := by
    funext δ
    by_cases hα : δ = α
    · subst hα; simp
    by_cases hγ : δ = γ
    · subst hγ; simp [Function.update_of_ne coeff_ne_zero_of_val_lem.symm]
    · simp [Function.update_of_ne hα, Function.update_of_ne hγ, Equiv.swap_apply_of_ne_of_ne hα hγ]
  have hi : R.ConvexMeasureNs588 F := by
    have hc := IsConvexMeasureExistsPred82.convex_measure_eq_lem_3992.comp IsConvexMeasureExistsPred82.1 (Equiv.swap α γ).toEmbedding
    rw [hswap] at hc
    have hs := hc.wittSubspaceDef_454 (fun δ i => ?_) coeff_ne_zero_of_val_lem (β := 1) (χ := IsAbelianHeightsLePred24 u) (ConvexMeasureNs2052.abs_eq_lem_138 1)
      (Filter.Eventually.of_forall fun i => by simp)
    · rwa [Function.update_self, Function.update_of_ne coeff_ne_zero_of_val_lem.symm, Function.update_self, one_smul, add_comm,
        Function.update_idem] at hs
    · by_cases hα : δ = α
      · subst hα; rw [Function.update_self]; exact IsConvexMeasureExistsPred82.1 γ i
      by_cases hγ : δ = γ
      · subst hγ; rw [Function.update_of_ne hα, Function.update_self]; exact IsConvexMeasureExistsPred82.1 α i
      · rw [Function.update_of_ne hα, Function.update_of_ne hγ]; exact IsConvexMeasureExistsPred82.1 δ i
  have hFs : ∀ δ, ∃ y, R.ConvexMeasureNs40 (F δ) y := by
    intro δ
    by_cases hα : δ = α
    · subst hα; exact ⟨_, by rw [h_step_hyp_33128, Function.update_self]; exact hL⟩
    by_cases hγ : δ = γ
    · subst hγ; exact ⟨_, by rw [h_step_hyp_33128, Function.update_of_ne hα, Function.update_self]; exact IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 α⟩
    · exact ⟨_, by rw [h_step_hyp_33128, Function.update_of_ne hα, Function.update_of_ne hγ]; exact IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 δ⟩
  have e2 : (-IsAbelianHeightsLePred24 u) • F γ + (1 : convexMeasureDef_58) • F α = Z γ := by
    rw [h_step_hyp_33128, Function.update_of_ne coeff_ne_zero_of_val_lem.symm, Function.update_self, Function.update_self]
    funext i ω
    change -((u i : ℤ)) * Z α i ω + 1 * ((u i : ℤ) * Z α i ω + Z γ i ω) = Z γ i ω
    ring
  have matrix_linear_eq_lem_9940 : Function.update F γ ((-IsAbelianHeightsLePred24 u) • F γ + (1 : convexMeasureDef_58) • F α) =
      Function.update Z α (IsAbelianHeightsLePred24 u • Z α + Z γ) := by
    rw [e2, h_step_hyp_33128, Function.update_comm coeff_ne_zero_of_val_lem.symm, Function.update_idem]
    exact Function.update_eq_self_iff.2 (Function.update_of_ne coeff_ne_zero_of_val_lem.symm _ _).symm
  have hK : W.K (Function.update Z α (IsAbelianHeightsLePred24 u • Z α + Z γ)) w = W.K F w := by
    rw [← matrix_linear_eq_lem_9940]
    refine W.convex_measure_eq_lem_7280 F γ α (-IsAbelianHeightsLePred24 u) 1 w coeff_ne_zero_of_val_lem.symm hFs hi h.2.1.mvpoly_poly_eq_lem_14 (ConvexMeasureNs2052.abs_eq_lem_138 1)
      (h.1.mono fun i hi => ?_) ⟨z γ, by rw [e2]; exact IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 γ⟩ fun l => (hw l).1
    have hi' : 2 ≤ u i := hi
    change -((u i : ℤ)) ≠ 0
    omega
  have hu := convex_measure_eq_lem_1130 IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem (hL.1 ()) (IsConvexMeasureExistsPred82.1 α) hP.log_eq_lem_222
  exact convex_measure_prop_of_log_lem_30 W hn h hP.depth IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem (hP.idealDef_14.mono fun i hi => hi.ge) log_height_finrank_log_le_lem_8 hdt hw
    hL h_mem_hyp_3538 (IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 α) log_height_finrank_log_le_lem_8 rfl hi hu hK

end PlacedTensorLiouville.Heights.ConvexMeasureNs1618
