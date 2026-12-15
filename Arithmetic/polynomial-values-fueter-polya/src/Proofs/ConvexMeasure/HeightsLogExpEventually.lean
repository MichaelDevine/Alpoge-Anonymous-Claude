module

public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart6
import Proofs.ConvexMeasure.ConvexMeasureNs1618ConvexMeasureEq

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

open ConvexMeasureNs1562

private theorem log_exp_eventually_lem_2 {R : ConvexMeasureNs2052} {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hw : R.ConvexMeasureNs764 w) (hw' : R.ConvexMeasureNs764 w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.ConvexMeasureNs764 (fun i => w' i + 2 * Real.log (R.J i)) ∧
      R.ConvexMeasureNs764 (fun i => w' i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (w' i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  have matrix_eq_zero_lem_168 := (ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R)).eventually_ge_atTop 1
  have sum_mem_of_val_lem : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) ∧ 0 ≤ Real.log (u i) :=
    matrix_eq_zero_lem_168.mono fun i hi => ⟨Real.log_nonneg hi, Real.log_natCast_nonneg _⟩
  refine ⟨ConvexMeasureNs1618.convex_measure_prop_lem_92 hw hw' ?_, ConvexMeasureNs1618.convex_measure_prop_lem_92 hw hw' ?_, ?_, ?_⟩
  · filter_upwards [sum_mem_of_val_lem, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [sum_mem_of_val_lem, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [matrix_eq_zero_lem_168, sum_mem_of_val_lem, h2] with i h₁ h₀ h₂
    nth_rw 1 [← Real.exp_log (one_pos.trans_le h₁)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · filter_upwards [matrix_eq_zero_lem_168, hu, sum_mem_of_val_lem, h2] with i h₁ hu h₀ h₂
    rw [← Real.exp_log (one_pos.trans_le h₁), ← Real.exp_log (x := u i) (by positivity), ← Real.exp_add,
      ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

namespace ConvexMeasureNs908
variable {R : ConvexMeasureNs2052} {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c)
theorem convex_measure_eq_of_log_lem_18 (hn : 0 < R.n) {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → convexMeasureDef_416} {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (𝔭.u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.ConvexMeasureNs764 fun i => z α i + Real.log (𝔭.u i)) (w : σ × Fin R.n → ℝ≥0)
    (hw : IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.sum_eq_lem_32 (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  have hP := ConvexMeasureNs1618.convex_measure_eq_of_log_lem_12 IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem h.1 hd h1 h2
  cases 𝔭 with
  | fin u => exact ConvexMeasureNs1618.convex_measure_eq_lem_6752 W hn h IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem hP hw
  | inf u => exact ConvexMeasureNs1618.convex_measure_eq_lem_2506 W hn h IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem hP hw

private theorem convex_measure_prop_of_log_lem_48 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hd : 0 < (CoreArithmeticNs226.fin u).depth R) {σ : Type}
    [Fintype σ] [DecidableEq σ] {V : σ → convexMeasureDef_416} {v} (hV : R.ConvexMeasureNs52 V v) {α γ ξ : σ} (val_fld_5676 : α ≠ γ) (h_ne_hyp_60 : α ≠ ξ)
    (h_ne_hyp_330 : ξ ≠ γ) (hξ : v ξ = fun i => v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    {w : σ × Fin R.n → ℝ≥0} (hw : IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)) (statement_type_bridge : ∀ j, w (ξ, j) = w (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + IsAbelianHeightsLePred24 u • V γ)) w) = W.ν (.fin u) (W.K V w) := by
  obtain ⟨-, h_step_hyp_12564, h_step_hyp_21396, h_step_hyp_14346⟩ := log_exp_eventually_lem_2 (u := u) h.1 (hV.2.1 α) (hV.2.1 γ) h2
  have hx : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ v γ i := h1.mono fun i hi => ⟨congrFun hξ i, hi⟩
  have h_step_hyp_43386 : R.ConvexMeasureNs764 fun i => v ξ i + Real.log (u i) := by rwa [hξ]
  have hw' : IsConvexMeasureLePred8 (fun j => w (ξ, j)) fun j => w (γ, j) := by simpa only [statement_type_bridge] using hw
  have levels : ∀ l, core_arithmetic_eq_of_matrix_lem_476 (fun j => w (α, j)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => w (ξ, j)) l := fun l => by simp only [statement_type_bridge, le_rfl]
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : convexMeasureDef_58) i ≠ 0 := by simp
  have h_eq_hyp_6178 := ConvexMeasureNs1618.convex_measure_prop_of_exp_abs_lem_4 hV h_ne_hyp_60 (χ := -1) (by simpa [hξ] using h_step_hyp_21396)
  have h_eq_hyp_6210 := ConvexMeasureNs1618.convex_measure_prop_of_exp_abs_lem_4 hV val_fld_5676 (χ := IsAbelianHeightsLePred24 u) (by simpa using h_step_hyp_14346)
  set V₁ := Function.update V α (V α + (-1 : convexMeasureDef_58) • V ξ) with hV₁
  set V₂ := Function.update V α (V α + IsAbelianHeightsLePred24 u • V γ) with hV₂
  have size₁ : R.ConvexMeasureNs40 ((1 : convexMeasureDef_58) • V α + (-1 : convexMeasureDef_58) • V ξ) (v α) := by simpa [hV₁] using h_eq_hyp_6178.core_arithmetic_prop_lem_3572 α
  have size₂ : R.ConvexMeasureNs40 (V α + IsAbelianHeightsLePred24 u • V γ) (v α) := by simpa [hV₂] using h_eq_hyp_6210.core_arithmetic_prop_lem_3572 α
  have lin_indep_exists_lem := (ConvexMeasureNs1988.convex_measure_eq_lem_6540 h_eq_hyp_6178).wittSubspaceDef_454 h_ne_hyp_330 (β := 1) (χ := IsAbelianHeightsLePred24 u) (ConvexMeasureNs2052.abs_eq_lem_138 1) one
    ⟨_, by simpa using (ConvexMeasureNs1618.convex_measure_eq_of_log_lem_12 (u := u) h_eq_hyp_6178 h_ne_hyp_330 h.1 hd hx h_step_hyp_43386).log_eq_lem_48 ()⟩
  rw [one_smul] at lin_indep_exists_lem
  set V₃ := Function.update V₁ ξ (V₁ ξ + IsAbelianHeightsLePred24 u • V₁ γ) with hV₃
  have sum : (1 : convexMeasureDef_58) • V₃ α + (1 : convexMeasureDef_58) • V₃ ξ = V α + IsAbelianHeightsLePred24 u • V γ := by
    simp [hV₃, hV₁, h_ne_hyp_60, h_ne_hyp_60.symm, val_fld_5676.symm]
  have last : Function.update V₃ α (V α + IsAbelianHeightsLePred24 u • V γ) = Function.update V₂ ξ (V₂ ξ + IsAbelianHeightsLePred24 u • V₂ γ) := by
    simp [hV₃, hV₁, hV₂, h_ne_hyp_60.symm, val_fld_5676.symm, Function.update_comm h_ne_hyp_60]
  have h_eq_hyp_5596 := W.convex_measure_eq_lem_7280 V α ξ 1 (-1) w h_ne_hyp_60 (ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV).1 hV.convex_measure_eq_lem_3992 (ConvexMeasureNs2052.abs_eq_lem_138 1)
    (ConvexMeasureNs2052.abs_eq_lem_138 (-1)) one ⟨_, size₁⟩ levels
  have h_eq_hyp_7684 := W.convex_measure_eq_lem_7280 V₃ α ξ 1 1 w h_ne_hyp_60 lin_indep_exists_lem.1 lin_indep_exists_lem.2 (ConvexMeasureNs2052.abs_eq_lem_138 1) (ConvexMeasureNs2052.abs_eq_lem_138 1) one
    ⟨_, sum ▸ size₂⟩ levels
  rw [one_smul] at h_eq_hyp_5596
  rw [sum, last] at h_eq_hyp_7684
  calc W.ν (.fin u) (W.K V₂ w) = W.ν _ (W.K (Function.update V₂ ξ (V₂ ξ + IsAbelianHeightsLePred24 u • V₂ γ)) w) :=
        (W.convex_measure_eq_of_log_lem_18 hn h hd h_eq_hyp_6210 h_ne_hyp_330 hx h_step_hyp_43386 w hw').symm
    _ = W.ν _ (W.K V₃ w) := by rw [h_eq_hyp_7684]
    _ = W.ν _ (W.K V₁ w) := W.convex_measure_eq_of_log_lem_18 hn h hd h_eq_hyp_6178 h_ne_hyp_330 hx h_step_hyp_43386 w hw'
    _ = W.ν _ (W.K V w) := by rw [h_eq_hyp_5596]

theorem convex_measure_prop_of_log_lem_52 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hd : 0 < (CoreArithmeticNs226.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.ConvexMeasureNs764 w) (hw' : R.ConvexMeasureNs764 w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toConvexMeasureNs1562.CoreArithmeticNs24 (.fin u) Set.univ w w' := by
  intro σ _ _ Z z α γ y coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 hα hγ _ hy
  subst hα hγ
  obtain ⟨val_fld_3760, -, -, h_step_hyp_14346⟩ := log_exp_eventually_lem_2 (u := u) h.1 hw hw' h2
  refine dist_le_zero.1 (W.toConvexMeasureNs1562.convex_measure_prop_lem_412 h _ _ 0
    √(∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := ConvexMeasureNs2052.convex_measure_eq_lem_696 IsConvexMeasureExistsPred82.1 (w := fun _ : Fin m => fun i => z γ i + 2 * Real.log (R.J i))
    fun _ => val_fld_3760
  have val_fld_160 := hX (fun δ _ x => x δ) z IsConvexMeasureExistsPred82
  have h_eq_hyp_888 := ConvexMeasureNs1618.convex_measure_prop_of_exp_abs_lem_4 val_fld_160 (α := .inl α) (γ := .inl γ) (by simpa) (χ := IsAbelianHeightsLePred24 u) (by simpa using h_step_hyp_14346)
  set V := Sum.elim (fun δ i ω => Z δ i ω) X with hV
  set V' := Function.update V (.inl α) (V (.inl α) + IsAbelianHeightsLePred24 u • V (.inl γ)) with hV'
  have lin_indep_exists_lem := ConvexMeasureNs1988.convex_measure_eq_lem_6540 val_fld_160
  have prop_fld_1548 := ConvexMeasureNs1988.convex_measure_eq_lem_6540 h_eq_hyp_888
  let A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun δ => y (δ, p.2)) 0 p.1
  let B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun l p => if p.1 = .inr l then y (α, p.2) else 0
  have h_step_hyp_20620 : ∀ p : (σ ⊕ Fin m) × Fin R.n, p.1 ∉ Set.range (Function.Embedding.inl : σ ↪ σ ⊕ Fin m) → A p = 0 := by
    rintro ⟨δ | l, j⟩ hp
    exacts [absurd ⟨δ, rfl⟩ hp, rfl]
  have restrict : V' ∘ Function.Embedding.inl = Function.update Z α (Z α + IsAbelianHeightsLePred24 u • Z γ) :=
    Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
  refine ⟨σ ⊕ Fin m, inferInstance, V', V, A, A, B, B, prop_fld_1548, lin_indep_exists_lem, W.convex_measure_eq_lem_6154 hn h hd _ _ h_eq_hyp_888 fun _ => trivial,
    W.convex_measure_eq_lem_6154 hn h hd _ _ val_fld_160 fun _ => trivial, ?_, W.convex_measure_eq_lem_2208 V _ A lin_indep_exists_lem.1 lin_indep_exists_lem.2 h_step_hyp_20620, fun l => ?_, fun l => ?_,
    fun l l' hl => ?_, fun l => ?_⟩
  · rw [W.convex_measure_eq_lem_2208 V' _ A prop_fld_1548.1 prop_fld_1548.2 h_step_hyp_20620, restrict]
    rfl
  · rw [W.toConvexMeasureNs1562.convex_measure_eq_lem_376 prop_fld_1548 (.inr l) fun j => y (α, j), W.toConvexMeasureNs1562.convex_measure_eq_lem_376 lin_indep_exists_lem (.inr l) fun j => y (α, j)]
    simp [hV']
  · rw [W.toConvexMeasureNs1562.convex_measure_eq_lem_376 prop_fld_1548 (.inr l) fun j => y (α, j)]
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, W.toConvexMeasureNs1562.convex_measure_prop_of_sum_lem_8 (ConvexMeasureNs1988.convex_measure_eq_lem_6540 (h_eq_hyp_888.core_arithmetic_prop_lem_3572 (.inr l))), Fintype.sum_unique]
  · refine (W.toConvexMeasureNs1562.convex_measure_prop_of_sum_lem_8 prop_fld_1548 _ _).trans (Finset.sum_eq_zero fun δ _ => ?_)
    by_cases hδ : δ = .inr l
    · simp [B, hδ, hl]
    · simp [B, hδ]
  · refine (dist_eq_zero.2 (convex_measure_prop_of_log_lem_48 W hn h hd val_fld_160 (α := .inl α) (γ := .inl γ) (ξ := .inr l) (by simpa)
      (by simp) (by simp) rfl h1 h2 ?_ fun j => ?_)).le
    · simpa [A, B] using hy
    · simp [A, B]
end ConvexMeasureNs908

end PlacedTensorLiouville.Heights
