module

public import Proofs.Measure.MeasureCoprimeTendstoLe
import Proofs.Measure.MeasureFilterNnreal3

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

open AuxStruct239

private theorem eventually_filter_le_lem_25 {R : AuxNs6363} {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hw : R.AuxNs2477 w) (hw' : R.AuxNs2477 w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.AuxNs2477 (fun i => w' i + 2 * Real.log (R.J i)) ∧
      R.AuxNs2477 (fun i => w' i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (w' i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  have aux_sym_5952 := (AuxNs6363.tendsto_filter_lem_9 (R := R)).eventually_ge_atTop 1
  have aux_sym_3732 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) ∧ 0 ≤ Real.log (u i) :=
    aux_sym_5952.mono fun i hi => ⟨Real.log_nonneg hi, Real.log_natCast_nonneg _⟩
  refine ⟨AuxNs5060.of_eventually_filter_lem_3 hw hw' ?_, AuxNs5060.of_eventually_filter_lem_3 hw hw' ?_, ?_, ?_⟩
  · filter_upwards [aux_sym_3732, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [aux_sym_3732, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [aux_sym_5952, aux_sym_3732, h2] with i h₁ h₀ h₂
    nth_rw 1 [← Real.exp_log (one_pos.trans_le h₁)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · filter_upwards [aux_sym_5952, hu, aux_sym_3732, h2] with i h₁ hu h₀ h₂
    rw [← Real.exp_log (one_pos.trans_le h₁), ← Real.exp_log (x := u i) (by positivity), ← Real.exp_add,
      ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

namespace AuxNs2914
variable {R : AuxNs6363} {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c)
theorem eq_of_eventually_filter_lem_23 (hn : 0 < R.n) {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → auxDef_6683} {z} (aux_sym_5944 : R.AuxNs212 Z z) {α γ : σ} (aux_sym_8036 : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (𝔭.u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.AuxNs2477 fun i => z α i + Real.log (𝔭.u i)) (w : σ × Fin R.n → ℝ≥0)
    (hw : aux_sym_437 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.aux_sym_198 (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  have hP := AuxNs5060.of_eventually_filter_lem_42 aux_sym_5944 aux_sym_8036 h.1 hd h1 h2
  cases 𝔭 with
  | fin u => exact AuxNs5060.eq_of_nnreal_lem_476 W hn h aux_sym_5944 aux_sym_8036 hP hw
  | inf u => exact AuxNs5060.eq_of_nnreal_lem_176 W hn h aux_sym_5944 aux_sym_8036 hP hw

private theorem eq_of_eventually_filter_lem_17 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (aux_sym_360.fin u).AuxNs149 R) (hd : 0 < (aux_sym_360.fin u).depth R) {σ : Type}
    [Fintype σ] [DecidableEq σ] {V : σ → auxDef_6683} {v} (hV : R.AuxNs212 V v) {α γ ξ : σ} (aux_sym_9315 : α ≠ γ) (h_step_8609 : α ≠ ξ)
    (h_step_40424 : ξ ≠ γ) (hξ : v ξ = fun i => v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    {w : σ × Fin R.n → ℝ≥0} (hw : aux_sym_437 (fun j => w (α, j)) fun j => w (γ, j)) (aux_sym_1626 : ∀ j, w (ξ, j) = w (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + aux_sym_2745 u • V γ)) w) = W.ν (.fin u) (W.K V w) := by
  obtain ⟨-, h_step_11093, h_step_18906, h_step_12643⟩ := eventually_filter_le_lem_25 (u := u) h.1 (hV.2.1 α) (hV.2.1 γ) h2
  have hx : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ v γ i := h1.mono fun i hi => ⟨congrFun hξ i, hi⟩
  have h_step_38322 : R.AuxNs2477 fun i => v ξ i + Real.log (u i) := by rwa [hξ]
  have hw' : aux_sym_437 (fun j => w (ξ, j)) fun j => w (γ, j) := by simpa only [aux_sym_1626] using hw
  have levels : ∀ l, aux_sym_5807 (fun j => w (α, j)) l ≤ aux_sym_5807 (fun j => w (ξ, j)) l := fun l => by simp only [aux_sym_1626, le_rfl]
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : auxDef_283) i ≠ 0 := by simp
  have h_step_35577 := AuxNs5060.of_eventually_filter_lem_17 hV h_step_8609 (χ := -1) (by simpa [hξ] using h_step_18906)
  have h_step_35745 := AuxNs5060.of_eventually_filter_lem_17 hV aux_sym_9315 (χ := aux_sym_2745 u) (by simpa using h_step_12643)
  set V₁ := Function.update V α (V α + (-1 : auxDef_283) • V ξ) with hV₁
  set V₂ := Function.update V α (V α + aux_sym_2745 u • V γ) with hV₂
  have size₁ : R.AuxNs131 ((1 : auxDef_283) • V α + (-1 : auxDef_283) • V ξ) (v α) := by simpa [hV₁] using h_step_35577.aux_sym_10048 α
  have size₂ : R.AuxNs131 (V α + aux_sym_2745 u • V γ) (v α) := by simpa [hV₂] using h_step_35745.aux_sym_10048 α
  have aux_sym_425 := (AuxStruct302.aux_lem_28384 h_step_35577).aux_sym_4519 h_step_40424 (β := 1) (χ := aux_sym_2745 u) (AuxNs6363.aux_lem_2524 1) one
    ⟨_, by simpa using (AuxNs5060.of_eventually_filter_lem_42 (u := u) h_step_35577 h_step_40424 h.1 hd hx h_step_38322).log_lem_16 ()⟩
  rw [one_smul] at aux_sym_425
  set V₃ := Function.update V₁ ξ (V₁ ξ + aux_sym_2745 u • V₁ γ) with hV₃
  have sum : (1 : auxDef_283) • V₃ α + (1 : auxDef_283) • V₃ ξ = V α + aux_sym_2745 u • V γ := by
    simp [hV₃, hV₁, h_step_8609, h_step_8609.symm, aux_sym_9315.symm]
  have last : Function.update V₃ α (V α + aux_sym_2745 u • V γ) = Function.update V₂ ξ (V₂ ξ + aux_sym_2745 u • V₂ γ) := by
    simp [hV₃, hV₁, hV₂, h_step_8609.symm, aux_sym_9315.symm, Function.update_comm h_step_8609]
  have h_step_32166 := W.aux_sym_10435 V α ξ 1 (-1) w h_step_8609 (AuxStruct302.aux_lem_28384 hV).1 hV.aux_lem_17768 (AuxNs6363.aux_lem_2524 1)
    (AuxNs6363.aux_lem_2524 (-1)) one ⟨_, size₁⟩ levels
  have h_step_44022 := W.aux_sym_10435 V₃ α ξ 1 1 w h_step_8609 aux_sym_425.1 aux_sym_425.2 (AuxNs6363.aux_lem_2524 1) (AuxNs6363.aux_lem_2524 1) one
    ⟨_, sum ▸ size₂⟩ levels
  rw [one_smul] at h_step_32166
  rw [sum, last] at h_step_44022
  calc W.ν (.fin u) (W.K V₂ w) = W.ν _ (W.K (Function.update V₂ ξ (V₂ ξ + aux_sym_2745 u • V₂ γ)) w) :=
        (W.eq_of_eventually_filter_lem_23 hn h hd h_step_35745 h_step_40424 hx h_step_38322 w hw').symm
    _ = W.ν _ (W.K V₃ w) := by rw [h_step_44022]
    _ = W.ν _ (W.K V₁ w) := W.eq_of_eventually_filter_lem_23 hn h hd h_step_35577 h_step_40424 hx h_step_38322 w hw'
    _ = W.ν _ (W.K V w) := by rw [h_step_32166]

theorem of_eventually_filter_lem_26 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (aux_sym_360.fin u).AuxNs149 R) (hd : 0 < (aux_sym_360.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.AuxNs2477 w) (hw' : R.AuxNs2477 w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toAuxStruct239.AuxNs57 (.fin u) Set.univ w w' := by
  intro σ _ _ Z z α γ y aux_sym_8036 aux_sym_5944 hα hγ _ hy
  subst hα hγ
  obtain ⟨aux_sym_6269, -, -, h_step_12643⟩ := eventually_filter_le_lem_25 (u := u) h.1 hw hw' h2
  refine dist_le_zero.1 (W.toAuxStruct239.dist_le_of_nnreal_lem_24 h _ _ 0
    √(∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := AuxNs6363.aux_exists_lem_49 aux_sym_5944.1 (w := fun _ : Fin m => fun i => z γ i + 2 * Real.log (R.J i))
    fun _ => aux_sym_6269
  have aux_sym_662 := hX (fun δ _ x => x δ) z aux_sym_5944
  have h_step_5306 := AuxNs5060.of_eventually_filter_lem_17 aux_sym_662 (α := .inl α) (γ := .inl γ) (by simpa) (χ := aux_sym_2745 u) (by simpa using h_step_12643)
  set V := Sum.elim (fun δ i ω => Z δ i ω) X with hV
  set V' := Function.update V (.inl α) (V (.inl α) + aux_sym_2745 u • V (.inl γ)) with hV'
  have aux_sym_425 := AuxStruct302.aux_lem_28384 aux_sym_662
  have h_step_36667 := AuxStruct302.aux_lem_28384 h_step_5306
  let A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun δ => y (δ, p.2)) 0 p.1
  let B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun l p => if p.1 = .inr l then y (α, p.2) else 0
  have h_step_18242 : ∀ p : (σ ⊕ Fin m) × Fin R.n, p.1 ∉ Set.range (Function.Embedding.inl : σ ↪ σ ⊕ Fin m) → A p = 0 := by
    rintro ⟨δ | l, j⟩ hp
    exacts [absurd ⟨δ, rfl⟩ hp, rfl]
  have restrict : V' ∘ Function.Embedding.inl = Function.update Z α (Z α + aux_sym_2745 u • Z γ) :=
    Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
  refine ⟨σ ⊕ Fin m, inferInstance, V', V, A, A, B, B, h_step_36667, aux_sym_425, W.aux_lem_26940 hn h hd _ _ h_step_5306 fun _ => trivial,
    W.aux_lem_26940 hn h hd _ _ aux_sym_662 fun _ => trivial, ?_, W.aux_sym_3356 V _ A aux_sym_425.1 aux_sym_425.2 h_step_18242, fun l => ?_, fun l => ?_,
    fun l l' hl => ?_, fun l => ?_⟩
  · rw [W.aux_sym_3356 V' _ A h_step_36667.1 h_step_36667.2 h_step_18242, restrict]
    rfl
  · rw [W.toAuxStruct239.eq_of_nnreal_lem_26 h_step_36667 (.inr l) fun j => y (α, j), W.toAuxStruct239.eq_of_nnreal_lem_26 aux_sym_425 (.inr l) fun j => y (α, j)]
    simp [hV']
  · rw [W.toAuxStruct239.eq_of_nnreal_lem_26 h_step_36667 (.inr l) fun j => y (α, j)]
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [AuxNs4291.aux_sym_9005, W.toAuxStruct239.sum_lem_44 (AuxStruct302.aux_lem_28384 (h_step_5306.aux_sym_10048 (.inr l))), Fintype.sum_unique]
  · refine (W.toAuxStruct239.sum_lem_44 h_step_36667 _ _).trans (Finset.sum_eq_zero fun δ _ => ?_)
    by_cases hδ : δ = .inr l
    · simp [B, hδ, hl]
    · simp [B, hδ]
  · refine (dist_eq_zero.2 (eq_of_eventually_filter_lem_17 W hn h hd aux_sym_662 (α := .inl α) (γ := .inl γ) (ξ := .inr l) (by simpa)
      (by simp) (by simp) rfl h1 h2 ?_ fun j => ?_)).le
    · simpa [A, B] using hy
    · simp [A, B]
end AuxNs2914

end aux_sym_4249.AuxNs1028
