module
public import Proofs.Measure.MeasureCoprimeTendstoLe2
import Proofs.Measure.MeasureEventuallyFilter32

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

open AuxStruct239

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

private theorem eventually_filter_le_lem_25 {u : ℕ → ℕ} {w y : ℕ → ℝ} (hw : R.AuxNs2477 w) (hy : R.AuxNs2477 y)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), y i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.AuxNs2477 (fun i => y i + 2 * Real.log (R.J i)) ∧
      R.AuxNs2477 (fun i => y i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (y i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (y i) ≤ Real.exp (w i) := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i ∧ 0 ≤ Real.log (R.J i) ∧ 0 < (u i : ℝ) ∧
      0 ≤ Real.log (u i) ∧ y i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i := by
    filter_upwards [AuxNs6363.tendsto_filter_lem_9.eventually_ge_atTop 1, hu, h2] with i hJi hui h2i
    have hu1 : (1 : ℝ) ≤ u i := by exact_mod_cast le_trans (by norm_num) hui
    exact ⟨by linarith, Real.log_nonneg hJi, by linarith, Real.log_nonneg hu1, h2i⟩
  refine ⟨AuxNs5060.of_eventually_filter_lem_3 hw hy ?_, AuxNs5060.of_eventually_filter_lem_3 hw hy ?_, ?_, ?_⟩
  · filter_upwards [hb] with i ⟨_, hl, _, hl', h⟩
    constructor <;> linarith
  · filter_upwards [hb] with i ⟨_, hl, _, hl', h⟩
    constructor <;> linarith
  · filter_upwards [hb] with i ⟨h_step_35628, hl, _, hl', h⟩
    rw [← Real.exp_log h_step_35628, ← Real.exp_add, Real.exp_log h_step_35628]
    exact Real.exp_le_exp.mpr (by linarith)
  · filter_upwards [hb] with i ⟨h_step_35628, hl, hu0, hl', h⟩
    have e : R.J i * u i * Real.exp (y i) = Real.exp (Real.log (R.J i) + Real.log (u i) + y i) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log h_step_35628, Real.exp_log hu0]
    exact e ▸ Real.exp_le_exp.mpr (by linarith)

private theorem aux_lem_15091 : R.AuxNs408 (1 : auxDef_283) := ⟨0, Eventually.of_forall fun i => by simp⟩

private theorem eq_of_eventually_filter_lem_17 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (aux_sym_360.fin u).AuxNs149 R)
    (hd : 0 < (aux_sym_360.fin u).depth R) {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → auxDef_6683}
    {v : ι → ℕ → ℝ} (hV : R.AuxNs212 V v) {α γ ξ : ι} (hαγ : α ≠ γ) (h_step_35985 : α ≠ ξ) (h_step_35668 : ξ ≠ γ)
    (hξ : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    (y : ι × Fin R.n → ℝ≥0) (hI : aux_sym_437 (fun j => y (α, j)) fun j => y (γ, j))
    (hy : ∀ j, y (ξ, j) = y (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + aux_sym_2745 u • V γ)) y) = W.ν (.fin u) (W.K V y) := by
  obtain ⟨-, -, h_step_42711, h_step_33372⟩ := eventually_filter_le_lem_25 (u := u) (hV.2.1 α) (hV.2.1 γ) h.1 h2
  have h_step_53878 : R.AuxNs2477 fun i => v ξ i + Real.log (u i) :=
    AuxNs5060.of_eventually_filter_lem_3 (hV.2.1 α) (hV.2.1 γ) (by
      filter_upwards [hξ, h2, AuxNs6363.tendsto_filter_lem_9.eventually_ge_atTop 1, h.1] with i h_step_46981 h2i hJi hui
      have := Real.log_nonneg hJi
      have := Real.log_nonneg (show (1 : ℝ) ≤ u i by exact_mod_cast le_trans (by norm_num) hui)
      constructor <;> linarith)
  have h_step_16059 : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log ((aux_sym_360.fin u).u i) + Real.log (R.J i) ≤ v γ i := hξ.and h1
  have h_step_18651 : aux_sym_437 (fun j => y (ξ, j)) fun j => y (γ, j) := by simpa only [hy] using hI
  have h_step_21305 : ∀ l, aux_sym_5807 (fun j => y (α, j)) l ≤ aux_sym_5807 (fun j => y (ξ, j)) l := fun l => by
    simp only [hy, le_refl]
  have aux_sym_8036 : ∀ᶠ i in (R.U : Filter ℕ), (1 : auxDef_283) i ≠ 0 := Eventually.of_forall fun i => one_ne_zero
  set V₂ := Function.update V α (V α + aux_sym_2745 u • V γ) with h_step_38396
  set V₁ := Function.update V α (V α + (-1 : auxDef_283) • V ξ) with h_step_7932
  have hV₂ : R.AuxNs212 V₂ v :=
    AuxNs5060.of_eventually_filter_lem_17 hV hαγ (by filter_upwards [h_step_33372] with i hi; simpa [aux_sym_2745] using hi)
  have hV₁ : R.AuxNs212 V₁ v :=
    AuxNs5060.of_eventually_filter_lem_17 hV h_step_35985 (by filter_upwards [h_step_42711, hξ] with i hi h_step_46981; simpa [h_step_46981] using hi)
  have h_step_29750 : V₂ ξ = V ξ := Function.update_of_ne h_step_35985.symm _ _
  have h_step_9220 : V₂ γ = V γ := Function.update_of_ne hαγ.symm _ _
  have h_step_51844 : V₁ ξ = V ξ := Function.update_of_ne h_step_35985.symm _ _
  have h_step_6893 : V₁ γ = V γ := Function.update_of_ne hαγ.symm _ _
  have aux_sym_10280 := eq_of_eventually_filter_lem_23 W hn h hd hV₂ h_step_35668 h_step_16059 h_step_53878 y h_step_18651
  have aux_sym_2639 := eq_of_eventually_filter_lem_23 W hn h hd hV₁ h_step_35668 h_step_16059 h_step_53878 y h_step_18651
  set V₃ := Function.update V₁ ξ ((aux_sym_360.fin u).aux_sym_198 (V₁ ξ) (V₁ γ)) with h_step_22954
  have h_step_9912 : AuxStruct302 R V₃ := by
    have hs : R.AuxNs131 (V₁ ξ + aux_sym_2745 u • V₁ γ) fun i => v γ i + Real.log (u i) :=
      AuxNs6363.AuxNs1888.log_lem_16 (AuxNs5060.of_eventually_filter_lem_42 hV₁ h_step_35668 h.1 hd h_step_16059 h_step_53878) ()
    have := AuxStruct302.aux_sym_4519 (AuxStruct302.aux_lem_28384 hV₁) h_step_35668 aux_lem_15091 aux_sym_8036 ⟨_, by rw [one_smul]; exact hs⟩
    rwa [one_smul] at this
  have hsum : (V α + (-1 : auxDef_283) • V ξ) + (V ξ + aux_sym_2745 u • V γ) = V α + aux_sym_2745 u • V γ := by
    funext i ω
    change (V α i ω + (-1 : ℤ) * V ξ i ω) + (V ξ i ω + (u i : ℤ) * V γ i ω) =
      V α i ω + (u i : ℤ) * V γ i ω
    ring
  have h_step_4006 : V₃ α + V₃ ξ = V₂ α := by
    rw [h_step_22954, Function.update_self, Function.update_of_ne h_step_35985, h_step_51844, h_step_6893, h_step_7932, Function.update_self,
      h_step_38396, Function.update_self]
    exact hsum
  have E2 := W.toAuxStruct239.aux_sym_10435 V₃ α ξ 1 1 y h_step_35985 h_step_9912.1 h_step_9912.2 aux_lem_15091 aux_lem_15091 aux_sym_8036
    ⟨v α, by rw [one_smul, one_smul, h_step_4006]; exact hV₂.aux_sym_10048 α⟩ h_step_21305
  have key : Function.update V₃ α ((1 : auxDef_283) • V₃ α + (1 : auxDef_283) • V₃ ξ) =
      Function.update V₂ ξ ((aux_sym_360.fin u).aux_sym_198 (V₂ ξ) (V₂ γ)) := by
    rw [one_smul, one_smul, h_step_4006, h_step_29750, h_step_9220]
    funext β
    by_cases hβα : β = α
    · subst hβα; simp [Function.update_of_ne h_step_35985]
    · by_cases h_step_36350 : β = ξ
      · subst h_step_36350; simp [V₃, h_step_51844, h_step_6893, Function.update_of_ne h_step_35985.symm]
      · simp [V₃, V₁, V₂, Function.update_of_ne h_step_36350, Function.update_of_ne hβα]
  have aux_sym_6929 : W.K V₁ y = W.K V y := by
    have := W.toAuxStruct239.aux_sym_10435 V α ξ 1 (-1) y h_step_35985 (AuxStruct302.aux_lem_28384 hV).1 (AuxStruct302.aux_lem_28384 hV).2
      aux_lem_15091 ⟨0, Eventually.of_forall fun i => by simp⟩ aux_sym_8036
      ⟨v α, by have := hV₁.aux_sym_10048 α; rwa [h_step_7932, Function.update_self, ← one_smul auxDef_283 (V α)] at this⟩ h_step_21305
    rwa [one_smul] at this
  rw [← aux_sym_10280, ← key, E2, aux_sym_2639, aux_sym_6929]

theorem of_eventually_filter_lem_26 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (aux_sym_360.fin u).AuxNs149 R) (hd : 0 < (aux_sym_360.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.AuxNs2477 w) (hw' : R.AuxNs2477 w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toAuxStruct239.AuxNs57 (.fin u) Set.univ w w' := by
  obtain ⟨hx, -, -, h_step_33372⟩ := eventually_filter_le_lem_25 (u := u) hw hw' h.1 h2
  intro σ _ _ Z z α γ y aux_sym_8036 aux_sym_5944 h_step_13591 h_step_46157 _ hI
  subst h_step_13591 h_step_46157
  change W.ν (.fin u) (W.K (Function.update Z α (Z α + aux_sym_2745 u • Z γ)) y) = W.ν (.fin u) (W.K Z y)
  refine dist_le_zero.mp (AuxStruct239.dist_le_of_nnreal_lem_24 W.toAuxStruct239 h _ _ 0
    (Real.sqrt (∑ j : Fin R.n, ∑ j' : Fin R.n,
      (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_)
  obtain ⟨X, -, -, aux_sym_9549⟩ := AuxNs6363.aux_exists_lem_49 (τ := Fin m) aux_sym_5944.1
    (w := fun _ i => z γ i + 2 * Real.log (R.J i)) fun _ => hx
  have hV := aux_sym_9549 (fun β _ v => v β) z aux_sym_5944
  have hαγ : (Sum.inl α : σ ⊕ Fin m) ≠ Sum.inl γ := fun e => aux_sym_8036 (Sum.inl_injective e)
  set V' := Function.update (Sum.elim Z X) (Sum.inl α)
    (Sum.elim Z X (Sum.inl α) + aux_sym_2745 u • Sum.elim Z X (Sum.inl γ)) with h_step_47295
  have hV' : R.AuxNs212 V' _ :=
    AuxNs5060.of_eventually_filter_lem_17 hV hαγ (by filter_upwards [h_step_33372] with i hi; simpa [aux_sym_2745] using hi)
  have hF := AuxStruct302.aux_lem_28384 hV
  have hF' := AuxStruct302.aux_lem_28384 hV'
  set A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun β => y (β, p.2)) (fun _ => 0) p.1
  set B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 :=
    fun l p => if p.1 = Sum.inr l then y (α, p.2) else 0 with h_step_18648
  have hA : ∀ {Y : σ ⊕ Fin m → auxDef_6683}, AuxStruct302 R Y → W.K Y A = W.K (Y ∘ Sum.inl) y := fun hY => by
    rw [W.toAuxStruct239.aux_sym_3356 _ Function.Embedding.inl A hY.1 hY.2 (by
      rintro ⟨β | l, j⟩ hβ
      · exact absurd ⟨β, rfl⟩ hβ
      · rfl)]
    rfl
  have h_step_30861 : V' ∘ Sum.inl = Function.update Z α (Z α + aux_sym_2745 u • Z γ) := by
    funext β
    rw [h_step_47295, Function.comp_apply]
    by_cases hβ : β = α
    · subst hβ
      rw [Function.update_self, Function.update_self]
      rfl
    · rw [Function.update_of_ne fun e => hβ (Sum.inl_injective e), Function.update_of_ne hβ]
      rfl
  have hip : ∀ l l', aux_sym_6129 (W.K V' (B l)) (W.K V' (B l')) = if l = l' then
      ∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)
      else 0 := fun l l' => by
    rw [AuxStruct239.sum_lem_44 W.toAuxStruct239 hF']
    split_ifs with hl
    · subst hl
      rw [Finset.sum_eq_single (Sum.inr l) (fun δ _ hδ => by simp [B, hδ]) (by simp)]
      simp [B]
    · refine Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
      by_cases hδ : δ = Sum.inr l
      · subst hδ; simp [B, hl]
      · simp [B, hδ]
  refine ⟨σ ⊕ Fin m, inferInstance, V', Sum.elim Z X, A, A, B, B, hF', hF,
    aux_lem_26940 W hn h hd V' _ hV' fun _ => Set.mem_univ _,
    aux_lem_26940 W hn h hd _ _ hV fun _ => Set.mem_univ _,
    by rw [hA hF', h_step_30861], by rw [hA hF]; rfl, fun l => ?_, fun l => ?_, fun l l' hll' => ?_, fun l => ?_⟩
  ·
    refine AuxStruct239.aux_eq_lem_13452 W.toAuxStruct239 hF' hF (B l) ?_
    rintro β ⟨j, hj⟩
    have hβ : β = Sum.inr l := by
      by_contra hβ
      simp [B, hβ] at hj
    rw [hβ, h_step_47295, Function.update_of_ne Sum.inr_ne_inl]
  · have hsq := hip l l
    rw [ite_eq_left rfl, ← AuxNs4291.aux_sym_9005] at hsq
    rw [← hsq, Real.sqrt_sq dist_nonneg]
  · change aux_sym_6129 _ _ = 0
    rw [hip, ite_eq_right hll']
  · rw [h_step_47295, eq_of_eventually_filter_lem_17 W hn h hd hV hαγ Sum.inl_ne_inr Sum.inr_ne_inl (ξ := Sum.inr l)
      (Eventually.of_forall fun i => rfl) h1 h2 _ (by simpa [A, B] using hI) (fun j => by simp [A, B]),
      dist_self]
end AuxNs2914

end aux_sym_4249.AuxNs1028
