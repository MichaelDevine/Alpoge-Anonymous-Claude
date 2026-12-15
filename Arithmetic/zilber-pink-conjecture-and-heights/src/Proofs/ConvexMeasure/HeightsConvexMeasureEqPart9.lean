module
public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart16
import Proofs.ConvexMeasure.ConvexMeasureNs1618ConvexMeasureEqPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

open ConvexMeasureNs1562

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

private theorem log_exp_eventually_lem_2 {u : ℕ → ℕ} {w y : ℕ → ℝ} (hw : R.ConvexMeasureNs764 w) (hy : R.ConvexMeasureNs764 y)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), y i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.ConvexMeasureNs764 (fun i => y i + 2 * Real.log (R.J i)) ∧
      R.ConvexMeasureNs764 (fun i => y i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (y i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (y i) ≤ Real.exp (w i) := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i ∧ 0 ≤ Real.log (R.J i) ∧ 0 < (u i : ℝ) ∧
      0 ≤ Real.log (u i) ∧ y i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i := by
    filter_upwards [ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_ge_atTop 1, hu, h2] with i hJi hui h2i
    have hu1 : (1 : ℝ) ≤ u i := by exact_mod_cast le_trans (by norm_num) hui
    exact ⟨by linarith, Real.log_nonneg hJi, by linarith, Real.log_nonneg hu1, h2i⟩
  refine ⟨ConvexMeasureNs1618.convex_measure_prop_lem_92 hw hy ?_, ConvexMeasureNs1618.convex_measure_prop_lem_92 hw hy ?_, ?_, ?_⟩
  · filter_upwards [hb] with i ⟨_, hl, _, hl', h⟩
    constructor <;> linarith
  · filter_upwards [hb] with i ⟨_, hl, _, hl', h⟩
    constructor <;> linarith
  · filter_upwards [hb] with i ⟨h_lt_hyp_1466, hl, _, hl', h⟩
    rw [← Real.exp_log h_lt_hyp_1466, ← Real.exp_add, Real.exp_log h_lt_hyp_1466]
    exact Real.exp_le_exp.mpr (by linarith)
  · filter_upwards [hb] with i ⟨h_lt_hyp_1466, hl, hu0, hl', h⟩
    have e : R.J i * u i * Real.exp (y i) = Real.exp (Real.log (R.J i) + Real.log (u i) + y i) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log h_lt_hyp_1466, Real.exp_log hu0]
    exact e ▸ Real.exp_le_exp.mpr (by linarith)

private theorem log_eventually_lem_20 : R.ConvexMeasureNs88 (1 : convexMeasureDef_58) := ⟨0, Eventually.of_forall fun i => by simp⟩

private theorem convex_measure_prop_of_log_lem_48 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R)
    (hd : 0 < (CoreArithmeticNs226.fin u).depth R) {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → convexMeasureDef_416}
    {v : ι → ℕ → ℝ} (hV : R.ConvexMeasureNs52 V v) {α γ ξ : ι} (hαγ : α ≠ γ) (h_ne_hyp_296 : α ≠ ξ) (h_ne_hyp_292 : ξ ≠ γ)
    (hξ : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    (y : ι × Fin R.n → ℝ≥0) (hI : IsConvexMeasureLePred8 (fun j => y (α, j)) fun j => y (γ, j))
    (hy : ∀ j, y (ξ, j) = y (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + IsAbelianHeightsLePred24 u • V γ)) y) = W.ν (.fin u) (W.K V y) := by
  obtain ⟨-, -, h_step_hyp_48280, h_step_hyp_37792⟩ := log_exp_eventually_lem_2 (u := u) (hV.2.1 α) (hV.2.1 γ) h.1 h2
  have h_step_hyp_60898 : R.ConvexMeasureNs764 fun i => v ξ i + Real.log (u i) :=
    ConvexMeasureNs1618.convex_measure_prop_lem_92 (hV.2.1 α) (hV.2.1 γ) (by
      filter_upwards [hξ, h2, ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_ge_atTop 1, h.1] with i h_step_hyp_53064 h2i hJi hui
      have := Real.log_nonneg hJi
      have := Real.log_nonneg (show (1 : ℝ) ≤ u i by exact_mod_cast le_trans (by norm_num) hui)
      constructor <;> linarith)
  have h_step_hyp_18170 : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log ((CoreArithmeticNs226.fin u).u i) + Real.log (R.J i) ≤ v γ i := hξ.and h1
  have h_step_hyp_21072 : IsConvexMeasureLePred8 (fun j => y (ξ, j)) fun j => y (γ, j) := by simpa only [hy] using hI
  have h_step_hyp_24042 : ∀ l, core_arithmetic_eq_of_matrix_lem_476 (fun j => y (α, j)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => y (ξ, j)) l := fun l => by
    simp only [hy, le_refl]
  have coeff_ne_zero_of_val_lem : ∀ᶠ i in (R.U : Filter ℕ), (1 : convexMeasureDef_58) i ≠ 0 := Eventually.of_forall fun i => one_ne_zero
  set V₂ := Function.update V α (V α + IsAbelianHeightsLePred24 u • V γ) with h_step_hyp_43480
  set V₁ := Function.update V α (V α + (-1 : convexMeasureDef_58) • V ξ) with h_step_hyp_9016
  have hV₂ : R.ConvexMeasureNs52 V₂ v :=
    ConvexMeasureNs1618.convex_measure_prop_of_exp_abs_lem_4 hV hαγ (by filter_upwards [h_step_hyp_37792] with i hi; simpa [IsAbelianHeightsLePred24] using hi)
  have hV₁ : R.ConvexMeasureNs52 V₁ v :=
    ConvexMeasureNs1618.convex_measure_prop_of_exp_abs_lem_4 hV h_ne_hyp_296 (by filter_upwards [h_step_hyp_48280, hξ] with i hi h_step_hyp_53064; simpa [h_step_hyp_53064] using hi)
  have h_step_hyp_33774 : V₂ ξ = V ξ := Function.update_of_ne h_ne_hyp_296.symm _ _
  have h_step_hyp_10488 : V₂ γ = V γ := Function.update_of_ne hαγ.symm _ _
  have h_step_hyp_58576 : V₁ ξ = V ξ := Function.update_of_ne h_ne_hyp_296.symm _ _
  have h_step_hyp_7834 : V₁ γ = V γ := Function.update_of_ne hαγ.symm _ _
  have CoreArithmeticNs3744 := convex_measure_eq_of_log_lem_18 W hn h hd hV₂ h_ne_hyp_292 h_step_hyp_18170 h_step_hyp_60898 y h_step_hyp_21072
  have PolynomialRingsNs606 := convex_measure_eq_of_log_lem_18 W hn h hd hV₁ h_ne_hyp_292 h_step_hyp_18170 h_step_hyp_60898 y h_step_hyp_21072
  set V₃ := Function.update V₁ ξ ((CoreArithmeticNs226.fin u).sum_eq_lem_32 (V₁ ξ) (V₁ γ)) with h_step_hyp_25962
  have h_step_hyp_11274 : ConvexMeasureNs1988 R V₃ := by
    have hs : R.ConvexMeasureNs40 (V₁ ξ + IsAbelianHeightsLePred24 u • V₁ γ) fun i => v γ i + Real.log (u i) :=
      ConvexMeasureNs2052.ConvexMeasureNs564.log_eq_lem_48 (ConvexMeasureNs1618.convex_measure_eq_of_log_lem_12 hV₁ h_ne_hyp_292 h.1 hd h_step_hyp_18170 h_step_hyp_60898) ()
    have := ConvexMeasureNs1988.wittSubspaceDef_454 (ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV₁) h_ne_hyp_292 log_eventually_lem_20 coeff_ne_zero_of_val_lem ⟨_, by rw [one_smul]; exact hs⟩
    rwa [one_smul] at this
  have hsum : (V α + (-1 : convexMeasureDef_58) • V ξ) + (V ξ + IsAbelianHeightsLePred24 u • V γ) = V α + IsAbelianHeightsLePred24 u • V γ := by
    funext i ω
    change (V α i ω + (-1 : ℤ) * V ξ i ω) + (V ξ i ω + (u i : ℤ) * V γ i ω) =
      V α i ω + (u i : ℤ) * V γ i ω
    ring
  have h_step_hyp_4558 : V₃ α + V₃ ξ = V₂ α := by
    rw [h_step_hyp_25962, Function.update_self, Function.update_of_ne h_ne_hyp_296, h_step_hyp_58576, h_step_hyp_7834, h_step_hyp_9016, Function.update_self,
      h_step_hyp_43480, Function.update_self]
    exact hsum
  have E2 := W.toConvexMeasureNs1562.convex_measure_eq_lem_7280 V₃ α ξ 1 1 y h_ne_hyp_296 h_step_hyp_11274.1 h_step_hyp_11274.2 log_eventually_lem_20 log_eventually_lem_20 coeff_ne_zero_of_val_lem
    ⟨v α, by rw [one_smul, one_smul, h_step_hyp_4558]; exact hV₂.core_arithmetic_prop_lem_3572 α⟩ h_step_hyp_24042
  have key : Function.update V₃ α ((1 : convexMeasureDef_58) • V₃ α + (1 : convexMeasureDef_58) • V₃ ξ) =
      Function.update V₂ ξ ((CoreArithmeticNs226.fin u).sum_eq_lem_32 (V₂ ξ) (V₂ γ)) := by
    rw [one_smul, one_smul, h_step_hyp_4558, h_step_hyp_33774, h_step_hyp_10488]
    funext β
    by_cases hβα : β = α
    · subst hβα; simp [Function.update_of_ne h_ne_hyp_296]
    · by_cases h_step_hyp_41182 : β = ξ
      · subst h_step_hyp_41182; simp [V₃, h_step_hyp_58576, h_step_hyp_7834, Function.update_of_ne h_ne_hyp_296.symm]
      · simp [V₃, V₁, V₂, Function.update_of_ne h_step_hyp_41182, Function.update_of_ne hβα]
  have CoreArithmeticNs2568 : W.K V₁ y = W.K V y := by
    have := W.toConvexMeasureNs1562.convex_measure_eq_lem_7280 V α ξ 1 (-1) y h_ne_hyp_296 (ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV).1 (ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV).2
      log_eventually_lem_20 ⟨0, Eventually.of_forall fun i => by simp⟩ coeff_ne_zero_of_val_lem
      ⟨v α, by have := hV₁.core_arithmetic_prop_lem_3572 α; rwa [h_step_hyp_9016, Function.update_self, ← one_smul convexMeasureDef_58 (V α)] at this⟩ h_step_hyp_24042
    rwa [one_smul] at this
  rw [← CoreArithmeticNs3744, ← key, E2, PolynomialRingsNs606, CoreArithmeticNs2568]

theorem convex_measure_prop_of_log_lem_52 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hd : 0 < (CoreArithmeticNs226.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.ConvexMeasureNs764 w) (hw' : R.ConvexMeasureNs764 w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toConvexMeasureNs1562.CoreArithmeticNs24 (.fin u) Set.univ w w' := by
  obtain ⟨hx, -, -, h_step_hyp_37792⟩ := log_exp_eventually_lem_2 (u := u) hw hw' h.1 h2
  intro σ _ _ Z z α γ y coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 h_step_hyp_15388 h_eq_hyp_8028 _ hI
  subst h_step_hyp_15388 h_eq_hyp_8028
  change W.ν (.fin u) (W.K (Function.update Z α (Z α + IsAbelianHeightsLePred24 u • Z γ)) y) = W.ν (.fin u) (W.K Z y)
  refine dist_le_zero.mp (ConvexMeasureNs1562.convex_measure_prop_lem_412 W.toConvexMeasureNs1562 h _ _ 0
    (Real.sqrt (∑ j : Fin R.n, ∑ j' : Fin R.n,
      (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_)
  obtain ⟨X, -, -, schemes_curves_eq_lem_3492⟩ := ConvexMeasureNs2052.convex_measure_eq_lem_696 (τ := Fin m) IsConvexMeasureExistsPred82.1
    (w := fun _ i => z γ i + 2 * Real.log (R.J i)) fun _ => hx
  have hV := schemes_curves_eq_lem_3492 (fun β _ v => v β) z IsConvexMeasureExistsPred82
  have hαγ : (Sum.inl α : σ ⊕ Fin m) ≠ Sum.inl γ := fun e => coeff_ne_zero_of_val_lem (Sum.inl_injective e)
  set V' := Function.update (Sum.elim Z X) (Sum.inl α)
    (Sum.elim Z X (Sum.inl α) + IsAbelianHeightsLePred24 u • Sum.elim Z X (Sum.inl γ)) with h_step_hyp_53410
  have hV' : R.ConvexMeasureNs52 V' _ :=
    ConvexMeasureNs1618.convex_measure_prop_of_exp_abs_lem_4 hV hαγ (by filter_upwards [h_step_hyp_37792] with i hi; simpa [IsAbelianHeightsLePred24] using hi)
  have hF := ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV
  have hF' := ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV'
  set A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun β => y (β, p.2)) (fun _ => 0) p.1
  set B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 :=
    fun l p => if p.1 = Sum.inr l then y (α, p.2) else 0 with h_step_hyp_21066
  have hA : ∀ {Y : σ ⊕ Fin m → convexMeasureDef_416}, ConvexMeasureNs1988 R Y → W.K Y A = W.K (Y ∘ Sum.inl) y := fun hY => by
    rw [W.toConvexMeasureNs1562.convex_measure_eq_lem_2208 _ Function.Embedding.inl A hY.1 hY.2 (by
      rintro ⟨β | l, j⟩ hβ
      · exact absurd ⟨β, rfl⟩ hβ
      · rfl)]
    rfl
  have h_step_hyp_35000 : V' ∘ Sum.inl = Function.update Z α (Z α + IsAbelianHeightsLePred24 u • Z γ) := by
    funext β
    rw [h_step_hyp_53410, Function.comp_apply]
    by_cases hβ : β = α
    · subst hβ
      rw [Function.update_self, Function.update_self]
      rfl
    · rw [Function.update_of_ne fun e => hβ (Sum.inl_injective e), Function.update_of_ne hβ]
      rfl
  have hip : ∀ l l', tensorLiouvilleDef_126 (W.K V' (B l)) (W.K V' (B l')) = if l = l' then
      ∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)
      else 0 := fun l l' => by
    rw [ConvexMeasureNs1562.convex_measure_prop_of_sum_lem_8 W.toConvexMeasureNs1562 hF']
    split_ifs with hl
    · subst hl
      rw [Finset.sum_eq_single (Sum.inr l) (fun δ _ hδ => by simp [B, hδ]) (by simp)]
      simp [B]
    · refine Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
      by_cases hδ : δ = Sum.inr l
      · subst hδ; simp [B, hl]
      · simp [B, hδ]
  refine ⟨σ ⊕ Fin m, inferInstance, V', Sum.elim Z X, A, A, B, B, hF', hF,
    convex_measure_eq_lem_6154 W hn h hd V' _ hV' fun _ => Set.mem_univ _,
    convex_measure_eq_lem_6154 W hn h hd _ _ hV fun _ => Set.mem_univ _,
    by rw [hA hF', h_step_hyp_35000], by rw [hA hF]; rfl, fun l => ?_, fun l => ?_, fun l l' hll' => ?_, fun l => ?_⟩
  ·
    refine ConvexMeasureNs1562.convex_measure_eq_lem_6172 W.toConvexMeasureNs1562 hF' hF (B l) ?_
    rintro β ⟨j, hj⟩
    have hβ : β = Sum.inr l := by
      by_contra hβ
      simp [B, hβ] at hj
    rw [hβ, h_step_hyp_53410, Function.update_of_ne Sum.inr_ne_inl]
  · have hsq := hip l l
    rw [ite_eq_left rfl, ← ConvexMeasureNs1358.finrank_abs_zmod_eq_lem] at hsq
    rw [← hsq, Real.sqrt_sq dist_nonneg]
  · change tensorLiouvilleDef_126 _ _ = 0
    rw [hip, ite_eq_right hll']
  · rw [h_step_hyp_53410, convex_measure_prop_of_log_lem_48 W hn h hd hV hαγ Sum.inl_ne_inr Sum.inr_ne_inl (ξ := Sum.inr l)
      (Eventually.of_forall fun i => rfl) h1 h2 _ (by simpa [A, B] using hI) (fun j => by simp [A, B]),
      dist_self]
end ConvexMeasureNs908

end PlacedTensorLiouville.Heights
