module

public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart3
public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart9

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

theorem ConvexMeasureNs2052.ConvexMeasureNs52.convex_measure_prop_of_exp_abs_lem_8 {R : ConvexMeasureNs2052} {σ : Type} [Fintype σ] {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) {α γ : σ}
    (coeff_ne_zero_of_val_lem : α ≠ γ) {u : convexMeasureDef_58}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.ConvexMeasureNs40 (Z α + u • Z γ) (z α) := by
  refine (ConvexMeasureNs2052.convex_measure_eq_of_exp_lem_10 (h.core_arithmetic_prop_lem_3572 α) (V := Z ∘ fun _ : Unit => γ) (fun _ => h.1 γ) (h.convex_measure_prop_lem_722 α _ fun _ => coeff_ne_zero_of_val_lem.symm)
    (fun i v => u i * v ()) ⟨1, ?_⟩).1
  refine ConvexMeasureNs2052.ConvexMeasureNs178.mono' (h.core_arithmetic_prop_lem_3572 γ).IsPolynomialRingsLePred (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
  filter_upwards [hu, ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi matrix_eq_zero_lem_168
  refine MeasureTheory.measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq, ← not_le] at hω ⊢
  refine fun small => hω ?_
  rw [Int.cast_mul, abs_mul, one_mul, le_div_iff₀' matrix_eq_zero_lem_168, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left small (by positivity)).trans hi

namespace ConvexMeasureNs1562
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R) {𝔭 : CoreArithmeticNs226} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → convexMeasureDef_416}

def IsConvexMeasureLePred108 (𝔭 : CoreArithmeticNs226) (x z : W.X) : Prop := ∀ p, W.convexMeasureDef_398 𝔭 x p + W.convexMeasureDef_398 𝔭 z p ≤ W.convexMeasureDef_398 𝔭 (x ⊞ z) p

theorem convex_measure_le_lem_724 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {x z : W.X} {ς : ℝ≥0} (h_le_hyp_12106 : 0 < ς) (h : W.IsConvexMeasureLePred108 𝔭 x (ς • z)) :
    W.diff_deriv_eq_lem 𝔭 z x ≤ ς * (norm_integral_eq_of_measurable_lem z ^ 2 / 2) := by
  have col := h (W.ν 𝔭 x)
  have self := W.convex_measure_le_lem_1556 h_step_hyp_14842 1 x
  have IsSumZmodLePred8 := W.convex_measure_le_lem_464 h_step_hyp_14842 (x ⊞ ς • z) (W.ν 𝔭 x) (W.ν 𝔭 0)
  have norm := ConvexMeasureNs1358.prop_fld_1570 x (ς • z)
  rw [one_smul, NNReal.coe_one, one_mul] at self
  rw [W.core_arithmetic_eq_zero_lem_512 _ _ h_step_hyp_14842, W.prop_fld_1890 _ _ h_step_hyp_14842] at IsSumZmodLePred8
  rw [← ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ← ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ← ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.convex_measure_eq_lem_6884, ConvexMeasureNs1358.convex_measure_eq_lem_5838] at norm
  rw [W.convex_measure_eq_lem_1024 _ _ _ _ h_step_hyp_14842, self] at col
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h_le_hyp_12106)
  rw [diff_deriv_eq_lem]
  nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem (x ⊞ ς • z) - norm_integral_eq_of_measurable_lem x)]

theorem convex_measure_prop_lem_566 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.IsConvexMeasureLePred108 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.IsConvexMeasureLePred108 𝔭 (W.K Z a) (W.K Z b) := fun p => by
  have convexMeasureDef_398 : Continuous fun x => W.convexMeasureDef_398 𝔭 x p := (W.convex_measure_eq_of_cont_lem_12 h_step_hyp_14842).comp (continuous_id.prodMk continuous_const)
  have fst := (W.cont_eq_lem_22 IsConvexMeasureExistsPred82).comp (continuous_fst (Y := σ × Fin R.n → ℝ≥0))
  have snd := (W.cont_eq_lem_22 IsConvexMeasureExistsPred82).comp (continuous_snd (X := σ × Fin R.n → ℝ≥0))
  exact closure_minimal (fun c hc => h c.1 hc.1 c.2 hc.2 p)
    (isClosed_le ((convexMeasureDef_398.comp fst).add (convexMeasureDef_398.comp snd)) (convexMeasureDef_398.comp (ConvexMeasureNs1358.convex_measure_le_of_cont_lem_2.comp (fst.prodMk snd))))
    (hT.prod hT (a, b))

theorem convex_measure_prop_lem_124 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z) (h : ∀ a b, W.IsConvexMeasureLePred108 𝔭 (W.K Z a) (W.K Z b)) :
    W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.convex_measure_le_lem_2294 h_step_hyp_14842 _ _)
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (norm_integral_eq_of_measurable_lem (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) :=
    ((NNReal.continuous_coe.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ς h_le_hyp_12106 => W.convex_measure_le_lem_724 h_step_hyp_14842 h_le_hyp_12106 ?_)
  rw [← W.convex_measure_eq_lem_2714 IsConvexMeasureExistsPred82]
  exact h _ _

theorem convex_measure_prop_lem_80 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {g : ProjectiveVarieties} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z))) : W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg, ← hg, W.convex_measure_eq_zero_lem_318 h_step_hyp_14842]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

theorem convex_measure_prop_lem_484 (IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z) (e : τ ≃ σ) (h : W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z))) :
    W.CoreArithmeticNs130 𝔭 (Set.range (W.K (Z ∘ e))) := by
  have sub : Set.range (W.K (Z ∘ e)) ⊆ Set.range (W.K Z) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨fun p => a (e.symm p.1, p.2), by simpa using (W.convex_measure_exists_lem_250 IsConvexMeasureExistsPred82 e fun p => a (e.symm p.1, p.2)).symm⟩
  exact fun x hx z hz => h x (sub hx) z (sub hz)

theorem convex_measure_prop_lem_1806 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (hZ' : R.ConvexMeasureNs52 Z' z)
    (h : W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z))) : W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.core_arithmetic_eq_lem_90 IsConvexMeasureExistsPred82.1 hZ'.1 (IsConvexMeasureExistsPred82.convex_measure_eq_lem_3530 hZ')
  exact W.convex_measure_prop_lem_80 h_step_hyp_14842 (hg (fun α _ v => v α) fun α => ⟨_, IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 α⟩) h

theorem convex_measure_prop_of_exp_lem_20 {Z : Fin 2 → convexMeasureDef_416} {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : ConvexMeasureNs1988 R ![Z 0 + Z 1, Z 0] := by
  have size : R.ConvexMeasureNs40 (Z 0 + (1 : convexMeasureDef_58) • Z 1) (z 0) := IsConvexMeasureExistsPred82.convex_measure_prop_of_exp_abs_lem_8 zero_ne_one (by simpa using hz)
  have wittSubspaceDef_454 := (ConvexMeasureNs1988.convex_measure_eq_lem_6540 IsConvexMeasureExistsPred82).wittSubspaceDef_454 (α := 1) (γ := 0) one_ne_zero (β := 1) (χ := 1) (ConvexMeasureNs2052.abs_eq_lem_138 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by rwa [add_comm, one_smul _ (Z 0)]⟩
  convert wittSubspaceDef_454.comp (Equiv.swap 0 1).toEmbedding using 1
  funext α
  fin_cases α <;> simp [add_comm]

theorem convex_measure_prop_of_exp_lem_18 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {Z Z' : Fin 2 → convexMeasureDef_416} {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (hZ' : R.ConvexMeasureNs52 Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.CoreArithmeticNs130 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.CoreArithmeticNs130 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.core_arithmetic_eq_lem_90 IsConvexMeasureExistsPred82.1 hZ'.1 (IsConvexMeasureExistsPred82.convex_measure_eq_lem_3530 hZ')
  have form : ∀ Y : Fin 2 → convexMeasureDef_416, (fun γ i ω => ![fun _ v => v 0 + v 1, fun _ (v : Fin 2 → ℤ) => v 0] γ i
      fun α => Y α i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext γ
    fin_cases γ <;> rfl
  have move := hg ![fun _ v => v 0 + v 1, fun _ v => v 0] (by
    simpa only [fun γ => congrFun (form Z) γ] using (convex_measure_prop_of_exp_lem_20 IsConvexMeasureExistsPred82 hz).1)
  rw [form, form] at move
  exact W.convex_measure_prop_lem_80 h_step_hyp_14842 move h

section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : convexMeasureDef_58}

def IsConvexMeasureExistsPred62 (𝔭 : CoreArithmeticNs226) (u : convexMeasureDef_58) (Z : σ → convexMeasureDef_416) (α γ : σ) : Prop :=
  ∀ a, IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)

theorem ConvexMeasureNs1988.convex_measure_prop_lem_22 (IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z) (coeff_ne_zero_of_val_lem : α ≠ γ) (hs : ∃ y, R.ConvexMeasureNs40 (Z α + u • Z γ) y) :
    ConvexMeasureNs1988 R (Function.update Z α (Z α + u • Z γ)) := by
  simpa only [one_smul] using IsConvexMeasureExistsPred82.wittSubspaceDef_454 coeff_ne_zero_of_val_lem (β := 1) (χ := u) (ConvexMeasureNs2052.abs_eq_lem_138 1) (.of_forall fun _ => one_ne_zero)
    (by simpa only [one_smul] using hs)

omit [DecidableEq σ] in
theorem abs_exists_lem_384 (IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z) (hZ' : ConvexMeasureNs1988 R Z') (a) : norm_integral_eq_of_measurable_lem (W.K Z' a) = norm_integral_eq_of_measurable_lem (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, W.convex_measure_prop_of_sum_lem_8 IsConvexMeasureExistsPred82, W.convex_measure_prop_of_sum_lem_8 hZ']

theorem convex_measure_prop_of_abs_lem_26 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z) (coeff_ne_zero_of_val_lem : α ≠ γ) (hs : ∃ y, R.ConvexMeasureNs40 (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | IsConvexMeasureLePred8 (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.IsConvexMeasureExistsPred62 𝔭 u Z α γ := fun _ ha => by
  have ν : Continuous (W.ν 𝔭) := (LipschitzWith.mk_one fun x y => W.prop_fld_1490 𝔭 x y h_step_hyp_14842).continuous
  exact closure_minimal h
    (isClosed_eq (ν.comp (W.cont_eq_lem_22 (IsConvexMeasureExistsPred82.convex_measure_prop_lem_22 coeff_ne_zero_of_val_lem hs))) (ν.comp (W.cont_eq_lem_22 IsConvexMeasureExistsPred82))) (hT ha)

theorem convex_measure_prop_lem_950 (IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z) (e : τ ≃ σ) {α γ : τ} (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hs : ∃ y, R.ConvexMeasureNs40 (Z (e α) + u • Z (e γ)) y) (h : W.IsConvexMeasureExistsPred62 𝔭 u Z (e α) (e γ)) :
    W.IsConvexMeasureExistsPred62 𝔭 u (Z ∘ e) α γ := fun a ha => by
  have step := h (fun p => a (e.symm p.1, p.2)) (by simpa using ha)
  rw [← W.convex_measure_exists_lem_250 IsConvexMeasureExistsPred82 e, ← W.convex_measure_exists_lem_250 (IsConvexMeasureExistsPred82.convex_measure_prop_lem_22 (e.injective.ne coeff_ne_zero_of_val_lem) hs) e,
    Function.update_comp_eq_of_injective _ e.injective] at step
  simpa using step

theorem convex_measure_prop_lem_1030 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (hZ' : R.ConvexMeasureNs52 Z' z) (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hs : ∃ y, R.ConvexMeasureNs40 (Z α + u • Z γ) y) (h : W.IsConvexMeasureExistsPred62 𝔭 u Z α γ) : W.IsConvexMeasureExistsPred62 𝔭 u Z' α γ := fun a ha => by
  obtain ⟨g, hg⟩ := W.core_arithmetic_eq_lem_90 IsConvexMeasureExistsPred82.1 hZ'.1 (IsConvexMeasureExistsPred82.convex_measure_eq_lem_3530 hZ')
  have form : ∀ Y : σ → convexMeasureDef_416, (fun δ i ω => (fun δ i (v : σ → ℤ) => if δ = α then v α + u i * v γ else v δ) δ i
      fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) := fun Y => by
    funext δ i ω
    by_cases hδ : δ = α <;> simp [hδ]
  have move := hg (fun δ i v => if δ = α then v α + u i * v γ else v δ) (by
    simpa only [← form Z] using ((ConvexMeasureNs1988.convex_measure_eq_lem_6540 IsConvexMeasureExistsPred82).convex_measure_prop_lem_22 coeff_ne_zero_of_val_lem hs).1) a
  have statement_type_bridge : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨_, IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 δ⟩) a
  rw [form, form] at move
  rw [← move, ← statement_type_bridge, W.prop_fld_1510 _ _ _ h_step_hyp_14842, W.prop_fld_1510 _ _ _ h_step_hyp_14842, h a ha]
end Step

theorem convex_measure_le_lem_1094 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {z₀ IsSchemesCurvesNeZeroPred10 x₀ xs c : W.X} {e : ℝ} (hn : norm_integral_eq_of_measurable_lem IsSchemesCurvesNeZeroPred10 = norm_integral_eq_of_measurable_lem z₀) (hx : norm_integral_eq_of_measurable_lem x₀ ≤ norm_integral_eq_of_measurable_lem z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs IsSchemesCurvesNeZeroPred10 ≤ e) (hc : dist z₀ c ≤ e) (core_arithmetic_mem_lem_832 : norm_integral_eq_of_measurable_lem c ≤ norm_integral_eq_of_measurable_lem z₀)
    (h : norm_integral_eq_of_measurable_lem x₀ ^ 2 - dist c x₀ * norm_integral_eq_of_measurable_lem x₀ ≤ W.convexMeasureDef_398 𝔭 xs (W.ν 𝔭 c)) :
    norm_integral_eq_of_measurable_lem z₀ ^ 2 - 6 * e * norm_integral_eq_of_measurable_lem z₀ ≤ W.convexMeasureDef_398 𝔭 IsSchemesCurvesNeZeroPred10 (W.ν 𝔭 z₀) := by
  have he : 0 ≤ e := dist_nonneg.trans hc
  have hz : 0 ≤ norm_integral_eq_of_measurable_lem z₀ := dist_nonneg
  have low : norm_integral_eq_of_measurable_lem z₀ - e ≤ norm_integral_eq_of_measurable_lem x₀ := by
    linarith [dist_triangle_left z₀ 0 x₀]
  have sum_ne_zero_of_abs_lem : dist c x₀ * norm_integral_eq_of_measurable_lem x₀ ≤ 2 * e * norm_integral_eq_of_measurable_lem z₀ :=
    mul_le_mul (by linarith [dist_triangle_left c x₀ z₀, dist_comm x₀ z₀]) hx dist_nonneg (by positivity)
  have h_eq_hyp_3516 := W.convex_measure_le_lem_2522 h_step_hyp_14842 xs IsSchemesCurvesNeZeroPred10 (W.ν 𝔭 c)
  have point := W.convex_measure_le_lem_464 h_step_hyp_14842 IsSchemesCurvesNeZeroPred10 (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  rw [W.prop_fld_1890 _ _ h_step_hyp_14842] at h_eq_hyp_3516
  rw [hn] at point
  have e₁ : dist xs IsSchemesCurvesNeZeroPred10 * norm_integral_eq_of_measurable_lem c ≤ e * norm_integral_eq_of_measurable_lem z₀ := mul_le_mul hs core_arithmetic_mem_lem_832 dist_nonneg he
  have e₂ : norm_integral_eq_of_measurable_lem z₀ * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ norm_integral_eq_of_measurable_lem z₀ * e :=
    mul_le_mul_of_nonneg_left ((W.prop_fld_1490 𝔭 c z₀ h_step_hyp_14842).trans ((dist_comm c z₀).trans_le hc)) hz
  nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem x₀ - norm_integral_eq_of_measurable_lem z₀), mul_le_mul_of_nonneg_left low hz]

end ConvexMeasureNs1562
end PlacedTensorLiouville.Heights
