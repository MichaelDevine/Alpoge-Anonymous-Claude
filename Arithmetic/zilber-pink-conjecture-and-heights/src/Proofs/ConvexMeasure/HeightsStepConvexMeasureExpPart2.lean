module
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart6
public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart19

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

theorem ConvexMeasureNs2052.ConvexMeasureNs52.convex_measure_prop_of_exp_abs_lem_8 {R : ConvexMeasureNs2052} {σ : Type} [Fintype σ] {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) {α γ : σ}
    (coeff_ne_zero_of_val_lem : α ≠ γ) {u : convexMeasureDef_58}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.ConvexMeasureNs40 (Z α + u • Z γ) (z α) := by
  classical
  have small : R.Below (fun i ω => u i * Z γ i ω) fun i => 1 * Real.exp (z α i) / R.J i := by
    refine (h.core_arithmetic_prop_lem_3572 γ).IsPolynomialRingsLePred.mono' (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
    filter_upwards [hu, ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi matrix_eq_zero_lem_168
    refine MeasureTheory.measureReal_mono fun ω (hω : _ < _) => ?_
    rw [one_mul, Int.cast_mul, abs_mul, div_lt_iff₀ matrix_eq_zero_lem_168] at hω
    have key : R.J i * |(u i : ℝ)| * Real.exp (z γ i) < R.J i * |(u i : ℝ)| * |(Z γ i ω : ℝ)| := by linarith
    exact lt_of_mul_lt_mul_left key (by positivity)
  obtain ⟨val_fld_160, -⟩ := ConvexMeasureNs2052.convex_measure_eq_of_exp_lem_6 h α (fun i x => u i * x γ)
    (fun i _ _ hxy => congrArg (u i * ·) (hxy γ coeff_ne_zero_of_val_lem.symm)) ⟨1, small⟩
  have hs := val_fld_160.core_arithmetic_prop_lem_3572 α
  rw [Function.update_self] at hs
  exact hs

namespace ConvexMeasureNs1562
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R) {𝔭 : CoreArithmeticNs226} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → convexMeasureDef_416}

def IsConvexMeasureLePred108 (𝔭 : CoreArithmeticNs226) (x z : W.X) : Prop := ∀ p, W.convexMeasureDef_398 𝔭 x p + W.convexMeasureDef_398 𝔭 z p ≤ W.convexMeasureDef_398 𝔭 (x ⊞ z) p

theorem convex_measure_le_lem_724 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {x z : W.X} {ς : ℝ≥0} (h_le_hyp_12106 : 0 < ς) (h : W.IsConvexMeasureLePred108 𝔭 x (ς • z)) :
    W.diff_deriv_eq_lem 𝔭 z x ≤ ς * (norm_integral_eq_of_measurable_lem z ^ 2 / 2) := by
  have hs := h (W.ν 𝔭 x)
  rw [W.convex_measure_eq_lem_1024 𝔭 ς z _ h_step_hyp_14842] at hs
  have hx : W.convexMeasureDef_398 𝔭 x (W.ν 𝔭 x) = norm_integral_eq_of_measurable_lem x ^ 2 := by simpa using W.convex_measure_le_lem_1556 h_step_hyp_14842 1 x
  have up := W.convex_measure_le_lem_464 h_step_hyp_14842 (x ⊞ ς • z) (W.ν 𝔭 x) (W.ν 𝔭 0)
  rw [W.core_arithmetic_eq_zero_lem_512 𝔭 _ h_step_hyp_14842, sub_zero, W.prop_fld_1890 𝔭 x h_step_hyp_14842] at up
  have sq : norm_integral_eq_of_measurable_lem (x ⊞ ς • z) ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + ς ^ 2 * norm_integral_eq_of_measurable_lem z ^ 2 + 2 * (ς * tensorLiouvilleDef_126 x z) := by
    rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.prop_fld_1570, ← ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ← ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.convex_measure_eq_lem_6884, ConvexMeasureNs1358.convex_measure_eq_lem_5838,
      mul_pow]
  have am : norm_integral_eq_of_measurable_lem (x ⊞ ς • z) * norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem x ^ 2 + ς * tensorLiouvilleDef_126 x z + ς ^ 2 * norm_integral_eq_of_measurable_lem z ^ 2 / 2 := by
    nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem (x ⊞ ς • z) - norm_integral_eq_of_measurable_lem x)]
  have split : W.convexMeasureDef_398 𝔭 z (W.ν 𝔭 x) = W.diff_deriv_eq_lem 𝔭 z x + tensorLiouvilleDef_126 x z := by
    rw [diff_deriv_eq_lem]
    ring
  rw [hx, split] at hs
  have key : (ς : ℝ) * W.diff_deriv_eq_lem 𝔭 z x ≤ ς * (ς * (norm_integral_eq_of_measurable_lem z ^ 2 / 2)) := by nlinarith
  exact le_of_mul_le_mul_left key (NNReal.coe_pos.2 h_le_hyp_12106)

theorem convex_measure_prop_lem_566 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.IsConvexMeasureLePred108 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.IsConvexMeasureLePred108 𝔭 (W.K Z a) (W.K Z b) := by
  intro p
  have hb := W.convex_measure_eq_of_cont_lem_12 h_step_hyp_14842
  have hK := W.cont_eq_lem_22 IsConvexMeasureExistsPred82
  have h_step_hyp_2546 : ∀ f : (σ × Fin R.n → ℝ≥0) × (σ × Fin R.n → ℝ≥0) → W.X, Continuous f →
      Continuous fun q => W.convexMeasureDef_398 𝔭 (f q) p := fun f hf => hb.comp (hf.prodMk continuous_const)
  have cont : Continuous fun q : (σ × Fin R.n → ℝ≥0) × (σ × Fin R.n → ℝ≥0) =>
      W.convexMeasureDef_398 𝔭 (W.K Z q.1) p + W.convexMeasureDef_398 𝔭 (W.K Z q.2) p - W.convexMeasureDef_398 𝔭 (W.K Z (q.1 + q.2)) p :=
    ((h_step_hyp_2546 _ (hK.comp continuous_fst)).add (h_step_hyp_2546 _ (hK.comp continuous_snd))).sub
      (h_step_hyp_2546 _ (hK.comp (continuous_fst.add continuous_snd)))
  have sub : T ×ˢ T ⊆
      {q | W.convexMeasureDef_398 𝔭 (W.K Z q.1) p + W.convexMeasureDef_398 𝔭 (W.K Z q.2) p - W.convexMeasureDef_398 𝔭 (W.K Z (q.1 + q.2)) p ≤ 0} :=
    fun q hq => by
      have := h q.1 hq.1 q.2 hq.2 p
      rw [← W.convex_measure_eq_lem_4970 IsConvexMeasureExistsPred82] at this
      exact sub_nonpos.2 this
  have mem := (isClosed_le cont continuous_const).closure_subset_iff.2 sub ((hT.prod hT) (a, b))
  have := sub_nonpos.1 mem
  rwa [W.convex_measure_eq_lem_4970 IsConvexMeasureExistsPred82] at this

theorem convex_measure_prop_lem_124 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z) (h : ∀ a b, W.IsConvexMeasureLePred108 𝔭 (W.K Z a) (W.K Z b)) :
    W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.convex_measure_le_lem_2294 h_step_hyp_14842 _ _)
  have bound : ∀ ς : ℝ≥0, 0 < ς → W.diff_deriv_eq_lem 𝔭 (W.K Z b) (W.K Z a) ≤ ς * (norm_integral_eq_of_measurable_lem (W.K Z b) ^ 2 / 2) :=
    fun ς h_le_hyp_12106 =>
    W.convex_measure_le_lem_724 h_step_hyp_14842 h_le_hyp_12106 (by rw [← W.convex_measure_eq_lem_2714 IsConvexMeasureExistsPred82]; exact h a (ς • b))
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (norm_integral_eq_of_measurable_lem (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
    refine ((by fun_prop : Continuous fun ς : ℝ≥0 => (ς : ℝ) * (norm_integral_eq_of_measurable_lem (W.K Z b) ^ 2 / 2)).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ς h_le_hyp_12106 => bound ς h_le_hyp_12106)

theorem convex_measure_prop_lem_80 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {g : ProjectiveVarieties} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z))) : W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg a, ← hg b, W.convex_measure_eq_zero_lem_318 h_step_hyp_14842]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

private theorem convex_measure_eq_lem_7046 (IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z) (e : τ ≃ σ) (c : τ × Fin R.n → ℝ≥0) :
    W.K (Z ∘ e) c = W.K Z fun p => c (e.symm p.1, p.2) := by
  rw [← W.convex_measure_exists_lem_250 IsConvexMeasureExistsPred82 e]
  exact congrArg (W.K (Z ∘ e)) (funext fun p => by simp)

theorem convex_measure_prop_lem_484 (IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z) (e : τ ≃ σ) (h : W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z))) :
    W.CoreArithmeticNs130 𝔭 (Set.range (W.K (Z ∘ e))) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [W.convex_measure_eq_lem_7046 IsConvexMeasureExistsPred82, W.convex_measure_eq_lem_7046 IsConvexMeasureExistsPred82]
  exact h _ ⟨_, rfl⟩ _ ⟨_, rfl⟩

theorem convex_measure_prop_lem_1806 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (hZ' : R.ConvexMeasureNs52 Z' z)
    (h : W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z))) : W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.core_arithmetic_eq_lem_90 IsConvexMeasureExistsPred82.1 hZ'.1 (IsConvexMeasureExistsPred82.convex_measure_eq_lem_3530 hZ')
  exact W.convex_measure_prop_lem_80 h_step_hyp_14842 (fun a => hg (fun δ _ v => v δ) (fun δ => ⟨z δ, IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 δ⟩) a) h

theorem convex_measure_prop_of_exp_lem_20 {Z : Fin 2 → convexMeasureDef_416} {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : ConvexMeasureNs1988 R ![Z 0 + Z 1, Z 0] := by
  have h₁ : R.ConvexMeasureNs40 (Z 0 + (1 : convexMeasureDef_58) • Z 1) (z 0) :=
    IsConvexMeasureExistsPred82.convex_measure_prop_of_exp_abs_lem_8 (by decide) (hz.mono fun i hi => by simpa using hi)
  have f₁ := (ConvexMeasureNs1988.convex_measure_eq_lem_6540 IsConvexMeasureExistsPred82).wittSubspaceDef_454 (α := 0) (γ := 1) (by decide) (β := 1) (χ := 1) (R.abs_eq_lem_138 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by convert h₁ using 1; funext i ω; simp⟩
  have f₂ := f₁.wittSubspaceDef_454 (α := 1) (γ := 0) (by decide) (β := -1) (χ := 1) (R.abs_eq_lem_138 (-1))
    (.of_forall fun _ => by simp) ⟨z 0, by
      convert IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 0 using 1
      funext i ω
      simp [Function.update]⟩
  convert f₂ using 1
  funext k
  fin_cases k <;> funext i ω <;> simp [Function.update]

theorem convex_measure_prop_of_exp_lem_18 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {Z Z' : Fin 2 → convexMeasureDef_416} {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (hZ' : R.ConvexMeasureNs52 Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.CoreArithmeticNs130 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.CoreArithmeticNs130 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.core_arithmetic_eq_lem_90 IsConvexMeasureExistsPred82.1 hZ'.1 (IsConvexMeasureExistsPred82.convex_measure_eq_lem_3530 hZ')
  let f : Fin 2 → ℕ → (Fin 2 → ℤ) → ℤ := fun δ _ v => ![v 0 + v 1, v 0] δ
  have e : ∀ Y : Fin 2 → convexMeasureDef_416, (fun δ i ω => f δ i fun β => Y β i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext δ i ω
    fin_cases δ <;> rfl
  have hf : ∀ δ, ∃ y, R.ConvexMeasureNs40 (fun i ω => f δ i fun β => Z β i ω) y := fun δ => by
    have := (convex_measure_prop_of_exp_lem_20 IsConvexMeasureExistsPred82 hz).1 δ
    rw [← e Z] at this
    exact this
  refine W.convex_measure_prop_lem_80 h_step_hyp_14842 (g := g) (fun a => ?_) h
  have := hg f hf a
  rwa [e Z, e Z'] at this

section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : convexMeasureDef_58}

def IsConvexMeasureExistsPred62 (𝔭 : CoreArithmeticNs226) (u : convexMeasureDef_58) (Z : σ → convexMeasureDef_416) (α γ : σ) : Prop :=
  ∀ a, IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)

theorem ConvexMeasureNs1988.convex_measure_prop_lem_22 (IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z) (coeff_ne_zero_of_val_lem : α ≠ γ) (hs : ∃ y, R.ConvexMeasureNs40 (Z α + u • Z γ) y) :
    ConvexMeasureNs1988 R (Function.update Z α (Z α + u • Z γ)) := by
  have e : (1 : convexMeasureDef_58) • Z α + u • Z γ = Z α + u • Z γ := by
    funext i ω
    simp
  have := IsConvexMeasureExistsPred82.wittSubspaceDef_454 coeff_ne_zero_of_val_lem (β := 1) (χ := u) (R.abs_eq_lem_138 1) (.of_forall fun _ => one_ne_zero)
    (by rw [e]; exact hs)
  rwa [e] at this

omit [DecidableEq σ] in
theorem abs_exists_lem_384 (IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z) (hZ' : ConvexMeasureNs1988 R Z') (a) : norm_integral_eq_of_measurable_lem (W.K Z' a) = norm_integral_eq_of_measurable_lem (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, W.convex_measure_prop_of_sum_lem_8 IsConvexMeasureExistsPred82, W.convex_measure_prop_of_sum_lem_8 hZ']

theorem convex_measure_prop_of_abs_lem_26 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z) (coeff_ne_zero_of_val_lem : α ≠ γ) (hs : ∃ y, R.ConvexMeasureNs40 (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | IsConvexMeasureLePred8 (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.IsConvexMeasureExistsPred62 𝔭 u Z α γ := by
  intro a ha
  have hν : Continuous (W.ν 𝔭) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using W.prop_fld_1490 𝔭 x y h_step_hyp_14842).continuous
  have closed :=
    isClosed_eq (hν.comp (W.cont_eq_lem_22 (IsConvexMeasureExistsPred82.convex_measure_prop_lem_22 coeff_ne_zero_of_val_lem hs))) (hν.comp (W.cont_eq_lem_22 IsConvexMeasureExistsPred82))
  exact closed.closure_subset_iff.2 (fun b hb => h b hb) (hT ha)

theorem convex_measure_prop_lem_950 (IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z) (e : τ ≃ σ) {α γ : τ} (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hs : ∃ y, R.ConvexMeasureNs40 (Z (e α) + u • Z (e γ)) y) (h : W.IsConvexMeasureExistsPred62 𝔭 u Z (e α) (e γ)) :
    W.IsConvexMeasureExistsPred62 𝔭 u (Z ∘ e) α γ := by
  intro a ha
  have hne' : e α ≠ e γ := e.injective.ne coeff_ne_zero_of_val_lem
  have comp : Function.update (Z ∘ e) α ((Z ∘ e) α + u • (Z ∘ e) γ) =
      Function.update Z (e α) (Z (e α) + u • Z (e γ)) ∘ e := by
    funext t
    by_cases ht : t = α
    · subst ht
      simp
    · simp [Function.update_of_ne ht, Function.update_of_ne (e.injective.ne ht)]
  rw [comp, W.convex_measure_eq_lem_7046 (IsConvexMeasureExistsPred82.convex_measure_prop_lem_22 hne' hs), W.convex_measure_eq_lem_7046 IsConvexMeasureExistsPred82]
  exact h _ (by simpa using ha)

theorem convex_measure_prop_lem_1030 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (hZ' : R.ConvexMeasureNs52 Z' z) (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hs : ∃ y, R.ConvexMeasureNs40 (Z α + u • Z γ) y) (h : W.IsConvexMeasureExistsPred62 𝔭 u Z α γ) : W.IsConvexMeasureExistsPred62 𝔭 u Z' α γ := by
  intro a ha
  obtain ⟨g, hg⟩ := W.core_arithmetic_eq_lem_90 IsConvexMeasureExistsPred82.1 hZ'.1 (IsConvexMeasureExistsPred82.convex_measure_eq_lem_3530 hZ')
  let f : σ → ℕ → (σ → ℤ) → ℤ := fun δ i v => if δ = α then v α + u i * v γ else v δ
  have e : ∀ Y : σ → convexMeasureDef_416, (fun δ i ω => f δ i fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) :=
    fun Y => by
      funext δ i ω
      by_cases hδ : δ = α
      · subst hδ
        simp [f]
      · simp [f, hδ]
  have hf : ∀ δ, ∃ y, R.ConvexMeasureNs40 (fun i ω => f δ i fun β => Z β i ω) y := fun δ => by
    have := ((ConvexMeasureNs1988.convex_measure_eq_lem_6540 IsConvexMeasureExistsPred82).convex_measure_prop_lem_22 coeff_ne_zero_of_val_lem hs).1 δ
    rw [← e Z] at this
    exact this
  have h₁ : g • W.K (Function.update Z α (Z α + u • Z γ)) a =
      W.K (Function.update Z' α (Z' α + u • Z' γ)) a := by
    have := hg f hf a
    rwa [e Z, e Z'] at this
  have h₀ : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨z δ, IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 δ⟩) a
  rw [← h₁, ← h₀, W.prop_fld_1510 𝔭 g _ h_step_hyp_14842, W.prop_fld_1510 𝔭 g _ h_step_hyp_14842, h a ha]
end Step

theorem convex_measure_le_lem_1094 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {z₀ IsSchemesCurvesNeZeroPred10 x₀ xs c : W.X} {e : ℝ} (hn : norm_integral_eq_of_measurable_lem IsSchemesCurvesNeZeroPred10 = norm_integral_eq_of_measurable_lem z₀) (hx : norm_integral_eq_of_measurable_lem x₀ ≤ norm_integral_eq_of_measurable_lem z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs IsSchemesCurvesNeZeroPred10 ≤ e) (hc : dist z₀ c ≤ e) (core_arithmetic_mem_lem_832 : norm_integral_eq_of_measurable_lem c ≤ norm_integral_eq_of_measurable_lem z₀)
    (h : norm_integral_eq_of_measurable_lem x₀ ^ 2 - dist c x₀ * norm_integral_eq_of_measurable_lem x₀ ≤ W.convexMeasureDef_398 𝔭 xs (W.ν 𝔭 c)) :
    norm_integral_eq_of_measurable_lem z₀ ^ 2 - 6 * e * norm_integral_eq_of_measurable_lem z₀ ≤ W.convexMeasureDef_398 𝔭 IsSchemesCurvesNeZeroPred10 (W.ν 𝔭 z₀) := by
  set N := norm_integral_eq_of_measurable_lem z₀ with hN
  have e0 : 0 ≤ e := dist_nonneg.trans h₀
  have MatrixLinearNs996 : 0 ≤ N := dist_nonneg
  have t0 : 0 ≤ norm_integral_eq_of_measurable_lem x₀ := dist_nonneg
  have h_step_hyp_4336 : dist (W.ν 𝔭 z₀) (W.ν 𝔭 0) = N := W.prop_fld_1890 𝔭 z₀ h_step_hyp_14842
  have low : -(N * N) ≤ W.convexMeasureDef_398 𝔭 IsSchemesCurvesNeZeroPred10 (W.ν 𝔭 z₀) := by
    have := W.convex_measure_le_lem_464 h_step_hyp_14842 IsSchemesCurvesNeZeroPred10 (W.ν 𝔭 0) (W.ν 𝔭 z₀)
    rw [W.core_arithmetic_eq_zero_lem_512 𝔭 IsSchemesCurvesNeZeroPred10 h_step_hyp_14842, dist_comm (W.ν 𝔭 0), h_step_hyp_4336, hn] at this
    linarith
  have l₁ := W.convex_measure_le_lem_2522 h_step_hyp_14842 xs IsSchemesCurvesNeZeroPred10 (W.ν 𝔭 z₀)
  rw [h_step_hyp_4336] at l₁
  have l₂ := W.convex_measure_le_lem_464 h_step_hyp_14842 xs (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  have h_step_hyp_32342 : dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ e := (W.prop_fld_1490 𝔭 c z₀ h_step_hyp_14842).trans (by rw [dist_comm]; exact hc)
  have t₁ : norm_integral_eq_of_measurable_lem xs ≤ dist xs IsSchemesCurvesNeZeroPred10 + norm_integral_eq_of_measurable_lem IsSchemesCurvesNeZeroPred10 := dist_triangle xs IsSchemesCurvesNeZeroPred10 0
  have t₂ : N ≤ dist z₀ x₀ + norm_integral_eq_of_measurable_lem x₀ := dist_triangle z₀ x₀ 0
  have t₃ : dist c x₀ ≤ dist c z₀ + dist z₀ x₀ := dist_triangle c z₀ x₀
  have h₀' : dist z₀ x₀ ≤ e := by rw [dist_comm]; exact h₀
  have hc' : dist c z₀ ≤ e := by rw [dist_comm]; exact hc
  have p₁ : norm_integral_eq_of_measurable_lem xs * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ (N + e) * e :=
    mul_le_mul (by linarith) h_step_hyp_32342 dist_nonneg (by linarith)
  have p₂ : dist xs IsSchemesCurvesNeZeroPred10 * N ≤ e * N := mul_le_mul_of_nonneg_right hs MatrixLinearNs996
  have p₃ : dist c x₀ * norm_integral_eq_of_measurable_lem x₀ ≤ 2 * e * norm_integral_eq_of_measurable_lem x₀ := mul_le_mul_of_nonneg_right (by linarith) t0
  rcases le_total e N with hle | hle
  · have a₁ : 0 ≤ (norm_integral_eq_of_measurable_lem x₀ - (N - e)) * (N - e) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (N - norm_integral_eq_of_measurable_lem x₀), sq_nonneg e]
  · nlinarith [mul_le_mul_of_nonneg_right hle MatrixLinearNs996]

end ConvexMeasureNs1562
end PlacedTensorLiouville.Heights
