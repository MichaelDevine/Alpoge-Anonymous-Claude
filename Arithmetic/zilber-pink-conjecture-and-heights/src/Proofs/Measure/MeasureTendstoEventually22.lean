module
public import Proofs.Measure.MeasureEventuallyFilterEq5
public import Proofs.Measure.MeasureTendstoEventuallyLe13

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

theorem AuxNs6363.AuxNs212.of_eventually_filter_lem_47 {R : AuxNs6363} {σ : Type} [Fintype σ] {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) {α γ : σ}
    (aux_sym_8036 : α ≠ γ) {u : auxDef_283}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.AuxNs131 (Z α + u • Z γ) (z α) := by
  classical
  have small : R.AuxNs1162 (fun i ω => u i * Z γ i ω) fun i => 1 * Real.exp (z α i) / R.J i := by
    refine (h.aux_sym_10048 γ).aux_sym_277.mono' (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
    filter_upwards [hu, AuxNs6363.tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi aux_sym_5952
    refine MeasureTheory.measureReal_mono fun ω (hω : _ < _) => ?_
    rw [one_mul, Int.cast_mul, abs_mul, div_lt_iff₀ aux_sym_5952] at hω
    have key : R.J i * |(u i : ℝ)| * Real.exp (z γ i) < R.J i * |(u i : ℝ)| * |(Z γ i ω : ℝ)| := by linarith
    exact lt_of_mul_lt_mul_left key (by positivity)
  obtain ⟨aux_sym_662, -⟩ := AuxNs6363.of_exp_lem_6 h α (fun i x => u i * x γ)
    (fun i _ _ hxy => congrArg (u i * ·) (hxy γ aux_sym_8036.symm)) ⟨1, small⟩
  have hs := aux_sym_662.aux_sym_10048 α
  rw [Function.update_self] at hs
  exact hs

namespace AuxStruct239
variable {R : AuxNs6363} (W : AuxStruct239 R) {𝔭 : aux_sym_360} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → auxDef_6683}

def auxDef_10938 (𝔭 : aux_sym_360) (x z : W.X) : Prop := ∀ p, W.aux_sym_5047 𝔭 x p + W.aux_sym_5047 𝔭 z p ≤ W.aux_sym_5047 𝔭 (x ⊞ z) p

theorem le_of_nnreal_lem_31 (h_step_13091 : 𝔭.AuxNs149 R) {x z : W.X} {ς : ℝ≥0} (h_step_43546 : 0 < ς) (h : W.auxDef_10938 𝔭 x (ς • z)) :
    W.aux_decl_368 𝔭 z x ≤ ς * (aux_sym_2804 z ^ 2 / 2) := by
  have hs := h (W.ν 𝔭 x)
  rw [W.aux_sym_1544 𝔭 ς z _ h_step_13091] at hs
  have hx : W.aux_sym_5047 𝔭 x (W.ν 𝔭 x) = aux_sym_2804 x ^ 2 := by simpa using W.eq_of_nnreal_lem_191 h_step_13091 1 x
  have up := W.dist_le_lem_37 h_step_13091 (x ⊞ ς • z) (W.ν 𝔭 x) (W.ν 𝔭 0)
  rw [W.aux_sym_5405 𝔭 _ h_step_13091, sub_zero, W.dist_fld_11 𝔭 x h_step_13091] at up
  have sq : aux_sym_2804 (x ⊞ ς • z) ^ 2 = aux_sym_2804 x ^ 2 + ς ^ 2 * aux_sym_2804 z ^ 2 + 2 * (ς * aux_sym_6129 x z) := by
    rw [AuxNs4291.aux_sym_9005, AuxNs4291.fld_2006, ← AuxNs4291.aux_sym_9005, ← AuxNs4291.aux_sym_9005, AuxNs4291.aux_eq_lem_14871, AuxNs4291.eq_of_nnreal_lem_418,
      mul_pow]
  have am : aux_sym_2804 (x ⊞ ς • z) * aux_sym_2804 x ≤ aux_sym_2804 x ^ 2 + ς * aux_sym_6129 x z + ς ^ 2 * aux_sym_2804 z ^ 2 / 2 := by
    nlinarith [sq_nonneg (aux_sym_2804 (x ⊞ ς • z) - aux_sym_2804 x)]
  have split : W.aux_sym_5047 𝔭 z (W.ν 𝔭 x) = W.aux_decl_368 𝔭 z x + aux_sym_6129 x z := by
    rw [aux_decl_368]
    ring
  rw [hx, split] at hs
  have key : (ς : ℝ) * W.aux_decl_368 𝔭 z x ≤ ς * (ς * (aux_sym_2804 z ^ 2 / 2)) := by nlinarith
  exact le_of_mul_le_mul_left key (NNReal.coe_pos.2 h_step_43546)

theorem of_nnreal_lem_158 (h_step_13091 : 𝔭.AuxNs149 R) (aux_sym_5944 : AuxStruct302 R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.auxDef_10938 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.auxDef_10938 𝔭 (W.K Z a) (W.K Z b) := by
  intro p
  have hb := W.continuous_lem_39 h_step_13091
  have hK := W.continuous_lem_10 aux_sym_5944
  have h_step_2191 : ∀ f : (σ × Fin R.n → ℝ≥0) × (σ × Fin R.n → ℝ≥0) → W.X, Continuous f →
      Continuous fun q => W.aux_sym_5047 𝔭 (f q) p := fun f hf => hb.comp (hf.prodMk continuous_const)
  have cont : Continuous fun q : (σ × Fin R.n → ℝ≥0) × (σ × Fin R.n → ℝ≥0) =>
      W.aux_sym_5047 𝔭 (W.K Z q.1) p + W.aux_sym_5047 𝔭 (W.K Z q.2) p - W.aux_sym_5047 𝔭 (W.K Z (q.1 + q.2)) p :=
    ((h_step_2191 _ (hK.comp continuous_fst)).add (h_step_2191 _ (hK.comp continuous_snd))).sub
      (h_step_2191 _ (hK.comp (continuous_fst.add continuous_snd)))
  have sub : T ×ˢ T ⊆
      {q | W.aux_sym_5047 𝔭 (W.K Z q.1) p + W.aux_sym_5047 𝔭 (W.K Z q.2) p - W.aux_sym_5047 𝔭 (W.K Z (q.1 + q.2)) p ≤ 0} :=
    fun q hq => by
      have := h q.1 hq.1 q.2 hq.2 p
      rw [← W.aux_eq_lem_10984 aux_sym_5944] at this
      exact sub_nonpos.2 this
  have mem := (isClosed_le cont continuous_const).closure_subset_iff.2 sub ((hT.prod hT) (a, b))
  have := sub_nonpos.1 mem
  rwa [W.aux_eq_lem_10984 aux_sym_5944] at this

theorem aux_lem_2496 (h_step_13091 : 𝔭.AuxNs149 R) (aux_sym_5944 : AuxStruct302 R Z) (h : ∀ a b, W.auxDef_10938 𝔭 (W.K Z a) (W.K Z b)) :
    W.AuxNs259 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.aux_le_lem_5689 h_step_13091 _ _)
  have bound : ∀ ς : ℝ≥0, 0 < ς → W.aux_decl_368 𝔭 (W.K Z b) (W.K Z a) ≤ ς * (aux_sym_2804 (W.K Z b) ^ 2 / 2) :=
    fun ς h_step_43546 =>
    W.le_of_nnreal_lem_31 h_step_13091 h_step_43546 (by rw [← W.eq_of_nnreal_lem_186 aux_sym_5944]; exact h a (ς • b))
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (aux_sym_2804 (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
    refine ((by fun_prop : Continuous fun ς : ℝ≥0 => (ς : ℝ) * (aux_sym_2804 (W.K Z b) ^ 2 / 2)).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ς h_step_43546 => bound ς h_step_43546)

theorem aux_lem_1653 (h_step_13091 : 𝔭.AuxNs149 R) {g : aux_sym_7646} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.AuxNs259 𝔭 (Set.range (W.K Z))) : W.AuxNs259 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg a, ← hg b, W.aux_eq_lem_4545 h_step_13091]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

private theorem eq_of_nnreal_lem_498 (aux_sym_5944 : AuxStruct302 R Z) (e : τ ≃ σ) (c : τ × Fin R.n → ℝ≥0) :
    W.K (Z ∘ e) c = W.K Z fun p => c (e.symm p.1, p.2) := by
  rw [← W.aux_eq_lem_7845 aux_sym_5944 e]
  exact congrArg (W.K (Z ∘ e)) (funext fun p => by simp)

theorem aux_lem_9325 (aux_sym_5944 : AuxStruct302 R Z) (e : τ ≃ σ) (h : W.AuxNs259 𝔭 (Set.range (W.K Z))) :
    W.AuxNs259 𝔭 (Set.range (W.K (Z ∘ e))) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [W.eq_of_nnreal_lem_498 aux_sym_5944, W.eq_of_nnreal_lem_498 aux_sym_5944]
  exact h _ ⟨_, rfl⟩ _ ⟨_, rfl⟩

theorem aux_lem_33298 (h_step_13091 : 𝔭.AuxNs149 R) {z} (aux_sym_5944 : R.AuxNs212 Z z) (hZ' : R.AuxNs212 Z' z)
    (h : W.AuxNs259 𝔭 (Set.range (W.K Z))) : W.AuxNs259 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.aux_decl_130 aux_sym_5944.1 hZ'.1 (aux_sym_5944.aux_lem_15678 hZ')
  exact W.aux_lem_1653 h_step_13091 (fun a => hg (fun δ _ v => v δ) (fun δ => ⟨z δ, aux_sym_5944.aux_sym_10048 δ⟩) a) h

theorem of_eventually_filter_lem_37 {Z : Fin 2 → auxDef_6683} {z} (aux_sym_5944 : R.AuxNs212 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : AuxStruct302 R ![Z 0 + Z 1, Z 0] := by
  have h₁ : R.AuxNs131 (Z 0 + (1 : auxDef_283) • Z 1) (z 0) :=
    aux_sym_5944.of_eventually_filter_lem_47 (by decide) (hz.mono fun i hi => by simpa using hi)
  have f₁ := (AuxStruct302.aux_lem_28384 aux_sym_5944).aux_sym_4519 (α := 0) (γ := 1) (by decide) (β := 1) (χ := 1) (R.aux_lem_2524 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by convert h₁ using 1; funext i ω; simp⟩
  have f₂ := f₁.aux_sym_4519 (α := 1) (γ := 0) (by decide) (β := -1) (χ := 1) (R.aux_lem_2524 (-1))
    (.of_forall fun _ => by simp) ⟨z 0, by
      convert aux_sym_5944.aux_sym_10048 0 using 1
      funext i ω
      simp [Function.update]⟩
  convert f₂ using 1
  funext k
  fin_cases k <;> funext i ω <;> simp [Function.update]

theorem of_eventually_filter_lem_32 (h_step_13091 : 𝔭.AuxNs149 R) {Z Z' : Fin 2 → auxDef_6683} {z} (aux_sym_5944 : R.AuxNs212 Z z) (hZ' : R.AuxNs212 Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.AuxNs259 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.AuxNs259 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.aux_decl_130 aux_sym_5944.1 hZ'.1 (aux_sym_5944.aux_lem_15678 hZ')
  let f : Fin 2 → ℕ → (Fin 2 → ℤ) → ℤ := fun δ _ v => ![v 0 + v 1, v 0] δ
  have e : ∀ Y : Fin 2 → auxDef_6683, (fun δ i ω => f δ i fun β => Y β i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext δ i ω
    fin_cases δ <;> rfl
  have hf : ∀ δ, ∃ y, R.AuxNs131 (fun i ω => f δ i fun β => Z β i ω) y := fun δ => by
    have := (of_eventually_filter_lem_37 aux_sym_5944 hz).1 δ
    rw [← e Z] at this
    exact this
  refine W.aux_lem_1653 h_step_13091 (g := g) (fun a => ?_) h
  have := hg f hf a
  rwa [e Z, e Z'] at this

section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : auxDef_283}

def auxDef_6066 (𝔭 : aux_sym_360) (u : auxDef_283) (Z : σ → auxDef_6683) (α γ : σ) : Prop :=
  ∀ a, aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)

theorem AuxStruct302.aux_lem_487 (aux_sym_5944 : AuxStruct302 R Z) (aux_sym_8036 : α ≠ γ) (hs : ∃ y, R.AuxNs131 (Z α + u • Z γ) y) :
    AuxStruct302 R (Function.update Z α (Z α + u • Z γ)) := by
  have e : (1 : auxDef_283) • Z α + u • Z γ = Z α + u • Z γ := by
    funext i ω
    simp
  have := aux_sym_5944.aux_sym_4519 aux_sym_8036 (β := 1) (χ := u) (R.aux_lem_2524 1) (.of_forall fun _ => one_ne_zero)
    (by rw [e]; exact hs)
  rwa [e] at this

omit [DecidableEq σ] in
theorem aux_eq_lem_11502 (aux_sym_5944 : AuxStruct302 R Z) (hZ' : AuxStruct302 R Z') (a) : aux_sym_2804 (W.K Z' a) = aux_sym_2804 (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, AuxNs4291.aux_sym_9005, AuxNs4291.aux_sym_9005, W.sum_lem_44 aux_sym_5944, W.sum_lem_44 hZ']

theorem of_nnreal_lem_460 (h_step_13091 : 𝔭.AuxNs149 R) (aux_sym_5944 : AuxStruct302 R Z) (aux_sym_8036 : α ≠ γ) (hs : ∃ y, R.AuxNs131 (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | aux_sym_437 (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.auxDef_6066 𝔭 u Z α γ := by
  intro a ha
  have hν : Continuous (W.ν 𝔭) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using W.dist_fld_9 𝔭 x y h_step_13091).continuous
  have closed :=
    isClosed_eq (hν.comp (W.continuous_lem_10 (aux_sym_5944.aux_lem_487 aux_sym_8036 hs))) (hν.comp (W.continuous_lem_10 aux_sym_5944))
  exact closed.closure_subset_iff.2 (fun b hb => h b hb) (hT ha)

theorem aux_lem_18268 (aux_sym_5944 : AuxStruct302 R Z) (e : τ ≃ σ) {α γ : τ} (aux_sym_8036 : α ≠ γ)
    (hs : ∃ y, R.AuxNs131 (Z (e α) + u • Z (e γ)) y) (h : W.auxDef_6066 𝔭 u Z (e α) (e γ)) :
    W.auxDef_6066 𝔭 u (Z ∘ e) α γ := by
  intro a ha
  have hne' : e α ≠ e γ := e.injective.ne aux_sym_8036
  have comp : Function.update (Z ∘ e) α ((Z ∘ e) α + u • (Z ∘ e) γ) =
      Function.update Z (e α) (Z (e α) + u • Z (e γ)) ∘ e := by
    funext t
    by_cases ht : t = α
    · subst ht
      simp
    · simp [Function.update_of_ne ht, Function.update_of_ne (e.injective.ne ht)]
  rw [comp, W.eq_of_nnreal_lem_498 (aux_sym_5944.aux_lem_487 hne' hs), W.eq_of_nnreal_lem_498 aux_sym_5944]
  exact h _ (by simpa using ha)

theorem aux_lem_19772 (h_step_13091 : 𝔭.AuxNs149 R) {z} (aux_sym_5944 : R.AuxNs212 Z z) (hZ' : R.AuxNs212 Z' z) (aux_sym_8036 : α ≠ γ)
    (hs : ∃ y, R.AuxNs131 (Z α + u • Z γ) y) (h : W.auxDef_6066 𝔭 u Z α γ) : W.auxDef_6066 𝔭 u Z' α γ := by
  intro a ha
  obtain ⟨g, hg⟩ := W.aux_decl_130 aux_sym_5944.1 hZ'.1 (aux_sym_5944.aux_lem_15678 hZ')
  let f : σ → ℕ → (σ → ℤ) → ℤ := fun δ i v => if δ = α then v α + u i * v γ else v δ
  have e : ∀ Y : σ → auxDef_6683, (fun δ i ω => f δ i fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) :=
    fun Y => by
      funext δ i ω
      by_cases hδ : δ = α
      · subst hδ
        simp [f]
      · simp [f, hδ]
  have hf : ∀ δ, ∃ y, R.AuxNs131 (fun i ω => f δ i fun β => Z β i ω) y := fun δ => by
    have := ((AuxStruct302.aux_lem_28384 aux_sym_5944).aux_lem_487 aux_sym_8036 hs).1 δ
    rw [← e Z] at this
    exact this
  have h₁ : g • W.K (Function.update Z α (Z α + u • Z γ)) a =
      W.K (Function.update Z' α (Z' α + u • Z' γ)) a := by
    have := hg f hf a
    rwa [e Z, e Z'] at this
  have h₀ : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨z δ, aux_sym_5944.aux_sym_10048 δ⟩) a
  rw [← h₁, ← h₀, W.fld_1903 𝔭 g _ h_step_13091, W.fld_1903 𝔭 g _ h_step_13091, h a ha]
end Step

theorem le_of_dist_lem_13 (h_step_13091 : 𝔭.AuxNs149 R) {z₀ aux_sym_9445 x₀ xs c : W.X} {e : ℝ} (hn : aux_sym_2804 aux_sym_9445 = aux_sym_2804 z₀) (hx : aux_sym_2804 x₀ ≤ aux_sym_2804 z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs aux_sym_9445 ≤ e) (hc : dist z₀ c ≤ e) (aux_sym_7077 : aux_sym_2804 c ≤ aux_sym_2804 z₀)
    (h : aux_sym_2804 x₀ ^ 2 - dist c x₀ * aux_sym_2804 x₀ ≤ W.aux_sym_5047 𝔭 xs (W.ν 𝔭 c)) :
    aux_sym_2804 z₀ ^ 2 - 6 * e * aux_sym_2804 z₀ ≤ W.aux_sym_5047 𝔭 aux_sym_9445 (W.ν 𝔭 z₀) := by
  set N := aux_sym_2804 z₀ with hN
  have e0 : 0 ≤ e := dist_nonneg.trans h₀
  have aux_sym_3759 : 0 ≤ N := dist_nonneg
  have t0 : 0 ≤ aux_sym_2804 x₀ := dist_nonneg
  have h_step_3811 : dist (W.ν 𝔭 z₀) (W.ν 𝔭 0) = N := W.dist_fld_11 𝔭 z₀ h_step_13091
  have low : -(N * N) ≤ W.aux_sym_5047 𝔭 aux_sym_9445 (W.ν 𝔭 z₀) := by
    have := W.dist_le_lem_37 h_step_13091 aux_sym_9445 (W.ν 𝔭 0) (W.ν 𝔭 z₀)
    rw [W.aux_sym_5405 𝔭 aux_sym_9445 h_step_13091, dist_comm (W.ν 𝔭 0), h_step_3811, hn] at this
    linarith
  have l₁ := W.dist_le_lem_236 h_step_13091 xs aux_sym_9445 (W.ν 𝔭 z₀)
  rw [h_step_3811] at l₁
  have l₂ := W.dist_le_lem_37 h_step_13091 xs (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  have h_step_28509 : dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ e := (W.dist_fld_9 𝔭 c z₀ h_step_13091).trans (by rw [dist_comm]; exact hc)
  have t₁ : aux_sym_2804 xs ≤ dist xs aux_sym_9445 + aux_sym_2804 aux_sym_9445 := dist_triangle xs aux_sym_9445 0
  have t₂ : N ≤ dist z₀ x₀ + aux_sym_2804 x₀ := dist_triangle z₀ x₀ 0
  have t₃ : dist c x₀ ≤ dist c z₀ + dist z₀ x₀ := dist_triangle c z₀ x₀
  have h₀' : dist z₀ x₀ ≤ e := by rw [dist_comm]; exact h₀
  have hc' : dist c z₀ ≤ e := by rw [dist_comm]; exact hc
  have p₁ : aux_sym_2804 xs * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ (N + e) * e :=
    mul_le_mul (by linarith) h_step_28509 dist_nonneg (by linarith)
  have p₂ : dist xs aux_sym_9445 * N ≤ e * N := mul_le_mul_of_nonneg_right hs aux_sym_3759
  have p₃ : dist c x₀ * aux_sym_2804 x₀ ≤ 2 * e * aux_sym_2804 x₀ := mul_le_mul_of_nonneg_right (by linarith) t0
  rcases le_total e N with hle | hle
  · have a₁ : 0 ≤ (aux_sym_2804 x₀ - (N - e)) * (N - e) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (N - aux_sym_2804 x₀), sq_nonneg e]
  · nlinarith [mul_le_mul_of_nonneg_right hle aux_sym_3759]

end AuxStruct239
end aux_sym_4249.AuxNs1028
