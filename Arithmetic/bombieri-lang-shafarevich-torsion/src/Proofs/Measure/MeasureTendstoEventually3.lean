module

public import Proofs.Measure.MeasureEventuallyFilterEq2
public import Proofs.Measure.MeasureTendstoEventuallyLe4

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

theorem AuxNs6363.AuxNs212.of_eventually_filter_lem_47 {R : AuxNs6363} {σ : Type} [Fintype σ] {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) {α γ : σ}
    (aux_sym_8036 : α ≠ γ) {u : auxDef_283}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.AuxNs131 (Z α + u • Z γ) (z α) := by
  refine (AuxNs6363.of_exp_lem_12 (h.aux_sym_10048 α) (V := Z ∘ fun _ : Unit => γ) (fun _ => h.1 γ) (h.aux_lem_13556 α _ fun _ => aux_sym_8036.symm)
    (fun i v => u i * v ()) ⟨1, ?_⟩).1
  refine AuxNs6363.AuxNs803.mono' (h.aux_sym_10048 γ).aux_sym_277 (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
  filter_upwards [hu, AuxNs6363.tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi aux_sym_5952
  refine MeasureTheory.measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq, ← not_le] at hω ⊢
  refine fun small => hω ?_
  rw [Int.cast_mul, abs_mul, one_mul, le_div_iff₀' aux_sym_5952, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left small (by positivity)).trans hi

namespace AuxStruct239
variable {R : AuxNs6363} (W : AuxStruct239 R) {𝔭 : aux_sym_360} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → auxDef_6683}

def auxDef_10938 (𝔭 : aux_sym_360) (x z : W.X) : Prop := ∀ p, W.aux_sym_5047 𝔭 x p + W.aux_sym_5047 𝔭 z p ≤ W.aux_sym_5047 𝔭 (x ⊞ z) p

theorem le_of_nnreal_lem_31 (h_step_13091 : 𝔭.AuxNs149 R) {x z : W.X} {ς : ℝ≥0} (h_step_43546 : 0 < ς) (h : W.auxDef_10938 𝔭 x (ς • z)) :
    W.aux_decl_368 𝔭 z x ≤ ς * (aux_sym_2804 z ^ 2 / 2) := by
  have col := h (W.ν 𝔭 x)
  have self := W.eq_of_nnreal_lem_191 h_step_13091 1 x
  have aux_sym_10973 := W.dist_le_lem_37 h_step_13091 (x ⊞ ς • z) (W.ν 𝔭 x) (W.ν 𝔭 0)
  have norm := AuxNs4291.fld_2006 x (ς • z)
  rw [one_smul, NNReal.coe_one, one_mul] at self
  rw [W.aux_sym_5405 _ _ h_step_13091, W.dist_fld_11 _ _ h_step_13091] at aux_sym_10973
  rw [← AuxNs4291.aux_sym_9005, ← AuxNs4291.aux_sym_9005, ← AuxNs4291.aux_sym_9005, AuxNs4291.aux_eq_lem_14871, AuxNs4291.eq_of_nnreal_lem_418] at norm
  rw [W.aux_sym_1544 _ _ _ _ h_step_13091, self] at col
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h_step_43546)
  rw [aux_decl_368]
  nlinarith [sq_nonneg (aux_sym_2804 (x ⊞ ς • z) - aux_sym_2804 x)]

theorem of_nnreal_lem_158 (h_step_13091 : 𝔭.AuxNs149 R) (aux_sym_5944 : AuxStruct302 R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.auxDef_10938 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.auxDef_10938 𝔭 (W.K Z a) (W.K Z b) := fun p => by
  have aux_sym_5047 : Continuous fun x => W.aux_sym_5047 𝔭 x p := (W.continuous_lem_39 h_step_13091).comp (continuous_id.prodMk continuous_const)
  have fst := (W.continuous_lem_10 aux_sym_5944).comp (continuous_fst (Y := σ × Fin R.n → ℝ≥0))
  have snd := (W.continuous_lem_10 aux_sym_5944).comp (continuous_snd (X := σ × Fin R.n → ℝ≥0))
  exact closure_minimal (fun c hc => h c.1 hc.1 c.2 hc.2 p)
    (isClosed_le ((aux_sym_5047.comp fst).add (aux_sym_5047.comp snd)) (aux_sym_5047.comp (AuxNs4291.continuous_lem_69.comp (fst.prodMk snd))))
    (hT.prod hT (a, b))

theorem aux_lem_2496 (h_step_13091 : 𝔭.AuxNs149 R) (aux_sym_5944 : AuxStruct302 R Z) (h : ∀ a b, W.auxDef_10938 𝔭 (W.K Z a) (W.K Z b)) :
    W.AuxNs259 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.aux_le_lem_5689 h_step_13091 _ _)
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (aux_sym_2804 (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) :=
    ((NNReal.continuous_coe.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ς h_step_43546 => W.le_of_nnreal_lem_31 h_step_13091 h_step_43546 ?_)
  rw [← W.eq_of_nnreal_lem_186 aux_sym_5944]
  exact h _ _

theorem aux_lem_1653 (h_step_13091 : 𝔭.AuxNs149 R) {g : aux_sym_7646} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.AuxNs259 𝔭 (Set.range (W.K Z))) : W.AuxNs259 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg, ← hg, W.aux_eq_lem_4545 h_step_13091]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

theorem aux_lem_9325 (aux_sym_5944 : AuxStruct302 R Z) (e : τ ≃ σ) (h : W.AuxNs259 𝔭 (Set.range (W.K Z))) :
    W.AuxNs259 𝔭 (Set.range (W.K (Z ∘ e))) := by
  have sub : Set.range (W.K (Z ∘ e)) ⊆ Set.range (W.K Z) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨fun p => a (e.symm p.1, p.2), by simpa using (W.aux_eq_lem_7845 aux_sym_5944 e fun p => a (e.symm p.1, p.2)).symm⟩
  exact fun x hx z hz => h x (sub hx) z (sub hz)

theorem aux_lem_33298 (h_step_13091 : 𝔭.AuxNs149 R) {z} (aux_sym_5944 : R.AuxNs212 Z z) (hZ' : R.AuxNs212 Z' z)
    (h : W.AuxNs259 𝔭 (Set.range (W.K Z))) : W.AuxNs259 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.aux_decl_130 aux_sym_5944.1 hZ'.1 (aux_sym_5944.aux_lem_15678 hZ')
  exact W.aux_lem_1653 h_step_13091 (hg (fun α _ v => v α) fun α => ⟨_, aux_sym_5944.aux_sym_10048 α⟩) h

theorem of_eventually_filter_lem_37 {Z : Fin 2 → auxDef_6683} {z} (aux_sym_5944 : R.AuxNs212 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : AuxStruct302 R ![Z 0 + Z 1, Z 0] := by
  have size : R.AuxNs131 (Z 0 + (1 : auxDef_283) • Z 1) (z 0) := aux_sym_5944.of_eventually_filter_lem_47 zero_ne_one (by simpa using hz)
  have aux_sym_4519 := (AuxStruct302.aux_lem_28384 aux_sym_5944).aux_sym_4519 (α := 1) (γ := 0) one_ne_zero (β := 1) (χ := 1) (AuxNs6363.aux_lem_2524 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by rwa [add_comm, one_smul _ (Z 0)]⟩
  convert aux_sym_4519.comp (Equiv.swap 0 1).toEmbedding using 1
  funext α
  fin_cases α <;> simp [add_comm]

theorem of_eventually_filter_lem_32 (h_step_13091 : 𝔭.AuxNs149 R) {Z Z' : Fin 2 → auxDef_6683} {z} (aux_sym_5944 : R.AuxNs212 Z z) (hZ' : R.AuxNs212 Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.AuxNs259 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.AuxNs259 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.aux_decl_130 aux_sym_5944.1 hZ'.1 (aux_sym_5944.aux_lem_15678 hZ')
  have form : ∀ Y : Fin 2 → auxDef_6683, (fun γ i ω => ![fun _ v => v 0 + v 1, fun _ (v : Fin 2 → ℤ) => v 0] γ i
      fun α => Y α i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext γ
    fin_cases γ <;> rfl
  have move := hg ![fun _ v => v 0 + v 1, fun _ v => v 0] (by
    simpa only [fun γ => congrFun (form Z) γ] using (of_eventually_filter_lem_37 aux_sym_5944 hz).1)
  rw [form, form] at move
  exact W.aux_lem_1653 h_step_13091 move h

section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : auxDef_283}

def auxDef_6066 (𝔭 : aux_sym_360) (u : auxDef_283) (Z : σ → auxDef_6683) (α γ : σ) : Prop :=
  ∀ a, aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)

theorem AuxStruct302.aux_lem_487 (aux_sym_5944 : AuxStruct302 R Z) (aux_sym_8036 : α ≠ γ) (hs : ∃ y, R.AuxNs131 (Z α + u • Z γ) y) :
    AuxStruct302 R (Function.update Z α (Z α + u • Z γ)) := by
  simpa only [one_smul] using aux_sym_5944.aux_sym_4519 aux_sym_8036 (β := 1) (χ := u) (AuxNs6363.aux_lem_2524 1) (.of_forall fun _ => one_ne_zero)
    (by simpa only [one_smul] using hs)

omit [DecidableEq σ] in
theorem aux_eq_lem_11502 (aux_sym_5944 : AuxStruct302 R Z) (hZ' : AuxStruct302 R Z') (a) : aux_sym_2804 (W.K Z' a) = aux_sym_2804 (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, AuxNs4291.aux_sym_9005, AuxNs4291.aux_sym_9005, W.sum_lem_44 aux_sym_5944, W.sum_lem_44 hZ']

theorem of_nnreal_lem_460 (h_step_13091 : 𝔭.AuxNs149 R) (aux_sym_5944 : AuxStruct302 R Z) (aux_sym_8036 : α ≠ γ) (hs : ∃ y, R.AuxNs131 (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | aux_sym_437 (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.auxDef_6066 𝔭 u Z α γ := fun _ ha => by
  have ν : Continuous (W.ν 𝔭) := (LipschitzWith.mk_one fun x y => W.dist_fld_9 𝔭 x y h_step_13091).continuous
  exact closure_minimal h
    (isClosed_eq (ν.comp (W.continuous_lem_10 (aux_sym_5944.aux_lem_487 aux_sym_8036 hs))) (ν.comp (W.continuous_lem_10 aux_sym_5944))) (hT ha)

theorem aux_lem_18268 (aux_sym_5944 : AuxStruct302 R Z) (e : τ ≃ σ) {α γ : τ} (aux_sym_8036 : α ≠ γ)
    (hs : ∃ y, R.AuxNs131 (Z (e α) + u • Z (e γ)) y) (h : W.auxDef_6066 𝔭 u Z (e α) (e γ)) :
    W.auxDef_6066 𝔭 u (Z ∘ e) α γ := fun a ha => by
  have step := h (fun p => a (e.symm p.1, p.2)) (by simpa using ha)
  rw [← W.aux_eq_lem_7845 aux_sym_5944 e, ← W.aux_eq_lem_7845 (aux_sym_5944.aux_lem_487 (e.injective.ne aux_sym_8036) hs) e,
    Function.update_comp_eq_of_injective _ e.injective] at step
  simpa using step

theorem aux_lem_19772 (h_step_13091 : 𝔭.AuxNs149 R) {z} (aux_sym_5944 : R.AuxNs212 Z z) (hZ' : R.AuxNs212 Z' z) (aux_sym_8036 : α ≠ γ)
    (hs : ∃ y, R.AuxNs131 (Z α + u • Z γ) y) (h : W.auxDef_6066 𝔭 u Z α γ) : W.auxDef_6066 𝔭 u Z' α γ := fun a ha => by
  obtain ⟨g, hg⟩ := W.aux_decl_130 aux_sym_5944.1 hZ'.1 (aux_sym_5944.aux_lem_15678 hZ')
  have form : ∀ Y : σ → auxDef_6683, (fun δ i ω => (fun δ i (v : σ → ℤ) => if δ = α then v α + u i * v γ else v δ) δ i
      fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) := fun Y => by
    funext δ i ω
    by_cases hδ : δ = α <;> simp [hδ]
  have move := hg (fun δ i v => if δ = α then v α + u i * v γ else v δ) (by
    simpa only [← form Z] using ((AuxStruct302.aux_lem_28384 aux_sym_5944).aux_lem_487 aux_sym_8036 hs).1) a
  have aux_sym_1626 : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨_, aux_sym_5944.aux_sym_10048 δ⟩) a
  rw [form, form] at move
  rw [← move, ← aux_sym_1626, W.fld_1903 _ _ _ h_step_13091, W.fld_1903 _ _ _ h_step_13091, h a ha]
end Step

theorem le_of_dist_lem_13 (h_step_13091 : 𝔭.AuxNs149 R) {z₀ aux_sym_9445 x₀ xs c : W.X} {e : ℝ} (hn : aux_sym_2804 aux_sym_9445 = aux_sym_2804 z₀) (hx : aux_sym_2804 x₀ ≤ aux_sym_2804 z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs aux_sym_9445 ≤ e) (hc : dist z₀ c ≤ e) (aux_sym_7077 : aux_sym_2804 c ≤ aux_sym_2804 z₀)
    (h : aux_sym_2804 x₀ ^ 2 - dist c x₀ * aux_sym_2804 x₀ ≤ W.aux_sym_5047 𝔭 xs (W.ν 𝔭 c)) :
    aux_sym_2804 z₀ ^ 2 - 6 * e * aux_sym_2804 z₀ ≤ W.aux_sym_5047 𝔭 aux_sym_9445 (W.ν 𝔭 z₀) := by
  have he : 0 ≤ e := dist_nonneg.trans hc
  have hz : 0 ≤ aux_sym_2804 z₀ := dist_nonneg
  have low : aux_sym_2804 z₀ - e ≤ aux_sym_2804 x₀ := by
    linarith [dist_triangle_left z₀ 0 x₀]
  have aux_sym_3679 : dist c x₀ * aux_sym_2804 x₀ ≤ 2 * e * aux_sym_2804 z₀ :=
    mul_le_mul (by linarith [dist_triangle_left c x₀ z₀, dist_comm x₀ z₀]) hx dist_nonneg (by positivity)
  have h_step_19981 := W.dist_le_lem_236 h_step_13091 xs aux_sym_9445 (W.ν 𝔭 c)
  have point := W.dist_le_lem_37 h_step_13091 aux_sym_9445 (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  rw [W.dist_fld_11 _ _ h_step_13091] at h_step_19981
  rw [hn] at point
  have e₁ : dist xs aux_sym_9445 * aux_sym_2804 c ≤ e * aux_sym_2804 z₀ := mul_le_mul hs aux_sym_7077 dist_nonneg he
  have e₂ : aux_sym_2804 z₀ * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ aux_sym_2804 z₀ * e :=
    mul_le_mul_of_nonneg_left ((W.dist_fld_9 𝔭 c z₀ h_step_13091).trans ((dist_comm c z₀).trans_le hc)) hz
  nlinarith [sq_nonneg (aux_sym_2804 x₀ - aux_sym_2804 z₀), mul_le_mul_of_nonneg_left low hz]

end AuxStruct239
end aux_sym_4249.AuxNs1028
