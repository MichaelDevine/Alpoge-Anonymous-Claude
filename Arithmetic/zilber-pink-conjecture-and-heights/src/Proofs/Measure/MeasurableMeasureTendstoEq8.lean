module

public import Proofs.Measure.MeasureMatrixFilter24
public import Proofs.Topology.ZmodPrimeTendsto2
public import Proofs.Measure.MeasureEventuallyFilterLe59
import Proofs.Measure.MeasurableMeasureTendsto5
import Proofs.Measure.MeasurableMeasureCoprime2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs4096.MeasureTendstoNs3
open AuxNs1028 AuxNs1028.AuxNs6363

section Frames
variable {n : ℕ}

theorem aux_eq_lem_10721 (Z : AuxStruct196 n → auxDef_6683) : aux_sym_53 (0 : aux_sym_3628 auxDef_283) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [aux_sym_53]

def aux_sym_4856 (s : Finset (aux_sym_788 n)) (y : aux_sym_3628 auxDef_283) (Z : AuxStruct196 n → auxDef_6683) : AuxStruct196 n → auxDef_6683
  | (β, false) => if β ∈ s then Z (β, false) + y β.aux_sym_73 • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem aux_eq_lem_13745 (y : aux_sym_3628 auxDef_283) (Z : AuxStruct196 n → auxDef_6683) : aux_sym_4856 ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [aux_sym_4856]

theorem finset_eq_lem_97 (y : aux_sym_3628 auxDef_283) (Z : AuxStruct196 n → auxDef_6683) : aux_sym_4856 Finset.univ y Z = aux_sym_53 y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [aux_sym_4856, aux_sym_53]

theorem eq_of_finset_lem_436 {s : Finset (aux_sym_788 n)} {β : aux_sym_788 n} (hβ : β ∉ s) (y : aux_sym_3628 auxDef_283) (Z : AuxStruct196 n → auxDef_6683) :
    aux_sym_4856 (insert β s) y Z = MeasureEventuallyNs.aux_sym_4519 (β, false) (β, true) (y β.aux_sym_73) (aux_sym_4856 s y Z) := by
  funext ⟨α, b⟩
  cases b
  · by_cases h : α = β
    · subst h
      simp [aux_sym_4856, MeasureEventuallyNs.aux_sym_4519, hβ]
    · simp [aux_sym_4856, MeasureEventuallyNs.aux_sym_4519, h]
  · simp [aux_sym_4856, MeasureEventuallyNs.aux_sym_4519]

theorem aux_lem_25723 {P : (AuxStruct196 n → auxDef_6683) → Prop} {y : aux_sym_3628 auxDef_283} {Z : AuxStruct196 n → auxDef_6683} (base : P Z)
    (step : ∀ V β, P V → P (MeasureEventuallyNs.aux_sym_4519 (β, false) (β, true) (y β.aux_sym_73) V)) : P (aux_sym_53 y Z) := by
  have key : ∀ s : Finset (aux_sym_788 n), P (aux_sym_4856 s y Z) := by
    intro s
    refine Finset.induction_on s (by simpa [aux_eq_lem_13745] using base) ?_
    intro β s hβ ih
    rw [eq_of_finset_lem_436 hβ]
    exact step _ _ ih
  simpa [finset_eq_lem_97] using key Finset.univ

def auxDef_8935 {A : Type} [CommRing A] (y : aux_sym_3628 A) : (AuxStruct196 n → A) →+ (AuxStruct196 n → A) where
  toFun := aux_sym_53 y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [aux_sym_53]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [aux_sym_53, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem aux_surjective_lem_70 {A : Type} [CommRing A] (y : aux_sym_3628 A) :
    Function.Surjective (auxDef_8935 (n := n) y) := by
  intro v
  refine ⟨aux_sym_53 (-y) v, ?_⟩
  funext ⟨β, b⟩
  cases b
  · show aux_sym_53 y (aux_sym_53 (-y) v) (β, false) = v (β, false)
    simp only [aux_sym_53, Pi.neg_apply, smul_eq_mul]
    ring
  · rfl

end Frames

section Weights
variable {n : ℕ}

theorem aux_iff_lem_1347 {β : aux_sym_788 n} : β.aux_sym_73 = 6 ↔ β = none := by
  rcases β with _ | ⟨a, j⟩
  · simp [aux_sym_788.aux_sym_73]
  · have : a.castSucc ≠ (6 : Fin 7) := by fin_cases a <;> decide
    simp [aux_sym_788.aux_sym_73, this]

theorem aux_lt_lem_1127 (hn : 0 < n) (β : aux_sym_788 n) : β.aux_decl_404 < n := by
  rcases β with _ | ⟨a, j⟩
  · simpa [aux_sym_788.aux_decl_404] using hn
  · simp [aux_sym_788.aux_decl_404]

def aux_sym_61 (hn : 0 < n) (β : aux_sym_788 n) : Fin n := ⟨β.aux_decl_404, aux_lt_lem_1127 hn β⟩

def aux_sym_357 (s t : aux_sym_788 n → ℝ≥0) (α : AuxStruct196 n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem eq_of_nnreal_lem_213 (hn : 0 < n) (s t : aux_sym_788 n → ℝ≥0) :
    wt s t = nnrealDef_68 (fun α => aux_sym_61 hn α.1) (aux_sym_357 s t) := by
  funext ⟨⟨β, b⟩, j⟩
  simp [wt, nnrealDef_68, aux_sym_10420, aux_sym_61, aux_sym_357, Fin.ext_iff]

theorem eq_of_nnreal_lem_442 (hn : 0 < n) (s t : aux_sym_788 n → ℝ≥0) (β : aux_sym_788 n) (j : Fin n) :
    wt s t ((β, false), j) = aux_sym_10420 (aux_sym_61 hn β) (s β) j := by
  simp [wt, aux_sym_10420, aux_sym_61, Fin.ext_iff]

theorem eq_of_nnreal_lem_25 (hn : 0 < n) (s t : aux_sym_788 n → ℝ≥0) (β : aux_sym_788 n) (j : Fin n) :
    wt s t ((β, true), j) = aux_sym_10420 (aux_sym_61 hn β) (t β) j := by
  simp [wt, aux_sym_10420, aux_sym_61, Fin.ext_iff]

theorem aux_lem_14003 (s s' t t' : aux_sym_788 n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem aux_eq_lem_391 (ξ : ℝ≥0) (s t : aux_sym_788 n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem iff_of_nnreal_lem (hn : 0 < n) {s t : aux_sym_788 n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    refine ⟨funext fun β => ?_, funext fun β => ?_⟩
    · simpa [eq_of_nnreal_lem_442 hn, aux_sym_10420] using congrFun h ((β, false), aux_sym_61 hn β)
    · simpa [eq_of_nnreal_lem_25 hn, aux_sym_10420] using congrFun h ((β, true), aux_sym_61 hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem eq_of_nnreal_lem_36 (hn : 0 < n) {s : aux_sym_788 n → ℝ≥0} (hs : ∀ β, s β = if aux_sym_788.aux_sym_73 β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then aux_sym_10420 (aux_sym_61 hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · rw [eq_of_nnreal_lem_442 hn, hs β]
    rcases β with _ | ⟨a, k⟩
    · simp [aux_sym_788.aux_sym_73]
    · have : a.castSucc ≠ (6 : Fin 7) := by fin_cases a <;> decide
      simp [aux_sym_788.aux_sym_73, this, aux_sym_10420]
  · simp [wt]

end Weights

theorem aux_eq_zero_lem_1036 {R : AuxNs6363} (W : AuxStruct239 R) {σ : Type} [Fintype σ] {Z : σ → auxDef_6683}
    (h : AuxStruct239.AuxStruct302 R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.aux_sym_1980 Z h.1 h.2
  have hs := c.dist_sum_eq_of_nnreal_lem a 0
  rw [hc, e, ← hc, c.aux_sym_6338, dist_self, sum_lem_61] at hs
  simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero] at hs
  have nn : ∀ α (j j' : Fin R.n), 0 ≤ (a (α, j) : ℝ) * a (α, j') * ((min (j : ℕ) j' + 1) * W.κ) :=
    fun _ _ _ => by have := W.fld_2002; positivity
  have hS : ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (a (α, j) : ℝ) * a (α, j') * ((min (j : ℕ) j' + 1) * W.κ) = 0 := by simpa using hs.symm
  funext ⟨α, j⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun α _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun j' _ => nn α j j').1 hS α (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun j' _ =>
    nn α j j').1 h1 j (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => nn α j j').1 h2 j (Finset.mem_univ _)
  have hp : (0 : ℝ) < (min (j : ℕ) j + 1) * W.κ := by have := W.fld_2002; positivity
  have : (a (α, j) : ℝ) = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact mul_self_eq_zero.1 h
    · exact absurd h hp.ne'
  simpa using this

variable {R : AuxNs6363}

theorem tendsto_nhds_lem_247 : Tendsto (fun i => R.logDef_34 i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    (AuxNs1028.AuxNs6363.tendsto_filter_lem_9 (R := R))
  refine h.congr fun i => ?_
  simp [Function.comp, AuxNs6363.logDef_34]

theorem tendsto_nhds_lem_68 (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(AuxNs1028.AuxNs6363.tendsto_filter_lem_9 (R := R)).eventually_gt_atTop 0] with i hi
  rw [mul_div_assoc, div_self hi.ne', mul_one]

theorem aux_eq_zero_lem_880 : R.AuxNs2477 R.logDef_34 ∧ R.aux_decl_53 R.logDef_34 = 0 := by
  exact AuxNs1028.AuxNs6363.eq_of_tendsto_eventually_lem_5 (Eventually.of_forall fun _ => le_rfl) (by norm_num)
    tendsto_nhds_lem_247

theorem aux_eq_lem_9503 {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.AuxNs2477 (fun i => t * R.J i) ∧ R.aux_decl_53 (fun i => t * R.J i) = t := by
  refine AuxNs1028.AuxNs6363.eq_of_tendsto_eventually_lem_5 ?_ h2 (tendsto_nhds_lem_68 t)
  filter_upwards [(tendsto_nhds_lem_247 (R := R)).eventually (gt_mem_nhds h0),
    (AuxNs1028.AuxNs6363.tendsto_filter_lem_9 (R := R)).eventually_gt_atTop 0] with i h1 aux_sym_5952
  rw [div_lt_iff₀ aux_sym_5952] at h1
  exact h1.le

theorem tendsto_nhds_lem_44 {u : auxDef_283} (h : R.AuxNs408 u) :
    Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.aux_decl_53 fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  obtain ⟨C, hC⟩ := h
  refine AuxNs1028.AuxNs6363.tendsto_nhds_of_eventually_lem (C := |C|) ?_
  filter_upwards [hC, (AuxNs1028.AuxNs6363.tendsto_filter_lem_9 (R := R)).eventually_gt_atTop 0] with i hi aux_sym_5952
  have h_step_17229 : 0 ≤ Real.log (max 1 |(u i : ℝ)|) := Real.log_nonneg (le_max_left _ _)
  have hl : Real.log (max 1 |(u i : ℝ)|) ≤ |C| * R.J i := by
    rcases le_total 1 |(u i : ℝ)| with h1 | h1
    · rw [max_eq_right h1]
      calc Real.log |(u i : ℝ)| ≤ C * R.J i := by
            rw [Real.log_le_iff_le_exp (by linarith)]; exact hi
        _ ≤ |C| * R.J i := mul_le_mul_of_nonneg_right (le_abs_self C) aux_sym_5952.le
    · rw [max_eq_left h1, Real.log_one]; positivity
  rw [abs_div, abs_of_nonneg h_step_17229, abs_of_pos aux_sym_5952, div_le_iff₀ aux_sym_5952]
  exact hl

theorem tendsto_nhds_lem_203 (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (AuxNs1028.AuxNs6363.tendsto_filter_lem_9 (R := R))

theorem eventually_filter_le_of_tendsto_lem_4 {u : auxDef_283} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r))
    (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.logDef_34 i) ≤ Real.exp (t * R.J i) := by
  have hA := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (AuxNs1028.AuxNs6363.tendsto_filter_lem_9 (R := R))
  have h2 : Tendsto (fun i => (Real.log (R.J i) + R.logDef_34 i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have := hA.add (tendsto_nhds_lem_247 (R := R))
    rw [add_zero] at this
    refine this.congr fun i => ?_
    simp [Function.comp, add_div]
  have h1 := h.eventually (gt_mem_nhds (show r < r + (t - r) / 2 by linarith))
  have h3 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < (t - r) / 2 by linarith))
  filter_upwards [h1, h3, (AuxNs1028.AuxNs6363.tendsto_filter_lem_9 (R := R)).eventually_gt_atTop 0] with i h1 h3 aux_sym_5952
  rw [div_lt_iff₀ aux_sym_5952] at h1 h3
  have hm : 0 < max 1 |(u i : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc R.J i * |(u i : ℝ)| * Real.exp (R.logDef_34 i)
      ≤ R.J i * max 1 |(u i : ℝ)| * Real.exp (R.logDef_34 i) := by gcongr; exact le_max_right _ _
    _ = Real.exp (Real.log (R.J i) + Real.log (max 1 |(u i : ℝ)|) + R.logDef_34 i) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log aux_sym_5952, Real.exp_log hm]
    _ ≤ Real.exp (t * R.J i) := Real.exp_le_exp.2 (by linarith)

theorem aux_lem_27487 {X : auxDef_6683} (h : R.AuxNs131 X R.logDef_34) (c : ℤ) : R.aux_sym_270 ((c : auxDef_283) • X) := by
  intro ε hε
  refine MeasureEventuallyNs.aux_lem_31464 h.aux_sym_277 _ ?_
  filter_upwards [eventually_filter_le_of_tendsto_lem_4 (u := fun _ => c) (tendsto_nhds_lem_203 c) hε,
    (AuxNs1028.AuxNs6363.tendsto_filter_lem_9 (R := R)).eventually_ge_atTop 1] with i hi aux_sym_5952
  have e : |((c : auxDef_283) i : ℝ)| = |(c : ℝ)| := by simp
  rw [e]
  calc |(c : ℝ)| * Real.exp (R.logDef_34 i) ≤ R.J i * |(c : ℝ)| * Real.exp (R.logDef_34 i) := by
        rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) aux_sym_5952
    _ ≤ _ := hi

theorem prod_lem_22 {σ : Type} [Fintype σ] {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z)
    {α γ : σ} (aux_sym_8036 : γ ≠ α)
    (u : auxDef_283) : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((aux_sym_7730.map (Z α i)).prod (aux_sym_7730.map ((u • Z γ) i))) := by
  classical
  obtain ⟨hl, -, hn⟩ := h
  refine (hn.aux_lem_188 3).mono (fun i => le_of_measure_lem_10 _ _) fun i => ?_
  have hg : Measurable fun ω α => Z α i ω := measurable_lem_114 fun α => hl α i
  set P := aux_sym_7730.map fun ω α => Z α i ω
  set Q := Measure.pi fun α => aux_decl_805 (z α i)
  let f : (σ → ℤ) → ℤ × ℤ := fun v => (v α, u i * v γ)
  let fa : (σ → ℤ) → ℤ := fun v => v α
  let aux_sym_3081 : (σ → ℤ) → ℤ := fun v => u i * v γ
  have aux_sym_2417 : Measurable f := Measurable.of_discrete
  have h_step_35670 : Measurable fa := Measurable.of_discrete
  have h_step_8372 : Measurable aux_sym_3081 := Measurable.of_discrete
  have e1 : aux_sym_7730.map (fun ω => (Z α i ω, (u • Z γ) i ω)) = P.map f := by
    rw [Measure.map_map aux_sym_2417 hg]; rfl
  have e2 : aux_sym_7730.map (Z α i) = P.map fa := by rw [Measure.map_map h_step_35670 hg]; rfl
  have aux_sym_7858 : aux_sym_7730.map ((u • Z γ) i) = P.map aux_sym_3081 := by rw [Measure.map_map h_step_8372 hg]; rfl
  have mm : Measurable fun x : ℤ => u i * x := Measurable.of_discrete
  have aux_sym_755 : Q.map f = (Q.map fa).prod (Q.map aux_sym_3081) := by
    have hf : f = Prod.map id (fun x : ℤ => u i * x) ∘ fun v => (v α, v γ) := rfl
    have hc : aux_sym_3081 = (fun x : ℤ => u i * x) ∘ Function.eval γ := rfl
    rw [hf, ← Measure.map_map (measurable_id.prodMap mm) Measurable.of_discrete,
      AuxNs1028.AuxNs1506.measure_prod_eq_lem_2 _ aux_sym_8036.symm, ← Measure.map_prod_map _ _ measurable_id mm, hc,
      ← Measure.map_map mm (measurable_pi_apply γ)]
    simp [Q, fa, Measure.pi_map_eval]
  rw [e1, e2, aux_sym_7858]
  have t1 : aux_sym_5955 (P.map f) (Q.map f) ≤ aux_sym_5955 P Q := aux_le_lem_1140 P Q f
  have t2 : aux_sym_5955 (Q.map fa) (P.map fa) ≤ aux_sym_5955 Q P := aux_le_lem_1140 Q P fa
  have aux_sym_9222 : aux_sym_5955 (Q.map aux_sym_3081) (P.map aux_sym_3081) ≤ aux_sym_5955 Q P := aux_le_lem_1140 Q P aux_sym_3081
  have aux_sym_8421 := prod_le_of_measure_lem (Q.map fa) (P.map fa) (Q.map aux_sym_3081) (P.map aux_sym_3081)
  have aux_sym_9739 := aux_le_lem_5041 (P.map f) (Q.map f) ((P.map fa).prod (P.map aux_sym_3081))
  rw [aux_sym_755] at t1 aux_sym_9739
  rw [eq_of_measure_lem_4 Q P] at t2 aux_sym_9222
  linarith

end aux_sym_4249.AuxNs4096.MeasureTendstoNs3
