module

public import Proofs.Measure.MeasureFilterDist
public import Proofs.Topology.ZmodPrimeTendsto2
public import Proofs.Measure.MeasureEventuallyFilterLe9
import Proofs.Measure.MeasurableMeasureTendsto2
import Proofs.Measure.MeasurableMeasureCoprime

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
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [aux_sym_4856, MeasureEventuallyNs.aux_sym_4519, hγ, hβ]
    · simp [aux_sym_4856, MeasureEventuallyNs.aux_sym_4519, hγ]
  · simp [aux_sym_4856, MeasureEventuallyNs.aux_sym_4519]

theorem aux_lem_25723 {P : (AuxStruct196 n → auxDef_6683) → Prop} {y : aux_sym_3628 auxDef_283} {Z : AuxStruct196 n → auxDef_6683} (base : P Z)
    (step : ∀ V β, P V → P (MeasureEventuallyNs.aux_sym_4519 (β, false) (β, true) (y β.aux_sym_73) V)) : P (aux_sym_53 y Z) := by
  rw [← finset_eq_lem_97]
  induction (Finset.univ : Finset (aux_sym_788 n)) using Finset.induction_on with
  | empty => rwa [aux_eq_lem_13745]
  | insert β s hβ ih => exact eq_of_finset_lem_436 hβ y Z ▸ step _ β ih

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

theorem aux_surjective_lem_70 {A : Type} [CommRing A] (y : aux_sym_3628 A) : Function.Surjective (auxDef_8935 (n := n) y) := fun v =>
  ⟨aux_sym_53 (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [auxDef_8935, aux_sym_53]⟩

end Frames

section Weights
variable {n : ℕ}

theorem aux_iff_lem_1347 {β : aux_sym_788 n} : β.aux_sym_73 = 6 ↔ β = none := by
  rcases β with _ | ⟨l, j⟩
  · simp [aux_sym_788.aux_sym_73]
  · simpa [aux_sym_788.aux_sym_73] using (Fin.castSucc_lt_last l).ne

theorem aux_lt_lem_1127 (hn : 0 < n) (β : aux_sym_788 n) : β.aux_decl_404 < n := by
  rcases β with _ | ⟨l, j⟩
  exacts [hn, j.2]

def aux_sym_61 (hn : 0 < n) (β : aux_sym_788 n) : Fin n := ⟨β.aux_decl_404, aux_lt_lem_1127 hn β⟩

def aux_sym_357 (s t : aux_sym_788 n → ℝ≥0) (α : AuxStruct196 n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem eq_of_nnreal_lem_213 (hn : 0 < n) (s t : aux_sym_788 n → ℝ≥0) : wt s t = nnrealDef_68 (fun α => aux_sym_61 hn α.1) (aux_sym_357 s t) := by
  funext q
  simp [wt, nnrealDef_68, aux_sym_10420, aux_sym_61, aux_sym_357, Fin.ext_iff]

theorem eq_of_nnreal_lem_442 (hn : 0 < n) (s t : aux_sym_788 n → ℝ≥0) (β : aux_sym_788 n) (j : Fin n) :
    wt s t ((β, false), j) = aux_sym_10420 (aux_sym_61 hn β) (s β) j := by
  simp [eq_of_nnreal_lem_213 hn, nnrealDef_68, aux_sym_357]

theorem eq_of_nnreal_lem_25 (hn : 0 < n) (s t : aux_sym_788 n → ℝ≥0) (β : aux_sym_788 n) (j : Fin n) :
    wt s t ((β, true), j) = aux_sym_10420 (aux_sym_61 hn β) (t β) j := by
  simp [eq_of_nnreal_lem_213 hn, nnrealDef_68, aux_sym_357]

theorem aux_lem_14003 (s s' t t' : aux_sym_788 n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem aux_eq_lem_391 (ξ : ℝ≥0) (s t : aux_sym_788 n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem iff_of_nnreal_lem (hn : 0 < n) {s t : aux_sym_788 n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [eq_of_nnreal_lem_442 hn, aux_sym_10420] using congrFun h ((β, false), aux_sym_61 hn β)
  · simpa [eq_of_nnreal_lem_25 hn, aux_sym_10420] using congrFun h ((β, true), aux_sym_61 hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem eq_of_nnreal_lem_36 (hn : 0 < n) {s : aux_sym_788 n → ℝ≥0} (hs : ∀ β, s β = if aux_sym_788.aux_sym_73 β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then aux_sym_10420 (aux_sym_61 hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = none <;> simp [eq_of_nnreal_lem_442 hn, hs, aux_iff_lem_1347, hβ, aux_sym_10420]
  · simp [wt]

end Weights

theorem aux_eq_zero_lem_1036 {R : AuxNs6363} (W : AuxStruct239 R) {σ : Type} [Fintype σ] {Z : σ → auxDef_6683} (h : AuxStruct239.AuxStruct302 R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  have sum := W.sum_lem_44 h a a
  rw [e, AuxNs4291.aux_eq_zero_lem_2037, eq_comm] at sum
  have κ := W.fld_2002
  funext ⟨α, j⟩
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 sum α (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₁ j (Finset.mem_univ _)
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₂ j (Finset.mem_univ _)
  have h₄ := (mul_eq_zero.1 h₃).resolve_right (by positivity)
  simpa using h₄

variable {R : AuxNs6363}

theorem tendsto_nhds_lem_247 : Tendsto (fun i => R.logDef_34 i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_filter_lem_9

theorem tendsto_nhds_lem_68 (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_filter_lem_9.eventually_gt_atTop 0] with i aux_sym_5952
  rw [mul_div_cancel_right₀ _ aux_sym_5952.ne']

theorem aux_eq_zero_lem_880 : R.AuxNs2477 R.logDef_34 ∧ R.aux_decl_53 R.logDef_34 = 0 :=
  eq_of_tendsto_eventually_lem_5 (Eventually.of_forall fun _ => le_rfl) two_pos tendsto_nhds_lem_247

theorem aux_eq_lem_9503 {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.AuxNs2477 (fun i => t * R.J i) ∧ R.aux_decl_53 (fun i => t * R.J i) = t := by
  refine eq_of_tendsto_eventually_lem_5 ?_ h2 (tendsto_nhds_lem_68 t)
  filter_upwards [tendsto_nhds_lem_247.eventually_le_const h0, tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi aux_sym_5952
  rwa [div_le_iff₀ aux_sym_5952] at hi

theorem tendsto_nhds_lem_44 {u : auxDef_283} (h : R.AuxNs408 u) : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.aux_decl_53 fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  have e : ∀ i, Real.log (max 1 |(u i : ℝ)|) = Real.log ((u i).natAbs : ℕ) := fun i => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rcases (u i).natAbs.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [max_eq_right (by exact_mod_cast h0)]
  simp only [e]
  obtain ⟨C, hC⟩ := h
  exact (AuxNs408.tendsto_filter_lem_8 ⟨C, hC.mono fun i hi => by simpa using hi⟩).1

theorem tendsto_nhds_lem_203 (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_filter_lem_9

theorem eventually_filter_le_of_tendsto_lem_4 {u : auxDef_283} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r)) (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.logDef_34 i) ≤ Real.exp (t * R.J i) := by
  have lim := (AuxNs1506.tendsto_nhds_lem_64.add h).add tendsto_nhds_lem_247
  rw [zero_add, add_zero] at lim
  filter_upwards [lim.eventually_le_const ht, tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi aux_sym_5952
  rw [← add_div, ← add_div, div_le_iff₀ aux_sym_5952] at hi
  refine le_trans ?_ (Real.exp_le_exp.2 hi)
  rw [Real.exp_add, Real.exp_add, Real.exp_log aux_sym_5952, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  gcongr
  exact le_max_right _ _

theorem aux_lem_27487 {X : auxDef_6683} (h : R.AuxNs131 X R.logDef_34) (c : ℤ) : R.aux_sym_270 ((c : auxDef_283) • X) := fun ε hε => by
  refine MeasureEventuallyNs.aux_lem_31464 h.aux_sym_277 _ ?_
  filter_upwards [eventually_filter_le_of_tendsto_lem_4 (u := c) (tendsto_nhds_lem_203 c) hε, tendsto_filter_lem_9.eventually_ge_atTop 1] with i hi aux_sym_5952
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) aux_sym_5952

theorem prod_lem_22 {σ : Type} [Fintype σ] {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) {α γ : σ} (aux_sym_8036 : γ ≠ α)
    (u : auxDef_283) : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((aux_sym_7730.map (Z α i)).prod (aux_sym_7730.map ((u • Z γ) i))) :=
  AuxNs2210.aux_lem_10201 (V := fun _ : Unit => u • Z γ) (h.1 α) (fun _ i => (h.1 γ i).comp (u i * ·))
    ((h.aux_lem_13556 α (fun _ : Unit => γ) fun _ => aux_sym_8036).comp (h.1 α) (fun _ => h.1 γ) fun _ i x => u i * x ()) ()

end aux_sym_4249.AuxNs4096.MeasureTendstoNs3
