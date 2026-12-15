module

public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart13
public import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeZmod28
public import Proofs.ConvexMeasure.ConvexMeasureNs1616AbsEventually34Part2
import Proofs.ConvexMeasure.ConvexMeasureNs678ConvexMeasureAbsPart2
import Proofs.ConvexMeasure.ConvexMeasureNs432TendstoLogEventuallyPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureFramesNs
open Heights Heights.ConvexMeasureNs2052

section Frames
variable {n : ℕ}

theorem abs_lt_lem_332 (Z : MatrixLinearNs1586 n → convexMeasureDef_416) : matrix_linear_exists_lem (0 : ArtinGaloisNs1088 convexMeasureDef_58) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [matrix_linear_exists_lem]

def absDef_256 (s : Finset (WittSubspaceNs122 n)) (y : ArtinGaloisNs1088 convexMeasureDef_58) (Z : MatrixLinearNs1586 n → convexMeasureDef_416) : MatrixLinearNs1586 n → convexMeasureDef_416
  | (β, false) => if β ∈ s then Z (β, false) + y β.core_arithmetic_mem_lem_6 • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem convex_measure_lt_lem_336 (y : ArtinGaloisNs1088 convexMeasureDef_58) (Z : MatrixLinearNs1586 n → convexMeasureDef_416) : absDef_256 ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [absDef_256]

theorem convex_measure_lt_lem_224 (y : ArtinGaloisNs1088 convexMeasureDef_58) (Z : MatrixLinearNs1586 n → convexMeasureDef_416) : absDef_256 Finset.univ y Z = matrix_linear_exists_lem y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [absDef_256, matrix_linear_exists_lem]

theorem convex_measure_eq_lem_7532 {s : Finset (WittSubspaceNs122 n)} {β : WittSubspaceNs122 n} (hβ : β ∉ s) (y : ArtinGaloisNs1088 convexMeasureDef_58) (Z : MatrixLinearNs1586 n → convexMeasureDef_416) :
    absDef_256 (insert β s) y Z = ConvexMeasureNs1616.wittSubspaceDef_454 (β, false) (β, true) (y β.core_arithmetic_mem_lem_6) (absDef_256 s y Z) := by
  funext ⟨α, b⟩
  cases b
  · by_cases h : α = β
    · subst h
      simp [absDef_256, ConvexMeasureNs1616.wittSubspaceDef_454, hβ]
    · simp [absDef_256, ConvexMeasureNs1616.wittSubspaceDef_454, h]
  · simp [absDef_256, ConvexMeasureNs1616.wittSubspaceDef_454]

theorem convex_measure_prop_lem_1360 {P : (MatrixLinearNs1586 n → convexMeasureDef_416) → Prop} {y : ArtinGaloisNs1088 convexMeasureDef_58} {Z : MatrixLinearNs1586 n → convexMeasureDef_416} (base : P Z)
    (step : ∀ V β, P V → P (ConvexMeasureNs1616.wittSubspaceDef_454 (β, false) (β, true) (y β.core_arithmetic_mem_lem_6) V)) : P (matrix_linear_exists_lem y Z) := by
  have key : ∀ s : Finset (WittSubspaceNs122 n), P (absDef_256 s y Z) := by
    intro s
    refine Finset.induction_on s (by simpa [convex_measure_lt_lem_336] using base) ?_
    intro β s hβ ih
    rw [convex_measure_eq_lem_7532 hβ]
    exact step _ _ ih
  simpa [convex_measure_lt_lem_224] using key Finset.univ

def convexMeasureDef_576 {A : Type} [CommRing A] (y : ArtinGaloisNs1088 A) : (MatrixLinearNs1586 n → A) →+ (MatrixLinearNs1586 n → A) where
  toFun := matrix_linear_exists_lem y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [matrix_linear_exists_lem]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [matrix_linear_exists_lem, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem surj_iff_lem_34 {A : Type} [CommRing A] (y : ArtinGaloisNs1088 A) :
    Function.Surjective (convexMeasureDef_576 (n := n) y) := by
  intro v
  refine ⟨matrix_linear_exists_lem (-y) v, ?_⟩
  funext ⟨β, b⟩
  cases b
  · show matrix_linear_exists_lem y (matrix_linear_exists_lem (-y) v) (β, false) = v (β, false)
    simp only [matrix_linear_exists_lem, Pi.neg_apply, smul_eq_mul]
    ring
  · rfl

end Frames

section Weights
variable {n : ℕ}

theorem abs_iff_lem_144 {β : WittSubspaceNs122 n} : β.core_arithmetic_mem_lem_6 = 6 ↔ β = none := by
  rcases β with _ | ⟨a, j⟩
  · simp [WittSubspaceNs122.core_arithmetic_mem_lem_6]
  · have : a.castSucc ≠ (6 : Fin 7) := by fin_cases a <;> decide
    simp [WittSubspaceNs122.core_arithmetic_mem_lem_6, this]

theorem abs_lt_lem_466 (hn : 0 < n) (β : WittSubspaceNs122 n) : β.coreArithmeticDef_96 < n := by
  rcases β with _ | ⟨a, j⟩
  · simpa [WittSubspaceNs122.coreArithmeticDef_96] using hn
  · simp [WittSubspaceNs122.coreArithmeticDef_96]

def nat_deg_exists_lem (hn : 0 < n) (β : WittSubspaceNs122 n) : Fin n := ⟨β.coreArithmeticDef_96, abs_lt_lem_466 hn β⟩

def IsCoreArithmeticExistsPred22 (s t : WittSubspaceNs122 n → ℝ≥0) (α : MatrixLinearNs1586 n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem convex_measure_lt_lem_154 (hn : 0 < n) (s t : WittSubspaceNs122 n → ℝ≥0) :
    wt s t = convexMeasureDef_292 (fun α => nat_deg_exists_lem hn α.1) (IsCoreArithmeticExistsPred22 s t) := by
  funext ⟨⟨β, b⟩, j⟩
  simp [wt, convexMeasureDef_292, artinGaloisDef_1548, nat_deg_exists_lem, IsCoreArithmeticExistsPred22, Fin.ext_iff]

theorem convex_measure_eq_lem_6214 (hn : 0 < n) (s t : WittSubspaceNs122 n → ℝ≥0) (β : WittSubspaceNs122 n) (j : Fin n) :
    wt s t ((β, false), j) = artinGaloisDef_1548 (nat_deg_exists_lem hn β) (s β) j := by
  simp [wt, artinGaloisDef_1548, nat_deg_exists_lem, Fin.ext_iff]

theorem convex_measure_eq_lem_356 (hn : 0 < n) (s t : WittSubspaceNs122 n → ℝ≥0) (β : WittSubspaceNs122 n) (j : Fin n) :
    wt s t ((β, true), j) = artinGaloisDef_1548 (nat_deg_exists_lem hn β) (t β) j := by
  simp [wt, artinGaloisDef_1548, nat_deg_exists_lem, Fin.ext_iff]

theorem polynomial_rings_eq_lem_3104 (s s' t t' : WittSubspaceNs122 n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem convex_measure_iff_lem_16 (ξ : ℝ≥0) (s t : WittSubspaceNs122 n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem convex_measure_iff_lem_14 (hn : 0 < n) {s t : WittSubspaceNs122 n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    refine ⟨funext fun β => ?_, funext fun β => ?_⟩
    · simpa [convex_measure_eq_lem_6214 hn, artinGaloisDef_1548] using congrFun h ((β, false), nat_deg_exists_lem hn β)
    · simpa [convex_measure_eq_lem_356 hn, artinGaloisDef_1548] using congrFun h ((β, true), nat_deg_exists_lem hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem convex_measure_eq_lem_544 (hn : 0 < n) {s : WittSubspaceNs122 n → ℝ≥0} (hs : ∀ β, s β = if WittSubspaceNs122.core_arithmetic_mem_lem_6 β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then artinGaloisDef_1548 (nat_deg_exists_lem hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · rw [convex_measure_eq_lem_6214 hn, hs β]
    rcases β with _ | ⟨a, k⟩
    · simp [WittSubspaceNs122.core_arithmetic_mem_lem_6]
    · have : a.castSucc ≠ (6 : Fin 7) := by fin_cases a <;> decide
      simp [WittSubspaceNs122.core_arithmetic_mem_lem_6, this, artinGaloisDef_1548]
  · simp [wt]

end Weights

theorem convex_measure_eq_zero_lem_552 {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R) {σ : Type} [Fintype σ] {Z : σ → convexMeasureDef_416}
    (h : ConvexMeasureNs1562.ConvexMeasureNs1988 R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.convex_measure_eq_lem_1290 Z h.1 h.2
  have hs := c.sum_eq_lem_908 a 0
  rw [hc, e, ← hc, c.sum_eq_zero_lem_160, dist_self, sum_eq_lem_586] at hs
  simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero] at hs
  have nn : ∀ α (j j' : Fin R.n), 0 ≤ (a (α, j) : ℝ) * a (α, j') * ((min (j : ℕ) j' + 1) * W.κ) :=
    fun _ _ _ => by have := W.val_fld_4552; positivity
  have hS : ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (a (α, j) : ℝ) * a (α, j') * ((min (j : ℕ) j' + 1) * W.κ) = 0 := by simpa using hs.symm
  funext ⟨α, j⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun α _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun j' _ => nn α j j').1 hS α (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun j' _ =>
    nn α j j').1 h1 j (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => nn α j j').1 h2 j (Finset.mem_univ _)
  have hp : (0 : ℝ) < (min (j : ℕ) j + 1) * W.κ := by have := W.val_fld_4552; positivity
  have : (a (α, j) : ℝ) = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact mul_self_eq_zero.1 h
    · exact absurd h hp.ne'
  simpa using this

variable {R : ConvexMeasureNs2052}

theorem tendsto_eq_lem_508 : Tendsto (fun i => R.logDef_22 i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    (Heights.ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R))
  refine h.congr fun i => ?_
  simp [Function.comp, ConvexMeasureNs2052.logDef_22]

theorem tendsto_eq_zero_lem (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Heights.ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R)).eventually_gt_atTop 0] with i hi
  rw [mul_div_assoc, div_self hi.ne', mul_one]

theorem convex_measure_eq_zero_lem_470 : R.ConvexMeasureNs764 R.logDef_22 ∧ R.matrix_linear_le_lem_4 R.logDef_22 = 0 := by
  exact Heights.ConvexMeasureNs2052.convex_measure_eq_of_tendsto_lem_8 (Eventually.of_forall fun _ => le_rfl) (by norm_num)
    tendsto_eq_lem_508

theorem convex_measure_eq_lem_4292 {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.ConvexMeasureNs764 (fun i => t * R.J i) ∧ R.matrix_linear_le_lem_4 (fun i => t * R.J i) = t := by
  refine Heights.ConvexMeasureNs2052.convex_measure_eq_of_tendsto_lem_8 ?_ h2 (tendsto_eq_zero_lem t)
  filter_upwards [(tendsto_eq_lem_508 (R := R)).eventually (gt_mem_nhds h0),
    (Heights.ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R)).eventually_gt_atTop 0] with i h1 matrix_eq_zero_lem_168
  rw [div_lt_iff₀ matrix_eq_zero_lem_168] at h1
  exact h1.le

theorem tendsto_log_abs_eq_lem {u : convexMeasureDef_58} (h : R.ConvexMeasureNs88 u) :
    Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  obtain ⟨C, hC⟩ := h
  refine Heights.ConvexMeasureNs2052.tendsto_prop_of_abs_lem (C := |C|) ?_
  filter_upwards [hC, (Heights.ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R)).eventually_gt_atTop 0] with i hi matrix_eq_zero_lem_168
  have h_ne_zero_hyp_608 : 0 ≤ Real.log (max 1 |(u i : ℝ)|) := Real.log_nonneg (le_max_left _ _)
  have hl : Real.log (max 1 |(u i : ℝ)|) ≤ |C| * R.J i := by
    rcases le_total 1 |(u i : ℝ)| with h1 | h1
    · rw [max_eq_right h1]
      calc Real.log |(u i : ℝ)| ≤ C * R.J i := by
            rw [Real.log_le_iff_le_exp (by linarith)]; exact hi
        _ ≤ |C| * R.J i := mul_le_mul_of_nonneg_right (le_abs_self C) matrix_eq_zero_lem_168.le
    · rw [max_eq_left h1, Real.log_one]; positivity
  rw [abs_div, abs_of_nonneg h_ne_zero_hyp_608, abs_of_pos matrix_eq_zero_lem_168, div_le_iff₀ matrix_eq_zero_lem_168]
  exact hl

theorem tendsto_log_abs_eq_lem_6 (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (Heights.ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R))

theorem exp_abs_eventually_of_tendsto_log_lem {u : convexMeasureDef_58} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r))
    (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.logDef_22 i) ≤ Real.exp (t * R.J i) := by
  have hA := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (Heights.ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R))
  have h2 : Tendsto (fun i => (Real.log (R.J i) + R.logDef_22 i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have := hA.add (tendsto_eq_lem_508 (R := R))
    rw [add_zero] at this
    refine this.congr fun i => ?_
    simp [Function.comp, add_div]
  have h1 := h.eventually (gt_mem_nhds (show r < r + (t - r) / 2 by linarith))
  have h3 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < (t - r) / 2 by linarith))
  filter_upwards [h1, h3, (Heights.ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R)).eventually_gt_atTop 0] with i h1 h3 matrix_eq_zero_lem_168
  rw [div_lt_iff₀ matrix_eq_zero_lem_168] at h1 h3
  have hm : 0 < max 1 |(u i : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc R.J i * |(u i : ℝ)| * Real.exp (R.logDef_22 i)
      ≤ R.J i * max 1 |(u i : ℝ)| * Real.exp (R.logDef_22 i) := by gcongr; exact le_max_right _ _
    _ = Real.exp (Real.log (R.J i) + Real.log (max 1 |(u i : ℝ)|) + R.logDef_22 i) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log matrix_eq_zero_lem_168, Real.exp_log hm]
    _ ≤ Real.exp (t * R.J i) := Real.exp_le_exp.2 (by linarith)

theorem convex_measure_eq_lem_6306 {X : convexMeasureDef_416} (h : R.ConvexMeasureNs40 X R.logDef_22) (c : ℤ) : R.ConvexMeasurePermNs ((c : convexMeasureDef_58) • X) := by
  intro ε hε
  refine ConvexMeasureNs1616.convex_measure_prop_of_abs_lem_28 h.IsPolynomialRingsLePred _ ?_
  filter_upwards [exp_abs_eventually_of_tendsto_log_lem (u := fun _ => c) (tendsto_log_abs_eq_lem_6 c) hε,
    (Heights.ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R)).eventually_ge_atTop 1] with i hi matrix_eq_zero_lem_168
  have e : |((c : convexMeasureDef_58) i : ℝ)| = |(c : ℝ)| := by simp
  rw [e]
  calc |(c : ℝ)| * Real.exp (R.logDef_22 i) ≤ R.J i * |(c : ℝ)| * Real.exp (R.logDef_22 i) := by
        rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) matrix_eq_zero_lem_168
    _ ≤ _ := hi

theorem convex_measure_eq_lem_1566 {σ : Type} [Fintype σ] {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z)
    {α γ : σ} (coeff_ne_zero_of_val_lem : γ ≠ α)
    (u : convexMeasureDef_58) : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((CoreArithmeticInjNs2.map (Z α i)).prod (CoreArithmeticInjNs2.map ((u • Z γ) i))) := by
  classical
  obtain ⟨hl, -, hn⟩ := h
  refine (hn.sum_mem_lem_8 3).mono (fun i => convex_measure_le_lem_3812 _ _) fun i => ?_
  have hg : Measurable fun ω α => Z α i ω := measurable_abs_sum_ne_lem fun α => hl α i
  set P := CoreArithmeticInjNs2.map fun ω α => Z α i ω
  set Q := Measure.pi fun α => expDef_50 (z α i)
  let f : (σ → ℤ) → ℤ × ℤ := fun v => (v α, u i * v γ)
  let fa : (σ → ℤ) → ℤ := fun v => v α
  let linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : (σ → ℤ) → ℤ := fun v => u i * v γ
  have supp_coeff_eq_lem_2 : Measurable f := Measurable.of_discrete
  have h_measurable_hyp_76 : Measurable fa := Measurable.of_discrete
  have h_measurable_hyp_26 : Measurable linear_recurrence_eq_zero_of_submodule_matrix_lem_4 := Measurable.of_discrete
  have e1 : CoreArithmeticInjNs2.map (fun ω => (Z α i ω, (u • Z γ) i ω)) = P.map f := by
    rw [Measure.map_map supp_coeff_eq_lem_2 hg]; rfl
  have e2 : CoreArithmeticInjNs2.map (Z α i) = P.map fa := by rw [Measure.map_map h_measurable_hyp_76 hg]; rfl
  have matrix_linear_eq_lem_9940 : CoreArithmeticInjNs2.map ((u • Z γ) i) = P.map linear_recurrence_eq_zero_of_submodule_matrix_lem_4 := by rw [Measure.map_map h_measurable_hyp_26 hg]; rfl
  have mm : Measurable fun x : ℤ => u i * x := Measurable.of_discrete
  have matrix_linear_eq_lem_662 : Q.map f = (Q.map fa).prod (Q.map linear_recurrence_eq_zero_of_submodule_matrix_lem_4) := by
    have hf : f = Prod.map id (fun x : ℤ => u i * x) ∘ fun v => (v α, v γ) := rfl
    have hc : linear_recurrence_eq_zero_of_submodule_matrix_lem_4 = (fun x : ℤ => u i * x) ∘ Function.eval γ := rfl
    rw [hf, ← Measure.map_map (measurable_id.prodMap mm) Measurable.of_discrete,
      Heights.ConvexMeasureNs432.convex_measure_eq_lem_2494 _ coeff_ne_zero_of_val_lem.symm, ← Measure.map_prod_map _ _ measurable_id mm, hc,
      ← Measure.map_map mm (measurable_pi_apply γ)]
    simp [Q, fa, Measure.pi_map_eval]
  rw [e1, e2, matrix_linear_eq_lem_9940]
  have t1 : absMeasurableDef (P.map f) (Q.map f) ≤ absMeasurableDef P Q := discr_measurable_le_lem P Q f
  have t2 : absMeasurableDef (Q.map fa) (P.map fa) ≤ absMeasurableDef Q P := discr_measurable_le_lem Q P fa
  have matrix_linear_le_lem_2088 : absMeasurableDef (Q.map linear_recurrence_eq_zero_of_submodule_matrix_lem_4) (P.map linear_recurrence_eq_zero_of_submodule_matrix_lem_4) ≤ absMeasurableDef Q P := discr_measurable_le_lem Q P linear_recurrence_eq_zero_of_submodule_matrix_lem_4
  have matrix_linear_lt_lem_352 := convex_measure_le_lem_218 (Q.map fa) (P.map fa) (Q.map linear_recurrence_eq_zero_of_submodule_matrix_lem_4) (P.map linear_recurrence_eq_zero_of_submodule_matrix_lem_4)
  have matrix_linear_eq_lem_12402 := convex_measure_le_lem_2026 (P.map f) (Q.map f) ((P.map fa).prod (P.map linear_recurrence_eq_zero_of_submodule_matrix_lem_4))
  rw [matrix_linear_eq_lem_662] at t1 matrix_linear_eq_lem_12402
  rw [convex_measure_eq_zero_lem_282 Q P] at t2 matrix_linear_le_lem_2088
  linarith

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureFramesNs
