module

public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeZmod28
public import Proofs.ConvexMeasure.ConvexMeasureNs1616AbsEventually34
import Proofs.ConvexMeasure.ConvexMeasureNs678ConvexMeasureAbs
import Proofs.ConvexMeasure.ConvexMeasureNs432TendstoLogEventually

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
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [absDef_256, ConvexMeasureNs1616.wittSubspaceDef_454, hγ, hβ]
    · simp [absDef_256, ConvexMeasureNs1616.wittSubspaceDef_454, hγ]
  · simp [absDef_256, ConvexMeasureNs1616.wittSubspaceDef_454]

theorem convex_measure_prop_lem_1360 {P : (MatrixLinearNs1586 n → convexMeasureDef_416) → Prop} {y : ArtinGaloisNs1088 convexMeasureDef_58} {Z : MatrixLinearNs1586 n → convexMeasureDef_416} (base : P Z)
    (step : ∀ V β, P V → P (ConvexMeasureNs1616.wittSubspaceDef_454 (β, false) (β, true) (y β.core_arithmetic_mem_lem_6) V)) : P (matrix_linear_exists_lem y Z) := by
  rw [← convex_measure_lt_lem_224]
  induction (Finset.univ : Finset (WittSubspaceNs122 n)) using Finset.induction_on with
  | empty => rwa [convex_measure_lt_lem_336]
  | insert β s hβ ih => exact convex_measure_eq_lem_7532 hβ y Z ▸ step _ β ih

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

theorem surj_iff_lem_34 {A : Type} [CommRing A] (y : ArtinGaloisNs1088 A) : Function.Surjective (convexMeasureDef_576 (n := n) y) := fun v =>
  ⟨matrix_linear_exists_lem (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [convexMeasureDef_576, matrix_linear_exists_lem]⟩

end Frames

section Weights
variable {n : ℕ}

theorem abs_iff_lem_144 {β : WittSubspaceNs122 n} : β.core_arithmetic_mem_lem_6 = 6 ↔ β = none := by
  rcases β with _ | ⟨l, j⟩
  · simp [WittSubspaceNs122.core_arithmetic_mem_lem_6]
  · simpa [WittSubspaceNs122.core_arithmetic_mem_lem_6] using (Fin.castSucc_lt_last l).ne

theorem abs_lt_lem_466 (hn : 0 < n) (β : WittSubspaceNs122 n) : β.coreArithmeticDef_96 < n := by
  rcases β with _ | ⟨l, j⟩
  exacts [hn, j.2]

def nat_deg_exists_lem (hn : 0 < n) (β : WittSubspaceNs122 n) : Fin n := ⟨β.coreArithmeticDef_96, abs_lt_lem_466 hn β⟩

def IsCoreArithmeticExistsPred22 (s t : WittSubspaceNs122 n → ℝ≥0) (α : MatrixLinearNs1586 n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem convex_measure_lt_lem_154 (hn : 0 < n) (s t : WittSubspaceNs122 n → ℝ≥0) : wt s t = convexMeasureDef_292 (fun α => nat_deg_exists_lem hn α.1) (IsCoreArithmeticExistsPred22 s t) := by
  funext q
  simp [wt, convexMeasureDef_292, artinGaloisDef_1548, nat_deg_exists_lem, IsCoreArithmeticExistsPred22, Fin.ext_iff]

theorem convex_measure_eq_lem_6214 (hn : 0 < n) (s t : WittSubspaceNs122 n → ℝ≥0) (β : WittSubspaceNs122 n) (j : Fin n) :
    wt s t ((β, false), j) = artinGaloisDef_1548 (nat_deg_exists_lem hn β) (s β) j := by
  simp [convex_measure_lt_lem_154 hn, convexMeasureDef_292, IsCoreArithmeticExistsPred22]

theorem convex_measure_eq_lem_356 (hn : 0 < n) (s t : WittSubspaceNs122 n → ℝ≥0) (β : WittSubspaceNs122 n) (j : Fin n) :
    wt s t ((β, true), j) = artinGaloisDef_1548 (nat_deg_exists_lem hn β) (t β) j := by
  simp [convex_measure_lt_lem_154 hn, convexMeasureDef_292, IsCoreArithmeticExistsPred22]

theorem polynomial_rings_eq_lem_3104 (s s' t t' : WittSubspaceNs122 n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem convex_measure_iff_lem_16 (ξ : ℝ≥0) (s t : WittSubspaceNs122 n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem convex_measure_iff_lem_14 (hn : 0 < n) {s t : WittSubspaceNs122 n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [convex_measure_eq_lem_6214 hn, artinGaloisDef_1548] using congrFun h ((β, false), nat_deg_exists_lem hn β)
  · simpa [convex_measure_eq_lem_356 hn, artinGaloisDef_1548] using congrFun h ((β, true), nat_deg_exists_lem hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem convex_measure_eq_lem_544 (hn : 0 < n) {s : WittSubspaceNs122 n → ℝ≥0} (hs : ∀ β, s β = if WittSubspaceNs122.core_arithmetic_mem_lem_6 β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then artinGaloisDef_1548 (nat_deg_exists_lem hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = none <;> simp [convex_measure_eq_lem_6214 hn, hs, abs_iff_lem_144, hβ, artinGaloisDef_1548]
  · simp [wt]

end Weights

theorem convex_measure_eq_zero_lem_552 {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R) {σ : Type} [Fintype σ] {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1562.ConvexMeasureNs1988 R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  have sum := W.convex_measure_prop_of_sum_lem_8 h a a
  rw [e, ConvexMeasureNs1358.convex_measure_eq_zero_lem_1076, eq_comm] at sum
  have κ := W.val_fld_4552
  funext ⟨α, j⟩
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 sum α (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₁ j (Finset.mem_univ _)
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₂ j (Finset.mem_univ _)
  have h₄ := (mul_eq_zero.1 h₃).resolve_right (by positivity)
  simpa using h₄

variable {R : ConvexMeasureNs2052}

theorem tendsto_eq_lem_508 : Tendsto (fun i => R.logDef_22 i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_abs_eventually_lem_2

theorem tendsto_eq_zero_lem (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i matrix_eq_zero_lem_168
  rw [mul_div_cancel_right₀ _ matrix_eq_zero_lem_168.ne']

theorem convex_measure_eq_zero_lem_470 : R.ConvexMeasureNs764 R.logDef_22 ∧ R.matrix_linear_le_lem_4 R.logDef_22 = 0 :=
  convex_measure_eq_of_tendsto_lem_8 (Eventually.of_forall fun _ => le_rfl) two_pos tendsto_eq_lem_508

theorem convex_measure_eq_lem_4292 {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.ConvexMeasureNs764 (fun i => t * R.J i) ∧ R.matrix_linear_le_lem_4 (fun i => t * R.J i) = t := by
  refine convex_measure_eq_of_tendsto_lem_8 ?_ h2 (tendsto_eq_zero_lem t)
  filter_upwards [tendsto_eq_lem_508.eventually_le_const h0, tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi matrix_eq_zero_lem_168
  rwa [div_le_iff₀ matrix_eq_zero_lem_168] at hi

theorem tendsto_log_abs_eq_lem {u : convexMeasureDef_58} (h : R.ConvexMeasureNs88 u) : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  have e : ∀ i, Real.log (max 1 |(u i : ℝ)|) = Real.log ((u i).natAbs : ℕ) := fun i => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rcases (u i).natAbs.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [max_eq_right (by exact_mod_cast h0)]
  simp only [e]
  obtain ⟨C, hC⟩ := h
  exact (ConvexMeasureNs88.tendsto_log_le_lem_10 ⟨C, hC.mono fun i hi => by simpa using hi⟩).1

theorem tendsto_log_abs_eq_lem_6 (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_abs_eventually_lem_2

theorem exp_abs_eventually_of_tendsto_log_lem {u : convexMeasureDef_58} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r)) (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.logDef_22 i) ≤ Real.exp (t * R.J i) := by
  have lim := (ConvexMeasureNs432.tendsto_log_eventually_lem_6.add h).add tendsto_eq_lem_508
  rw [zero_add, add_zero] at lim
  filter_upwards [lim.eventually_le_const ht, tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi matrix_eq_zero_lem_168
  rw [← add_div, ← add_div, div_le_iff₀ matrix_eq_zero_lem_168] at hi
  refine le_trans ?_ (Real.exp_le_exp.2 hi)
  rw [Real.exp_add, Real.exp_add, Real.exp_log matrix_eq_zero_lem_168, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  gcongr
  exact le_max_right _ _

theorem convex_measure_eq_lem_6306 {X : convexMeasureDef_416} (h : R.ConvexMeasureNs40 X R.logDef_22) (c : ℤ) : R.ConvexMeasurePermNs ((c : convexMeasureDef_58) • X) := fun ε hε => by
  refine ConvexMeasureNs1616.convex_measure_prop_of_abs_lem_28 h.IsPolynomialRingsLePred _ ?_
  filter_upwards [exp_abs_eventually_of_tendsto_log_lem (u := c) (tendsto_log_abs_eq_lem_6 c) hε, tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hi matrix_eq_zero_lem_168
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) matrix_eq_zero_lem_168

theorem convex_measure_eq_lem_1566 {σ : Type} [Fintype σ] {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) {α γ : σ} (coeff_ne_zero_of_val_lem : γ ≠ α)
    (u : convexMeasureDef_58) : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((CoreArithmeticInjNs2.map (Z α i)).prod (CoreArithmeticInjNs2.map ((u • Z γ) i))) :=
  ConvexMeasureNs678.convex_measure_eq_lem_2340 (V := fun _ : Unit => u • Z γ) (h.1 α) (fun _ i => (h.1 γ i).comp (u i * ·))
    ((h.convex_measure_prop_lem_722 α (fun _ : Unit => γ) fun _ => coeff_ne_zero_of_val_lem).comp (h.1 α) (fun _ => h.1 γ) fun _ i x => u i * x ()) ()

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureFramesNs
