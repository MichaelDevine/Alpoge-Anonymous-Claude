module

public import Proofs.ConvexMeasure.HeightsConvexMeasureExists
public import Proofs.ConvexMeasure.ConvexMeasureNs678ConvexMeasureAbs

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs678
open ConvexMeasureNs2052 ConvexMeasureNs1562

variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R) {σ : Type} [Fintype σ]

def only [DecidableEq σ] (n : ℕ) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 := if p.1 = α then top n t p.2 else 0

theorem convex_measure_eq_lem_6342 [DecidableEq σ] {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (only R.n t α) = W.ζ t (Z α) := W.convex_measure_eq_lem_376 h α (top R.n t)

theorem convex_measure_eq_zero_lem_338 {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) (t : ℝ≥0) (α : σ) : W.ζ t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, convex_measure_eq_lem_6342 W h t α⟩

theorem convex_measure_eq_zero_lem_330 {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) (s t : ℝ≥0) :
    tensorLiouvilleDef_126 (W.ζ s (Z α)) (W.ζ t (Z γ)) = 0 := by
  classical
  rw [← convex_measure_eq_lem_6342 W h, ← convex_measure_eq_lem_6342 W h, W.convex_measure_prop_of_sum_lem_8 h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [only, hδ, coeff_ne_zero_of_val_lem]
  · simp [only, hδ]

theorem convex_measure_eq_lem_3130 {X Y : convexMeasureDef_416} (h : ConvexMeasureNs1988 R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => top R.n t p.2) = W.ζ t X ⊞ W.ζ t Y := W.convex_measure_eq_lem_3824 h _

theorem convex_measure_eq_lem_4414 (X V : convexMeasureDef_416) (β : convexMeasureDef_58) :
    Function.update ![X, V] 0 (β • ![X, V] 0 + (1 : convexMeasureDef_58) • ![X, V] 1) = ![V + β • X, V] := by
  funext a
  fin_cases a
  · simp [add_comm]
  · simp

theorem convex_measure_prop_lem_1202 {X V : convexMeasureDef_416} (h : ConvexMeasureNs1988 R ![X, V]) {β : convexMeasureDef_58} (hβ : R.ConvexMeasureNs88 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.ConvexMeasureNs40 (V + β • X) z) : ConvexMeasureNs1988 R ![V + β • X, V] := by
  rw [← convex_measure_eq_lem_4414]
  exact h.wittSubspaceDef_454 zero_ne_one hβ h0 ⟨z, by simpa [add_comm] using hs⟩

theorem convex_measure_eq_lem_6270 {X V : convexMeasureDef_416} (h : ConvexMeasureNs1988 R ![X, V]) {β : convexMeasureDef_58} (hβ : R.ConvexMeasureNs88 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.ConvexMeasureNs40 (V + β • X) z) (t : ℝ≥0) :
    (W.ζ t (V + β • X) ⊞ W.ζ t V : W.X) = W.ζ t X ⊞ W.ζ t V := by
  rw [← convex_measure_eq_lem_3130 W h, ← convex_measure_eq_lem_3130 W (convex_measure_prop_lem_1202 h hβ h0 hs), ← convex_measure_eq_lem_4414]
  exact W.convex_measure_eq_lem_7280 _ 0 1 β 1 _ zero_ne_one h.1 h.2 hβ (abs_eq_lem_138 1) h0 ⟨z, by simpa [add_comm] using hs⟩
    fun _ => le_rfl

theorem convex_measure_le_lem_4278 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (t : ℝ≥0) (z x : W.X) : W.diff_deriv_eq_lem 𝔭 (t • z) x = t * W.diff_deriv_eq_lem 𝔭 z x := by
  rw [diff_deriv_eq_lem, diff_deriv_eq_lem, W.convex_measure_eq_lem_1024 _ _ _ _ h_step_hyp_14842, ConvexMeasureNs1358.convex_measure_eq_lem_5838, mul_sub]

theorem convex_measure_le_lem_1996 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {x' x'' ω : W.X} (h : tensorLiouvilleDef_126 x' ω ≤ tensorLiouvilleDef_126 x'' ω) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ≤ δ) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * δ * norm_integral_eq_of_measurable_lem ω + 4 * δ ^ 2 + 8 * W.diff_deriv_eq_lem 𝔭 ω x' := by
  refine (W.convex_measure_le_lem_808 h_step_hyp_14842 x' x'' ω h).trans ?_
  gcongr

structure ConvexMeasureNs1548 (R : ConvexMeasureNs2052) (𝔭 : CoreArithmeticNs226) (r : ℕ) (z : ℕ → ℕ → ℝ) (X L Y : convexMeasureDef_416) (val_fld_6270 submoduleZmodSubmoduleDef : ℕ → ℝ) (β : convexMeasureDef_58) : Prop where
  val_fld_3760 : R.ConvexMeasureNs40 X val_fld_6270
  val_fld_5660 : R.ConvexMeasureNs40 L submoduleZmodSubmoduleDef
  val_fld_3066 : ∀ i, Loc (Y i)
  exp : R.ConvexMeasureNs88 β
  ne : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0
  form : R.ConvexMeasureNs834 L (β • X + (𝔭.sumDef_10 ^ r) • Y)
  below : R.Below Y fun i => Real.exp (z r i) / R.J i
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (val_fld_6270 i) ≤ Real.exp (z 0 i)

variable {𝔭 : CoreArithmeticNs226} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : convexMeasureDef_416} {val_fld_6270 submoduleZmodSubmoduleDef : ℕ → ℝ} {β : convexMeasureDef_58}

theorem ConvexMeasureNs1548.core_arithmetic_eq_lem_236 (d : ConvexMeasureNs1548 R 𝔭 r z X L Y val_fld_6270 submoduleZmodSubmoduleDef β) (α i) : Loc (![X, L, Y] α i) := by
  fin_cases α
  exacts [d.val_fld_3760.1 () i, d.val_fld_5660.1 () i, d.val_fld_3066 i]

theorem ConvexMeasureNs1548.convex_measure_prop_lem_236 (d : ConvexMeasureNs1548 R 𝔭 r z X L Y val_fld_6270 submoduleZmodSubmoduleDef β) (hV : R.ConvexMeasureNs40 V (z 0))
    (hi : R.ConvexMeasureNs492 V ![X, L, Y]) : R.ConvexMeasureNs40 (V + β • X) (z 0) ∧ R.ConvexMeasureNs492 (V + β • X) ![X, L, Y] := by
  refine convex_measure_prop_of_exp_lem_12 hV d.core_arithmetic_eq_lem_236 hi β 0 (convex_measure_prop_of_abs_lem_28 d.val_fld_3760.IsPolynomialRingsLePred ?_)
  filter_upwards [d.matrix_linear_mem_of_mvpoly_poly_lem_134, ConvexMeasureIndexNs.exp_eventually_lem_2] with i hi matrix_eq_zero_lem_168
  rw [le_div_iff₀ matrix_eq_zero_lem_168]
  push_cast at hi
  linarith

theorem ConvexMeasureNs1548.convex_measure_prop_lem_526 (d : ConvexMeasureNs1548 R 𝔭 r z X L Y val_fld_6270 submoduleZmodSubmoduleDef β) (V : convexMeasureDef_416) :
    R.ConvexMeasureNs834 (V + L) (V + β • X + (𝔭.sumDef_10 ^ r) • Y) := by
  rw [add_assoc]
  exact convex_measure_eq_lem_4074 V d.form

theorem ConvexMeasureNs1548.sum_le_lem_816 (d : ConvexMeasureNs1548 R 𝔭 r z X L Y val_fld_6270 submoduleZmodSubmoduleDef β) (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) (hV : R.ConvexMeasureNs40 V (z 0))
    (hi : R.ConvexMeasureNs492 V ![X, L, Y]) : R.ConvexMeasureNs40 (V + β • X + (𝔭.sumDef_10 ^ r) • Y) (z 0) := by
  obtain ⟨hW, hi'⟩ := d.convex_measure_prop_lem_236 hV hi
  refine (convex_measure_prop_of_exp_lem_12 hW d.core_arithmetic_eq_lem_236 hi' _ 2 (convex_measure_prop_of_abs_lem_28 d.below ?_)).1
  filter_upwards [exp_le_lem_118 (abs_eventually_lem_34 𝔭) fun α hα => (hl.2 α hα).2, ConvexMeasureIndexNs.exp_eventually_lem_2] with i hi matrix_eq_zero_lem_168
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi matrix_eq_zero_lem_168.le

theorem ConvexMeasureNs1548.matrix_linear_eq_lem_192 (d : ConvexMeasureNs1548 R 𝔭 r z X L Y val_fld_6270 submoduleZmodSubmoduleDef β) (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hc : W.ConvexMeasureStruct78 𝔭 𝔖)
    (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) (hV : R.ConvexMeasureNs40 V (z 0)) (hi : R.ConvexMeasureNs492 V ![X, L, Y]) :
    dist (W.ν 𝔭 (W.ζ r X ⊞ W.ζ r V)) (W.ν 𝔭 (W.ζ r L ⊞ W.ζ r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.matrix_linear_ne_zero_lem_38 + 8 * r * W.diff_deriv_eq_lem 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  obtain ⟨hW, hi'⟩ := d.convex_measure_prop_lem_236 hV hi
  have hsum := d.sum_le_lem_816 W hl hV hi
  have h_step_hyp_27912 : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).mvpoly_poly_eq_lem_28 (d.val_fld_5660.1 () i)).comp fun c => c.1 + c.2
  have h_subset_hyp_122 : R.ConvexMeasureNs40 (V + (1 : convexMeasureDef_58) • L) (z 0) := by
    rw [one_smul]
    exact convex_measure_prop_lem_876 hsum h_step_hyp_27912 (d.convex_measure_prop_lem_526 V).symm
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : convexMeasureDef_58) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  have combinatorics_graph_mem_lem_228 : ConvexMeasureNs1988 R ![X, V] := .convex_measure_eq_lem_6540 (convex_measure_eq_lem_4558 (convex_measure_prop_lem_512 hV d.core_arithmetic_eq_lem_236 hi 0 d.val_fld_3760))
  have fL : ConvexMeasureNs1988 R ![L, V] := .convex_measure_eq_lem_6540 (convex_measure_eq_lem_4558 (convex_measure_prop_lem_512 hV d.core_arithmetic_eq_lem_236 hi 1 d.val_fld_5660))
  have h5 := W.convex_measure_le_of_exp_lem h_step_hyp_14842 hc hl hW d.val_fld_3066 (convex_measure_eq_lem_2340 (hW.1 ()) d.core_arithmetic_eq_lem_236 hi' 2) d.below
  have e : W.ζ r (V + β • X + (𝔭.sumDef_10 ^ r) • Y) = W.ζ r (V + (1 : convexMeasureDef_58) • L) := by
    rw [one_smul]
    exact W.convex_measure_eq_lem_920 _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => h_step_hyp_27912) fun _ => (d.convex_measure_prop_lem_526 V).symm
  rw [e] at h5
  have p₁ : tensorLiouvilleDef_126 (W.ζ r (V + β • X)) (W.ζ r V) = 0 := convex_measure_eq_zero_lem_330 W (convex_measure_prop_lem_1202 combinatorics_graph_mem_lem_228 d.exp d.ne hW) zero_ne_one r r
  have p₂ : tensorLiouvilleDef_126 (W.ζ r (V + (1 : convexMeasureDef_58) • L)) (W.ζ r V) = 0 :=
    convex_measure_eq_zero_lem_330 W (convex_measure_prop_lem_1202 fL (abs_eq_lem_138 1) h1 h_subset_hyp_122) zero_ne_one r r
  have h4 := convex_measure_le_lem_1996 W h_step_hyp_14842 (p₁.trans p₂.symm).le h5
  rw [convex_measure_eq_lem_6270 W combinatorics_graph_mem_lem_228 d.exp d.ne hW, convex_measure_eq_lem_6270 W fL (β := 1) (abs_eq_lem_138 1) h1 h_subset_hyp_122, W.convex_measure_eq_lem_6328 hV] at h4
  refine h4.trans_eq ?_
  have hz : √W.matrix_linear_ne_zero_lem_38 ^ 2 = W.matrix_linear_ne_zero_lem_38 := Real.sq_sqrt (mul_nonneg R.n.cast_nonneg W.val_fld_4552.le)
  rw [W.convex_measure_eq_lem_1530 hV r, convex_measure_le_lem_4278 W h_step_hyp_14842, NNReal.coe_natCast]
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz

theorem convex_measure_eq_lem_2994 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {V' : convexMeasureDef_416} {v} (h : R.ConvexMeasureNs52 ![V, X] ![v, val_fld_6270]) (h' : R.ConvexMeasureNs52 ![V', X] ![v, val_fld_6270])
    (hs : R.ConvexMeasureNs40 (V + β • X) v) (t : ℝ≥0) :
    W.diff_deriv_eq_lem 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.diff_deriv_eq_lem 𝔭 (W.ζ 1 V) (W.ζ t (V + β • X)) := by
  obtain ⟨g, hg⟩ := W.core_arithmetic_eq_lem_90 h.1 h'.1 (h.convex_measure_eq_lem_3530 h')
  have e₁ : g • W.ζ 1 V = W.ζ 1 V' := hg (fun (_ : Unit) _ x => x 0) (fun _ => ⟨v, h.core_arithmetic_prop_lem_3572 0⟩) _
  have e₂ : g • W.ζ t (V + β • X) = W.ζ t (V' + β • X) :=
    hg (fun (_ : Unit) i x => x 0 + β i * x 1) (fun _ => ⟨v, hs⟩) _
  rw [← e₁, ← e₂, W.convex_measure_eq_zero_lem_318 h_step_hyp_14842]

theorem convex_measure_le_lem_2458 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hc : W.ConvexMeasureStruct78 𝔭 𝔖) (hX : R.ConvexMeasureNs40 X val_fld_6270) (hL : R.ConvexMeasureNs40 L submoduleZmodSubmoduleDef)
    (hX' : val_fld_6270 ∈ 𝔖) (hL' : submoduleZmodSubmoduleDef ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (core_arithmetic_eq_lem_15176 : R.ConvexMeasureNs764 v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.ConvexMeasureNs40 V v → R.ConvexMeasureNs492 V ![X, L, Y] →
      dist (W.ν 𝔭 (W.ζ t X ⊞ W.ζ t V)) (W.ν 𝔭 (W.ζ t L ⊞ W.ζ t V)) ≤ e) :
    dist (W.ν 𝔭 (W.ζ t X)) (W.ν 𝔭 (W.ζ t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.convex_measure_prop_lem_412 h_step_hyp_14842 _ _ e (t * √W.matrix_linear_ne_zero_lem_38) fun m => ?_
  obtain ⟨V, hV, hi, h_step_hyp_41566⟩ := convex_measure_eq_lem_696 l (w := fun _ : Fin m => v) fun _ => core_arithmetic_eq_lem_15176
  have mvpoly_poly_coeff_le_lem_128 : R.ConvexMeasureNs52 (Sum.elim (fun _ : Unit => X) V) _ := h_step_hyp_41566 (fun _ _ x => x 0) _ hX
  have artinGaloisDef_1328 : R.ConvexMeasureNs52 (Sum.elim (fun _ : Unit => L) V) _ := h_step_hyp_41566 (fun _ _ x => x 1) _ hL
  have combinatorics_graph_mem_lem_228 := ConvexMeasureNs1988.convex_measure_eq_lem_6540 mvpoly_poly_coeff_le_lem_128
  have fL := ConvexMeasureNs1988.convex_measure_eq_lem_6540 artinGaloisDef_1328
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, only R.n t (.inl ()), only R.n t (.inl ()),
    fun l => only R.n t (.inr l), fun l => only R.n t (.inr l), combinatorics_graph_mem_lem_228, fL,
    hc _ _ mvpoly_poly_coeff_le_lem_128 (by rintro (_ | _) <;> assumption), hc _ _ artinGaloisDef_1328 (by rintro (_ | _) <;> assumption),
    convex_measure_eq_lem_6342 W combinatorics_graph_mem_lem_228 t _, convex_measure_eq_lem_6342 W fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [convex_measure_eq_lem_6342 W combinatorics_graph_mem_lem_228, convex_measure_eq_lem_6342 W fL]
    rfl
  · rw [convex_measure_eq_lem_6342 W combinatorics_graph_mem_lem_228]
    exact (W.convex_measure_eq_lem_6328 (hV.core_arithmetic_prop_lem_3572 k) t).le
  · simp only [convex_measure_eq_lem_6342 W combinatorics_graph_mem_lem_228]
    exact convex_measure_eq_zero_lem_330 W combinatorics_graph_mem_lem_228 (Sum.inr_injective.ne hk) t t
  · rw [W.convex_measure_eq_lem_4970 combinatorics_graph_mem_lem_228, W.convex_measure_eq_lem_4970 fL, convex_measure_eq_lem_6342 W combinatorics_graph_mem_lem_228, convex_measure_eq_lem_6342 W combinatorics_graph_mem_lem_228, convex_measure_eq_lem_6342 W fL, convex_measure_eq_lem_6342 W fL]
    exact h (V k) (hV.core_arithmetic_prop_lem_3572 k) (convex_measure_prop_lem_768 (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)

end PlacedTensorLiouville.Heights.ConvexMeasureNs678
