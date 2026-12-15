module

public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart13
public import Proofs.ConvexMeasure.HeightsCoreArithmeticLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs678OnlyPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs182
open ConvexMeasureNs2052 ConvexMeasureNs1562 ConvexMeasureNs678

variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R) {σ : Type} [Fintype σ] (o : Fin R.n)

def convexMeasureDef_494 [DecidableEq σ] {n : ℕ} (o : Fin n) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 :=
  if p.1 = α then artinGaloisDef_1548 o t p.2 else 0

theorem convex_measure_eq_lem_2880 [DecidableEq σ] {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (convexMeasureDef_494 o t α) = W.convexMeasureDef_824 o t (Z α) :=
  W.convex_measure_eq_lem_376 h α (artinGaloisDef_1548 o t)

theorem convex_measure_eq_zero_lem_744 {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) (s t : ℝ≥0) :
    tensorLiouvilleDef_126 (W.convexMeasureDef_824 o s (Z α)) (W.convexMeasureDef_824 o t (Z γ)) = 0 := by
  classical
  rw [← convex_measure_eq_lem_2880 W o h s α, ← convex_measure_eq_lem_2880 W o h t γ, W.convex_measure_prop_of_sum_lem_8 h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α <;> simp [convexMeasureDef_494, hδ, coeff_ne_zero_of_val_lem]

theorem convex_measure_eq_lem_6428 {X Y : convexMeasureDef_416} (h : ConvexMeasureNs1988 R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => artinGaloisDef_1548 o t p.2) = W.convexMeasureDef_824 o t X ⊞ W.convexMeasureDef_824 o t Y :=
  W.convex_measure_eq_lem_3824 h _

theorem convex_measure_eq_lem_3010 {X V : convexMeasureDef_416} (h : ConvexMeasureNs1988 R ![X, V]) {z}
    (hs : R.ConvexMeasureNs40 (V + (1 : convexMeasureDef_58) • X) z) (t : ℝ≥0) :
    (W.convexMeasureDef_824 o t (V + (1 : convexMeasureDef_58) • X) ⊞ W.convexMeasureDef_824 o t V : W.X) = W.convexMeasureDef_824 o t X ⊞ W.convexMeasureDef_824 o t V := by
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : convexMeasureDef_58) i ≠ 0 := .of_forall fun _ => one_ne_zero
  rw [← convex_measure_eq_lem_6428 W o h, ← convex_measure_eq_lem_6428 W o (convex_measure_prop_lem_1202 h (β := 1) (abs_eq_lem_138 1) h1 hs),
    ← convex_measure_eq_lem_4414]
  exact W.convex_measure_eq_lem_7280 _ 0 1 1 1 _ zero_ne_one h.1 h.2 (abs_eq_lem_138 1) (abs_eq_lem_138 1) h1
    ⟨z, by simpa [add_comm] using hs⟩ fun _ => le_rfl

theorem convex_measure_eventually_lem_64 : 0 ≤ W.matrix_linear_ne_zero_lem_38 :=
  mul_nonneg (Nat.cast_nonneg _) W.val_fld_4552.le

variable {𝔭 : CoreArithmeticNs226} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : convexMeasureDef_416} {val_fld_6270 submoduleZmodSubmoduleDef : ℕ → ℝ}

theorem convex_measure_le_lem_3714 (d : ConvexMeasureNs1548 R 𝔭 r z X L Y val_fld_6270 submoduleZmodSubmoduleDef 1) (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hc : W.ConvexMeasureStruct78 𝔭 𝔖)
    (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) (hV : R.ConvexMeasureNs40 V (z 0)) (hi : R.ConvexMeasureNs492 V ![X, L, Y])
    (hcd : W.diff_deriv_eq_lem 𝔭 (W.convexMeasureDef_824 o r V) (W.convexMeasureDef_824 o r (V + (1 : convexMeasureDef_58) • X)) = 0) :
    dist (W.ν 𝔭 (W.convexMeasureDef_824 o r X ⊞ W.convexMeasureDef_824 o r V)) (W.ν 𝔭 (W.convexMeasureDef_824 o r L ⊞ W.convexMeasureDef_824 o r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.matrix_linear_ne_zero_lem_38 := by
  obtain ⟨hW, hi'⟩ := d.convex_measure_prop_lem_236 hV hi
  have hsum := d.sum_le_lem_816 W hl hV hi
  have h_step_hyp_27912 : ∀ i, Loc ((V + L) i) := fun i =>
    ((hV.1 () i).mvpoly_poly_eq_lem_28 (d.val_fld_5660.1 () i)).comp fun c => c.1 + c.2
  have h_subset_hyp_122 : R.ConvexMeasureNs40 (V + (1 : convexMeasureDef_58) • L) (z 0) := by
    rw [one_smul]
    exact convex_measure_prop_lem_876 hsum h_step_hyp_27912 (d.convex_measure_prop_lem_526 V).symm
  have combinatorics_graph_mem_lem_228 : ConvexMeasureNs1988 R ![X, V] := .convex_measure_eq_lem_6540 (convex_measure_eq_lem_4558 (convex_measure_prop_lem_512 hV d.core_arithmetic_eq_lem_236 hi 0 d.val_fld_3760))
  have fL : ConvexMeasureNs1988 R ![L, V] := .convex_measure_eq_lem_6540 (convex_measure_eq_lem_4558 (convex_measure_prop_lem_512 hV d.core_arithmetic_eq_lem_236 hi 1 d.val_fld_5660))
  have hloc := W.convex_measure_le_of_exp_lem_12 (o := o) h_step_hyp_14842 hc hl hW d.val_fld_3066
    (convex_measure_eq_lem_2340 (hW.1 ()) d.core_arithmetic_eq_lem_236 hi' 2) d.below
  have e : W.convexMeasureDef_824 o r (V + (1 : convexMeasureDef_58) • X + (𝔭.sumDef_10 ^ r) • Y) = W.convexMeasureDef_824 o r (V + L) :=
    W.convex_measure_eq_lem_920 _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => h_step_hyp_27912) fun _ => (d.convex_measure_prop_lem_526 V).symm
  rw [e, ← one_smul convexMeasureDef_58 L] at hloc
  have key := convex_measure_le_lem_1996 W h_step_hyp_14842
    ((convex_measure_eq_zero_lem_744 W o (convex_measure_prop_lem_1202 combinatorics_graph_mem_lem_228 d.exp d.ne hW) zero_ne_one r r).trans
    (convex_measure_eq_zero_lem_744 W o (convex_measure_prop_lem_1202 fL (β := 1) (abs_eq_lem_138 1) (.of_forall fun _ => one_ne_zero) h_subset_hyp_122)
      zero_ne_one r r).symm).le hloc
  dsimp at key
  rw [convex_measure_eq_lem_3010 W o combinatorics_graph_mem_lem_228 hW, convex_measure_eq_lem_3010 W o fL h_subset_hyp_122, hcd, mul_zero, add_zero] at key
  have hN := W.convex_measure_le_lem_2914 (o := o) hV r
  rw [NNReal.coe_natCast] at hN
  have ho : ((o : ℕ) : ℝ) ≤ R.n := by exact_mod_cast o.2.le
  have hs : √W.matrix_linear_ne_zero_lem_38 ^ 2 = W.matrix_linear_ne_zero_lem_38 := Real.sq_sqrt (convex_measure_eventually_lem_64 W)
  refine key.trans ?_
  calc _ ≤ 8 * (4 * (o : ℕ) * √W.matrix_linear_ne_zero_lem_38) * (r * √W.matrix_linear_ne_zero_lem_38) + 4 * (4 * (o : ℕ) * √W.matrix_linear_ne_zero_lem_38) ^ 2 := by
        gcongr
    _ = (32 * (o : ℕ) * r + 64 * ((o : ℕ) : ℝ) ^ 2) * W.matrix_linear_ne_zero_lem_38 := by
        linear_combination (32 * ((o : ℕ) : ℝ) * r + 64 * ((o : ℕ) : ℝ) ^ 2) * hs
    _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) (convex_measure_eventually_lem_64 W)

theorem convex_measure_le_lem_4328 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hc : W.ConvexMeasureStruct78 𝔭 𝔖) (hX : R.ConvexMeasureNs40 X val_fld_6270)
    (hL : R.ConvexMeasureNs40 L submoduleZmodSubmoduleDef) (hX' : val_fld_6270 ∈ 𝔖) (hL' : submoduleZmodSubmoduleDef ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v}
    (core_arithmetic_eq_lem_15176 : R.ConvexMeasureNs764 v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.ConvexMeasureNs40 V v → R.ConvexMeasureNs492 V ![X, L, Y] →
      dist (W.ν 𝔭 (W.convexMeasureDef_824 o t X ⊞ W.convexMeasureDef_824 o t V)) (W.ν 𝔭 (W.convexMeasureDef_824 o t L ⊞ W.convexMeasureDef_824 o t V)) ≤ e) :
    dist (W.ν 𝔭 (W.convexMeasureDef_824 o t X)) (W.ν 𝔭 (W.convexMeasureDef_824 o t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.convex_measure_prop_lem_412 h_step_hyp_14842 _ _ e (t * √W.matrix_linear_ne_zero_lem_38) fun m => ?_
  obtain ⟨V, hV, hi, h_step_hyp_41566⟩ := convex_measure_eq_lem_696 l (w := fun _ : Fin m => v) fun _ => core_arithmetic_eq_lem_15176
  have mvpoly_poly_coeff_le_lem_128 : R.ConvexMeasureNs52 (Sum.elim (fun _ : Unit => X) V) _ := h_step_hyp_41566 (fun _ _ x => x 0) _ hX
  have artinGaloisDef_1328 : R.ConvexMeasureNs52 (Sum.elim (fun _ : Unit => L) V) _ := h_step_hyp_41566 (fun _ _ x => x 1) _ hL
  have combinatorics_graph_mem_lem_228 := ConvexMeasureNs1988.convex_measure_eq_lem_6540 mvpoly_poly_coeff_le_lem_128
  have fL := ConvexMeasureNs1988.convex_measure_eq_lem_6540 artinGaloisDef_1328
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, convexMeasureDef_494 o t (.inl ()), convexMeasureDef_494 o t (.inl ()),
    fun k => convexMeasureDef_494 o t (.inr k), fun k => convexMeasureDef_494 o t (.inr k), combinatorics_graph_mem_lem_228, fL,
    hc _ _ mvpoly_poly_coeff_le_lem_128 (by rintro (_ | _) <;> assumption), hc _ _ artinGaloisDef_1328 (by rintro (_ | _) <;> assumption),
    convex_measure_eq_lem_2880 W o combinatorics_graph_mem_lem_228 t _, convex_measure_eq_lem_2880 W o fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_,
    fun k => ?_⟩
  · simp only [convex_measure_eq_lem_2880 W o combinatorics_graph_mem_lem_228, convex_measure_eq_lem_2880 W o fL]
    rfl
  · rw [convex_measure_eq_lem_2880 W o combinatorics_graph_mem_lem_228]
    exact W.convex_measure_le_lem_2914 (hV.core_arithmetic_prop_lem_3572 k) t
  · simp only [convex_measure_eq_lem_2880 W o combinatorics_graph_mem_lem_228]
    exact convex_measure_eq_zero_lem_744 W o combinatorics_graph_mem_lem_228 (Sum.inr_injective.ne hk) t t
  · simp only [W.convex_measure_eq_lem_4970 combinatorics_graph_mem_lem_228, W.convex_measure_eq_lem_4970 fL, convex_measure_eq_lem_2880 W o combinatorics_graph_mem_lem_228, convex_measure_eq_lem_2880 W o fL]
    exact h (V k) (hV.core_arithmetic_prop_lem_3572 k) (convex_measure_prop_lem_768 (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)

theorem convex_measure_eventually_lem_12 {z : ℕ → ℝ} (h : TowerConstants R 𝔖 z) : z ∈ 𝔖 := by
  simpa using h 0

theorem convex_measure_eq_lem_6700 {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i)
    (hg : W.CoreArithmeticNs3170 𝔖 P) {z} (hz : TowerConstants R 𝔖 z) (hs : R.ConvexMeasureNs764 z) (r : ℕ) :
    W.IsPrimePrimeEqPred (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * IsConvexMeasureEqZeroPred14 R i := by
  refine ⟨fun α _ => ⟨hz _, log_eventually_lem hs _⟩, fun α hα => ?_⟩
  have e : ∀ i, 1 ≤ R.J i → Real.exp (z i + (r + 1 - α : ℕ) * IsConvexMeasureEqZeroPred14 R i) =
      2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * IsConvexMeasureEqZeroPred14 R i) := fun i matrix_eq_zero_lem_168 => by
    rw [← tendsto_exp_eq_lem matrix_eq_zero_lem_168, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) ?_, ?_⟩
  · filter_upwards [tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i matrix_eq_zero_lem_168
    exact (e i matrix_eq_zero_lem_168).ge
  · filter_upwards [hP, tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hPi matrix_eq_zero_lem_168
    have hm : ((CoreArithmeticNs226.fin P).sumDef_10 i : ℝ) = P i := by simp [CoreArithmeticNs226.sumDef_10]
    have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.matrix_linear_mem_lem_464 hPi matrix_eq_zero_lem_168).2.2.2
    rw [e i matrix_eq_zero_lem_168, hm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hJ2 : R.J i ≤ R.J i ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hle (zero_le_one.trans matrix_eq_zero_lem_168),
      mul_le_mul_of_nonneg_right hJ2 (Nat.cast_nonneg (α := ℝ) (R.P₀ i))]

theorem exp_eventually_lem_4 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * IsConvexMeasureEqZeroPred14 R i) := by
  filter_upwards [tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i matrix_eq_zero_lem_168
  have h2 : 2 * R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i := by
    nlinarith [mul_le_mul_of_nonneg_left (convex_measure_le_lem_246 matrix_eq_zero_lem_168) (sq_nonneg (R.J i))]
  rw [Real.exp_add, Real.exp_nat_mul, tendsto_exp_eq_lem matrix_eq_zero_lem_168, mul_comm (Real.exp _)]
  gcongr
  exact h2.trans (le_self_pow₀ (exp_le_lem_310 matrix_eq_zero_lem_168) (by omega))

theorem convex_measure_eq_lem_904 {P : ℕ → ℕ} {x} {X₂ : convexMeasureDef_416} (h : R.ConvexMeasureNs40 X x)
    (h₂ : R.ConvexMeasureNs40 X₂ x) (hc : R.IsAbsEqPred2 (fun i => P i ^ r) X X₂) :
    ConvexMeasureNs1548 R (.fin P) r (fun α i => x i + (r + 1 - α : ℕ) * IsConvexMeasureEqZeroPred14 R i) X X₂
      (coreArithmeticDef_68 (fun i => P i ^ r) X X₂) x x 1 := by
  refine ⟨h, h₂, convex_measure_prop_lem_1372 _ (h.1 ()) (h₂.1 ()), abs_eq_lem_138 1, .of_forall fun _ => one_ne_zero,
    ?_, convex_measure_prop_of_exp_lem_14 _ h h₂ ?_, ?_⟩
  · rw [one_smul]
    convert exp_eventually_lem_6 hc using 3
    funext i
    simp [CoreArithmeticNs226.sumDef_10]
  · filter_upwards [exp_eventually_lem_4 (R := R) x (k := r + 1 - r) (by omega),
      tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hi matrix_eq_zero_lem_168
    rw [le_div_iff₀ (by linarith)]
    linarith
  · filter_upwards [exp_eventually_lem_4 (R := R) x (k := r + 1 - 0) (by omega),
      tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hi matrix_eq_zero_lem_168
    have := mul_pos (show 0 < R.J i by linarith) (Real.exp_pos (x i))
    simp only [Pi.one_apply, Int.cast_one, abs_one, mul_one]
    linarith

theorem convex_measure_le_lem_3890 {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i)
    (hg : W.CoreArithmeticNs3170 𝔖 P) {x} (hx : TowerConstants R 𝔖 x) {X₂ : convexMeasureDef_416} (h : R.ConvexMeasureNs40 X x)
    (h₂ : R.ConvexMeasureNs40 X₂ x) (r : ℕ) (hc : R.IsAbsEqPred2 (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.convexMeasureDef_824 o r X)) (W.ν (.fin P) (W.convexMeasureDef_824 o r X₂)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.matrix_linear_ne_zero_lem_38 := by
  have hl := convex_measure_eq_lem_6700 W hP hg hx (h.2.1 ()) r
  have d := convex_measure_eq_lem_904 (P := P) (r := r) h h₂ hc
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.matrix_linear_ne_zero_lem_38 := mul_nonneg (by positivity) (convex_measure_eventually_lem_64 W)
  obtain ⟨h_step_hyp_21172, h_step_hyp_51544⟩ := hl.1 0 r.zero_le
  refine (Real.le_sqrt dist_nonneg h0).1 <| convex_measure_le_lem_4328 W o (core_arithmetic_eq_lem_7640 hP) hg.1 h h₂
    (convex_measure_eventually_lem_12 hx) (convex_measure_eventually_lem_12 hx) d.val_fld_3066 h_step_hyp_51544 h_step_hyp_21172 r fun V hV hi => Real.le_sqrt_of_sq_le ?_
  have coreArithmeticDef_800 : R.ConvexMeasureNs52 ![V, X] _ := convex_measure_prop_lem_512 hV d.core_arithmetic_eq_lem_236 hi 0 h
  have lin_indep_exists_lem : ConvexMeasureNs1988 R ![V + (1 : convexMeasureDef_58) • X, V] :=
    convex_measure_prop_lem_1202 (.convex_measure_eq_lem_6540 (convex_measure_eq_lem_4558 coreArithmeticDef_800)) d.exp d.ne (d.convex_measure_prop_lem_236 hV hi).1
  rw [one_smul] at lin_indep_exists_lem
  have clean := hg.2.1 _ _ coreArithmeticDef_800 (Fin.forall_fin_two.2 ⟨h_step_hyp_21172, convex_measure_eventually_lem_12 hx⟩)
    (d.matrix_linear_mem_of_mvpoly_poly_lem_134.mono fun i hi => by simpa using hi)
  refine convex_measure_le_lem_3714 W o d (core_arithmetic_eq_lem_7640 hP) hg.1 hl hV hi ?_
  rw [one_smul]
  exact clean _ (W.convex_measure_eq_zero_lem_148 (o := o) lin_indep_exists_lem r 0) _ (W.convex_measure_eq_zero_lem_148 (o := o) lin_indep_exists_lem r 1)
end PlacedTensorLiouville.Heights.ConvexMeasureNs182
