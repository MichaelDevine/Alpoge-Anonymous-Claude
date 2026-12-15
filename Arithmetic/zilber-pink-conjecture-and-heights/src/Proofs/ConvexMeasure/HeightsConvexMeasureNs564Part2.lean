module
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart5
import Proofs.ConvexMeasure.ConvexMeasureNs432TendstoLogEventuallyPart2
import Proofs.ConvexMeasure.ConvexMeasureNs432ConvexMeasureEqPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

namespace ConvexMeasureNs2052
open ConvexMeasureIndexNs ConvexMeasureNs432
variable {R : ConvexMeasureNs2052} {κ τ : Type} [Fintype κ] [Fintype τ]
structure ConvexMeasureNs564 (R : ConvexMeasureNs2052) (X Y : κ → convexMeasureDef_416) (W : τ → convexMeasureDef_416) (x y : ℕ → ℝ) (w : τ → ℕ → ℝ) (u : ℕ → ℕ) : Prop where
  val_fld_160 : R.ConvexMeasureNs52 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w))
  idealDef_14 : ∀ᶠ i in (R.U : Filter ℕ), x i = y i + 2 * Real.log (R.J i)
  log_eventually_fld : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i ∧ Real.log (u i) + Real.log (R.J i) ≤ y i
  depth : 0 < R.matrix_linear_le_lem_4 fun i => Real.log (u i)
  val_fld_2912 : R.ConvexMeasureNs764 y
  size : R.ConvexMeasureNs764 fun i => x i + Real.log (u i)
variable {X Y : κ → convexMeasureDef_416} {W : τ → convexMeasureDef_416} {x y w u}
private theorem ConvexMeasureNs564.tendsto_log_eq_lem_36 (h : R.ConvexMeasureNs564 X Y W x y w u) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 fun i => Real.log (u i))) := by
  obtain ⟨c, -, hc⟩ := h.val_fld_2912.2
  refine tendsto_prop_of_abs_lem (C := c) ?_
  filter_upwards [h.log_eventually_fld, hc, log_exp_eventually_lem (R := R), exp_eventually_lem_2] with i hu hy hl matrix_eq_zero_lem_168
  have h0 : 0 ≤ Real.log (u i) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ u i))
  rw [abs_of_nonneg (div_nonneg h0 matrix_eq_zero_lem_168.le), div_le_iff₀ matrix_eq_zero_lem_168]
  linarith [hu.2]
private theorem ConvexMeasureNs564.tendsto_eq_lem_202 (h : R.ConvexMeasureNs564 X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 y)) := by
  have := h.val_fld_2912.tendsto_prop_of_matrix_lem.add ((tendsto_log_eventually_lem_6 (R := R)).const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [h.idealDef_14] with i hi
  rw [hi, add_div, mul_div_assoc]
private theorem ConvexMeasureNs564.tendsto_log_eq_lem (h : R.ConvexMeasureNs564 X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.matrix_linear_le_lem_4 fun i => Real.log (u i))) :=
  (hz.add h.tendsto_log_eq_lem_36).congr fun _ => (add_div _ _ _).symm
private theorem ConvexMeasureNs564.tendsto_log_eq_lem_2 (h : R.ConvexMeasureNs564 X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.matrix_linear_le_lem_4 fun i => Real.log (u i))) :=
  (hz.sub h.tendsto_log_eq_lem_36).congr fun _ => (sub_div _ _ _).symm
private theorem ConvexMeasureNs564.core_arithmetic_exists_lem_20 (h : R.ConvexMeasureNs564 X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i ∧ 1 ≤ R.J i ∧
    2 ≤ u i ∧ 0 ≤ Real.log (R.J i) ∧ R.J i * u i ≤ Real.exp (y i) ∧ Real.exp (x i) = Real.exp (y i) * R.J i ^ 2 := by
  filter_upwards [h.log_eventually_fld, h.idealDef_14, exp_eventually_lem_2, log_exp_eventually_lem] with i hu hx matrix_eq_zero_lem_168 hl
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast (by omega : 0 < u i)
  have h1 := Real.add_one_le_exp (Real.log (R.J i))
  rw [Real.exp_log matrix_eq_zero_lem_168] at h1
  refine ⟨matrix_eq_zero_lem_168, by linarith, hu.1, by linarith, ?_, ?_⟩
  · calc R.J i * u i = Real.exp (Real.log (u i) + Real.log (R.J i)) := by
          rw [Real.exp_add, Real.exp_log hu0, Real.exp_log matrix_eq_zero_lem_168, mul_comm]
      _ ≤ Real.exp (y i) := Real.exp_le_exp.2 hu.2
  · rw [hx, Real.exp_add, show 2 * Real.log (R.J i) = Real.log (R.J i) + Real.log (R.J i) by ring,
      Real.exp_add, Real.exp_log matrix_eq_zero_lem_168, sq]
private theorem ConvexMeasureNs564.exp_eventually_lem_20 (h : R.ConvexMeasureNs564 X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.core_arithmetic_exists_lem_20] with i ⟨matrix_eq_zero_lem_168, hJ1, hu, _, hy, hx⟩
  refine ⟨by omega, hy, ?_⟩
  have hu' : (2 : ℝ) ≤ u i := by exact_mod_cast hu
  rw [hx, Nat.cast_one, one_mul]
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (u i : ℝ) * R.J i by nlinarith) (Real.exp_pos (y i)).le]
private theorem ConvexMeasureNs564.exp_eventually_lem (h : R.ConvexMeasureNs564 X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h1 := h.tendsto_log_eq_lem_36.eventually (lt_mem_nhds (half_lt_self h.depth))
  have h2 := (tendsto_log_eventually_lem_6 (R := R)).eventually (gt_mem_nhds (show (0 : ℝ) < (R.matrix_linear_le_lem_4 fun i => Real.log (u i)) / 6 by
    linarith [h.depth]))
  filter_upwards [h.core_arithmetic_exists_lem_20, h1, h2] with i ⟨matrix_eq_zero_lem_168, hJ1, hu, hl, hy, hx⟩ h1 h2
  rw [lt_div_iff₀ matrix_eq_zero_lem_168] at h1
  rw [div_lt_iff₀ matrix_eq_zero_lem_168] at h2
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast (by omega : 0 < u i)
  have h3 : R.J i ^ 3 ≤ u i := by
    have e : Real.exp (Real.log (R.J i) + Real.log (R.J i) + Real.log (R.J i)) = R.J i ^ 3 := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log matrix_eq_zero_lem_168]
      ring
    rw [← e, ← Real.exp_log hu0]
    exact Real.exp_le_exp.2 (by linarith)
  have := Real.exp_pos (y i)
  refine ⟨by omega, ?_, ?_⟩
  · rw [hx]
    exact hy.trans (le_mul_of_one_le_right this.le (one_le_pow₀ hJ1))
  · rw [hx, Nat.cast_one, one_mul]
    calc R.J i * (Real.exp (y i) * R.J i ^ 2) = R.J i ^ 3 * Real.exp (y i) := by ring
      _ ≤ u i * Real.exp (y i) := mul_le_mul_of_nonneg_right h3 this.le
private theorem ConvexMeasureNs564.log_eq_lem_128 (h : R.ConvexMeasureNs564 X Y W x y w u) : R.ConvexMeasureNs764 fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hc'⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.val_fld_2912.1, h.core_arithmetic_exists_lem_20] with i hy ⟨_, _, hu, _⟩
    have := Real.log_nonneg (show (1 : ℝ) ≤ u i by exact_mod_cast (by omega : 1 ≤ u i))
    linarith
  · filter_upwards [hc', h.idealDef_14, h.core_arithmetic_exists_lem_20] with i h1 h2 ⟨_, _, _, hl, _⟩
    linarith
private theorem log_eq_lem_208 (Z : convexMeasureDef_416) : IsAbelianHeightsLePred24 (fun _ => 1) • Z = Z := funext fun _ => funext fun _ => by simp

theorem ConvexMeasureNs564.log_eq_lem_48 (h : R.ConvexMeasureNs564 X Y W x y w u) (k : κ) :
    R.ConvexMeasureNs40 (X k + IsAbelianHeightsLePred24 u • Y k) fun i => y i + Real.log (u i) := by
  have := log_eq_of_exp_lem_2 h.val_fld_160 (α := Sum.inr (Sum.inl k)) (γ := Sum.inl k) (by simp) (a := fun _ => 1) (c := u)
    (Eventually.of_forall fun i => Nat.coprime_one_left _) h.exp_eventually_lem h.log_eq_lem_128
  rw [log_eq_lem_208, add_comm] at this
  exact this
theorem ConvexMeasureNs564.log_eq_lem_22 (h : R.ConvexMeasureNs564 X Y W x y w u) (k : κ) :
    R.ConvexMeasureNs40 (IsAbelianHeightsLePred24 u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := log_eq_of_exp_lem_2 h.val_fld_160 (α := Sum.inl k) (γ := Sum.inr (Sum.inl k)) (by simp) (a := fun _ => 1) (c := u)
    (Eventually.of_forall fun i => Nat.coprime_one_left _) h.exp_eventually_lem_20 h.size
  rw [log_eq_lem_208] at this
  exact this
theorem ConvexMeasureNs564.log_le_lem_564 (h : R.ConvexMeasureNs564 X Y W x y w u) : R.matrix_linear_le_lem_4 (fun i => Real.log (u i)) ≤ R.matrix_linear_le_lem_4 y ∧ R.matrix_linear_le_lem_4 x = R.matrix_linear_le_lem_4 y ∧
    R.matrix_linear_le_lem_4 (fun i => x i + Real.log (u i)) = R.matrix_linear_le_lem_4 y + R.matrix_linear_le_lem_4 (fun i => Real.log (u i)) ∧
    R.matrix_linear_le_lem_4 (fun i => y i + Real.log (u i)) = R.matrix_linear_le_lem_4 y + R.matrix_linear_le_lem_4 fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.tendsto_log_eq_lem_36 h.val_fld_2912.tendsto_prop_of_matrix_lem ?_, artin_galois_eventually_lem_6 h.tendsto_eq_lem_202,
    artin_galois_eventually_lem_6 (h.tendsto_log_eq_lem h.tendsto_eq_lem_202), artin_galois_eventually_lem_6 (h.tendsto_log_eq_lem h.val_fld_2912.tendsto_prop_of_matrix_lem)⟩
  filter_upwards [h.log_eventually_fld, h.core_arithmetic_exists_lem_20] with i hu ⟨matrix_eq_zero_lem_168, _, _, hl, _⟩
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) matrix_eq_zero_lem_168.le
theorem ConvexMeasureNs564.log_eq_lem_64 (h : R.ConvexMeasureNs564 X Y W x y w u) :
    R.CoreArithmeticNs1252 (Sum.elim (fun k => X k + IsAbelianHeightsLePred24 u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.matrix_linear_le_lem_4 y + R.matrix_linear_le_lem_4 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.matrix_linear_le_lem_4 y - R.matrix_linear_le_lem_4 fun i => Real.log (u i)) fun β => R.matrix_linear_le_lem_4 (w β))) := by
  let e := ((Equiv.sumAssoc κ κ τ).symm.trans ((Equiv.sumComm κ κ).sumCongr (Equiv.refl τ))).trans
    (Equiv.sumAssoc κ κ τ)
  have hc : R.ConvexMeasureNs52 (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    convert h.val_fld_160.comp e.toEmbedding using 1 <;> funext a <;> rcases a with k | k | β <;> rfl
  have := convex_measure_prop_of_tendsto_log_lem_4 hc h.exp_eventually_lem (h.tendsto_log_eq_lem h.val_fld_2912.tendsto_prop_of_matrix_lem) (h.tendsto_log_eq_lem_2 h.tendsto_eq_lem_202)
  rw [show (fun k => X k + IsAbelianHeightsLePred24 u • Y k) = fun k => IsAbelianHeightsLePred24 u • Y k + X k from funext fun k => add_comm _ _]
  exact this
theorem ConvexMeasureNs564.log_eq_lem_222 (h : R.ConvexMeasureNs564 X Y W x y w u) :
    R.CoreArithmeticNs1252 (Sum.elim (fun k => IsAbelianHeightsLePred24 u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => R.matrix_linear_le_lem_4 y + R.matrix_linear_le_lem_4 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.matrix_linear_le_lem_4 y - R.matrix_linear_le_lem_4 fun i => Real.log (u i)) fun β => R.matrix_linear_le_lem_4 (w β))) :=
  convex_measure_prop_of_tendsto_log_lem_4 h.val_fld_160 h.exp_eventually_lem_20 (h.tendsto_log_eq_lem h.tendsto_eq_lem_202) (h.tendsto_log_eq_lem_2 h.val_fld_2912.tendsto_prop_of_matrix_lem)
theorem convex_measure_mem_of_coprime_prod_lem {σ ι : Type} [Fintype σ] [DecidableEq κ] [DecidableEq ι] {Z : σ → convexMeasureDef_416} (l : ∀ α i, Loc (Z α i))
    (core_arithmetic_eq_lem_17920 : σ → ι) (c : κ → ι) (Q : κ → ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ Q b i) ∧
      Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i))
    (hu : R.IsConvexMeasureEqPred190 Z fun α i => ∏ b with c b = core_arithmetic_eq_lem_17920 α, Q b i) :
    ∃ H : κ → Set ProjectiveVarieties, ConvexMeasureNs1580 H ∧ ∀ b, ∀ g ∈ H b, ∀ α, core_arithmetic_eq_lem_17920 α = c b → R.IsAbsEqPred2 (Q b) (Z α) (g • Z α) := by
  classical
  let idx : κ × σ ↪ ℕ := (Fintype.equivFin (κ × σ)).toEmbedding.trans Fin.valEmbedding
  let P : ℕ → Prop := fun i => (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)
  let g : ProjectiveVarieties := fun i => if hi : P i then (convex_measure_exists_lem_112 core_arithmetic_eq_lem_17920 c (fun α => l α i) hi.1 hi.2 idx).choose else 1
  let I : κ → ℕ → Finset CombinatoricsGraphNs16 := fun b i => {α | core_arithmetic_eq_lem_17920 α = c b}.toFinset.image fun α => MatrixLinearNs370.val_iff_lem_8 (Q b i) (idx (b, α))
  have hI : ∀ i, Pairwise fun a b => Disjoint (I a i) (I b i) := fun i a b hab => by
    refine Finset.disjoint_left.2 fun m ha hb => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨α', -, he⟩ := Finset.mem_image.1 hb
    exact hab (congrArg Prod.fst (idx.injective (congrArg Prod.snd he))).symm
  refine ⟨fun b => {h | ∀ i ω, ∀ m ∈ I b i, ((g i)⁻¹ * h i * g i : SchemesCurvesNs400).1 ω m = ω m}, ⟨g, I, hI, fun _ => rfl⟩, ?_⟩
  intro b h hh α hb
  refine ConvexMeasureNs178.mono' (ConvexMeasureNs178.sum_mem_lem_8 hu 2) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hQ] with i hi
  have e : g i = (convex_measure_exists_lem_112 core_arithmetic_eq_lem_17920 c (fun α => l α i) hi.1 hi.2 idx).choose := dite_eq_left hi
  refine (convex_measure_exists_lem_112 core_arithmetic_eq_lem_17920 c (fun α => l α i) hi.1 hi.2 idx).choose_spec b α hb (h i) fun ω => ?_
  rw [← e]
  exact hh i ω (MatrixLinearNs370.val_iff_lem_8 (Q b i) (idx (b, α))) (Finset.mem_image.2 ⟨α, by simpa using hb, rfl⟩)
end ConvexMeasureNs2052

end PlacedTensorLiouville.Heights
