module

public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs432TendstoLogEventually
import Proofs.ConvexMeasure.ConvexMeasureNs432ConvexMeasureEq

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
  refine (ConvexMeasureNs88.tendsto_log_le_lem_10 ⟨c, ?_⟩).1
  filter_upwards [hc, h.log_eventually_fld, log_exp_eventually_lem] with i hc hu matrix_eq_zero_lem_168
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [Int.cast_natCast, Nat.abs_cast, ← Real.log_le_iff_le_exp hu0]
  linarith [hu.2]

private theorem ConvexMeasureNs564.tendsto_eq_lem_202 (h : R.ConvexMeasureNs564 X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 y)) := by
  have := h.val_fld_2912.tendsto_prop_of_matrix_lem.add (tendsto_log_eventually_lem_6.const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' (h.idealDef_14.mono fun i hi => ?_)
  simp only [hi, add_div, mul_div_assoc]

private theorem ConvexMeasureNs564.tendsto_log_eq_lem (h : R.ConvexMeasureNs564 X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.matrix_linear_le_lem_4 fun i => Real.log (u i))) := by
  simpa only [add_div] using hz.add h.tendsto_log_eq_lem_36

private theorem ConvexMeasureNs564.tendsto_log_eq_lem_2 (h : R.ConvexMeasureNs564 X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.matrix_linear_le_lem_4 fun i => Real.log (u i))) := by
  simpa only [sub_div] using hz.sub h.tendsto_log_eq_lem_36

private theorem ConvexMeasureNs564.exp_eventually_lem_20 (h : R.ConvexMeasureNs564 X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.idealDef_14, h.log_eventually_fld, log_exp_eventually_lem, exp_eventually_lem_2] with i hx hu hl matrix_eq_zero_lem_168
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  have hlu := Real.log_natCast_nonneg (u i)
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log matrix_eq_zero_lem_168, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem ConvexMeasureNs564.exp_eventually_lem (h : R.ConvexMeasureNs564 X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h3 := tendsto_log_eventually_lem_6 (R := R).const_mul 3
  rw [mul_zero] at h3
  filter_upwards [h.idealDef_14, h.log_eventually_fld, log_exp_eventually_lem, exp_eventually_lem_2, h3.eventually_lt h.tendsto_log_eq_lem_36 h.depth]
    with i hx hu hl matrix_eq_zero_lem_168 hd
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right matrix_eq_zero_lem_168] at hd
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log matrix_eq_zero_lem_168, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem ConvexMeasureNs564.log_eq_lem_128 (h : R.ConvexMeasureNs564 X Y W x y w u) : R.ConvexMeasureNs764 fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hx⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.val_fld_2912.1] with i hi using hi.trans (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  · filter_upwards [hx, h.idealDef_14, log_exp_eventually_lem] with i h₁ h₂ h₃
    linarith

private theorem log_eq_lem_208 (Z : convexMeasureDef_416) : IsAbelianHeightsLePred24 (fun _ => 1) • Z = Z := by
  funext i ω
  simp

theorem ConvexMeasureNs564.log_eq_lem_48 (h : R.ConvexMeasureNs564 X Y W x y w u) (k : κ) :
    R.ConvexMeasureNs40 (X k + IsAbelianHeightsLePred24 u • Y k) fun i => y i + Real.log (u i) := by
  have := log_eq_of_exp_lem_2 h.val_fld_160 (α := .inr (.inl k)) (γ := .inl k) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.exp_eventually_lem h.log_eq_lem_128
  rwa [log_eq_lem_208, add_comm] at this
theorem ConvexMeasureNs564.log_eq_lem_22 (h : R.ConvexMeasureNs564 X Y W x y w u) (k : κ) :
    R.ConvexMeasureNs40 (IsAbelianHeightsLePred24 u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := log_eq_of_exp_lem_2 h.val_fld_160 (α := .inl k) (γ := .inr (.inl k)) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.exp_eventually_lem_20 h.size
  rwa [log_eq_lem_208] at this
theorem ConvexMeasureNs564.log_le_lem_564 (h : R.ConvexMeasureNs564 X Y W x y w u) : R.matrix_linear_le_lem_4 (fun i => Real.log (u i)) ≤ R.matrix_linear_le_lem_4 y ∧ R.matrix_linear_le_lem_4 x = R.matrix_linear_le_lem_4 y ∧
    R.matrix_linear_le_lem_4 (fun i => x i + Real.log (u i)) = R.matrix_linear_le_lem_4 y + R.matrix_linear_le_lem_4 (fun i => Real.log (u i)) ∧
    R.matrix_linear_le_lem_4 (fun i => y i + Real.log (u i)) = R.matrix_linear_le_lem_4 y + R.matrix_linear_le_lem_4 fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.tendsto_log_eq_lem_36 h.val_fld_2912.tendsto_prop_of_matrix_lem ?_, artin_galois_eventually_lem_6 h.tendsto_eq_lem_202,
    artin_galois_eventually_lem_6 (h.tendsto_log_eq_lem h.tendsto_eq_lem_202), artin_galois_eventually_lem_6 (h.tendsto_log_eq_lem h.val_fld_2912.tendsto_prop_of_matrix_lem)⟩
  filter_upwards [h.log_eventually_fld, log_exp_eventually_lem, exp_eventually_lem_2] with i hu hl matrix_eq_zero_lem_168
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) matrix_eq_zero_lem_168.le
theorem ConvexMeasureNs564.log_eq_lem_64 (h : R.ConvexMeasureNs564 X Y W x y w u) :
    R.CoreArithmeticNs1252 (Sum.elim (fun k => X k + IsAbelianHeightsLePred24 u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.matrix_linear_le_lem_4 y + R.matrix_linear_le_lem_4 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.matrix_linear_le_lem_4 y - R.matrix_linear_le_lem_4 fun i => Real.log (u i)) fun β => R.matrix_linear_le_lem_4 (w β))) := by
  have hswap : R.ConvexMeasureNs52 (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    let e : κ ⊕ κ ⊕ τ → κ ⊕ κ ⊕ τ := Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun β => .inr (.inr β))
    have he : Function.Involutive e := by rintro (k | k | β) <;> rfl
    convert h.val_fld_160.comp ⟨e, he.injective⟩ using 1 <;> funext s <;> rcases s with k | k | β <;> rfl
  simpa only [add_comm (X _)] using
    convex_measure_prop_of_tendsto_log_lem_4 hswap h.exp_eventually_lem (h.tendsto_log_eq_lem h.val_fld_2912.tendsto_prop_of_matrix_lem) (h.tendsto_log_eq_lem_2 h.tendsto_eq_lem_202)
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
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset CombinatoricsGraphNs16 := fun b i => Finset.univ.image fun α => MatrixLinearNs370.val_iff_lem_8 (Q b i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)) =>
    convex_measure_exists_lem_112 core_arithmetic_eq_lem_17920 c (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α hα => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (ConvexMeasureNs178.sum_mem_lem_8 hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg) (hQ.mono fun i hi => ?_)
    exact hg i hi b α hα (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
end ConvexMeasureNs2052

end PlacedTensorLiouville.Heights
