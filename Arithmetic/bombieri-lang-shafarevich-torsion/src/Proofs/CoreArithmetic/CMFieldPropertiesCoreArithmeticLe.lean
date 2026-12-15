import Proofs.CoreArithmetic.CMFieldPropertiesMatrix616

open Filter Topology
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650

private theorem core_arithmetic_le_lem_706 {α : Type} {L : Type*} [Lattice L] {g h : α → L} (hgh : ∀ a, g a ≤ h a)
    (x : ArtinGaloisJoinNs α) : x.eval g ≤ x.eval h := by
  induction x with
  | atom a => exact hgh a
  | sup x y hx hy => exact sup_le_sup hx hy
  | inf x y hx hy => exact inf_le_inf hx hy

private theorem core_arithmetic_le_lem_2746 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊔ a') - val (b ⊔ b') ≤ (val a - val b) + (val a' - val b') := by
  have := ConvexMeasureNs2062.convex_measure_le_lem_2072 (inf_le_inf h h')
  linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 a a', ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 b b']

private theorem core_arithmetic_le_lem_1416 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊓ a') - val (b ⊓ b') ≤ (val a - val b) + (val a' - val b') := by
  have := ConvexMeasureNs2062.convex_measure_le_lem_2072 (sup_le_sup h h')
  linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 a a', ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 b b']

private theorem core_arithmetic_prop_of_tendsto_lem_12 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (op : L → L → L)
    (mono : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → op b b' ≤ op a a')
    (bound : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → val (op a a') - val (op b b') ≤ (val a - val b) + (val a' - val b'))
    {u v : ℝ → L} {u₀ v₀ : L} (h_ne_zero_hyp_810 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u₀ ≤ u ε) (hv₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), v₀ ≤ v ε)
    (hu : Tendsto (fun ε => val (u ε)) (𝓝[>] 0) (𝓝 (val u₀)))
    (core_arithmetic_eq_lem_15176 : Tendsto (fun ε => val (v ε)) (𝓝[>] 0) (𝓝 (val v₀))) :
    Tendsto (fun ε => val (op (u ε) (v ε))) (𝓝[>] 0) (𝓝 (val (op u₀ v₀))) := by
  have mvpoly_poly_ideal_exists_lem_42 := (tendsto_const_nhds (x := val (op u₀ v₀))).add ((hu.sub_const (val u₀)).add (core_arithmetic_eq_lem_15176.sub_const (val v₀)))
  simp only [sub_self, add_zero] at mvpoly_poly_ideal_exists_lem_42
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds mvpoly_poly_ideal_exists_lem_42 ?_ ?_
  · filter_upwards [h_ne_zero_hyp_810, hv₀] with ε h h' using ConvexMeasureNs2062.convex_measure_le_lem_2072 (mono h h')
  · filter_upwards [h_ne_zero_hyp_810, hv₀] with ε h h'
    linarith [bound h h']

private theorem tendsto_eq_lem_342 {L : Type*} [CoreArithmeticExtendNs4 L] (y : FilteredRingGrading L) (c : ℝ) :
    Tendsto (fun ε => val (y.step (c - ε))) (𝓝[>] 0) (𝓝 (val (y.step c))) := by
  have : Nonempty (Set.Iio c) := ⟨⟨c - 1, by simp⟩⟩
  have h_step_hyp_44024 : IsGLB (Set.range fun b : Set.Iio c => val (y.step b)) (val (y.step c)) := by
    have h := CoreArithmeticExtendNs4.convex_measure_eq_lem_1810 (y.anti.comp_monotone (fun _ _ h => h : Monotone ((↑) : Set.Iio c → ℝ))).directed_ge
    rwa [Function.comp_def, iInf_subtype'', ← y.left c] at h
  refine tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ha'.trans_le (ConvexMeasureNs2062.convex_measure_le_lem_2072 (y.anti (by linarith)))
  · obtain ⟨_, ⟨⟨b, hb⟩, rfl⟩, -, hlt⟩ := h_step_hyp_44024.exists_between ha'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (Set.mem_Iio.1 hb))] with ε hε
    exact (ConvexMeasureNs2062.convex_measure_le_lem_2072 (y.anti (show b ≤ c - ε by linarith [hε.2]))).trans_lt hlt

theorem core_arithmetic_eventually_lem_124 : TendstoStruct := by
  intro α L _ x f b
  have low : ∀ z : ArtinGaloisJoinNs α, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      z.eval (fun a => (f a).step (b a)) ≤ z.eval (fun a => (f a).step (b a - ε)) := fun z => by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact core_arithmetic_le_lem_706 (fun a => (f a).anti (by linarith)) z
  induction x with
  | atom a => exact tendsto_eq_lem_342 (f a) (b a)
  | sup x y hx hy => exact core_arithmetic_prop_of_tendsto_lem_12 (· ⊔ ·) sup_le_sup core_arithmetic_le_lem_2746 (low x) (low y) hx hy
  | inf x y hx hy => exact core_arithmetic_prop_of_tendsto_lem_12 (· ⊓ ·) inf_le_inf core_arithmetic_le_lem_1416 (low x) (low y) hx hy

end Arithmetic2.AllDegreesForm.CMFieldProperties
