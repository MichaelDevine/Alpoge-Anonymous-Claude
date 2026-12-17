import Proofs.Matrix.MatrixZmodPrime11

open Filter Topology
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238
open aux_sym_4249 aux_sym_4249.AuxNs4096

private theorem aux_sym_1237 {α : Type} {L : Type*} [Lattice L] {g h : α → L} (hgh : ∀ a, g a ≤ h a)
    (x : aux_sym_7815 α) : x.eval g ≤ x.eval h := by
  induction x with
  | atom a => exact hgh a
  | sup x y hx hy => exact sup_le_sup hx hy
  | inf x y hx hy => exact inf_le_inf hx hy

private theorem aux_le_lem_4171 {L : Type*} [Lattice L] [AuxStruct315 L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊔ a') - val (b ⊔ b') ≤ (val a - val b) + (val a' - val b') := by
  have := AuxStruct315.aux_sym_5520 (inf_le_inf h h')
  linarith [AuxStruct315.aux_sym_4634 a a', AuxStruct315.aux_sym_4634 b b']

private theorem aux_le_lem_2061 {L : Type*} [Lattice L] [AuxStruct315 L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊓ a') - val (b ⊓ b') ≤ (val a - val b) + (val a' - val b') := by
  have := AuxStruct315.aux_sym_5520 (sup_le_sup h h')
  linarith [AuxStruct315.aux_sym_4634 a a', AuxStruct315.aux_sym_4634 b b']

private theorem tendsto_nhds_of_eventually_lem_7 {L : Type*} [Lattice L] [AuxStruct315 L] (op : L → L → L)
    (mono : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → op b b' ≤ op a a')
    (bound : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → val (op a a') - val (op b b') ≤ (val a - val b) + (val a' - val b'))
    {u v : ℝ → L} {u₀ v₀ : L} (h_step_22970 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u₀ ≤ u ε) (hv₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), v₀ ≤ v ε)
    (hu : Tendsto (fun ε => val (u ε)) (𝓝[>] 0) (𝓝 (val u₀)))
    (aux_sym_6589 : Tendsto (fun ε => val (v ε)) (𝓝[>] 0) (𝓝 (val v₀))) :
    Tendsto (fun ε => val (op (u ε) (v ε))) (𝓝[>] 0) (𝓝 (val (op u₀ v₀))) := by
  have aux_sym_10764 := (tendsto_const_nhds (x := val (op u₀ v₀))).add ((hu.sub_const (val u₀)).add (aux_sym_6589.sub_const (val v₀)))
  simp only [sub_self, add_zero] at aux_sym_10764
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds aux_sym_10764 ?_ ?_
  · filter_upwards [h_step_22970, hv₀] with ε h h' using AuxStruct315.aux_sym_5520 (mono h h')
  · filter_upwards [h_step_22970, hv₀] with ε h h'
    linarith [bound h h']

private theorem tendsto_nhds_lem_176 {L : Type*} [aux_sym_7861 L] (y : aux_sym_6440 L) (c : ℝ) :
    Tendsto (fun ε => val (y.step (c - ε))) (𝓝[>] 0) (𝓝 (val (y.step c))) := by
  have : Nonempty (Set.Iio c) := ⟨⟨c - 1, by simp⟩⟩
  have h_step_38895 : IsGLB (Set.range fun b : Set.Iio c => val (y.step b)) (val (y.step c)) := by
    have h := aux_sym_7861.i_inf_lem_3 (y.anti.comp_monotone (fun _ _ h => h : Monotone ((↑) : Set.Iio c → ℝ))).directed_ge
    rwa [Function.comp_def, iInf_subtype'', ← y.left c] at h
  refine tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ha'.trans_le (AuxStruct315.aux_sym_5520 (y.anti (by linarith)))
  · obtain ⟨_, ⟨⟨b, hb⟩, rfl⟩, -, hlt⟩ := h_step_38895.exists_between ha'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (Set.mem_Iio.1 hb))] with ε hε
    exact (AuxStruct315.aux_sym_5520 (y.anti (show b ≤ c - ε by linarith [hε.2]))).trans_lt hlt

theorem aux_lem_32420 : tendstoNhdsEvalDef := by
  intro α L _ x f b
  have low : ∀ z : aux_sym_7815 α, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      z.eval (fun a => (f a).step (b a)) ≤ z.eval (fun a => (f a).step (b a - ε)) := fun z => by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact aux_sym_1237 (fun a => (f a).anti (by linarith)) z
  induction x with
  | atom a => exact tendsto_nhds_lem_176 (f a) (b a)
  | sup x y hx hy => exact tendsto_nhds_of_eventually_lem_7 (· ⊔ ·) sup_le_sup aux_le_lem_4171 (low x) (low y) hx hy
  | inf x y hx hy => exact tendsto_nhds_of_eventually_lem_7 (· ⊓ ·) inf_le_inf aux_le_lem_2061 (low x) (low y) hx hy

end aux_sym_5167.aux_sym_10058.aux_sym_8238
