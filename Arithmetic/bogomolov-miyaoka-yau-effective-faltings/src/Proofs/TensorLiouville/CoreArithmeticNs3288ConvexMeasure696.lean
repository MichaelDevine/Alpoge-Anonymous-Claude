module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureTypeclass

@[expose] public section

open Filter Topology Set
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3288

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : Matrix ρ κ ℝ}

def convexMeasureDef_696 (ρ κ : Type) : Set (ρ → κ → ℝ) := univ.pi fun _ => univ.pi fun _ => Icc 0 1

omit [Fintype ρ] [Fintype κ] in
theorem compact_mem_lem : IsCompact (convexMeasureDef_696 ρ κ) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

theorem measurable_iff_lem (h : MatrixStruct68 v sh w) : w ∈ convexMeasureDef_696 ρ κ := fun j _ i _ =>
  ⟨h.nonneg j i, (Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)).trans_eq (h.row j)⟩

theorem tendsto_sum_eventually_of_cont_matrix_lem (v : Matrix ρ κ ℤ) : Continuous fun w : ρ → κ → ℝ => matrixDef_120 v w := by
  unfold matrixDef_120
  fun_prop

theorem tendsto_sum_eq_lem_6 {I : Type*} {l : Filter I} [l.NeBot] {s : I → κ → ℝ} {u : I → ρ → κ → ℝ}
    (h : ∀ᶠ i in l, MatrixStruct68 v (s i) (u i)) {w : ρ → κ → ℝ} (lim : Tendsto u l (𝓝 w)) :
    MatrixStruct68 v (fun k => ∑ j, w j k) w ∧ ∀ k, Tendsto (fun i => s i k) l (𝓝 (∑ j, w j k)) := by
  have entry : ∀ j k, Tendsto (fun i => u i j k) l (𝓝 (w j k)) := fun j k =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 lim j) k
  refine ⟨⟨fun j k => ge_of_tendsto (entry j k) (h.mono fun i hi => hi.nonneg j k), fun j k core_arithmetic_eq_lem_15176 => ?_, fun j => ?_,
    fun _ => rfl⟩, fun k => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (entry j k) tendsto_const_nhds (h.mono fun i hi => hi.supp j k core_arithmetic_eq_lem_15176)
  · exact tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun k _ => entry j k) tendsto_const_nhds
      (h.mono fun i hi => hi.row j)
  · exact (tendsto_finsetSum _ fun j _ => entry j k).congr' (h.mono fun i hi => hi.col k)

theorem sum_exists_of_tendsto_lem {I : Type*} {l : Filter I} [l.NeBot] {β₀ : κ → ℝ} {J : I → (κ → ℝ) → ℝ}
    {J' : (κ → ℝ) → ℝ} {d e : I → ℝ} {d' : ℝ} (matrix_eq_zero_lem_168 : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β)))
    (hd : Tendsto d l (𝓝 d')) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ MatrixStruct68 v sh w ∧
      d i ≤ matrixDef_120 v w + e i) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ MatrixStruct68 v sh w ∧ d' ≤ matrixDef_120 v w := by
  obtain ⟨s, hs⟩ := h.choice
  obtain ⟨u, hu⟩ := hs.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  replace hu := hu.filter_mono hU
  obtain ⟨w, -, lim⟩ := compact_mem_lem.ultrafilter_le_nhds' (U.map u) (hu.mono fun i hi => measurable_iff_lem hi.2.1)
  obtain ⟨sum_exists_of_abs_lem, share⟩ := tendsto_sum_eq_lem_6 (hu.mono fun i hi => hi.2.1) lim
  refine ⟨_, w, fun β => ?_, sum_exists_of_abs_lem, ?_⟩
  · exact le_of_tendsto_of_tendsto
      (((matrix_eq_zero_lem_168 β₀).mono_left hU).add (tendsto_finsetSum _ fun k _ => (share k).mul_const _))
      ((matrix_eq_zero_lem_168 β).mono_left hU) (hu.mono fun i hi => hi.1 β)
  · have sumDef_256 := (((tendsto_sum_eventually_of_cont_matrix_lem v).tendsto w).comp lim).add (he.mono_left hU)
    rw [add_zero] at sumDef_256
    exact le_of_tendsto_of_tendsto (hd.mono_left hU) sumDef_256 (hu.mono fun i hi => hi.2.2)

end PlacedTensorLiouville.CoreArithmeticNs3288
