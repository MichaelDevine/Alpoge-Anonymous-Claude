module

public import Proofs.Convex.ConvexMeasureIntegralDefs

@[expose] public section

open Filter Topology Set
noncomputable section
namespace aux_sym_4249.AuxNs5595

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : Matrix ρ κ ℝ}

def aux_sym_8728 (ρ κ : Type) : Set (ρ → κ → ℝ) := univ.pi fun _ => univ.pi fun _ => Icc 0 1

omit [Fintype ρ] [Fintype κ] in
theorem compact_lem_6 : IsCompact (aux_sym_8728 ρ κ) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

theorem aux_lem_8027 (h : MatrixSumStruct2 v sh w) : w ∈ aux_sym_8728 ρ κ := fun j _ i _ =>
  ⟨h.nonneg j i, (Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)).trans_eq (h.row j)⟩

theorem continuous_of_matrix_lem_4 (v : Matrix ρ κ ℤ) : Continuous fun w : ρ → κ → ℝ => matrixLogSumDef v w := by
  unfold matrixLogSumDef
  fun_prop

theorem tendsto_nhds_of_eventually_lem_9 {I : Type*} {l : Filter I} [l.NeBot] {s : I → κ → ℝ} {u : I → ρ → κ → ℝ}
    (h : ∀ᶠ i in l, MatrixSumStruct2 v (s i) (u i)) {w : ρ → κ → ℝ} (lim : Tendsto u l (𝓝 w)) :
    MatrixSumStruct2 v (fun k => ∑ j, w j k) w ∧ ∀ k, Tendsto (fun i => s i k) l (𝓝 (∑ j, w j k)) := by
  have entry : ∀ j k, Tendsto (fun i => u i j k) l (𝓝 (w j k)) := fun j k =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 lim j) k
  refine ⟨⟨fun j k => ge_of_tendsto (entry j k) (h.mono fun i hi => hi.nonneg j k), fun j k aux_sym_6589 => ?_, fun j => ?_,
    fun _ => rfl⟩, fun k => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (entry j k) tendsto_const_nhds (h.mono fun i hi => hi.supp j k aux_sym_6589)
  · exact tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun k _ => entry j k) tendsto_const_nhds
      (h.mono fun i hi => hi.row j)
  · exact (tendsto_finsetSum _ fun j _ => entry j k).congr' (h.mono fun i hi => hi.col k)

theorem sum_le_of_tendsto_eventually_lem {I : Type*} {l : Filter I} [l.NeBot] {β₀ : κ → ℝ} {J : I → (κ → ℝ) → ℝ}
    {J' : (κ → ℝ) → ℝ} {d e : I → ℝ} {d' : ℝ} (aux_sym_5952 : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β)))
    (hd : Tendsto d l (𝓝 d')) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ MatrixSumStruct2 v sh w ∧
      d i ≤ matrixLogSumDef v w + e i) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ MatrixSumStruct2 v sh w ∧ d' ≤ matrixLogSumDef v w := by
  obtain ⟨s, hs⟩ := h.choice
  obtain ⟨u, hu⟩ := hs.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  replace hu := hu.filter_mono hU
  obtain ⟨w, -, lim⟩ := compact_lem_6.ultrafilter_le_nhds' (U.map u) (hu.mono fun i hi => aux_lem_8027 hi.2.1)
  obtain ⟨aux_sym_8509, share⟩ := tendsto_nhds_of_eventually_lem_9 (hu.mono fun i hi => hi.2.1) lim
  refine ⟨_, w, fun β => ?_, aux_sym_8509, ?_⟩
  · exact le_of_tendsto_of_tendsto
      (((aux_sym_5952 β₀).mono_left hU).add (tendsto_finsetSum _ fun k _ => (share k).mul_const _))
      ((aux_sym_5952 β).mono_left hU) (hu.mono fun i hi => hi.1 β)
  · have aux_sym_4185 := (((continuous_of_matrix_lem_4 v).tendsto w).comp lim).add (he.mono_left hU)
    rw [add_zero] at aux_sym_4185
    exact le_of_tendsto_of_tendsto (hd.mono_left hU) aux_sym_4185 (hu.mono fun i hi => hi.2.2)

end aux_sym_4249.AuxNs5595
