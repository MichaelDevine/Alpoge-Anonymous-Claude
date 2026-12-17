module

public import Proofs.Measure.MeasurePrimeFilterEq
import Proofs.Topology.PrimeEventuallyFilterEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M N : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem dist_le_of_finset_lem_13 (hM : M.aux_sym_127 = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' : M.F}
    (h : aux_sym_6440.aux_sym_9799 α α') (ϱ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c : aux_sym_10033.AuxNs66 M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ v ∈ T, aux_sym_6440.AuxNs5301 e.z e.z' (z v)) → aux_sym_6440.AuxNs5301 e.z e.z' α → aux_sym_6440.AuxNs5301 e.z e.z' α' →
      AuxNs2794 e c (fun m => auxDef_3599 p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((aux_sym_48 p T z).auxDef_6872 j' (0 : K) (auxDef_3599 p h j' 0 ϱ))
          ((auxDef_3599 p h j' 0 ϱ).aux_sym_10573.aux_sym_4638 ((aux_sym_48 p T z).auxDef_6872 j (0 : K) c)) ≤ ε := by
  obtain ⟨f, hf⟩ := ((Metric.tendsto_nhds.1 (tendsto_nhds_lem_91 p T z)) (ε / 3) (by positivity)).exists
  obtain ⟨j₀, aux_sym_1391⟩ := eventually_atTop.1 (AuxNs304.eventually_filter_le_of_nnreal_lem_2 hM h ϱ f (auxDef_3380 (AuxNs1460.aux_decl_111 K p) T z f).aux_sym_228
    (inv_ne_zero ((AuxNs1460.aux_decl_111 K p).aux_lt_lem_1298 f).ne') (show 0 < ε / 3 by positivity))
  refine ⟨j₀, fun j hj e c τ hτ hz h₁ h₂ hc => ?_⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (aux_sym_1391 j hj e c τ hτ
    (fun u hu => AuxNs304.le_of_finset_lem_4 T z f u fun v aux_sym_6589 a => hu _ (hz v aux_sym_6589 a)) h₁ h₂ hc)
  refine ⟨j₁, fun j' hj' => (dist_triangle4 _ _ _ _).trans ((add_le_add_three
    ((AuxNs4528.dist_le_lem_126 ..).trans ((dist_comm ..).trans_le hf.le)) (hj₁ j' hj')
    (((aux_sym_6440.aux_lem_22837 _ _ _).dist_le_mul _ _).trans ?_)).trans (add_thirds ε).le)⟩
  rw [NNReal.coe_one, one_mul]
  exact (AuxNs4528.dist_le_lem_126 ..).trans hf.le
theorem dist_le_of_finset_lem_7 (hM : M.aux_sym_127 = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' β β' : M.F}
    (H : AuxNs6433 α α' β β') (hβ : aux_sym_6440.aux_sym_9799 β' β) (hz : ∀ v ∈ T, aux_sym_6440.AuxNs5301 (α ⊞₂ β) (α' ⊞₂ β') (z v)) {ε : ℝ}
    (hε : 0 < ε) (j₀ h_step_8403 : ℕ) : ∃ ϱ ≥ h_step_8403, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((aux_sym_48 p T z).auxDef_6872 j' (0 : K) (auxDef_3599 p H.aux_sym_6252 j' 0 ϱ))
        ((auxDef_3599 p H.aux_sym_6252 j' 0 ϱ).aux_sym_10573.aux_sym_4638 ((aux_sym_48 p T z).auxDef_6872 j (0 : K) (auxDef_3599 p hβ j θ' ϱ))) ≤ ε := by
  obtain ⟨h_step_40811, h_step_9634⟩ := aux_lem_12258 H.aux_sym_4422 H.aux_sym_6252 H.aux_sym_10934.1 H.aux_sym_10934.2
  obtain ⟨h_step_35001, aux_sym_8808⟩ := aux_lem_24100 H.aux_sym_4422 H.aux_sym_6252 (H.aux_sym_4422.aux_iff_lem_232.1 h_step_40811) (H.aux_sym_4422.aux_iff_lem_232.1 h_step_9634)
  have h_step_35001 : aux_sym_6440.aux_sym_9799 (α ⊞₂ β) (α' ⊞₂ β') := h_step_35001
  have h_step_45565 {x} (h₁ : aux_sym_6440.AuxNs5301 α α' x) (h₂ : aux_sym_6440.AuxNs5301 β β' x) : aux_sym_6440.AuxNs5301 (α ⊞₂ β) (α' ⊞₂ β') x :=
    h_step_35001.aux_iff_lem_232.2 (aux_sym_8808 x (H.aux_sym_4422.aux_iff_lem_232.1 h₂) (H.aux_sym_6252.aux_iff_lem_232.1 h₁))
  have fib (t) : aux_sym_6440.AuxNs5301 (α ⊞₂ β) (α' ⊞₂ β') ((aux_sym_48 p T z).aux_sym_347 t) := aux_eq_lem_14502 p T z t ▸ aux_lem_9654 p T z t h_step_35001 hz
  obtain ⟨h_step_47620, J, aux_sym_5952, aux_sym_3679⟩ := dist_nnreal_le_lem_14 hM H hβ (aux_sym_48 p T z) fib (0 : K) (half_pos hε)
  obtain ⟨j₁, refine⟩ := dist_le_of_finset_lem_13 (p := p) hM T z H.aux_sym_6252 (max h_step_8403 h_step_47620) (half_pos hε)
  obtain ⟨e, c, aux_sym_10934, -, aux_sym_4646, sum⟩ := aux_sym_3679 (max h_step_8403 h_step_47620) (le_max_right _ _) (max j₀ j₁)
  have : Nonempty (Fin J) := ⟨⟨0, aux_sym_5952⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (g := fun _ => ε / 2) Finset.univ_nonempty
    (sum.trans_eq (by simp))
  obtain ⟨j₂, aux_sym_3124⟩ := refine (max j₀ j₁) (le_max_right _ _) e (c i) _
    (fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v aux_sym_6589 t => aux_sym_10934 _ (hz v aux_sym_6589 t))
    (fun t => aux_sym_10934 _ (h_step_45565 H.aux_sym_6252.aux_sym_5519 h_step_40811 t)) (fun t => aux_sym_10934 _ (h_step_45565 H.aux_sym_6252.aux_lem_6816 h_step_9634 t)) (aux_sym_4646 i)
  have pos : (0 : ℝ) < J := Nat.cast_pos.2 aux_sym_5952
  refine ⟨max h_step_8403 h_step_47620, le_max_left _ _, max j₀ j₁, le_max_left _ _, max j₀ j₂, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one pos).2 (Nat.cast_lt.2 i.2)⟩, ?_⟩
  have cut := (aux_lem_23895 (auxDef_3599 p H.aux_sym_6252 (max j₀ j₂) 0 (max h_step_8403 h_step_47620)).aux_sym_10573).dist_le_mul_of_le hi
  rw [NNReal.coe_one, one_mul] at cut
  exact (dist_triangle _ _ _).trans ((add_le_add (aux_sym_3124 _ (le_max_right _ _)) cut).trans_eq (add_halves ε))

end aux_sym_4249.aux_sym_1256
