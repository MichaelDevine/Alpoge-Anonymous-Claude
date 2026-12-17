module

public import Proofs.Measure.MeasurePrimeFilterEq9
import Proofs.Topology.PrimeEventuallyFilterEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M N : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem dist_le_of_finset_lem_13 (hM : M.aux_sym_127 = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F)
    {α α' : M.F} (h : aux_sym_6440.aux_sym_9799 α α') (ϱ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c : aux_sym_10033.AuxNs66 M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ v ∈ T, aux_sym_6440.AuxNs5301 e.z e.z' (z v)) → aux_sym_6440.AuxNs5301 e.z e.z' α → aux_sym_6440.AuxNs5301 e.z e.z' α' →
      AuxNs2794 e c (fun m => auxDef_3599 p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((aux_sym_48 p T z).auxDef_6872 j' (0 : K) (auxDef_3599 p h j' 0 ϱ))
          ((auxDef_3599 p h j' 0 ϱ).aux_sym_10573.aux_sym_4638 ((aux_sym_48 p T z).auxDef_6872 j (0 : K) c)) ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨f, hf⟩ := ((tendsto_nhds_lem_91 p T z).eventually (Metric.ball_mem_nhds _ h3)).exists
  obtain ⟨j₀, aux_sym_1391⟩ := eventually_atTop.1 (AuxNs304.eventually_filter_le_of_nnreal_lem_2 hM h ϱ f
    (auxDef_3380 (AuxNs1460.aux_decl_111 K p) T z f).aux_sym_228 (inv_ne_zero ((AuxNs1460.aux_decl_111 K p).aux_lt_lem_1298 f).ne') h3)
  set ξ := ((AuxNs1460.aux_decl_111 K p).Q f)⁻¹ • (auxDef_3380 (AuxNs1460.aux_decl_111 K p) T z f).aux_sym_228.auxDef_782 (AuxNs1460.aux_decl_111 K p) f
  refine ⟨j₀, fun j hj e c τ hτ hz h₁ h₂ hc => ?_⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (aux_sym_1391 j hj e c τ hτ
    (fun u hu => AuxNs304.le_of_finset_lem_4 T z f u fun v aux_sym_6589 a => hu _ (hz v aux_sym_6589 a)) h₁ h₂ hc)
  refine ⟨j₁, fun j' hj' => ?_⟩
  have b := (aux_lem_23895 (auxDef_3599 p h j' 0 ϱ).aux_sym_10573).dist_le_mul (ξ.auxDef_6872 j (0 : K) c)
    ((aux_sym_48 p T z).auxDef_6872 j (0 : K) c)
  simp at b
  refine (dist_triangle4 _ (ξ.auxDef_6872 j' (0 : K) (auxDef_3599 p h j' 0 ϱ))
    ((auxDef_3599 p h j' 0 ϱ).aux_sym_10573.aux_sym_4638 (ξ.auxDef_6872 j (0 : K) c)) _).trans ?_
  linarith [AuxNs4528.dist_le_lem_126 (aux_sym_48 p T z) ξ j' (0 : K) (auxDef_3599 p h j' 0 ϱ), hj₁ j' hj',
    AuxNs4528.dist_le_lem_126 ξ (aux_sym_48 p T z) j (0 : K) c, dist_comm ξ (aux_sym_48 p T z), hf.le]

theorem dist_le_of_finset_lem_7 (hM : M.aux_sym_127 = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F)
    {α α' β β' : M.F} (H : AuxNs6433 α α' β β') (hβ : aux_sym_6440.aux_sym_9799 β' β)
    (hz : ∀ v ∈ T, aux_sym_6440.AuxNs5301 (α ⊞₂ β) (α' ⊞₂ β') (z v)) {ε : ℝ}
    (hε : 0 < ε) (j₀ h_step_8403 : ℕ) : ∃ ϱ ≥ h_step_8403, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((aux_sym_48 p T z).auxDef_6872 j' (0 : K) (auxDef_3599 p H.aux_sym_6252 j' 0 ϱ))
        ((auxDef_3599 p H.aux_sym_6252 j' 0 ϱ).aux_sym_10573.aux_sym_4638 ((aux_sym_48 p T z).auxDef_6872 j (0 : K) (auxDef_3599 p hβ j θ' ϱ))) ≤ ε := by
  have e₁ := (aux_sym_6440.aux_sym_9799.aux_sym_6701 H.aux_sym_6252 β).1 H.aux_sym_10934.1
  have e₂ := (aux_sym_6440.aux_sym_9799.aux_sym_6701 H.aux_sym_6252 β').1 H.aux_sym_10934.2
  obtain ⟨hV, par⟩ := aux_lem_24100 H.aux_sym_6252 H.aux_sym_4422 e₁ e₂
  rw [aux_sym_7494 β, aux_sym_7494 β'] at hV par
  have l₁ := aux_sym_6440.aux_sym_9799.aux_le_lem_6218 H.aux_sym_4422 α
  have l₂ := aux_sym_6440.aux_sym_9799.aux_le_lem_6218 H.aux_sym_4422 α'
  rw [aux_sym_876 β, aux_sym_876 β α'] at e₁
  rw [aux_sym_876 β', aux_sym_876 β' α'] at e₂
  have hα := (aux_sym_6440.aux_sym_9799.aux_sym_6701 hV α).2 (par α (aux_lem_7677 H.aux_sym_6252) (by unfold aux_sym_5591; linarith))
  have hα' := (aux_sym_6440.aux_sym_9799.aux_sym_6701 hV α').2
    (par α' (aux_lem_7677 (aux_sym_6440.aux_sym_9799.symm H.aux_sym_6252)).symm (by unfold aux_sym_5591; linarith))
  obtain ⟨h_step_47620, J, aux_sym_5952, aux_sym_3679⟩ := dist_nnreal_le_lem_14 (p := p) hM H hβ (aux_sym_48 p T z)
    (fun t => aux_eq_lem_14502 p T z t ▸ aux_lem_9654 p T z t hV hz) (0 : K) (half_pos hε)
  obtain ⟨j₂, refine⟩ := dist_le_of_finset_lem_13 hM T z H.aux_sym_6252 (max h_step_8403 h_step_47620) (half_pos hε)
  obtain ⟨e, c, he, -, hc, hsum⟩ := aux_sym_3679 _ (le_max_right h_step_8403 h_step_47620) (max j₀ j₂)
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le ⟨⟨0, aux_sym_5952⟩, Finset.mem_univ _⟩
    (hsum.trans_eq (by simp) : _ ≤ ∑ _i : Fin J, ε / 2)
  obtain ⟨j₁, hj₁⟩ := refine _ (le_max_right j₀ j₂) e (c i) _
    (fun m => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v aux_sym_6589 a => he _ (hz v aux_sym_6589 a))
    (fun a => he _ (hα a)) (fun a => he _ (hα' a)) (hc i)
  refine ⟨_, le_max_left _ _, _, le_max_left _ _, max j₀ j₁, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one (by exact_mod_cast aux_sym_5952)).2 (by exact_mod_cast i.2)⟩,
    ((dist_triangle _ _ _).trans (add_le_add (hj₁ _ (le_max_right _ _))
      (((aux_lem_23895 _).dist_le_mul _ _).trans (by simpa using hi)))).trans_eq
      (add_halves ε)⟩

end aux_sym_4249.aux_sym_1256
