import Mathlib
import Proofs.MatrixLinear.ADiffOnDiff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.A.MatrixLinearNs778

open Metric Filter Topology
open scoped Pointwise

noncomputable section

def SchemesCurvesNs4 {N : ℕ} (g : Fin N → ℂ → ℂ) (l : ℕ) (p : ℂ × (Fin N → ℂ)) : ℂ :=
  ∑ j, p.2 j * artinGaloisDef_152 l (g j) p.1

def IsDiffOnDiffNormMemPred {N : ℕ} (g : Fin N → ℂ → ℂ) (μ : ℕ) (p : ℂ × (Fin N → ℂ)) : ℝ :=
  ∑ l ∈ Finset.range (μ + 1), ‖SchemesCurvesNs4 g l p‖

theorem diff_on_diff_sum_eq_lem {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (v : Fin N → ℂ) :
    DifferentiableOn ℂ (fun u => ∑ j, v j * g j u) Ω :=
  DifferentiableOn.fun_sum (fun j _ => (hg j).const_mul (v j))

theorem sum_eq_of_diff_on_diff_lem_2 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (h_step_hyp_61992 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) (v : Fin N → ℂ) {ζ : ℂ} (hζ : ζ ∈ Ω) :
    artinGaloisDef_152 l (fun u => ∑ j, v j * g j u) ζ = ∑ j, v j * artinGaloisDef_152 l (g j) ζ := by
  have hc : ∀ j, ContDiffAt ℂ l (g j) ζ := fun j =>
    ((hg j).contDiffOn h_step_hyp_61992).contDiffAt (h_step_hyp_61992.mem_nhds hζ)
  unfold artinGaloisDef_152
  rw [iteratedDeriv_fun_sum (fun j _ => contDiffAt_const.mul (hc j))]
  simp only [iteratedDeriv_const_mul (v _) (hc _), smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem cont_eq_of_diff_on_diff_lem {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (h_step_hyp_61992 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) (j : Fin N) :
    ContinuousOn (fun ζ => artinGaloisDef_152 l (g j) ζ) Ω := by
  have h := ((hg j).analyticOnNhd h_step_hyp_61992).iterated_deriv l
  simp only [artinGaloisDef_152, iteratedDeriv_eq_iterate, smul_eq_mul]
  exact continuousOn_const.mul h.continuousOn

theorem cont_prop_of_diff_on_diff_lem_4 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (h_step_hyp_61992 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) :
    ContinuousOn (SchemesCurvesNs4 g l) (Ω ×ˢ Set.univ) := by
  unfold SchemesCurvesNs4
  apply continuousOn_finsetSum
  intro j _
  refine ((continuous_apply j).comp continuous_snd).continuousOn.mul ?_
  exact (cont_eq_of_diff_on_diff_lem g Ω h_step_hyp_61992 hg l j).comp continuousOn_fst (fun p hp => hp.1)

theorem cont_prop_of_diff_on_diff_lem_2 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (h_step_hyp_61992 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (μ : ℕ) :
    ContinuousOn (IsDiffOnDiffNormMemPred g μ) (Ω ×ˢ Set.univ) := by
  unfold IsDiffOnDiffNormMemPred
  apply continuousOn_finsetSum
  intro l _
  exact (cont_prop_of_diff_on_diff_lem_4 g Ω h_step_hyp_61992 hg l).norm

theorem matrix_linear_exists_of_diff_on_diff_lem_2 {f : ℂ → ℂ} {Ω : Set ℂ} (h_step_hyp_61992 : IsOpen Ω) (hc : IsConnected Ω)
    (hf : DifferentiableOn ℂ f Ω) (coeff_ne_zero_of_val_lem : ∃ u ∈ Ω, f u ≠ 0) {ζ : ℂ} {r : ℝ}
    (hb : ball ζ r ⊆ Ω) (hr : 0 < r) : ∃ l, artinGaloisDef_152 l f ζ ≠ 0 := by
  by_contra h
  push_neg at h
  have hd : ∀ n, iteratedDeriv n f ζ = 0 := by
    intro n
    have h1 := h n
    unfold artinGaloisDef_152 at h1
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)))
    · exact h2
  have hz : ∀ z ∈ ball ζ r, f z = 0 := by
    intro z hz
    rw [← Complex.taylorSeries_eq_on_ball' hz (hf.mono hb)]
    simp [hd]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : f =ᶠ[𝓝 ζ] 0 := by
    filter_upwards [ball_mem_nhds ζ hr] with z hz' using hz z hz'
  have h0 := (hf.analyticOnNhd h_step_hyp_61992).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hc.isPreconnected (hb (mem_ball_self hr)) matrix_linear_eq_of_mvpoly_poly_lem_12
  obtain ⟨u, hu, hfu⟩ := coeff_ne_zero_of_val_lem
  exact hfu (h0 hu)

theorem matrix_linear_prop_of_matrix_lem {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ) (h_step_hyp_61992 : IsOpen Ω)
    (hc : IsConnected Ω) (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) (S : Set (Fin N → ℂ)) (hS : IsCompact S)
    (hSn : ∀ v ∈ S, ∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0) :
    ∃ (μ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ ζ ∈ K, ∀ v ∈ S, ∃ l ≤ μ, δ ≤ ‖SchemesCurvesNs4 g l (ζ, v)‖ := by
  have h_subset_hyp_24 : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  let O : ℕ → Set (ℂ × (Fin N → ℂ)) := fun μ => (Ω ×ˢ Set.univ) ∩ IsDiffOnDiffNormMemPred g μ ⁻¹' Set.Ioi 0
  have hO : ∀ μ, IsOpen (O μ) := fun μ =>
    (cont_prop_of_diff_on_diff_lem_2 g Ω h_step_hyp_61992 hg μ).isOpen_inter_preimage (h_step_hyp_61992.prod isOpen_univ) isOpen_Ioi
  have hmono : Monotone O := by
    intro a b hab p hp
    refine ⟨hp.1, ?_⟩
    have h1 : IsDiffOnDiffNormMemPred g a p ≤ IsDiffOnDiffNormMemPred g b p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun _ _ _ => norm_nonneg _)
    exact lt_of_lt_of_le hp.2 h1
  have hcov : K ×ˢ S ⊆ ⋃ μ, O μ := by
    rintro ⟨ζ, v⟩ ⟨hζ, core_arithmetic_eq_lem_15176⟩
    obtain ⟨l, hl⟩ := matrix_linear_exists_of_diff_on_diff_lem_2 h_step_hyp_61992 hc (diff_on_diff_sum_eq_lem g Ω hg v) (hSn v core_arithmetic_eq_lem_15176) (hb ζ hζ)
      (by linarith)
    rw [sum_eq_of_diff_on_diff_lem_2 g Ω h_step_hyp_61992 hg l v (h_subset_hyp_24 hζ)] at hl
    refine Set.mem_iUnion.2 ⟨l, ⟨h_subset_hyp_24 hζ, trivial⟩, ?_⟩
    show 0 < IsDiffOnDiffNormMemPred g l (ζ, v)
    have h2 : 0 < ‖SchemesCurvesNs4 g l (ζ, v)‖ := norm_pos_iff.2 hl
    exact lt_of_lt_of_le h2 (Finset.single_le_sum (f := fun l' => ‖SchemesCurvesNs4 g l' (ζ, v)‖)
      (fun _ _ => norm_nonneg _) (Finset.self_mem_range_succ l))
  obtain ⟨μ, hμ⟩ := (hK.prod hS).elim_directed_cover O hO hcov hmono.directed_le
  rcases (K ×ˢ S).eq_empty_or_nonempty with he | coeff_ne_zero_of_val_lem
  · refine ⟨μ, 1, one_pos, fun ζ hζ v core_arithmetic_eq_lem_15176 => ?_⟩
    have h3 : (ζ, v) ∈ K ×ˢ S := Set.mk_mem_prod hζ core_arithmetic_eq_lem_15176
    rw [he] at h3
    exact absurd h3 (Set.notMem_empty _)
  obtain ⟨p0, hp0, artin_galois_exists_of_submodule_matrix_lem⟩ := (hK.prod hS).exists_isMinOn coeff_ne_zero_of_val_lem
    ((cont_prop_of_diff_on_diff_lem_2 g Ω h_step_hyp_61992 hg μ).mono (Set.prod_mono h_subset_hyp_24 (Set.subset_univ _)))
  have hpos : 0 < IsDiffOnDiffNormMemPred g μ p0 := (hμ hp0).2
  refine ⟨μ, IsDiffOnDiffNormMemPred g μ p0 / (μ + 1), by positivity, fun ζ hζ v core_arithmetic_eq_lem_15176 => ?_⟩
  by_contra hcon
  push_neg at hcon
  have h1 : IsDiffOnDiffNormMemPred g μ (ζ, v) < IsDiffOnDiffNormMemPred g μ p0 := by
    calc IsDiffOnDiffNormMemPred g μ (ζ, v) = ∑ l ∈ Finset.range (μ + 1), ‖SchemesCurvesNs4 g l (ζ, v)‖ := rfl
      _ < ∑ _l ∈ Finset.range (μ + 1), IsDiffOnDiffNormMemPred g μ p0 / (μ + 1) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩
            (fun l hl => hcon l (by simp at hl; omega))
      _ = IsDiffOnDiffNormMemPred g μ p0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          field_simp
  exact absurd (isMinOn_iff.1 artin_galois_exists_of_submodule_matrix_lem _ (Set.mk_mem_prod hζ core_arithmetic_eq_lem_15176)) (not_le.2 h1)

theorem norm_sum_le_of_diff_on_diff_lem {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ζ ∈ K, ∀ t ∈ closedBall ζ ρ, ∀ v : Fin N → ℂ,
      ‖∑ j, v j * g j t‖ ≤ ‖v‖ * B := by
  have hK' : IsCompact (K + closedBall (0 : ℂ) ρ) := hK.add (isCompact_closedBall 0 ρ)
  have h_step_hyp_9864 : K + closedBall (0 : ℂ) ρ ⊆ Ω := by
    rintro _ ⟨ζ, hζ, w, hw, rfl⟩
    apply hb ζ hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    rw [mem_closedBall, dist_zero_right] at hw
    linarith
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn (f := fun x => ∑ j, ‖g j x‖)
    (continuousOn_finsetSum _ (fun j _ => ((hg j).continuousOn.mono h_step_hyp_9864).norm))
  refine ⟨max C 0, le_max_right _ _, fun ζ hζ t ht v => ?_⟩
  have cardSumDef_10 : t ∈ K + closedBall (0 : ℂ) ρ := by
    refine ⟨ζ, hζ, t - ζ, ?_, by ring⟩
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact ht
  have h1 := hC t cardSumDef_10
  rw [Real.norm_eq_abs] at h1
  calc ‖∑ j, v j * g j t‖ ≤ ∑ j, ‖v j * g j t‖ := norm_sum_le _ _
    _ = ∑ j, ‖v j‖ * ‖g j t‖ := by simp only [norm_mul]
    _ ≤ ∑ j, ‖v‖ * ‖g j t‖ := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (norm_le_pi_norm v j) (norm_nonneg _))
    _ = ‖v‖ * ∑ j, ‖g j t‖ := by rw [Finset.mul_sum]
    _ ≤ ‖v‖ * max C 0 := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (h1.trans (le_max_left _ _))) (norm_nonneg _)

theorem norm_sum_exists_of_diff_on_diff_lem {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ) (h_step_hyp_61992 : IsOpen Ω)
    (hc : IsConnected Ω) (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (h_le_hyp_10326 : ρ ≤ 1) (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) (C : Submodule ℂ (Fin N → ℂ))
    (hC : ∀ c ∈ C, c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0) :
    ∃ (μ : ℕ) (κ : ℝ), 1 ≤ κ ∧ ∀ c ∈ C, c ≠ 0 → ∀ ζ ∈ K, ∃ l ≤ μ,
      artinGaloisDef_152 l (fun u => ∑ j, c j * g j u) ζ ≠ 0 ∧
      (∀ t ∈ closedBall ζ ρ,
        ‖∑ j, c j * g j t‖ ≤ κ * ‖artinGaloisDef_152 l (fun u => ∑ j, c j * g j u) ζ‖ * ρ ^ l) ∧
      ‖c‖ ≤ κ * ‖artinGaloisDef_152 l (fun u => ∑ j, c j * g j u) ζ‖ := by
  have h_subset_hyp_24 : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  have hS : IsCompact (sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ))) :=
    (isCompact_sphere 0 1).inter_right C.closed_of_finiteDimensional
  have hSn : ∀ v ∈ sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ)),
      ∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0 := by
    rintro v ⟨hv1, matrix_linear_eq_lem_4296⟩
    refine hC v matrix_linear_eq_lem_4296 ?_
    intro h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hv1
    exact zero_ne_one hv1
  obtain ⟨μ, δ, hδ, hμ⟩ := matrix_linear_prop_of_matrix_lem g Ω K ρ h_step_hyp_61992 hc hg hK hρ hb _ hS hSn
  obtain ⟨B, hB0, hB⟩ := norm_sum_le_of_diff_on_diff_lem g Ω K ρ hg hK hρ hb
  have h_lt_hyp_1686 : 0 < ρ ^ μ := pow_pos hρ μ
  have schemes_curves_mem_lem_272 : 0 ≤ 1 / δ := by positivity
  have core_arithmetic_eq_lem_1694 : 0 ≤ B / (δ * ρ ^ μ) := by positivity
  refine ⟨μ, 1 + 1 / δ + B / (δ * ρ ^ μ), by linarith, ?_⟩
  intro c h_eq_zero_hyp_128 hc0 ζ hζ
  have val_fld_4140 : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have h_norm_ne_zero_hyp_4 : ((‖c‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast val_fld_4140.ne'
  obtain ⟨c', hc'⟩ : ∃ c' : Fin N → ℂ, c' = ((‖c‖ : ℝ) : ℂ)⁻¹ • c := ⟨_, rfl⟩
  have h_mem_hyp_3140 : c' ∈ sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ)) := by
    refine ⟨?_, hc' ▸ C.smul_mem _ h_eq_zero_hyp_128⟩
    rw [mem_sphere_zero_iff_norm, hc', norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos val_fld_4140]
    field_simp
  have h_step_hyp_39990 : c = ((‖c‖ : ℝ) : ℂ) • c' := by rw [hc', smul_inv_smul₀ h_norm_ne_zero_hyp_4]
  obtain ⟨l, h_step_hyp_36690, hl⟩ := hμ ζ hζ c' h_mem_hyp_3140
  have matrix_linear_eq_lem_13314 : artinGaloisDef_152 l (fun u => ∑ j, c j * g j u) ζ =
      ((‖c‖ : ℝ) : ℂ) * ∑ j, c' j * artinGaloisDef_152 l (g j) ζ := by
    rw [sum_eq_of_diff_on_diff_lem_2 g Ω h_step_hyp_61992 hg l c (h_subset_hyp_24 hζ)]
    conv_lhs => rw [h_step_hyp_39990]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hnorm : ‖artinGaloisDef_152 l (fun u => ∑ j, c j * g j u) ζ‖ = ‖c‖ * ‖SchemesCurvesNs4 g l (ζ, c')‖ := by
    rw [matrix_linear_eq_lem_13314, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos val_fld_4140]
    rfl
  have ha : 0 < ‖SchemesCurvesNs4 g l (ζ, c')‖ := lt_of_lt_of_le hδ hl
  refine ⟨l, h_step_hyp_36690, ?_, ?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hnorm
    have : 0 < ‖c‖ * ‖SchemesCurvesNs4 g l (ζ, c')‖ := mul_pos val_fld_4140 ha
    linarith
  · intro t ht
    have h1 := hB ζ hζ t ht c
    rw [hnorm]
    have h_le_hyp_9478 : ρ ^ μ ≤ ρ ^ l := pow_le_pow_of_le_one hρ.le h_le_hyp_10326 h_step_hyp_36690
    have h_zmod_hyp_30 : B / (δ * ρ ^ μ) ≤ 1 + 1 / δ + B / (δ * ρ ^ μ) := by linarith
    have h2 : B / (δ * ρ ^ μ) * (‖c‖ * δ) * ρ ^ μ = ‖c‖ * B := by
      field_simp
    calc ‖∑ j, c j * g j t‖ ≤ ‖c‖ * B := h1
      _ = B / (δ * ρ ^ μ) * (‖c‖ * δ) * ρ ^ μ := h2.symm
      _ ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * (‖c‖ * ‖SchemesCurvesNs4 g l (ζ, c')‖) * ρ ^ l := by
          apply mul_le_mul _ h_le_hyp_9478 h_lt_hyp_1686.le (by positivity)
          exact mul_le_mul h_zmod_hyp_30 (mul_le_mul_of_nonneg_left hl val_fld_4140.le) (by positivity)
            (by linarith)
  · rw [hnorm]
    have h3 : 1 ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * ‖SchemesCurvesNs4 g l (ζ, c')‖ := by
      calc (1 : ℝ) = 1 / δ * δ := by field_simp
        _ ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * ‖SchemesCurvesNs4 g l (ζ, c')‖ :=
            mul_le_mul (by linarith) hl hδ.le (by linarith)
    nlinarith

end

end PolynomialRingsNs360.A.MatrixLinearNs778

namespace PolynomialRingsNs360.A

open Metric Filter Topology

theorem matrix_linear_subset_lem_72 : IsDiffOnDiffCompactExistsPred2 := by
  intro N g Ω K ρ h_step_hyp_61992 hc hg hK hρ h_le_hyp_10326 hb
  have h_subset_hyp_24 : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  let T : (Fin N → ℂ) →ₗ[ℂ] (Ω → ℂ) :=
    { toFun := fun v u => ∑ j, v j * g j u
      map_add' := fun v w => by
        funext u
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        funext u
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  obtain ⟨C, h_le_hyp_7960⟩ := Submodule.exists_isCompl (LinearMap.ker T)
  have hC : ∀ c ∈ C, c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0 := by
    intro c h_eq_zero_hyp_128 hc0
    by_contra h
    push_neg at h
    have det_exists_lem_30 : c ∈ LinearMap.ker T := LinearMap.mem_ker.2 (funext fun u => h u.1 u.2)
    have h5 : c ∈ LinearMap.ker T ⊓ C := ⟨det_exists_lem_30, h_eq_zero_hyp_128⟩
    rw [h_le_hyp_7960.inf_eq_bot, Submodule.mem_bot] at h5
    exact hc0 h5
  obtain ⟨μ, κ, hκ, h_eq_hyp_1326⟩ := MatrixLinearNs778.norm_sum_exists_of_diff_on_diff_lem g Ω K ρ h_step_hyp_61992 hc hg hK hρ h_le_hyp_10326 hb C hC
  refine ⟨μ, κ, fun v core_arithmetic_eq_lem_15176 ζ hζ => ?_⟩
  obtain ⟨w, hw, c, h_eq_zero_hyp_128, hwc⟩ : ∃ w ∈ LinearMap.ker T, ∃ c ∈ C, w + c = v :=
    Submodule.mem_sup.1 (by rw [h_le_hyp_7960.sup_eq_top]; exact Submodule.mem_top)
  have hfw : ∀ u ∈ Ω, ∑ j, w j * g j u = 0 := fun u hu =>
    congrFun (LinearMap.mem_ker.1 hw) ⟨u, hu⟩
  have heq : ∀ u ∈ Ω, ∑ j, v j * g j u = ∑ j, c j * g j u := by
    intro u hu
    rw [← hwc]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hfw u hu, zero_add]
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨u, hu, coeff_ne_zero_of_val_lem⟩ := core_arithmetic_eq_lem_15176
    apply coeff_ne_zero_of_val_lem
    rw [heq u hu]
    simp
  obtain ⟨l, h_step_hyp_36690, coeff_ne_zero_of_val_lem, supp_coeff_le_of_mvpoly_poly_lem_80, -⟩ := h_eq_hyp_1326 c h_eq_zero_hyp_128 hc0 ζ hζ
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun u => ∑ j, v j * g j u) =ᶠ[𝓝 ζ] (fun u => ∑ j, c j * g j u) := by
    filter_upwards [h_step_hyp_61992.mem_nhds (h_subset_hyp_24 hζ)] with u hu using heq u hu
  have h_step_hyp_35994 : artinGaloisDef_152 l (fun u => ∑ j, v j * g j u) ζ = artinGaloisDef_152 l (fun u => ∑ j, c j * g j u) ζ := by
    unfold artinGaloisDef_152
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12.iteratedDeriv_eq l]
  refine ⟨hκ, (MatrixLinearNs778.diff_on_diff_sum_eq_lem g Ω hg v).mono (hb ζ hζ), l, h_step_hyp_36690, h_step_hyp_35994 ▸ coeff_ne_zero_of_val_lem, fun t ht => ?_⟩
  show ‖∑ j, v j * g j t‖ ≤ _
  rw [h_step_hyp_35994, heq t (hb ζ hζ (closedBall_subset_ball (by linarith) ht))]
  exact supp_coeff_le_of_mvpoly_poly_lem_80 t ht

theorem submodule_sum_exists_lem_4 : IsDiffOnDiffCompactExistsPred := by
  intro N g Ω K ρ h_step_hyp_61992 hc hg hK hρ h_le_hyp_10326 hb hli
  have hC : ∀ c ∈ (⊤ : Submodule ℂ (Fin N → ℂ)), c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0 := by
    intro c _ hc0
    by_contra h
    push_neg at h
    apply hc0
    have core_arithmetic_eq_lem_23628 := Fintype.linearIndependent_iff.1 hli c (by
      funext u
      rw [Finset.sum_apply]
      simpa using h u u.2)
    funext j
    exact core_arithmetic_eq_lem_23628 j
  obtain ⟨μ, κ, hκ, h_eq_hyp_1326⟩ := MatrixLinearNs778.norm_sum_exists_of_diff_on_diff_lem g Ω K ρ h_step_hyp_61992 hc hg hK hρ h_le_hyp_10326 hb ⊤ hC
  refine ⟨μ, κ, fun v ζ hζ => ?_⟩
  by_cases core_arithmetic_eq_lem_15176 : v = 0
  · refine ⟨fun h => absurd core_arithmetic_eq_lem_15176 h, 0, Nat.zero_le _, ?_⟩
    rw [core_arithmetic_eq_lem_15176, norm_zero]
    exact mul_nonneg (by linarith) (norm_nonneg _)
  · obtain ⟨l, h_step_hyp_36690, coeff_ne_zero_of_val_lem, supp_coeff_le_of_mvpoly_poly_lem_80, hn⟩ := h_eq_hyp_1326 v Submodule.mem_top core_arithmetic_eq_lem_15176 ζ hζ
    exact ⟨fun _ => ⟨hκ, (MatrixLinearNs778.diff_on_diff_sum_eq_lem g Ω hg v).mono (hb ζ hζ), l, h_step_hyp_36690, coeff_ne_zero_of_val_lem, supp_coeff_le_of_mvpoly_poly_lem_80⟩,
      l, h_step_hyp_36690, hn⟩

end PolynomialRingsNs360.A
