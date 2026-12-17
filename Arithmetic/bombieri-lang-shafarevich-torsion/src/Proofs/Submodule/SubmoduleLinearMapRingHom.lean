import Mathlib
import Proofs.Calculus.LinIndepComplexDeriv

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.A.SubmoduleLinearMapNs6

open Metric Filter Topology
open scoped Pointwise

noncomputable section

def AuxStruct8 {N : ℕ} (g : Fin N → ℂ → ℂ) (l : ℕ) (p : ℂ × (Fin N → ℂ)) : ℂ :=
  ∑ j, p.2 j * aux_sym_905 l (g j) p.1

def aux_sym_9083 {N : ℕ} (g : Fin N → ℂ → ℂ) (μ : ℕ) (p : ℂ × (Fin N → ℂ)) : ℝ :=
  ∑ l ∈ Finset.range (μ + 1), ‖AuxStruct8 g l p‖

theorem complex_deriv_lem_41 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (v : Fin N → ℂ) :
    DifferentiableOn ℂ (fun u => ∑ j, v j * g j u) Ω :=
  DifferentiableOn.fun_sum (fun j _ => (hg j).const_mul (v j))

theorem sum_eq_of_complex_deriv_lem {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (h_step_54887 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) (v : Fin N → ℂ) {ζ : ℂ} (hζ : ζ ∈ Ω) :
    aux_sym_905 l (fun u => ∑ j, v j * g j u) ζ = ∑ j, v j * aux_sym_905 l (g j) ζ := by
  have hc : ∀ j, ContDiffAt ℂ l (g j) ζ := fun j =>
    ((hg j).contDiffOn h_step_54887).contDiffAt (h_step_54887.mem_nhds hζ)
  unfold aux_sym_905
  rw [iteratedDeriv_fun_sum (fun j _ => contDiffAt_const.mul (hc j))]
  simp only [iteratedDeriv_const_mul (v _) (hc _), smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem continuous_of_complex_deriv_lem_2 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (h_step_54887 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) (j : Fin N) :
    ContinuousOn (fun ζ => aux_sym_905 l (g j) ζ) Ω := by
  have h := ((hg j).analyticOnNhd h_step_54887).iterated_deriv l
  simp only [aux_sym_905, iteratedDeriv_eq_iterate, smul_eq_mul]
  exact continuousOn_const.mul h.continuousOn

theorem continuous_of_complex_deriv_lem_7 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (h_step_54887 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) :
    ContinuousOn (AuxStruct8 g l) (Ω ×ˢ Set.univ) := by
  unfold AuxStruct8
  apply continuousOn_finsetSum
  intro j _
  refine ((continuous_apply j).comp continuous_snd).continuousOn.mul ?_
  exact (continuous_of_complex_deriv_lem_2 g Ω h_step_54887 hg l j).comp continuousOn_fst (fun p hp => hp.1)

theorem continuous_of_complex_deriv_lem_4 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (h_step_54887 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (μ : ℕ) :
    ContinuousOn (aux_sym_9083 g μ) (Ω ×ˢ Set.univ) := by
  unfold aux_sym_9083
  apply continuousOn_finsetSum
  intro l _
  exact (continuous_of_complex_deriv_lem_7 g Ω h_step_54887 hg l).norm

theorem ne_zero_of_complex_deriv_lem_7 {f : ℂ → ℂ} {Ω : Set ℂ} (h_step_54887 : IsOpen Ω) (hc : IsConnected Ω)
    (hf : DifferentiableOn ℂ f Ω) (aux_sym_8036 : ∃ u ∈ Ω, f u ≠ 0) {ζ : ℂ} {r : ℝ}
    (hb : ball ζ r ⊆ Ω) (hr : 0 < r) : ∃ l, aux_sym_905 l f ζ ≠ 0 := by
  by_contra h
  push_neg at h
  have hd : ∀ n, iteratedDeriv n f ζ = 0 := by
    intro n
    have h1 := h n
    unfold aux_sym_905 at h1
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)))
    · exact h2
  have hz : ∀ z ∈ ball ζ r, f z = 0 := by
    intro z hz
    rw [← Complex.taylorSeries_eq_on_ball' hz (hf.mono hb)]
    simp [hd]
  have aux_sym_398 : f =ᶠ[𝓝 ζ] 0 := by
    filter_upwards [ball_mem_nhds ζ hr] with z hz' using hz z hz'
  have h0 := (hf.analyticOnNhd h_step_54887).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hc.isPreconnected (hb (mem_ball_self hr)) aux_sym_398
  obtain ⟨u, hu, hfu⟩ := aux_sym_8036
  exact hfu (h0 hu)

theorem aux_sym_216 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ) (h_step_54887 : IsOpen Ω)
    (hc : IsConnected Ω) (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) (S : Set (Fin N → ℂ)) (hS : IsCompact S)
    (hSn : ∀ v ∈ S, ∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0) :
    ∃ (μ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ ζ ∈ K, ∀ v ∈ S, ∃ l ≤ μ, δ ≤ ‖AuxStruct8 g l (ζ, v)‖ := by
  have h_step_5514 : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  let O : ℕ → Set (ℂ × (Fin N → ℂ)) := fun μ => (Ω ×ˢ Set.univ) ∩ aux_sym_9083 g μ ⁻¹' Set.Ioi 0
  have hO : ∀ μ, IsOpen (O μ) := fun μ =>
    (continuous_of_complex_deriv_lem_4 g Ω h_step_54887 hg μ).isOpen_inter_preimage (h_step_54887.prod isOpen_univ) isOpen_Ioi
  have hmono : Monotone O := by
    intro a b hab p hp
    refine ⟨hp.1, ?_⟩
    have h1 : aux_sym_9083 g a p ≤ aux_sym_9083 g b p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun _ _ _ => norm_nonneg _)
    exact lt_of_lt_of_le hp.2 h1
  have hcov : K ×ˢ S ⊆ ⋃ μ, O μ := by
    rintro ⟨ζ, v⟩ ⟨hζ, aux_sym_6589⟩
    obtain ⟨l, hl⟩ := ne_zero_of_complex_deriv_lem_7 h_step_54887 hc (complex_deriv_lem_41 g Ω hg v) (hSn v aux_sym_6589) (hb ζ hζ)
      (by linarith)
    rw [sum_eq_of_complex_deriv_lem g Ω h_step_54887 hg l v (h_step_5514 hζ)] at hl
    refine Set.mem_iUnion.2 ⟨l, ⟨h_step_5514 hζ, trivial⟩, ?_⟩
    show 0 < aux_sym_9083 g l (ζ, v)
    have h2 : 0 < ‖AuxStruct8 g l (ζ, v)‖ := norm_pos_iff.2 hl
    exact lt_of_lt_of_le h2 (Finset.single_le_sum (f := fun l' => ‖AuxStruct8 g l' (ζ, v)‖)
      (fun _ _ => norm_nonneg _) (Finset.self_mem_range_succ l))
  obtain ⟨μ, hμ⟩ := (hK.prod hS).elim_directed_cover O hO hcov hmono.directed_le
  rcases (K ×ˢ S).eq_empty_or_nonempty with he | aux_sym_8036
  · refine ⟨μ, 1, one_pos, fun ζ hζ v aux_sym_6589 => ?_⟩
    have h3 : (ζ, v) ∈ K ×ˢ S := Set.mk_mem_prod hζ aux_sym_6589
    rw [he] at h3
    exact absurd h3 (Set.notMem_empty _)
  obtain ⟨p0, hp0, aux_sym_2099⟩ := (hK.prod hS).exists_isMinOn aux_sym_8036
    ((continuous_of_complex_deriv_lem_4 g Ω h_step_54887 hg μ).mono (Set.prod_mono h_step_5514 (Set.subset_univ _)))
  have hpos : 0 < aux_sym_9083 g μ p0 := (hμ hp0).2
  refine ⟨μ, aux_sym_9083 g μ p0 / (μ + 1), by positivity, fun ζ hζ v aux_sym_6589 => ?_⟩
  by_contra hcon
  push_neg at hcon
  have h1 : aux_sym_9083 g μ (ζ, v) < aux_sym_9083 g μ p0 := by
    calc aux_sym_9083 g μ (ζ, v) = ∑ l ∈ Finset.range (μ + 1), ‖AuxStruct8 g l (ζ, v)‖ := rfl
      _ < ∑ _l ∈ Finset.range (μ + 1), aux_sym_9083 g μ p0 / (μ + 1) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩
            (fun l hl => hcon l (by simp at hl; omega))
      _ = aux_sym_9083 g μ p0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          field_simp
  exact absurd (isMinOn_iff.1 aux_sym_2099 _ (Set.mk_mem_prod hζ aux_sym_6589)) (not_le.2 h1)

theorem complex_dist_le_of_deriv_lem_2 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ζ ∈ K, ∀ t ∈ closedBall ζ ρ, ∀ v : Fin N → ℂ,
      ‖∑ j, v j * g j t‖ ≤ ‖v‖ * B := by
  have hK' : IsCompact (K + closedBall (0 : ℂ) ρ) := hK.add (isCompact_closedBall 0 ρ)
  have h_step_8673 : K + closedBall (0 : ℂ) ρ ⊆ Ω := by
    rintro _ ⟨ζ, hζ, w, hw, rfl⟩
    apply hb ζ hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    rw [mem_closedBall, dist_zero_right] at hw
    linarith
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn (f := fun x => ∑ j, ‖g j x‖)
    (continuousOn_finsetSum _ (fun j _ => ((hg j).continuousOn.mono h_step_8673).norm))
  refine ⟨max C 0, le_max_right _ _, fun ζ hζ t ht v => ?_⟩
  have aux_sym_9582 : t ∈ K + closedBall (0 : ℂ) ρ := by
    refine ⟨ζ, hζ, t - ζ, ?_, by ring⟩
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact ht
  have h1 := hC t aux_sym_9582
  rw [Real.norm_eq_abs] at h1
  calc ‖∑ j, v j * g j t‖ ≤ ∑ j, ‖v j * g j t‖ := norm_sum_le _ _
    _ = ∑ j, ‖v j‖ * ‖g j t‖ := by simp only [norm_mul]
    _ ≤ ∑ j, ‖v‖ * ‖g j t‖ := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (norm_le_pi_norm v j) (norm_nonneg _))
    _ = ‖v‖ * ∑ j, ‖g j t‖ := by rw [Finset.mul_sum]
    _ ≤ ‖v‖ * max C 0 := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (h1.trans (le_max_left _ _))) (norm_nonneg _)

theorem aux_sym_1628 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ) (h_step_54887 : IsOpen Ω)
    (hc : IsConnected Ω) (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (h_step_36804 : ρ ≤ 1) (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) (C : Submodule ℂ (Fin N → ℂ))
    (hC : ∀ c ∈ C, c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0) :
    ∃ (μ : ℕ) (κ : ℝ), 1 ≤ κ ∧ ∀ c ∈ C, c ≠ 0 → ∀ ζ ∈ K, ∃ l ≤ μ,
      aux_sym_905 l (fun u => ∑ j, c j * g j u) ζ ≠ 0 ∧
      (∀ t ∈ closedBall ζ ρ,
        ‖∑ j, c j * g j t‖ ≤ κ * ‖aux_sym_905 l (fun u => ∑ j, c j * g j u) ζ‖ * ρ ^ l) ∧
      ‖c‖ ≤ κ * ‖aux_sym_905 l (fun u => ∑ j, c j * g j u) ζ‖ := by
  have h_step_5514 : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  have hS : IsCompact (sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ))) :=
    (isCompact_sphere 0 1).inter_right C.closed_of_finiteDimensional
  have hSn : ∀ v ∈ sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ)),
      ∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0 := by
    rintro v ⟨hv1, aux_sym_3543⟩
    refine hC v aux_sym_3543 ?_
    intro h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hv1
    exact zero_ne_one hv1
  obtain ⟨μ, δ, hδ, hμ⟩ := aux_sym_216 g Ω K ρ h_step_54887 hc hg hK hρ hb _ hS hSn
  obtain ⟨B, hB0, hB⟩ := complex_dist_le_of_deriv_lem_2 g Ω K ρ hg hK hρ hb
  have h_step_40490 : 0 < ρ ^ μ := pow_pos hρ μ
  have aux_sym_6640 : 0 ≤ 1 / δ := by positivity
  have aux_sym_969 : 0 ≤ B / (δ * ρ ^ μ) := by positivity
  refine ⟨μ, 1 + 1 / δ + B / (δ * ρ ^ μ), by linarith, ?_⟩
  intro c h_step_43568 hc0 ζ hζ
  have aux_sym_6910 : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have h_step_42100 : ((‖c‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast aux_sym_6910.ne'
  obtain ⟨c', hc'⟩ : ∃ c' : Fin N → ℂ, c' = ((‖c‖ : ℝ) : ℂ)⁻¹ • c := ⟨_, rfl⟩
  have h_step_40699 : c' ∈ sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ)) := by
    refine ⟨?_, hc' ▸ C.smul_mem _ h_step_43568⟩
    rw [mem_sphere_zero_iff_norm, hc', norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos aux_sym_6910]
    field_simp
  have h_step_35289 : c = ((‖c‖ : ℝ) : ℂ) • c' := by rw [hc', smul_inv_smul₀ h_step_42100]
  obtain ⟨l, h_step_32383, hl⟩ := hμ ζ hζ c' h_step_40699
  have aux_sym_10452 : aux_sym_905 l (fun u => ∑ j, c j * g j u) ζ =
      ((‖c‖ : ℝ) : ℂ) * ∑ j, c' j * aux_sym_905 l (g j) ζ := by
    rw [sum_eq_of_complex_deriv_lem g Ω h_step_54887 hg l c (h_step_5514 hζ)]
    conv_lhs => rw [h_step_35289]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hnorm : ‖aux_sym_905 l (fun u => ∑ j, c j * g j u) ζ‖ = ‖c‖ * ‖AuxStruct8 g l (ζ, c')‖ := by
    rw [aux_sym_10452, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos aux_sym_6910]
    rfl
  have ha : 0 < ‖AuxStruct8 g l (ζ, c')‖ := lt_of_lt_of_le hδ hl
  refine ⟨l, h_step_32383, ?_, ?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hnorm
    have : 0 < ‖c‖ * ‖AuxStruct8 g l (ζ, c')‖ := mul_pos aux_sym_6910 ha
    linarith
  · intro t ht
    have h1 := hB ζ hζ t ht c
    rw [hnorm]
    have h_step_33735 : ρ ^ μ ≤ ρ ^ l := pow_le_pow_of_le_one hρ.le h_step_36804 h_step_32383
    have h_step_50299 : B / (δ * ρ ^ μ) ≤ 1 + 1 / δ + B / (δ * ρ ^ μ) := by linarith
    have h2 : B / (δ * ρ ^ μ) * (‖c‖ * δ) * ρ ^ μ = ‖c‖ * B := by
      field_simp
    calc ‖∑ j, c j * g j t‖ ≤ ‖c‖ * B := h1
      _ = B / (δ * ρ ^ μ) * (‖c‖ * δ) * ρ ^ μ := h2.symm
      _ ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * (‖c‖ * ‖AuxStruct8 g l (ζ, c')‖) * ρ ^ l := by
          apply mul_le_mul _ h_step_33735 h_step_40490.le (by positivity)
          exact mul_le_mul h_step_50299 (mul_le_mul_of_nonneg_left hl aux_sym_6910.le) (by positivity)
            (by linarith)
  · rw [hnorm]
    have h3 : 1 ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * ‖AuxStruct8 g l (ζ, c')‖ := by
      calc (1 : ℝ) = 1 / δ * δ := by field_simp
        _ ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * ‖AuxStruct8 g l (ζ, c')‖ :=
            mul_le_mul (by linarith) hl hδ.le (by linarith)
    nlinarith

end

end aux_sym_1422.A.SubmoduleLinearMapNs6

namespace aux_sym_1422.A

open Metric Filter Topology

theorem aux_lem_22564 : auxDef_7933 := by
  intro N g Ω K ρ h_step_54887 hc hg hK hρ h_step_36804 hb
  have h_step_5514 : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  let T : (Fin N → ℂ) →ₗ[ℂ] (Ω → ℂ) :=
    { toFun := fun v u => ∑ j, v j * g j u
      map_add' := fun v w => by
        funext u
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        funext u
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  obtain ⟨C, h_step_28534⟩ := Submodule.exists_isCompl (LinearMap.ker T)
  have hC : ∀ c ∈ C, c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0 := by
    intro c h_step_43568 hc0
    by_contra h
    push_neg at h
    have aux_sym_5181 : c ∈ LinearMap.ker T := LinearMap.mem_ker.2 (funext fun u => h u.1 u.2)
    have h5 : c ∈ LinearMap.ker T ⊓ C := ⟨aux_sym_5181, h_step_43568⟩
    rw [h_step_28534.inf_eq_bot, Submodule.mem_bot] at h5
    exact hc0 h5
  obtain ⟨μ, κ, hκ, h_step_7688⟩ := SubmoduleLinearMapNs6.aux_sym_1628 g Ω K ρ h_step_54887 hc hg hK hρ h_step_36804 hb C hC
  refine ⟨μ, κ, fun v aux_sym_6589 ζ hζ => ?_⟩
  obtain ⟨w, hw, c, h_step_43568, hwc⟩ : ∃ w ∈ LinearMap.ker T, ∃ c ∈ C, w + c = v :=
    Submodule.mem_sup.1 (by rw [h_step_28534.sup_eq_top]; exact Submodule.mem_top)
  have hfw : ∀ u ∈ Ω, ∑ j, w j * g j u = 0 := fun u hu =>
    congrFun (LinearMap.mem_ker.1 hw) ⟨u, hu⟩
  have heq : ∀ u ∈ Ω, ∑ j, v j * g j u = ∑ j, c j * g j u := by
    intro u hu
    rw [← hwc]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hfw u hu, zero_add]
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨u, hu, aux_sym_8036⟩ := aux_sym_6589
    apply aux_sym_8036
    rw [heq u hu]
    simp
  obtain ⟨l, h_step_32383, aux_sym_8036, aux_sym_7917, -⟩ := h_step_7688 c h_step_43568 hc0 ζ hζ
  have aux_sym_398 : (fun u => ∑ j, v j * g j u) =ᶠ[𝓝 ζ] (fun u => ∑ j, c j * g j u) := by
    filter_upwards [h_step_54887.mem_nhds (h_step_5514 hζ)] with u hu using heq u hu
  have h_step_31754 : aux_sym_905 l (fun u => ∑ j, v j * g j u) ζ = aux_sym_905 l (fun u => ∑ j, c j * g j u) ζ := by
    unfold aux_sym_905
    rw [aux_sym_398.iteratedDeriv_eq l]
  refine ⟨hκ, (SubmoduleLinearMapNs6.complex_deriv_lem_41 g Ω hg v).mono (hb ζ hζ), l, h_step_32383, h_step_31754 ▸ aux_sym_8036, fun t ht => ?_⟩
  show ‖∑ j, v j * g j t‖ ≤ _
  rw [h_step_31754, heq t (hb ζ hζ (closedBall_subset_ball (by linarith) ht))]
  exact aux_sym_7917 t ht

theorem aux_lem_14269 : auxDef_5172 := by
  intro N g Ω K ρ h_step_54887 hc hg hK hρ h_step_36804 hb hli
  have hC : ∀ c ∈ (⊤ : Submodule ℂ (Fin N → ℂ)), c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0 := by
    intro c _ hc0
    by_contra h
    push_neg at h
    apply hc0
    have aux_sym_10106 := Fintype.linearIndependent_iff.1 hli c (by
      funext u
      rw [Finset.sum_apply]
      simpa using h u u.2)
    funext j
    exact aux_sym_10106 j
  obtain ⟨μ, κ, hκ, h_step_7688⟩ := SubmoduleLinearMapNs6.aux_sym_1628 g Ω K ρ h_step_54887 hc hg hK hρ h_step_36804 hb ⊤ hC
  refine ⟨μ, κ, fun v ζ hζ => ?_⟩
  by_cases aux_sym_6589 : v = 0
  · refine ⟨fun h => absurd aux_sym_6589 h, 0, Nat.zero_le _, ?_⟩
    rw [aux_sym_6589, norm_zero]
    exact mul_nonneg (by linarith) (norm_nonneg _)
  · obtain ⟨l, h_step_32383, aux_sym_8036, aux_sym_7917, hn⟩ := h_step_7688 v Submodule.mem_top aux_sym_6589 ζ hζ
    exact ⟨fun _ => ⟨hκ, (SubmoduleLinearMapNs6.complex_deriv_lem_41 g Ω hg v).mono (hb ζ hζ), l, h_step_32383, aux_sym_8036, aux_sym_7917⟩,
      l, h_step_32383, hn⟩

end aux_sym_1422.A
