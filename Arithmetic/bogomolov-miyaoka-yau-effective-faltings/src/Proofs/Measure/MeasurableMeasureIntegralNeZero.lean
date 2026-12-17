import Proofs.General.AuxLemmas772

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace aux_sym_5167.aux_sym_7962.Order
open AuxNs5459 (AuxStruct22)

private theorem aux_lem_19667 {n : ℕ} {Δ : MvPolynomial (Fin n) ℂ} {K : Set (AuxStruct22 n)} (hK : aux_decl_707 Δ K) :
    ∃ ε > 0, ∃ t : Finset (AuxStruct22 n), (∀ c ∈ t, c ∈ K) ∧ K ⊆ (⋃ c ∈ t, ball c ε) ∧
      aux_decl_707 Δ (cthickening (2 * ε) K) ∧ ∀ c ∈ t, ∀ ξ ∈ ball c (3 * ε), MvPolynomial.eval ξ Δ ≠ 0 := by
  obtain ⟨δ, hδ, hsub⟩ := hK.1.exists_cthickening_subset_open (t := {ξ | MvPolynomial.eval ξ Δ ≠ 0})
    (isOpen_ne_fun (MvPolynomial.continuous_eval Δ) continuous_const) hK.2
  refine ⟨δ / 4, by positivity, ?_⟩
  obtain ⟨t, aux_sym_9582, hcov⟩ := hK.1.elim_nhds_subcover (fun c => ball c (δ / 4))
    fun c _ => ball_mem_nhds c (by positivity)
  refine ⟨t, aux_sym_9582, hcov, ⟨hK.1.cthickening, fun ξ hξ => hsub (cthickening_mono (by linarith) K hξ)⟩, ?_⟩
  intro c hc ξ hξ
  exact hsub (mem_cthickening_of_dist_le ξ c δ K (aux_sym_9582 c hc) (by have := mem_ball.1 hξ; linarith))

private theorem measure_finrank_le_of_integral_lem (h_step_9001 : measurableMeasureIntegralDef_4) {n d : ℕ} {X : Type} {ε : ℝ} (hε : 0 < ε)
    (t : Finset (AuxStruct22 n)) (σ : t → Fin d → AuxStruct22 n → X) (V : Submodule ℂ (X → ℂ))
    (hfin : Module.Finite ℂ V) (hV : V ≠ ⊥)
    (hcont : ∀ f ∈ V, ∀ (c : t) i, ContinuousOn (f ∘ σ c i) (ball (c : AuxStruct22 n) (3 * ε)))
    (h_step_47938 : ∀ f ∈ V, ∀ (c : t) i, ∀ ξ ∈ ball (c : AuxStruct22 n) ε, ENNReal.ofReal (‖f (σ c i ξ)‖ ^ 2) * volume (ball ξ ε) ≤
      ∫⁻ z in ball ξ ε, ENNReal.ofReal (‖f (σ c i z)‖ ^ 2))
    (aux_sym_6647 : ∀ f ∈ V, (∀ (c : t) i, ∀ ζ ∈ ball (c : AuxStruct22 n) (2 * ε), f (σ c i ζ) = 0) → f = 0) :
    ∃ f ∈ V, (∀ c : t, ∀ ξ ∈ ball (c : AuxStruct22 n) ε, ∑ i, ‖f (σ c i ξ)‖ ^ 2 ≤ 1) ∧
      ∃ (c : t) (i : Fin d), ∃ ζ ∈ closedBall (c : AuxStruct22 n) (2 * ε),
        (Module.finrank ℂ V : ℝ) ≤ t.card * (volume (closedBall (0 : AuxStruct22 n) (2 * ε))).toReal /
          (volume (ball (0 : AuxStruct22 n) ε)).toReal * d * ‖f (σ c i ζ)‖ ^ 2 := by
  classical
  set h_step_37590 := (volume (ball (0 : AuxStruct22 n) ε)).toReal with h_step_50608
  set h_step_765 := (volume (closedBall (0 : AuxStruct22 n) (2 * ε))).toReal with h_step_31871
  have h_step_48031 : 0 < h_step_37590 := ENNReal.toReal_pos (measure_ball_pos _ _ hε).ne' measure_ball_lt_top.ne
  have hsq : ∀ z : ℂ, ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hcb : ∀ c : t, closedBall (c : AuxStruct22 n) (2 * ε) ⊆ ball (c : AuxStruct22 n) (3 * ε) := fun c =>
    closedBall_subset_ball (by linarith)
  let g : (t × Fin d) × AuxStruct22 n → X := fun y => σ y.1.1 y.1.2 y.2
  let μ : Measure ((t × Fin d) × AuxStruct22 n) := Measure.sum fun a : t × Fin d =>
    (volume.restrict (closedBall (a.1 : AuxStruct22 n) (2 * ε))).map (Prod.mk a)
  let A : Set ((t × Fin d) × AuxStruct22 n) := {y | y.2 ∈ closedBall (y.1.1 : AuxStruct22 n) (2 * ε)}
  let L := LinearMap.funLeft ℂ ℂ g
  have h_step_34942 : ∀ (f : X → ℂ) y, L f y = f (σ y.1.1 y.1.2 y.2) := fun _ _ => rfl
  have h_step_4848 : μ univ = ((t.card * d : ℕ) : ℝ≥0∞) * volume (closedBall (0 : AuxStruct22 n) (2 * ε)) := by
    simp only [μ, Measure.sum_apply _ MeasurableSet.univ, Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Measure.addHaar_closedBall_center, tsum_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul]
  have : IsFiniteMeasure μ := ⟨by
    rw [h_step_4848]; exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_closedBall_lt_top⟩
  have hA : μ Aᶜ = 0 := by
    simp only [μ, Measure.sum_apply_of_countable, (measurableEmbedding_prodMk_left _).map_apply]
    refine ENNReal.tsum_eq_zero.2 fun a => ?_
    rw [Measure.restrict_apply' measurableSet_closedBall]
    convert measure_empty (μ := (volume : Measure (AuxStruct22 n)))
    ext ζ
    simp [A]
  have hae : ∀ (P : (t × Fin d) × AuxStruct22 n → Prop) a, (∀ᵐ y ∂μ, P y) →
      ∀ᵐ ζ ∂volume.restrict (closedBall (a.1 : AuxStruct22 n) (2 * ε)), P (a, ζ) := fun P a h =>
    ae_of_ae_map measurable_prodMk_left.aemeasurable (ae_mono (Measure.le_sum _ a) h)
  have hinj : ∀ f ∈ V, (∀ᵐ y ∂μ, L f y = 0) → f = 0 := fun f hf h => aux_sym_6647 f hf fun c i => by
    have h1 := ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall (hae _ (c, i) h)
    exact Measure.eqOn_open_of_ae_eq (f := f ∘ σ c i) (g := 0) h1 isOpen_ball
      ((hcont f hf c i).mono (ball_subset_ball (by linarith))) continuousOn_const
  let φ := L.domRestrict V
  have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun v aux_sym_6589 =>
    Subtype.ext (hinj v v.2 (Eventually.of_forall fun y => congr_fun aux_sym_6589 y))
  have hrange : φ.range = V.map L := LinearMap.range_domRestrict V L
  have hrank : Module.finrank ℂ (V.map L) = Module.finrank ℂ V := by
    rw [← hrange, LinearMap.finrank_range_of_inj hφ]
  have := hfin
  have h_step_47003 : Module.Finite ℂ (V.map L) := Module.Finite.map V L
  have hW : V.map L ≠ ⊥ := by
    obtain ⟨f, hf, aux_sym_706⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    refine (Submodule.ne_bot_iff _).2 ⟨L f, Submodule.mem_map_of_mem hf, fun h => aux_sym_706 ?_⟩
    exact hinj f hf (Eventually.of_forall fun y => congr_fun h y)

  have hmem : ∀ F ∈ V.map L, MemLp F 2 μ ∧ (F =ᵐ[μ] 0 → F = 0) := by
    rintro F hF
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 hF
    refine ⟨?_, fun h => by rw [hinj f hf h, map_zero]⟩
    have aux_sym_7917 : ∀ a : t × Fin d, ∃ C, ∀ ζ ∈ closedBall (a.1 : AuxStruct22 n) (2 * ε), ‖f (σ a.1 a.2 ζ)‖ ≤ C := fun a =>
      (isCompact_closedBall _ _).exists_bound_of_continuousOn ((hcont f hf a.1 a.2).mono (hcb a.1))
    choose C hC using aux_sym_7917
    refine MemLp.of_bound ?_ (∑ a, |C a|) ((show ∀ᵐ y ∂μ, y ∈ A from mem_ae_iff.2 hA).mono fun y hy => ?_)
    · refine aestronglyMeasurable_sum_measure_iff.2 fun a =>
        (measurableEmbedding_prodMk_left (β := AuxStruct22 n) a).aestronglyMeasurable_map_iff.2 ?_
      exact ((hcont f hf a.1 a.2).mono (hcb a.1)).aestronglyMeasurable measurableSet_closedBall
    · rw [h_step_34942]
      exact (hC y.1 y.2 hy).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun a => |C a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y.1)))
  obtain ⟨F, h_step_5656, hint, y, hyA, hdim⟩ := h_step_9001 _ μ A (V.map L) h_step_47003 hW hA hmem
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 h_step_5656
  have hint' : ∑ a : t × Fin d, ∫⁻ ζ in closedBall (a.1 : AuxStruct22 n) (2 * ε), ‖f (σ a.1 a.2 ζ)‖ₑ ^ 2 ≤ 1 := by
    rw [lintegral_sum_measure, tsum_fintype] at hint
    refine le_of_eq_of_le (Finset.sum_congr rfl fun a _ => ?_) hint
    rw [(measurableEmbedding_prodMk_left (β := AuxStruct22 n) a).lintegral_map]
    rfl
  refine ⟨(Real.sqrt h_step_37590 : ℂ) • f, V.smul_mem _ hf, fun c ξ hξ => ?_, y.1.1, y.1.2, y.2, hyA, ?_⟩
  · have hle : ∑ i, ENNReal.ofReal (‖f (σ c i ξ)‖ ^ 2) * volume (ball ξ ε) ≤ 1 := by
      refine le_trans (b := ∑ i : Fin d, ∫⁻ ζ in closedBall (c : AuxStruct22 n) (2 * ε), ‖f (σ c i ζ)‖ₑ ^ 2) ?_
        (le_trans ?_ hint')
      · exact Finset.sum_le_sum fun i _ => (h_step_47938 f hf c i ξ hξ).trans (by
          simp_rw [hsq]
          exact lintegral_mono_set (ball_subset_closedBall.trans' (ball_subset_ball' (by
            have := mem_ball.1 hξ; linarith))))
      · rw [Fintype.sum_prod_type]
        exact Finset.single_le_sum (f := fun c' : t => ∑ i : Fin d,
          ∫⁻ ζ in closedBall (c' : AuxStruct22 n) (2 * ε), ‖f (σ c' i ζ)‖ₑ ^ 2) (fun _ _ => bot_le) (Finset.mem_univ c)
    have hball : volume (ball ξ ε) = ENNReal.ofReal h_step_37590 := by
      rw [Measure.addHaar_ball_center, h_step_50608, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    simp_rw [hball, ← ENNReal.ofReal_mul (sq_nonneg _)] at hle
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (sq_nonneg _) h_step_48031.le, ENNReal.ofReal_le_one] at hle
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) hle
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt h_step_48031.le, mul_comm]
  · rw [← hrank]
    refine hdim.trans (le_of_eq ?_)
    rw [measureReal_def, h_step_4848, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← h_step_31871, h_step_34942, Pi.smul_apply, smul_eq_mul,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h_step_48031.le]
    field_simp
    push_cast
    ring

theorem aux_lem_11479 : auxDef_3936 := by
  intro aux_sym_8186 h_step_9001 n Δ K hK
  obtain ⟨ε, hε, t, aux_sym_9582, hcov, hK', hΔ⟩ := aux_lem_19667 hK
  refine ⟨cthickening (2 * ε) K, t.card * (volume (closedBall (0 : AuxStruct22 n) (2 * ε))).toReal /
    (volume (ball (0 : AuxStruct22 n) ε)).toReal, hK', ?_⟩
  intro X _ U V hU h_step_20211 hfin hV hVK
  obtain ⟨-, -, hsplit, -⟩ := aux_sym_8186.aux_sym_8886 n X U hU
  have hs : ∀ c : t, ∃ σ : Fin U.aux_sym_377 → AuxStruct22 n → X, (∀ i, U.auxDef_2664 (ball (c : AuxStruct22 n) (3 * ε)) (σ i)) ∧
      ∀ ξ ∈ ball (c : AuxStruct22 n) (3 * ε), BijOn (fun i => σ i ξ) univ (U.aux_sym_124 ξ) := fun c =>
    hsplit _ isOpen_ball (convex_ball _ _) fun ξ hξ => h_step_20211 ▸ hΔ c c.2 ξ hξ
  choose σ hσ hbij using hs
  have hdiff : ∀ f ∈ V, ∀ (c : t) i, DifferentiableOn ℂ (f ∘ σ c i) (ball (c : AuxStruct22 n) (3 * ε)) :=
    fun f hf c i => (hVK f hf).1 _ _ (hσ c i)
  have hsub : ∀ (c : AuxStruct22 n) ξ, ξ ∈ ball c ε → ball ξ ε ⊆ ball c (3 * ε) := fun c ξ hξ =>
    ball_subset_ball' (by have := mem_ball.1 hξ; linarith)
  obtain ⟨f, h_step_6581, hbound, c, i, ζ, hζ, hrank⟩ := measure_finrank_le_of_integral_lem h_step_9001 hε t σ V hfin hV
    (fun f hf c i => (hdiff f hf c i).continuousOn)
    (fun f hf c i ξ hξ =>
      ((aux_sym_8186.aux_sym_6007.aux_sym_4241 n _ isOpen_ball).1 _ (hdiff f hf c i)).2 ξ ε hε (hsub c ξ hξ))
    (fun f hf h0 => (hVK f hf).2 fun x hx hxK => by
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcov hxK)
      obtain ⟨i, -, hi⟩ := (hbij ⟨c, hc⟩ (U.p x) (ball_subset_ball (by linarith) hxc)).surjOn ⟨hx, rfl⟩
      rw [← hi]
      exact h0 ⟨c, hc⟩ i _ (ball_subset_ball (by linarith) hxc))
  have h_step_50914 : ζ ∈ ball (c : AuxStruct22 n) (3 * ε) := closedBall_subset_ball (by linarith) hζ
  obtain ⟨h_step_11112, h_step_35904⟩ := (hσ c i).2.2 ζ h_step_50914
  refine ⟨f, h_step_6581, fun ξ hξ => ?_, σ c i ζ, h_step_11112, ?_, hrank⟩
  · obtain ⟨c', hc', h_step_31287⟩ := mem_iUnion₂.1 (hcov hξ)
    have hb := hbij ⟨c', hc'⟩ ξ (ball_subset_ball (by linarith) h_step_31287)
    rw [← hb.image_eq, finsum_mem_image hb.injOn, finsum_mem_univ, finsum_eq_sum_of_fintype]
    exact hbound ⟨c', hc'⟩ ξ h_step_31287
  · rw [h_step_35904]
    exact mem_cthickening_of_dist_le ζ c (2 * ε) K (aux_sym_9582 c c.2) (mem_closedBall.1 hζ)

end aux_sym_5167.aux_sym_7962.Order
