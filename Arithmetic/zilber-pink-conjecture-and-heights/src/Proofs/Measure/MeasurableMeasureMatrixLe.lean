import Mathlib
import Proofs.Measure.MeasureDerivFilterEq

set_option autoImplicit false

namespace aux_sym_3620.aux_sym_10360

open AuxNs1566.K AuxNs1566.K.AuxNs2291 AuxNs1566.K.MatrixDetNs42 AuxNs1566.K.AuxNs4438 Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ h_step_15108 μ ι : Type} [Fintype κ] [Fintype h_step_15108] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

variable [FiniteDimensional ℝ X]

variable [Fintype ι] [Nonempty ι] {C : AuxStruct76 X} {M K : ℕ} {ξ : X → X →L[ℝ] X} {l : X → μ → ℝ} {B : Set (μ → ℝ)} {ψ : ι → X → ℝ}

theorem measure_card_le_of_finrank_lem {b : ℕ} (hC : auxDef_101 C) (hb : AuxNs5826 C M b) (h : aux_sym_6093 C M ξ l B ψ K) (hB : IsOpen B)
    (hd : finrank ℝ X = finrank ℝ (h_step_15108 ⊕ μ → ℝ)) {H : X → h_step_15108 → ℝ} (hH : ∀ i, aux_sym_7951 C M fun x => H x i) (s : h_step_15108 → ℝ) :
    N * volume {n | n ∈ B ∧ Sum.elim s n ∈ auxDef_4963 C.U (fun x => Sum.elim (H x) (l x)) N} ≤
      ((Fintype.card ι * K * (2 * K)) ^ Fintype.card μ * b : ℕ) := by
  classical
  have c1 := aux_lem_12790 (aux_lem_22232 hC (aux_lem_10107 hH)) h.cd
  have op := (of_finrank_lem_12 (N := N) hd hC.1 c1).preimage (show Continuous fun p : (h_step_15108 → ℝ) × (μ → ℝ) => Sum.elim p.1 p.2 from
    continuous_pi (by rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop))
  have h_step_15509 : IsOpen {n | n ∈ B ∧ Sum.elim s n ∈ auxDef_4963 C.U (fun x => Sum.elim (H x) (l x)) N} :=
    hB.inter (op.preimage (Continuous.prodMk_right s))
  rw [h_step_15509.measure_eq_iSup_isCompact]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun Q => iSup_le fun aux_sym_1323 => iSup_le fun aux_sym_1492 => ?_
  obtain ⟨r, aux_sym_6612, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (aux_sym_1492.eventually_forall_of_forall_eventually
    (x₀ := s) (P := fun u n => Sum.elim u n ∈ auxDef_4963 C.U (fun x => Sum.elim (H x) (l x)) N) fun n hn => op.mem_nhds (aux_sym_1323 hn).2)
  let box : Set (μ → ℝ) → Set (h_step_15108 ⊕ μ → ℝ) := fun Q =>
    MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ) ⁻¹' Metric.closedBall s r ×ˢ Q
  have aux_sym_8407 : ∀ Q, volume (box Q) = volume (Metric.closedBall s r) * volume Q := fun Q =>
    ((volume_measurePreserving_sumPiEquivProdPi fun _ => ℝ).measure_preimage_equiv _).trans (Measure.prod_prod _ _)
  have aux_sym_6691 : ∀ Q, IsClosed Q → IsClosed (box Q) := fun Q h => (Metric.isClosed_closedBall.prod h).preimage
    (show Continuous fun y : h_step_15108 ⊕ μ → ℝ => ((fun i => y (.inl i), fun i => y (.inr i)) : (h_step_15108 → ℝ) × (μ → ℝ)) by fun_prop)
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hd.symm
  have aux_sym_1670 := hC.1.preimage e.continuous
  have ce : ∀ Ψ : X → h_step_15108 ⊕ μ → ℝ, ContDiffOn ℝ 1 Ψ C.U → ContDiffOn ℝ 1 (Ψ ∘ e) (e ⁻¹' C.U) := fun Ψ h =>
    h.comp e.contDiff.contDiffOn fun _ h => h
  obtain ⟨row, r1, r2⟩ : ∃ row : (X →L[ℝ] ℝ) → h_step_15108 ⊕ μ → ℝ, (∀ φ t, row φ ⬝ᵥ t = φ (e t)) ∧
      ∀ (Ψ : X → h_step_15108 ⊕ μ → ℝ) y, ContDiffOn ℝ 1 Ψ C.U → e y ∈ C.U →
        (fderiv ℝ (Ψ ∘ e) y).det = (Matrix.of fun i => row (fderiv ℝ (fun x => Ψ x i) (e y))).det :=
    ⟨fun φ k => φ (e (Pi.single k 1)), fun φ t => by
      conv_rhs => rw [pi_eq_sum_univ' t]
      simp [dotProduct, mul_comm], fun Ψ y h hy => by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', e.comp_right_fderiv]
      refine congrArg _ (Matrix.ext fun i k => ?_)
      rw [LinearMap.toMatrix'_apply]
      exact deriv_eq_lem_7 ((h.differentiableOn one_ne_zero).differentiableAt (hC.1.mem_nhds hy)) _ i⟩
  have aux_sym_4469 : MeasurableSet (e ⁻¹' C.U ∩ ((fun x => Sum.elim (H x) (l x)) ∘ e) ⁻¹' box Q) := by
    obtain ⟨u, u1, aux_sym_8753⟩ := continuousOn_iff_isClosed.1 (ce _ c1).continuousOn _ (aux_sym_6691 Q aux_sym_1492.isClosed)
    rw [inter_comm, aux_sym_8753]
    exact u1.measurableSet.inter aux_sym_1670.measurableSet
  have pj : ∀ (j : μ → ι) i, aux_sym_7951 C M fun x => Sum.elim (H x) (fun a => ψ (j a) x) i := by
    rintro j (i | i); exacts [hH i, h.aux_sym_5331 _]
  have aux_sym_4629 := fun j => aux_lem_22232 hC (aux_lem_10107 (pj j))
  have main := (measure_integral_le_of_measurable_lem aux_sym_1670 (ce _ c1) (aux_sym_6691 Q aux_sym_1492.isClosed).measurableSet aux_sym_4469 fun y hy => subset_of_norm_lem e
    (Sum.elim_comp_inl_inr y ▸ hr hy.1 _ hy.2)).trans (setLIntegral_mono' (g := fun y => ∑ j : μ → ι,
      (K : ℝ≥0∞) ^ Fintype.card μ * ENNReal.ofReal
        |(fderiv ℝ ((fun x => Sum.elim (H x) fun a => ψ (j a) x) ∘ e) y).det|) aux_sym_4469 fun y hy => by
    obtain ⟨j, hj⟩ := matrix_det_le_of_finset_lem_2 (fun i => row (fderiv ℝ (fun x => Sum.elim (H x) (l x) i) (e y)))
      (fun j => row (fderiv ℝ (ψ j) (e y))) K.cast_nonneg (Finset.univ.map Embedding.inr) fun a ha t => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 ha
        simp only [r1]
        exact (h.aux_sym_2926 _ hy.1 (aux_sym_1323 hy.2.2).1).2 a _
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (j ∘ .inr)))
    rw [r2 _ y c1 hy.1, r2 _ y (aux_sym_4629 _) hy.1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow K.cast_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (hj.trans_eq ?_)
    rw [Finset.card_map, Finset.card_univ]
    congr 4
    funext i
    rcases i with i | i <;> simp [Finset.piecewise])
  have mm : ∀ Ψ : (h_step_15108 ⊕ μ → ℝ) → h_step_15108 ⊕ μ → ℝ, Measurable fun y =>
      (K : ℝ≥0∞) ^ Fintype.card μ * ENNReal.ofReal |(fderiv ℝ Ψ y).det| := fun Ψ =>
    (((ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ Ψ)).abs).ennreal_ofReal).const_mul _
  rw [lintegral_finset_sum _ fun j _ => mm _] at main
  replace main := main.trans (Finset.sum_le_card_nsmul _ _ ((K : ℝ≥0∞) ^ Fintype.card μ *
      (b * volume (box (Metric.closedBall 0 K)))) fun j _ => by
    rw [lintegral_const_mul' _ _ (by simp)]
    refine mul_le_mul_right (measure_integral_le_of_measurable_lem_3 aux_sym_1670 (ce _ (aux_sym_4629 j)) (aux_sym_6691 _ Metric.isClosed_closedBall).measurableSet aux_sym_4469 inter_subset_left
      (fun y hy => ⟨hy.2.1, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg K.cast_nonneg).2 fun a =>
        (h.aux_sym_2926 _ hy.1 (aux_sym_1323 hy.2.2).1).1 _)⟩) fun y n hy => ?_) _
    obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := subset_of_norm_lem e.symm hy
    rw [comp_assoc, e.self_comp_symm, comp_id, ← preimage_comp, e.self_comp_symm, preimage_id] at aux_sym_619
    exact aux_sym_7014.trans (hb _ (fun x => Sum.elim (H x) (fun a => ψ (j a) x) - y) (aux_lem_10107 fun i => .congr
      (fun x _ => sub_eq_add_neg _ _) (.add (pj j i) (.mono M.zero_le (.const (-y i))))) Z fun x hx =>
        ⟨(aux_sym_619 x hx).1.1, sub_eq_zero.2 (aux_sym_619 x hx).2, by rw [fderiv_sub_const]; exact bijective_of_finrank_lem hd (aux_sym_619 x hx).1.2⟩))
  rw [aux_sym_8407, aux_sym_8407, Real.volume_pi_closedBall 0 K.cast_nonneg, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul] at main
  refine (ENNReal.mul_le_mul_iff_right (Metric.measure_closedBall_pos volume s aux_sym_6612).ne'
    measure_closedBall_lt_top.ne).1 ((mul_left_comm _ _ _).le.trans (main.trans_eq ?_))
  rw [show ((2 * K : ℝ)) ^ Fintype.card μ = ((2 * K) ^ Fintype.card μ : ℕ) by norm_cast, ENNReal.ofReal_natCast]
  push_cast
  simp only [mul_pow]
  ring

end aux_sym_3620.aux_sym_10360
