import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140.LinearRecurrenceNs114
open Complex

variable {k d : ℕ}

private theorem linear_recurrence_eq_of_card_lem_2 {k : ℕ} (m : Multiset ℂ) (hm : Multiset.card m = k) :
    ∃ Y : Fin k → ℂ, m = Multiset.map Y Finset.univ.val := by
  subst hm
  refine ⟨fun j => m.toList.get (j.cast (by simp)), ?_⟩
  rw [Fin.univ_val_map]
  conv_lhs => rw [← Multiset.coe_toList m]
  congr 1
  apply List.ext_get <;> simp

private theorem sqrt_norm_le_of_matrix_det_lem {k : ℕ} (m : Multiset ℂ) (hm : Multiset.card m = k) (g : ℂ → Fin k → ℂ)
    (f : Fin k → ℂ) (M D : ℝ) (hM : 1 ≤ M) (hD : 0 < D) (hg : ∀ Y ∈ m, ‖g Y‖ ≤ M)
    (he : ∀ Y ∈ m, ‖∑ a, f a * g Y a‖ ≤ 1)
    (diff_det_eq_of_matrix_lem_6 : D ≤ ‖(Matrix.of fun a a' => (m.map fun Y => g Y a * g Y a').sum).det‖) :
    ‖f‖ ≤ k.factorial * M ^ k / Real.sqrt D := by
  obtain ⟨Y, rfl⟩ := linear_recurrence_eq_of_card_lem_2 m hm
  set A : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun j a => g (Y j) a with hA
  have h_step_hyp_9926 : (Matrix.of fun a a' => ((Multiset.map Y Finset.univ.val).map fun Y => g Y a * g Y a').sum) =
      A.transpose * A := by
    ext a a'
    simp [hA, Matrix.mul_apply, Finset.sum_eq_multiset_sum]
    rfl
  rw [h_step_hyp_9926, Matrix.det_mul, Matrix.det_transpose, norm_mul] at diff_det_eq_of_matrix_lem_6
  have hsq : Real.sqrt D ≤ ‖A.det‖ := by
    rw [Real.sqrt_le_left]
    · nlinarith [norm_nonneg A.det]
    · exact norm_nonneg _
  have h_sqrt_lt_hyp : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  set e : Fin k → ℂ := A.mulVec f with matrix_linear_eq_zero_lem_1192
  have h_step_hyp_41694 : A.cramer e = A.det • f := by
    rw [Matrix.cramer_eq_adjugate_mulVec, matrix_linear_eq_zero_lem_1192, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hentry : ∀ a i j, ‖A.updateCol a e i j‖ ≤ M := by
    intro a i j
    rw [Matrix.updateCol_apply]
    split_ifs
    · have := he (Y i) (Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ _)))
      simp only [matrix_linear_eq_zero_lem_1192, Matrix.mulVec, dotProduct, hA, Matrix.of_apply]
      calc _ = ‖∑ a, f a * g (Y i) a‖ := by rw [Finset.sum_congr rfl fun _ _ => mul_comm _ _]
        _ ≤ 1 := this
        _ ≤ M := hM
    · exact (norm_le_pi_norm (g (Y i)) j).trans (hg _ (Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ _))))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
  have hdl : ‖(A.updateCol a e).det‖ ≤ k.factorial * M ^ k := by
    have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (A := A.updateCol a e) (x := M)
      (by intro i j; simpa using hentry a i j)
    simpa [NormedField.toAbsoluteValue_apply, nsmul_eq_mul] using this
  have matrix_eq_lem_2288 : A.det * f a = (A.updateCol a e).det := by
    rw [← Matrix.cramer_apply, h_step_hyp_41694]; simp
  rw [le_div_iff₀ h_sqrt_lt_hyp]
  calc ‖f a‖ * Real.sqrt D ≤ ‖f a‖ * ‖A.det‖ := by gcongr
    _ = ‖(A.updateCol a e).det‖ := by rw [← matrix_eq_lem_2288, norm_mul, mul_comm]
    _ ≤ _ := hdl

private theorem norm_le_of_cont_separable_lem (val_fld_6602 : CoreArithmeticStruct388) (hk : 0 < k) (u : ℂ → Plane k d) (hu : ContinuousAt u 0)
    (b : ℂ × ℂ × ℂ → Fin k → ℂ) (T₀ : ℂ) (hsep : ((u 0).F T₀).Separable)
    (hb : ∀ Y, ((u 0).F T₀).IsRoot Y → ContinuousAt b (0, T₀, Y)) :
    ∃ M, ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), ∀ Y, ((u z.1).F z.2).IsRoot Y → ‖b (z.1, z.2, Y)‖ ≤ M := by
  obtain ⟨hcov, -, -⟩ := val_fld_6602 k d hk
  obtain ⟨-, U, hxU, hU, -, H, hH⟩ := hcov (u 0, T₀) hsep
  classical
  let G : _ → Plane k d × ℂ → ℂ := fun i y => if h : y ∈ U then (H.symm (⟨y, h⟩, i)).1.1.2 else 0
  have h_step_hyp_37620 : ∀ y (hy : y ∈ U) Y, (y.1.F y.2).IsRoot Y → ∃ i, G i y = Y := by
    intro y hy Y hY
    let z : {z : (Plane k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} := ⟨(y, Y), hY⟩
    have hz : z ∈ (fun z : {z : (Plane k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' U := hy
    refine ⟨(H ⟨z, hz⟩).2, ?_⟩
    have hq : ((⟨y, hy⟩ : U), (H ⟨z, hz⟩).2) = H ⟨z, hz⟩ := Prod.ext (Subtype.ext (by rw [hH])) rfl
    simp only [G, hq, Homeomorph.symm_apply_apply, z]
    simp [hy]
  have h_cont_hyp_216 : ∀ i, ContinuousAt (G i) (u 0, T₀) := by
    intro i
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hxU)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (show Continuous fun y : U => (H.symm (y, i)).1.1.2 by fun_prop).congr ?_
    intro y
    simp [G, y.2]
  have h_ne_zero_hyp_1812 : ∀ i, ((u 0).F T₀).IsRoot (G i (u 0, T₀)) := by
    intro i
    have h1 := (H.symm (⟨(u 0, T₀), hxU⟩, i)).1.2
    have h2 : (H.symm (⟨(u 0, T₀), hxU⟩, i)).1.1.1 = (u 0, T₀) := by
      have := hH (H.symm (⟨(u 0, T₀), hxU⟩, i))
      rw [Homeomorph.apply_symm_apply] at this
      exact this.symm
    simp only [G, hxU, ↓reduceDIte]
    rw [h2] at h1
    exact h1
  have hfin : Finite ((fun z : {z : (Plane k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' {(u 0, T₀)}) := by
    have coeff_ne_zero_of_val_lem : (u 0).F T₀ ≠ 0 := hsep.ne_zero
    have hrf : Set.Finite {Y | ((u 0).F T₀).IsRoot Y} := Polynomial.finite_setOfPred_isRoot coeff_ne_zero_of_val_lem
    have := hrf.to_subtype
    refine Finite.of_injective (β := {Y | ((u 0).F T₀).IsRoot Y})
      (fun i => ⟨i.1.1.2, by
        have h := i.1.2
        have he : i.1.1.1 = (u 0, T₀) := i.2
        rw [he] at h; exact h⟩) ?_
    intro i j hij
    have hi : i.1.1.1 = (u 0, T₀) := i.2
    have hj : j.1.1.1 = (u 0, T₀) := j.2
    have h2 : i.1.1.2 = j.1.1.2 := congrArg Subtype.val hij
    exact Subtype.ext (Subtype.ext (Prod.ext (hi.trans hj.symm) h2))
  have := Fintype.ofFinite ((fun z : {z : (Plane k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹'
    {(u 0, T₀)})
  refine ⟨∑ i, (‖b (0, T₀, G i (u 0, T₀))‖ + 1), ?_⟩
  have h_mem_hyp_3012 : ContinuousAt (fun z : ℂ × ℂ => (u z.1, z.2)) (0, T₀) :=
    (ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℂ), T₀)) hu continuousAt_fst).prodMk continuousAt_snd
  have h_eventually_hyp_216 : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), (u z.1, z.2) ∈ U := h_mem_hyp_3012.preimage_mem_nhds (hU.mem_nhds hxU)
  have core_arithmetic_eq_lem_7230 : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), ∀ i, ‖b (z.1, z.2, G i (u z.1, z.2))‖ < ‖b (0, T₀, G i (u 0, T₀))‖ + 1 := by
    rw [Filter.eventually_all]
    intro i
    have hc : ContinuousAt (fun z : ℂ × ℂ => b (z.1, z.2, G i (u z.1, z.2))) (0, T₀) := by
      have h1 : ContinuousAt (fun z : ℂ × ℂ => (z.1, z.2, G i (u z.1, z.2))) (0, T₀) :=
        continuousAt_fst.prodMk (continuousAt_snd.prodMk (ContinuousAt.comp (g := G i) (f := fun z : ℂ × ℂ => (u z.1, z.2)) (h_cont_hyp_216 i) h_mem_hyp_3012))
      exact ContinuousAt.comp (g := b) (hb _ (h_ne_zero_hyp_1812 i)) h1
    exact hc.norm.eventually (Iio_mem_nhds (lt_add_one _))
  filter_upwards [h_eventually_hyp_216, core_arithmetic_eq_lem_7230] with z hz hz' Y hY
  obtain ⟨i, rfl⟩ := h_step_hyp_37620 _ hz Y hY
  refine (hz' i).le.trans ?_
  exact Finset.single_le_sum (f := fun i => ‖b (0, T₀, G i (u 0, T₀))‖ + 1)
    (fun j _ => by positivity) (Finset.mem_univ i)

private theorem cont_compact_separable_exists_lem : Continuous fun p : (Fin d → ℂ) × ℂ => (coeff_le_lem_2 p.1).eval p.2 := by
  simp only [coeff_le_lem_2, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  fun_prop

private theorem separable_norm_eventually_of_cont_compact_lem (val_fld_6602 : CoreArithmeticStruct388) (hk : 0 < k) (u : ℂ → Plane k d) (hu : ContinuousAt u 0)
    (b : ℂ × ℂ × ℂ → Fin k → ℂ) (K : Set ℂ) (hK : IsCompact K)
    (h_separable_hyp_22 : ∀ T ∈ K, ((u 0).F T).Separable ∧ (coeff_le_lem_2 (u 0).2).eval T ≠ 0)
    (hb : ∀ z ∈ (u 0).polynomial_rings_mem_of_has_deriv_deriv_lem univ, ContinuousAt b (0, z)) :
    ∃ M, ∃ m > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ), ∀ T ∈ K, ((u s).F T).Separable ∧
      m ≤ ‖(coeff_le_lem_2 (u s).2).eval T‖ ∧ ∀ Y, ((u s).F T).IsRoot Y → ‖b (s, T, Y)‖ ≤ M := by
  refine hK.induction_on (p := fun S => ∃ M, ∃ m > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ), ∀ T ∈ S,
      ((u s).F T).Separable ∧ m ≤ ‖(coeff_le_lem_2 (u s).2).eval T‖ ∧ ∀ Y, ((u s).F T).IsRoot Y → ‖b (s, T, Y)‖ ≤ M)
    ⟨0, 1, one_pos, Filter.Eventually.of_forall fun _ T hT => absurd hT (Set.notMem_empty T)⟩ ?_ ?_ ?_
  · rintro S S' h_step_hyp_31768 ⟨M, m, hm, h⟩
    exact ⟨M, m, hm, h.mono fun s hs T hT => hs T (h_step_hyp_31768 hT)⟩
  · rintro S S' ⟨M, m, hm, h⟩ ⟨M', m', hm', h'⟩
    refine ⟨max M M', min m m', lt_min hm hm', ?_⟩
    filter_upwards [h, h'] with s hs hs' T hT
    rcases hT with hT | hT
    · obtain ⟨h1, h2, h3⟩ := hs T hT
      exact ⟨h1, (min_le_left _ _).trans h2, fun Y hY => (h3 Y hY).trans (le_max_left _ _)⟩
    · obtain ⟨h1, h2, h3⟩ := hs' T hT
      exact ⟨h1, (min_le_right _ _).trans h2, fun Y hY => (h3 Y hY).trans (le_max_right _ _)⟩
  · intro T₀ hT₀
    obtain ⟨h_eq_hyp_8016, h_nonempty_hyp_30⟩ := h_separable_hyp_22 T₀ hT₀
    obtain ⟨M, hM⟩ := norm_le_of_cont_separable_lem val_fld_6602 hk u hu b T₀ h_eq_hyp_8016 fun Y hY => hb (T₀, Y) ⟨trivial, h_eq_hyp_8016, hY⟩
    have h_mem_hyp_3012 : ContinuousAt (fun z : ℂ × ℂ => (u z.1, z.2)) (0, T₀) :=
      (ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℂ), T₀)) hu continuousAt_fst).prodMk continuousAt_snd
    have h_eventually_hyp_210 : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), ((u z.1).F z.2).Separable :=
      h_mem_hyp_3012.preimage_mem_nhds ((val_fld_6602 k d hk).2.1.mem_nhds h_eq_hyp_8016)
    have h_step_hyp_18768 : ContinuousAt (fun z : ℂ × ℂ => (coeff_le_lem_2 (u z.1).2).eval z.2) (0, T₀) := by
      have h1 : ContinuousAt (fun z : ℂ × ℂ => ((u z.1).2, z.2)) (0, T₀) :=
        (continuousAt_snd.comp (ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℂ), T₀)) hu continuousAt_fst)).prodMk
          continuousAt_snd
      exact ContinuousAt.comp (g := fun p : (Fin d → ℂ) × ℂ => (coeff_le_lem_2 p.1).eval p.2)
        cont_compact_separable_exists_lem.continuousAt h1
    have hpos : 0 < ‖(coeff_le_lem_2 (u 0).2).eval T₀‖ / 2 := by positivity
    have h_eventually_hyp_186 : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), ‖(coeff_le_lem_2 (u 0).2).eval T₀‖ / 2 < ‖(coeff_le_lem_2 (u z.1).2).eval z.2‖ :=
      h_step_hyp_18768.norm.eventually (Ioi_mem_nhds (by linarith [norm_pos_iff.mpr h_nonempty_hyp_30]))
    have core_arithmetic_eq_lem_7230 := (hM.and (h_eventually_hyp_210.and h_eventually_hyp_186))
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at core_arithmetic_eq_lem_7230
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := core_arithmetic_eq_lem_7230
    refine ⟨{T | pb T}, mem_nhdsWithin_of_mem_nhds hpb, M, _, hpos, ?_⟩
    filter_upwards [hpa] with s hs T hT
    obtain ⟨h1, h2, h3⟩ := hp hs hT
    exact ⟨h2, h3.le, h1⟩

private theorem card_eq_lem_168 (val_fld_6602 : CoreArithmeticStruct388) (hk : 0 < k) (u : Plane k d) (T : ℂ) :
    Multiset.card (u.F T).roots = k := by
  have h := ((val_fld_6602 k d hk).2.2 u).1 T
  exact IsAlgClosed.card_roots_eq_natDegree.trans h.2

theorem linear_recurrence_mem_of_cont_separable_lem (val_fld_6602 : CoreArithmeticStruct388) (mvpolyPolyDef_616 : IsDiffOnDiffMatrixEventuallyPred) (u : ℂ → Plane k d)
    (B : ℂ) (b : ℂ × ℂ × ℂ → Fin k → ℂ) (hk : 0 < k) (hu : ContinuousAt u 0) (hframe : Plane.IsFrame u B b)
    (ρ₀ : ℝ) (h_le_hyp_2296 : 0 < ρ₀)
    (hiso : ∀ T ∈ closedBall B ρ₀, T ≠ B → ((u 0).F T).Separable ∧ (coeff_le_lem_2 (u 0).2).eval T ≠ 0)
    (O : Set ℂ) (hO : IsOpen O) (h_eq_hyp_8564 : B ∈ O) :
    ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ), ball B ρ ⊆ O ∧ ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e : ℂ × ℂ → ℂ, (u s).CoreArithmeticNs3170 →
      (∀ z ∈ (u s).polynomial_rings_mem_of_has_deriv_deriv_lem O, ‖e z‖ ≤ 1 ∧ ∀ᶠ z' in 𝓝[(u s).polynomial_rings_mem_of_has_deriv_deriv_lem univ] z, e z' = e z) →
      ∀ z ∈ (u s).polynomial_rings_mem_of_has_deriv_deriv_lem (ball B ρ), ∀ z' ∈ (u s).polynomial_rings_mem_of_has_deriv_deriv_lem (ball B ρ), z'.1 = z.1 →
        ‖e z' - e z‖ ≤ C * ‖b (s, z') - b (s, z)‖ := by
  obtain ⟨χ, h_step_hyp_18932, h_le_hyp_8654, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hframe
  set c₀ := ‖χ (0, B)‖ / 2 with hc₀
  have h_lt_hyp_1602 : 0 < c₀ := by have := norm_pos_iff.mpr h_le_hyp_8654; positivity
  have h_diff_eventually_hyp : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, B), c₀ < ‖χ p‖ :=
    h_step_hyp_18932.norm.eventually (Ioi_mem_nhds (by linarith [norm_pos_iff.mpr h_le_hyp_8654]))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at h_diff_eventually_hyp
  obtain ⟨pa, hpa, pb, hpb, h_step_hyp_1176⟩ := h_diff_eventually_hyp
  obtain ⟨ε, hε, h_norm_hyp_96⟩ := Metric.mem_nhds_iff.mp hpb
  obtain ⟨ε', hε', h_step_hyp_53396⟩ := Metric.isOpen_iff.mp hO B h_eq_hyp_8564
  set r := min (min ε ε') (min ρ₀ 1) with hr
  have h_finrank_lt_hyp_28 : 0 < r := lt_min (lt_min hε hε') (lt_min h_le_hyp_2296 one_pos)
  have hrε : r ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have h_le_hyp_7500 : r ≤ ε' := (min_le_left _ _).trans (min_le_right _ _)
  have h_le_hyp_5592 : r ≤ ρ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set ρ := r / 4 with hρ
  have h_lt_hyp_184 : 0 < ρ := by positivity
  have h_step_hyp_61762 : ball B (r / 2) ⊆ O := (ball_subset_ball (by linarith)).trans h_step_hyp_53396
  have hb₀ : ∀ z ∈ (u 0).polynomial_rings_mem_of_has_deriv_deriv_lem univ, ContinuousAt b (0, z) := fun z hz => (matrix_linear_eq_of_mvpoly_poly_lem_12.self_of_nhds.1 z hz).continuousAt
  have h_mem_hyp_1544 : ∀ T ∈ sphere B ρ, ((u 0).F T).Separable ∧ (coeff_le_lem_2 (u 0).2).eval T ≠ 0 := by
    intro T hT
    refine hiso T (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hT) ?_
    rintro rfl
    simp at hT
    exact h_lt_hyp_184.ne hT
  obtain ⟨M, m, hm, hK⟩ := separable_norm_eventually_of_cont_compact_lem val_fld_6602 hk u hu b _ (isCompact_sphere B ρ) h_mem_hyp_1544 hb₀
  set M₁ := max M 1
  set D := m * c₀ ^ 2
  have hD : 0 < D := by positivity
  set MatrixLinearNs730 := (k.factorial : ℝ) * M₁ ^ k / Real.sqrt D
  have hCf : 0 ≤ MatrixLinearNs730 := by positivity
  refine ⟨ρ, h_lt_hyp_184, k * MatrixLinearNs730 + 1, by positivity, (ball_subset_ball (by linarith)).trans h_step_hyp_61762, ?_⟩
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, hK, hpa] with s ⟨h_step_hyp_52576, ⟨MatrixLinearNs2340, hMb⟩, diff_det_eq_of_matrix_lem_6⟩ h_step_hyp_52550 hχs e h_step_hyp_58940 he z hz z' hz' h_step_hyp_37254
  have h_mem_hyp_2666 : ∀ T ∈ ball B (r / 2), c₀ < ‖χ (s, T)‖ := fun T hT =>
    h_step_hyp_1176 hχs (h_norm_hyp_96 (ball_subset_ball (by linarith) hT))
  obtain ⟨f, hfd, hfe⟩ := mvpolyPolyDef_616 k d (u s) (ball B (r / 2)) (fun z => b (s, z)) e (c₀ ^ 2) (max MatrixLinearNs2340 1) hk
    isOpen_ball (by positivity) h_step_hyp_58940
    (fun z hz => ⟨(h_step_hyp_52576 z ⟨trivial, hz.2⟩).comp (analyticAt_const.prod analyticAt_id),
      (hMb z ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩).trans (le_max_left _ _),
      (he z ⟨h_step_hyp_61762 hz.1, hz.2⟩).1.trans (le_max_right _ _), (he z ⟨h_step_hyp_61762 hz.1, hz.2⟩).2⟩)
    (fun T hT hsep => by
      rw [diff_det_eq_of_matrix_lem_6 T hsep, norm_mul, norm_pow, mul_comm]
      gcongr
      exact (h_mem_hyp_2666 T hT).le)
  have matrix_eq_lem_1888 : ∀ T ∈ sphere B ρ, ‖f T‖ ≤ MatrixLinearNs730 := by
    intro T hT
    obtain ⟨h_le_hyp_9210, h_le_hyp_7224, h_step_hyp_6868⟩ := h_step_hyp_52550 T hT
    have h_le_hyp_12414 : T ∈ ball B (r / 2) := sphere_subset_closedBall.trans (closedBall_subset_ball (by linarith)) hT
    refine sqrt_norm_le_of_matrix_det_lem ((u s).F T).roots (card_eq_lem_168 val_fld_6602 hk (u s) T) (fun Y => b (s, T, Y)) (f T) M₁ D
      (le_max_right _ _) hD (fun Y hY => (h_step_hyp_6868 Y (isRoot_of_mem_roots hY)).trans (le_max_left _ _)) ?_ ?_
    · intro Y hY
      have hY' : ((u s).F T).IsRoot Y := isRoot_of_mem_roots hY
      have hz : ((T, Y) : ℂ × ℂ) ∈ (u s).polynomial_rings_mem_of_has_deriv_deriv_lem (ball B (r / 2)) := ⟨h_le_hyp_12414, h_le_hyp_9210, hY'⟩
      have h_mem_hyp_2126 : ((T, Y) : ℂ × ℂ) ∈ (u s).polynomial_rings_mem_of_has_deriv_deriv_lem O := ⟨h_step_hyp_61762 h_le_hyp_12414, h_le_hyp_9210, hY'⟩
      have h1 := hfe (T, Y) hz
      have h2 := (he _ h_mem_hyp_2126).1
      rw [h1] at h2
      exact h2
    · have h3 := diff_det_eq_of_matrix_lem_6 T h_le_hyp_9210
      refine le_of_le_of_eq ?_ (congrArg norm h3).symm
      rw [norm_mul, norm_pow]
      exact mul_le_mul h_le_hyp_7224 (pow_le_pow_left₀ h_lt_hyp_1602.le (h_mem_hyp_2666 T h_le_hyp_12414).le 2) (by positivity) (norm_nonneg _)
  have hfb : ∀ T ∈ closedBall B ρ, ‖f T‖ ≤ MatrixLinearNs730 := by
    intro T hT
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ?_ ?_ (by rwa [closure_ball B h_lt_hyp_184.ne'])
    · refine DifferentiableOn.diffContOnCl (hfd.mono ?_)
      rw [closure_ball B h_lt_hyp_184.ne']
      exact closedBall_subset_ball (by linarith)
    · rwa [frontier_ball B h_lt_hyp_184.ne']
  have h_eq_hyp_9328 := hfe z' ⟨ball_subset_ball (by linarith) hz'.1, hz'.2⟩
  have h_step_hyp_40174 := hfe z ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  rw [h_eq_hyp_9328, h_step_hyp_40174, h_step_hyp_37254, ← Finset.sum_sub_distrib]
  have hfz := hfb z.1 (ball_subset_closedBall hz.1)
  calc ‖∑ a, (f z.1 a * b (s, z') a - f z.1 a * b (s, z) a)‖
      ≤ ∑ a : Fin k, MatrixLinearNs730 * ‖b (s, z') - b (s, z)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [← mul_sub, norm_mul]
        exact mul_le_mul ((norm_le_pi_norm (f z.1) a).trans hfz)
          (norm_le_pi_norm (b (s, z') - b (s, z)) a) (norm_nonneg _) hCf
    _ = k * MatrixLinearNs730 * ‖b (s, z') - b (s, z)‖ := by simp [mul_assoc]
    _ ≤ (k * MatrixLinearNs730 + 1) * ‖b (s, z') - b (s, z)‖ := by gcongr; linarith

end Arithmetic2.MilnorWood.LinearRecurrenceNs140.LinearRecurrenceNs114
