import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756
import Proofs.ArtinGalois.AMvpolyPolyEventually

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714.B

open Filter Topology MvPolynomial
open TensorLiouvilleNs66.Z (CombinatoricsGraphNs1064 ArtinGaloisStruct74)

noncomputable section

theorem mvpoly_poly_iff_lem_152 {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n))
    (hP : MatrixLinearProductsNs k x J T1 I) :
    ∃ z : Fin n → CombinatoricsGraphNs1064, (∀ i s, 0 < ((z i : ArtinGaloisStruct74 → ℂ) s).im) ∧
      (∀ i, (fun s => TensorLiouvilleNs66.artinGaloisDef_834 ((z i : ArtinGaloisStruct74 → ℂ) s)) ∈ CombinatoricsGraphNs1064) ∧
      (∀ G : MvPolynomial (Fin n) k,
        (∀ s, aeval (fun i => TensorLiouvilleNs66.artinGaloisDef_834 ((z i : ArtinGaloisStruct74 → ℂ) s)) G = 0) ↔ aeval x G = 0) ∧
      (∀ i ∈ I, ∃ u v : ℂ, ∀ s : ArtinGaloisStruct74, (z i : ArtinGaloisStruct74 → ℂ) s = u + v * ((s : ℝ) : ℂ)) ∧
      ∀ i, (∃ c, ∀ s, (z i : ArtinGaloisStruct74 → ℂ) s = c) ↔ i ∈ J := by
  classical
  have : Countable k := hP.card_le_of_mvpoly_poly_lem_20
  have hp : ∀ i, ∃ p : ℂ, 0 < p.im ∧ TensorLiouvilleNs66.artinGaloisDef_834 p = x i := fun i => by
    obtain ⟨τ, hτ⟩ := PolynomialRingsNs360.J.matrix_linear_mem_lem_374 (x i)
    exact ⟨τ, τ.im_pos, (dif_pos τ.im_pos).trans hτ⟩
  choose p p1 p2 using hp
  have matrix_eq_zero_lem_168 : ∀ i, i ∉ J → ¬ IsAlgebraic ℚ (x i) := fun i hi h => hi ((hP.mem i).2 (h.tower_top k))
  have hIJ : ∀ i ∈ I, i ∉ J := fun i hi hJi => hP.ind.transcendental ⟨i, hi⟩ ((hP.mem i).1 hJi)
  have h_le_hyp_3272 : ∀ i, i ∉ J → deriv TensorLiouvilleNs66.artinGaloisDef_834 (p i) ≠ 0 := fun i hi h =>
    matrix_eq_zero_lem_168 i hi (by simpa [p2] using ArtinGaloisNs2896.MatrixLinearNs776.matrix_linear_eq_of_deriv_lem_4 (p1 i) h)
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range fun i : I => x i)) (x i) := fun i => by
    have := hP.alg i
    rwa [Set.image_eq_range] at this
  obtain ⟨μ, hμ⟩ : ∃ μ : I → ℂ, LinearIndependent (IntermediateField.adjoin k (Set.range x)) μ := by
    have h2 : Countable (IntermediateField.adjoin k (Set.range x)) := Cardinal.mk_le_aleph0_iff.1
      ((IntermediateField.cardinalMk_adjoin_le _ _).trans (by simp))
    obtain ⟨t, ht⟩ := TensorLiouvilleNs66.Z.PolynomialRingsNs576.polynomial_rings_eq_lem_6650 ((IntermediateField.adjoin k (Set.range x)).restrictScalars ℚ) h2
      (Fintype.card I)
    exact ⟨_, (ht.comp _ (Fintype.equivFin I).injective).linearIndependent⟩
  have matrixLinearDef_1242 : ∀ a b : ℂ, AnalyticAt ℂ (fun u => a + b * u) 0 := fun a b => by fun_prop
  obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := ArtinGaloisNs1714.A.mvpoly_poly_eventually_lem_40 (K := k) x I hP.ind halg
    (fun i u => TensorLiouvilleNs66.artinGaloisDef_834 (p i + μ i / deriv TensorLiouvilleNs66.artinGaloisDef_834 (p i) * u)) fun i =>
      ⟨(ArtinGaloisNs2896.MatrixLinearNs776.matrix_linear_eq_lem_1742 (p1 i)).comp_of_eq (matrixLinearDef_1242 _ _) (by simp), by simp [p2]⟩
  have h_step_hyp_1354 : ∀ a : I, HasDerivAt (g a) (μ a) 0 := fun a => by
    refine (((ArtinGaloisNs2896.MatrixLinearNs776.matrix_linear_eq_lem_1742 (p1 a)).differentiableAt.hasDerivAt.comp_of_eq 0 (((hasDerivAt_id' (0 : ℂ)).const_mul
        _).const_add _) (by simp)).congr_deriv ?_).congr_of_eventuallyEq (g2 a)
    rw [mul_one, mul_div_cancel₀ _ (h_le_hyp_3272 a (hIJ a a.2))]
  have h_le_hyp_2026 : ∀ f, f ∉ J → ∀ c, ¬ ∀ᶠ u in 𝓝 (0 : ℂ), g f u = c := by
    intro f hf c hc
    set ρ : Option I → Fin n := fun o => o.elim f fun a => a with hρ
    have h1 := ArtinGaloisNs1714.A.submodule_mem_lem_6 (K := k) (fun o : Option I => o.elim (x f) fun a : I => x a)
      (fun _ : Unit => (none : Option I)) (fun _ _ _ => rfl)
      (algebraicIndependent_unique_type_iff.2 ((hP.mem f).not.1 hf)) fun F hF o ho => by
        rcases o with _ | a
        · exact absurd ⟨(), rfl⟩ ho
        have e0 : x ∘ ρ = fun o : Option I => o.elim (x f) fun a : I => x a := by
          funext o; cases o <;> rfl
        have hF' : aeval x (rename ρ F) = 0 := by
          rw [aeval_rename, e0]; exact hF
        have h2 := ArtinGaloisNs1714.A.deriv_sum_eq_zero_of_mvpoly_poly_lem_10 (K := k) (H := fun o => g (ρ o)) (H' := fun o : Option I => o.elim 0 μ) (s := 0)
          (by
            rintro (_ | b)
            · exact (hasDerivAt_const 0 c).congr_of_eventuallyEq hc
            · exact h_step_hyp_1354 b) (F := F) ((coreArithmeticDef_2204 _ hF').mono fun u hu => by rwa [aeval_rename] at hu)
        set L := IntermediateField.adjoin k (Set.range x)
        let zmodDef_206 : Option I → L := fun o => ⟨x (ρ o), IntermediateField.subset_adjoin _ _ ⟨ρ o, rfl⟩⟩
        have h3 : ∀ G : MvPolynomial (Option I) k, aeval (fun o => g (ρ o) 0) G = ((aeval zmodDef_206 G : L) : ℂ) := fun G => by
          rw [show (fun o => g (ρ o) 0) = fun o => ((zmodDef_206 o : L) : ℂ) from funext fun o => (g1 _).2]
          exact (comp_aeval_apply zmodDef_206 (IntermediateField.val L) G).symm
        simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero, zero_add] at h2
        have h4 := Fintype.linearIndependent_iff.1 hμ _ ((Finset.sum_congr rfl fun b _ =>
          congrArg (· * μ b) (h3 (pderiv (some b) F))).symm.trans h2) a
        have h5 := h3 (pderiv (some a) F)
        rw [h4] at h5
        have e2 : (fun o : Option I => o.elim (x f) fun a : I => x a) = fun o => g (ρ o) 0 := by
          funext o; cases o <;> simp [ρ, (g1 _).2]
        rw [e2, h5]
        rfl
    exact (hP.ind.option_iff_transcendental (x f)).1 h1
      (IntermediateField.isAlgebraic_adjoin_iff.1 (halg f))
  have h_step_hyp_17692 : ∀ i, i ∈ J → ∀ᶠ u in 𝓝 (0 : ℂ), g i u = x i := by
    intro i hi
    obtain ⟨m, hm0, hm⟩ := (hP.mem i).1 hi
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), Polynomial.aeval (g i u) m = 0 := by
      have h0 : aeval x (Polynomial.aeval (X i : MvPolynomial (Fin n) k) m) = 0 := by
        rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]; exact hm
      filter_upwards [coreArithmeticDef_2204 _ h0] with u hu
      rwa [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X] at hu
    rcases (g1 i).1.eventually_constant_or_nhds_le_map_nhds with h | h
    · simpa only [(g1 i).2] using h
    · exfalso
      have h2 : {w : ℂ | (m.map (algebraMap k ℂ)).IsRoot w} ∈ 𝓝 (g i 0) := h (Filter.mem_map.2 (h1.mono fun u hu => by
        simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using hu))
      exact hm0 ((Polynomial.map_eq_zero_iff (algebraMap k ℂ).injective).1
        (Polynomial.eq_zero_of_infinite_isRoot _ (infinite_of_mem_nhds _ h2)))
  have IsConvexMeasureExistsPred82 : ∀ i, ∃ Z : ℂ → ℂ, AnalyticAt ℂ Z 0 ∧ Z 0 = p i ∧ (∀ᶠ u in 𝓝 0, TensorLiouvilleNs66.artinGaloisDef_834 (Z u) = g i u) ∧
      (i ∈ I → ∃ b, ∀ u, Z u = p i + b * u) ∧ (i ∈ J → ∀ u, Z u = p i) := fun i => by
    by_cases h1 : i ∈ I
    · exact ⟨_, matrixLinearDef_1242 _ _, by simp, (g2 ⟨i, h1⟩).symm, fun _ => ⟨_, fun _ => rfl⟩, fun h => absurd h (hIJ i h1)⟩
    by_cases h2 : i ∈ J
    · exact ⟨fun _ => p i, analyticAt_const, rfl, (h_step_hyp_17692 i h2).mono fun u hu => by rw [hu, p2],
        fun h => absurd h h1, fun _ _ => rfl⟩
    · obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := ArtinGaloisNs2896.MatrixLinearNs776.lift TensorLiouvilleNs66.artinGaloisDef_834 (g i) (p i) (ArtinGaloisNs2896.MatrixLinearNs776.matrix_linear_eq_lem_1742 (p1 i)) (h_le_hyp_3272 i h2) (g1 i).1
        ((g1 i).2.trans (p2 i).symm)
      exact ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, fun h => absurd h h1, fun h => absurd h h2⟩
  choose Z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 polynomialRingsDef_754 h_step_hyp_15942 using IsConvexMeasureExistsPred82
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_all.2 fun i => (matrix_linear_mem_lem_616 i).and
    ((matrix_linear_mem_lem_1776 i).eventually_analyticAt.and (g1 i).1.eventually_analyticAt)).and (eventually_all.2 fun i =>
      (matrix_linear_mem_lem_1776 i).continuousAt.tendsto.eventually (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
        (show 0 < (Z i 0).im from matrix_linear_ne_zero_lem_38 i ▸ p1 i))))
  have IsAbsEqZeroPred22 : ∀ i, AnalyticOnNhd ℂ (Z i) (Metric.ball 0 δ) := fun i u hu => ((hb u hu).1 i).2.1
  have complex_analytic_eq_lem_432 : ∀ i, AnalyticOnNhd ℂ (g i) (Metric.ball 0 δ) := fun i u hu => ((hb u hu).1 i).2.2
  refine ⟨fun i => ArtinGaloisNs2896.MatrixLinearNs776.abs_ne_zero_of_mvpoly_poly_lem_22 hδ _ (IsAbsEqZeroPred22 i), fun i s => (hb _ (ArtinGaloisNs2896.MatrixLinearNs776.complex_analytic_mem_lem_6 hδ s.2)).2 i, fun i => ?_,
    fun G => ?_, fun i hi => ?_, fun i => ?_⟩
  · convert (ArtinGaloisNs2896.MatrixLinearNs776.abs_ne_zero_of_mvpoly_poly_lem_22 hδ _ (complex_analytic_eq_lem_432 i)).2 using 1
    funext s
    exact ((hb _ (ArtinGaloisNs2896.MatrixLinearNs776.complex_analytic_mem_lem_6 hδ s.2)).1 i).1
  · have e1 : ∀ s : ArtinGaloisStruct74, (fun i => TensorLiouvilleNs66.artinGaloisDef_834 ((ArtinGaloisNs2896.MatrixLinearNs776.abs_ne_zero_of_mvpoly_poly_lem_22 hδ _ (IsAbsEqZeroPred22 i) : ArtinGaloisStruct74 → ℂ) s)) =
        fun i => g i ((δ * s : ℝ) : ℂ) := fun s => funext fun i => ((hb _ (ArtinGaloisNs2896.MatrixLinearNs776.complex_analytic_mem_lem_6 hδ s.2)).1 i).1
    refine Iff.trans (forall_congr' fun s => Eq.congr_left (congrArg (aeval · G) (e1 s)))
      ((ArtinGaloisNs2896.MatrixLinearNs776.matrix_linear_iff_of_analytic_lem hδ (fun u => aeval (fun i => g i u) G)
        (fun u hu => TensorLiouvilleNs66.Z.PolynomialRingsNs366.mvpoly_poly_eq_lem_64 _ u (fun i => complex_analytic_eq_lem_432 i u hu) G) 0).trans ⟨fun h => ?_, coreArithmeticDef_2204 G⟩)
    simpa only [(g1 _).2] using h.self_of_nhds
  · obtain ⟨b, h⟩ := polynomialRingsDef_754 i hi
    exact ⟨p i, b * δ, fun s => (h _).trans (by push_cast; ring)⟩
  · refine ⟨fun ⟨c, h⟩ => by_contra fun hi => h_le_hyp_2026 i hi (TensorLiouvilleNs66.artinGaloisDef_834 c) ?_, fun h => ⟨p i, fun s => h_step_hyp_15942 i h _⟩⟩
    filter_upwards [(ArtinGaloisNs2896.MatrixLinearNs776.matrix_linear_iff_of_analytic_lem hδ _ (IsAbsEqZeroPred22 i) c).1 h, matrix_linear_mem_lem_616 i] with u h1 h2
    rw [← h2, h1]

end

end ArtinGaloisNs1714.B
