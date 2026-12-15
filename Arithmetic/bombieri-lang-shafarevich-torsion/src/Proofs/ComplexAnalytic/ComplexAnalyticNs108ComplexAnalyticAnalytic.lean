import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalytic
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
variable {g g' : ℕ}

theorem complex_analytic_prop_of_analytic_lem_16 {a : MatrixLinearNs2678 g} (ha : a.IsAnalyticLtPred) {f : complexAnalyticDef_90 g → complexAnalyticDef_90 g'} (hf : AnalyticOnNhd ℂ f (ArtinGaloisNs2080 g))
    (hm : Set.MapsTo f (ArtinGaloisNs2080 g) (ArtinGaloisNs2080 g')) : (a.map f).IsAnalyticLtPred :=
  ⟨ha.1, hf.comp ha.2.1 ha.2.2, hm.comp ha.2.2⟩

theorem complex_analytic_prop_of_analytic_lem_22 {k : ℕ} {a b : MatrixLinearNs2678 g} (h : CoreArithmeticNs908 MatrixLinearNs42 k a b) {f : complexAnalyticDef_90 g → complexAnalyticDef_90 g'} (hf : AnalyticOnNhd ℂ f (ArtinGaloisNs2080 g))
    (hm : Set.MapsTo f (ArtinGaloisNs2080 g) (ArtinGaloisNs2080 g')) : CoreArithmeticNs908 MatrixLinearNs42 k (a.map f) (b.map f) := by
  obtain ⟨x, rfl, rfl, hx⟩ := h
  refine ⟨fun i => (x i).map f, rfl, rfl, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx i hi
  exact ⟨complex_analytic_prop_of_analytic_lem_16 h1 hf hm, complex_analytic_prop_of_analytic_lem_16 h2 hf hm, h3, h4, fun t ht => congrArg f (h5 ht)⟩

theorem complex_analytic_prop_lem_14 {a b : MatrixLinearNs2678 g} (ha : a.IsAnalyticLtPred) (hc : b.c = a.c) (hR : b.R = a.R) (h : Set.EqOn a.β b.β (ball a.c a.R)) :
    MatrixLinearNs42 a b := by
  have := ha.1
  refine ⟨ha, ⟨hR ▸ ha.1, ?_, ?_⟩, ?_, ?_, h.mono Set.inter_subset_left⟩
  · rw [hc, hR]
    exact ha.2.1.congr isOpen_ball h
  · rw [hc, hR]
    exact ha.2.2.congr h
  · rw [hc, hR, sub_self, norm_zero, min_self]
    positivity
  · rw [hc, hR, sub_self, sub_self, abs_zero, norm_zero]

theorem complex_analytic_eq_lem_4 : IsComplexAnalyticEqPred120 := by
  intro core_arithmetic_eq_lem_9840 prop_fld_68 abs_sum_eq_lem_10 matrix_linear_eq_lem_2406 matrix_linear_le_lem_506 g k a ha
  obtain ⟨C, -, hE⟩ := matrix_linear_le_lem_506 g
  have hs : ∀ b : MatrixLinearNs2678 g, b.IsAnalyticLtPred → sym (b.β b.c) ∈ absDef_314 g := fun b hb => hb.2.2 (mem_ball_self hb.1)
  have two : ∀ b b' : MatrixLinearNs2678 g, MatrixLinearNs42 b b' → Eqv 2 (sym (b.β b.c)) (sym (b'.β b'.c)) := by
    rintro b b' ⟨h1, h2, h3, -, h5⟩
    have hR := h1.1
    have core_arithmetic_eq_lem_23628 : ‖b'.c - b.c‖ ≤ b.R / 10 := by
      rw [norm_sub_rev]
      exact h3.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h7 : b'.c ∈ ball b.c b.R := by
      rw [mem_ball, dist_eq_norm]
      linarith
    have h_dvd_hyp_98 := matrix_linear_eq_lem_2406 g b h1 _ h7
    rw [h5 ⟨h7, mem_ball_self h2.1⟩] at h_dvd_hyp_98
    have h_eq_hyp_32 := norm_nonneg (b'.c - b.c)
    refine (((hE _ (hs b h1)).2.2.2 _ (hs b' h2)).2 _ ?_ h_dvd_hyp_98).2.1 2 ?_
    · rw [le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith
  refine ⟨fun b hb => ?_, fun b => complex_analytic_prop_lem_14 ha, fun G _ ρ A m γ hA ⟨L, hL, h_step_hyp_36432, hγ⟩ => ?_⟩
  · have key : b.IsAnalyticLtPred ∧ Eqv (2 ^ k) (sym (a.β a.c)) (sym (b.β b.c)) := by
      obtain ⟨x, rfl, rfl, hx⟩ := hb
      induction k with
      | zero => exact ⟨ha, by simpa using (hE _ (hs _ ha)).2.2.1⟩
      | succ k ih =>
        obtain ⟨h1, h2⟩ := ih fun i hi => hx i (by omega)
        have h3 := hx k (by omega)
        refine ⟨h3.2.1, ?_⟩
        rw [pow_succ]
        exact (((hE _ (hs _ ha)).2.2.2 _ (hs _ h1)).2 _ (one_le_pow₀ one_le_two) h2).2.2.1 2 _ zero_le_two
          (two _ _ h3)
    exact ⟨key.1, key.2, fun g' f hf hm => ⟨complex_analytic_prop_of_analytic_lem_16 ha hf hm, complex_analytic_prop_of_analytic_lem_22 hb hf hm⟩⟩
  have han : ∀ δ : IsMultiplicativeSpectrumPoint g, AnalyticOnNhd ℂ (complexAnalyticDef_36 δ) (ArtinGaloisNs2080 g) := fun δ => ((prop_fld_68 g).2.2 δ).1
  have hmp : ∀ δ : IsMultiplicativeSpectrumPoint g, Set.MapsTo (complexAnalyticDef_36 δ) (ArtinGaloisNs2080 g) (ArtinGaloisNs2080 g) := fun δ v core_arithmetic_eq_lem_15176 => ((core_arithmetic_eq_lem_9840 g).2.2.2 δ v core_arithmetic_eq_lem_15176).2.1
  have one : ∀ b b' : MatrixLinearNs2678 g, MatrixLinearNs42 b b' → CoreArithmeticNs908 MatrixLinearNs42 1 b b' := fun b b' => (abs_sum_eq_lem_10 _ _ MatrixLinearNs42 (MatrixLinearNs42 (g := g)) 0 0 b b' b).2.2.2.1.1
  have cat : ∀ (i j : ℕ) (b b' b'' : MatrixLinearNs2678 g), CoreArithmeticNs908 MatrixLinearNs42 i b b' → CoreArithmeticNs908 MatrixLinearNs42 j b' b'' → CoreArithmeticNs908 MatrixLinearNs42 (i + j) b b'' :=
    fun i j b b' b'' => (abs_sum_eq_lem_10 _ _ MatrixLinearNs42 (MatrixLinearNs42 (g := g)) i j b b' b'').2.1
  have key : CoreArithmeticNs908 MatrixLinearNs42 (L.length * (k + 1) + 1) a (a.map (complexAnalyticDef_36 (ρ L.prod))) := by
    clear hL hγ
    induction L with
    | nil =>
      simp only [List.length_nil, zero_mul, zero_add, List.prod_nil, map_one]
      exact one _ _ (complex_analytic_prop_lem_14 ha rfl rfl fun t ht => ((core_arithmetic_eq_lem_9840 g).2.2.1 _ (ha.2.2 ht)).symm)
    | cons δ L ih =>
      have h1 := complex_analytic_prop_of_analytic_lem_22 (ih fun x hx => h_step_hyp_36432 x (List.mem_cons_of_mem _ hx)) (han (ρ δ)) (hmp _)
      have h2 : MatrixLinearNs42 ((a.map (complexAnalyticDef_36 (ρ L.prod))).map (complexAnalyticDef_36 (ρ δ))) (a.map (complexAnalyticDef_36 (ρ δ * ρ L.prod))) :=
        complex_analytic_prop_lem_14 (complex_analytic_prop_of_analytic_lem_16 (complex_analytic_prop_of_analytic_lem_16 ha (han _) (hmp _)) (han _) (hmp _)) rfl rfl fun t ht =>
          (((core_arithmetic_eq_lem_9840 g).2.2.2 _ _ (ha.2.2 ht)).2.2.2 _).symm
      have h3 := cat _ _ _ _ _ (cat _ _ _ _ _ (hA δ (h_step_hyp_36432 δ List.mem_cons_self)) h1) (one _ _ h2)
      rw [List.prod_cons, map_mul, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact (abs_sum_eq_lem_10 _ _ MatrixLinearNs42 (MatrixLinearNs42 (g := g)) _ _ a _ a).1 (by gcongr)
    (complex_analytic_prop_lem_14 (complex_analytic_prop_of_analytic_lem_16 ha (han _) (hmp _)) rfl rfl fun _ _ => rfl) key

end MatrixLinearNs2372.ComplexAnalyticNs108
