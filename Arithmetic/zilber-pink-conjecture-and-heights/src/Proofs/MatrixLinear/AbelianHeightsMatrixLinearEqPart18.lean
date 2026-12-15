module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPolyMatrix
public import Proofs.MatrixLinear.MatrixLinearAnalyticNsAnalyticMatrixLinearAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

private theorem matrix_linear_eq_lem_9890 {g M j l : ℕ}
    {G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ}
    (hG : G.IsWeightedHomogeneous (matrixDef_230 g M) (j, l)) : G.IsHomogeneous (j + l) := by
  intro d hd
  have h1 := congrArg (fun p : ℕ × ℕ => p.1 + p.2) (hG hd)
  simp only [Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum] at h1 ⊢
  rw [← h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases i with c | c <;> simp [matrixDef_230]

private theorem matrix_linear_subset_of_mvpoly_poly_lem {g M j : ℕ}
    {G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ}
    (hG : G.IsWeightedHomogeneous (matrixDef_230 g M) (j, 0)) :
    (G.vars : Set (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M)) ⊆ Set.range Sum.inl := by
  intro v core_arithmetic_eq_lem_15176
  rcases v with c | c
  · exact ⟨c, rfl⟩
  · exfalso
    obtain ⟨d, hd, h_step_hyp_42908⟩ := (mem_vars_iff_mem_support _).mp core_arithmetic_eq_lem_15176
    have h : ∑ i ∈ d.support, (d i • matrixDef_230 g M i).2 = 0 := by
      have h0 := hG (mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum] at h0
      rw [← Prod.snd_sum, h0]
    have hle : (d (Sum.inr c) • matrixDef_230 g M (Sum.inr c)).2 ≤
        ∑ i ∈ d.support, (d i • matrixDef_230 g M i).2 :=
      Finset.single_le_sum (f := fun i => (d i • matrixDef_230 g M i).2)
        (fun i _ => Nat.zero_le _) h_step_hyp_42908
    have core_arithmetic_eq_lem_15176 : (d (Sum.inr c) • matrixDef_230 g M (Sum.inr c)).2 = d (Sum.inr c) := by
      simp [matrixDef_230]
    have hpos := Finsupp.mem_support_iff.mp h_step_hyp_42908
    omega

private def mvpolyPolyDef_536 (g M : ℕ) :
    MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ →ₐ[ℂ]
      MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ :=
  rename (Sum.elim Sum.inl Sum.inl)

private theorem weighted_homog_matrix_eq_of_mvpoly_poly_lem {g M j : ℕ}
    {G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ}
    (hG : G.IsWeightedHomogeneous (matrixDef_230 g M) (j, 0)) :
    (mvpolyPolyDef_536 g M G).IsWeightedHomogeneous (polynomialRingsDef_156 g M) j ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
        aeval (matrixDef_696 M τ z) G = aeval (matrixDef_196 M τ) (mvpolyPolyDef_536 g M G) := by
  obtain ⟨G', rfl⟩ :=
    exists_rename_eq_of_vars_subset_range G Sum.inl Sum.inl_injective (matrix_linear_subset_of_mvpoly_poly_lem hG)
  have hG' : G'.IsHomogeneous j := by
    have := matrix_linear_eq_lem_9890 hG
    rw [add_zero] at this
    exact (IsHomogeneous.rename_isHomogeneous_iff Sum.inl_injective).mp this
  have core_arithmetic_eq_of_has_deriv_lem_2 : mvpolyPolyDef_536 g M (rename Sum.inl G') = rename Sum.inl G' := by
    simp only [mvpolyPolyDef_536, rename_rename, Sum.elim_comp_inl]
  refine ⟨?_, fun τ z => ?_⟩
  · rw [core_arithmetic_eq_of_has_deriv_lem_2]
    intro d hd
    obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
    have hw := hG' hu
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
    rw [Finsupp.weight_apply] at hw
    simpa [polynomialRingsDef_156] using hw
  · rw [core_arithmetic_eq_of_has_deriv_lem_2, aeval_rename, aeval_rename]
    congr 1

private theorem card_le_of_lin_indep_lem_4 {P D : Type*} (F : P → D → ℂ) (s : Finset P)
    (hli : LinearIndependent ℂ (fun G : s => F G.1)) (hF : ∀ G ∈ s, ∀ p p', F G p = F G p') :
    s.card ≤ 1 := by
  classical
  by_cases hD : Nonempty D
  · obtain ⟨p₀⟩ := hD
    let W : Submodule ℂ (D → ℂ) := ℂ ∙ (fun _ => (1 : ℂ))
    have hmem : ∀ G : s, F G.1 ∈ W := fun G => by
      refine Submodule.mem_span_singleton.mpr ⟨F G.1 p₀, ?_⟩
      ext p
      simp [hF G.1 G.2 p₀ p]
    have h_lin_indep_hyp_58 : LinearIndependent ℂ (fun G : s => (⟨F G.1, hmem G⟩ : W)) :=
      LinearIndependent.of_comp W.subtype hli
    have h1 := h_lin_indep_hyp_58.fintype_card_le_finrank
    have hW := finrank_span_le_card (R := ℂ) ({fun _ => (1 : ℂ)} : Set (D → ℂ))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at hW
    rw [Fintype.card_coe] at h1
    exact h1.trans hW
  · rcases s.eq_empty_or_nonempty with h | ⟨G, hG⟩
    · simp [h]
    · exact absurd (funext fun p => (hD ⟨p⟩).elim) (hli.ne_zero ⟨G, hG⟩)

private theorem matrix_linear_prop_of_mvpoly_poly_lem_386 {g M j : ℕ} (hj : 1 ≤ j) {CoreArithmeticNs1442 : ℝ}
    (hS : ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (polynomialRingsDef_156 g M) k) →
      LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} =>
        aeval (matrixDef_196 M τ.1) G.1) →
      (s.card : ℝ) ≤ CoreArithmeticNs1442 * (k : ℝ) ^ (g * (g + 1) / 2))
    (s : Finset (MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ))
    (hs : ∀ G ∈ s, G.IsWeightedHomogeneous (matrixDef_230 g M) (j, 0))
    (hli : LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} × (Fin g → ℂ) =>
          aeval (matrixDef_696 M p.1.1 p.2) G.1)) :
    (s.card : ℝ) ≤ CoreArithmeticNs1442 * (j : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  set v : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ →
      {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} → ℂ :=
    fun H τ => aeval (matrixDef_196 M τ.1) H with core_arithmetic_eq_lem_15176
  have h_lin_indep_hyp_158 : LinearIndependent ℂ (fun G : s => v (mvpolyPolyDef_536 g M G.1)) := by
    apply LinearIndependent.of_comp
      (LinearMap.funLeft ℂ ℂ (Prod.fst : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} ×
        (Fin g → ℂ) → {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ}))
    convert hli using 1
    funext G p
    simp [LinearMap.funLeft_apply, core_arithmetic_eq_lem_15176, (weighted_homog_matrix_eq_of_mvpoly_poly_lem (hs G.1 G.2)).2]
  have hinj : Set.InjOn (mvpolyPolyDef_536 g M) s := by
    intro G₁ h₁ G₂ h₂ h
    have := h_lin_indep_hyp_158.injective (a₁ := ⟨G₁, h₁⟩) (a₂ := ⟨G₂, h₂⟩) (by simp [h])
    exact congrArg Subtype.val this
  have h_lin_indep_hyp_146 : LinearIndependent ℂ (fun H : s.image (mvpolyPolyDef_536 g M) => v H.1) := by
    have := LinearIndepOn.image_of_comp (s := (s : Set _)) (mvpolyPolyDef_536 g M) v
      (show LinearIndepOn ℂ (v ∘ mvpolyPolyDef_536 g M) (s : Set _) from h_lin_indep_hyp_158)
    rw [← Finset.coe_image] at this
    exact this
  have h := hS j hj (s.image (mvpolyPolyDef_536 g M)) (by
    intro H hH
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hH
    exact (weighted_homog_matrix_eq_of_mvpoly_poly_lem (hs G hG)).1) h_lin_indep_hyp_146
  rwa [Finset.card_image_of_injOn hinj] at h

private theorem cont_prop_of_mvpoly_poly_lem_2 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ)
    (G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) :
    Continuous (mvpolyPolyDef_564 M τ G) := by
  have hp : Continuous fun z => matrixDef_696 M τ z := by
    refine continuous_pi fun v => ?_
    rcases v with c | c
    · exact continuous_const
    · exact (MatrixLinearAnalyticNs.diff_eq_lem_16 hτ.2 c).continuous
  exact (MvPolynomial.continuous_eval G).comp hp

private theorem sum_mem_of_mvpoly_poly_lem_80 {g M l : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ)
    {ι : Type*} (t : Finset ι) (c : ι → ℂ)
    (G : ι → MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) :
    mvpolyPolyDef_1276 M l τ (∑ i ∈ t, c i • G i) =
      ∑ i ∈ t, c i • mvpolyPolyDef_1276 M l τ (G i) := by
  funext a
  have key : ∀ e : (Fin g → ℝ) → ℂ, Continuous e →
      ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
          mvpolyPolyDef_564 M τ (∑ i ∈ t, c i • G i) (fun k => (M : ℂ) * x k) * e x =
        ∑ i ∈ t, c i * ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
          mvpolyPolyDef_564 M τ (G i) (fun k => (M : ℂ) * x k) * e x := by
    intro e he
    have hint : ∀ i, IntegrableOn (fun x : Fin g → ℝ =>
        mvpolyPolyDef_564 M τ (G i) (fun k => (M : ℂ) * x k) * e x)
        (Set.univ.pi fun _ : Fin g => Set.Icc (0 : ℝ) 1) := by
      intro i
      refine ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc) ?_
      refine Continuous.continuousOn (((cont_prop_of_mvpoly_poly_lem_2 hτ (G i)).comp ?_).mul he)
      exact continuous_pi fun k => continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply k))
    have polynomial_rings_eq_lem_5442 : ∀ z, mvpolyPolyDef_564 M τ (∑ i ∈ t, c i • G i) z =
        ∑ i ∈ t, c i * mvpolyPolyDef_564 M τ (G i) z := by
      intro z
      simp [mvpolyPolyDef_564, map_sum, smul_eq_mul]
    have h_eq_hyp_9734 : (fun x : Fin g → ℝ =>
        mvpolyPolyDef_564 M τ (∑ i ∈ t, c i • G i) (fun k => (M : ℂ) * x k) * e x) =
        fun x => ∑ i ∈ t, c i * (mvpolyPolyDef_564 M τ (G i) (fun k => (M : ℂ) * x k) * e x) := by
      funext x
      rw [polynomial_rings_eq_lem_5442, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [h_eq_hyp_9734, integral_finsetSum _ fun i _ => (hint i).const_mul (c i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have he : Continuous fun x : Fin g → ℝ => Complex.exp (-(2 * Real.pi * Complex.I) *
      ∑ k, (((a k : ℕ) : ℤ) : ℂ) * x k) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _
      fun k _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply k))))
  have := key _ he
  simp only [mvpolyPolyDef_1276, mvpolyPolyMatrixDef_24, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact this

private theorem lin_indep_matrix_eq_of_mvpoly_poly_lem {g M j l : ℕ} (hM : 0 < M) (hl : 1 ≤ l)
    (IsConvexMeasureExistsPred82 : IsMvpolyPolyWeightedHomogEqZeroPred)
    (s : Finset (MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ))
    (hs : ∀ G ∈ s, G.IsWeightedHomogeneous (matrixDef_230 g M) (j, l))
    (hli : LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} × (Fin g → ℂ) =>
          aeval (matrixDef_696 M p.1.1 p.2) G.1)) :
    LinearIndependent ℂ (fun G : s =>
      fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} =>
        mvpolyPolyDef_1276 M l τ.1 G.1) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  apply hli c
  funext p
  obtain ⟨⟨τ, hτ⟩, z⟩ := p
  have hG : (∑ i : s, c i • i.1).IsWeightedHomogeneous (matrixDef_230 g M) (j, l) := by
    rw [← mem_weightedHomogeneousSubmodule]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (hs i.1 i.2))
  have h_step_hyp_40776 : mvpolyPolyDef_1276 M l τ (∑ i : s, c i • i.1) = 0 := by
    rw [sum_mem_of_mvpoly_poly_lem_80 hτ]
    have := congrFun hc ⟨τ, hτ⟩
    simpa [Finset.sum_apply] using this
  have := congrFun (IsConvexMeasureExistsPred82 g M j l _ τ hM hl hG hτ h_step_hyp_40776) z
  simpa [mvpolyPolyDef_564, map_sum, Finset.sum_apply] using this

theorem matrix_linear_eq_lem_13038 : IsWittSubspaceEqPred1108 := by
  intro hS IsConvexMeasureExistsPred82 hC g M
  obtain ⟨CoreArithmeticNs1442, h_step_hyp_52528⟩ := hS g M
  obtain ⟨CardStruct90, hKC⟩ := hC g M
  refine ⟨max 1 (max CoreArithmeticNs1442 CardStruct90), fun j l s hs hli => ?_⟩
  have hbase : (1 : ℝ) ≤ ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) :=
    one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 _)
  have hconst : s.card ≤ 1 →
      (s.card : ℝ) ≤ max 1 (max CoreArithmeticNs1442 CardStruct90) * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := by
    intro h
    have h' : (s.card : ℝ) ≤ 1 := by exact_mod_cast h
    have := le_max_left (1 : ℝ) (max CoreArithmeticNs1442 CardStruct90)
    nlinarith
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine hconst (card_le_of_lin_indep_lem_4
      (fun (G : MvPolynomial (CoreArithmeticNs3768 g 0 ⊕ CoreArithmeticNs3768 g 0) ℂ)
        (p : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} × (Fin g → ℂ)) =>
          aeval (matrixDef_696 0 p.1.1 p.2) G) s hli fun G _ p p' => ?_)
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have hp : p = p' :=
        Prod.ext (Subtype.ext (Matrix.ext fun i => Fin.elim0 i)) (funext fun i => Fin.elim0 i)
      rw [hp]
    · have matrix_linear_exists_lem_288 : matrixDef_696 0 p.1.1 p.2 = matrixDef_696 0 p'.1.1 p'.2 := by
        funext v
        rcases v with c | c <;> exact (c.1 ⟨0, hg⟩).elim0
      rw [matrix_linear_exists_lem_288]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine hconst (card_le_of_lin_indep_lem_4
        (fun (G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ)
          (p : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} × (Fin g → ℂ)) =>
            aeval (matrixDef_696 M p.1.1 p.2) G) s hli fun G hG p p' => ?_)
      have val_fld_5594 : G = C (G.coeff 0) := by
        by_cases h0 : G = 0
        · simp [h0]
        · exact totalDegree_eq_zero_iff_eq_C.mp
            ((matrix_linear_eq_lem_9890 (hs G hG)).totalDegree h0)
      rw [val_fld_5594]
      simp
    · have h := matrix_linear_prop_of_mvpoly_poly_lem_386 hj (fun k hk => h_step_hyp_52528 k hk) s hs hli
      have hj1 :
          (j : ℝ) ^ (g * (g + 1) / 2) ≤ ((j + 0 + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := by
        calc (j : ℝ) ^ (g * (g + 1) / 2) ≤ ((j + 0 + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) _
          _ ≤ _ :=
            pow_le_pow_right₀ (by exact_mod_cast Nat.le_add_left 1 _) (Nat.le_add_right _ _)
      have h_le_hyp_1098 : (0 : ℝ) ≤ (j : ℝ) ^ (g * (g + 1) / 2) := by positivity
      have hK : CoreArithmeticNs1442 ≤ max 1 (max CoreArithmeticNs1442 CardStruct90) := (le_max_left _ _).trans (le_max_right _ _)
      have hK0 : (0 : ℝ) ≤ max 1 (max CoreArithmeticNs1442 CardStruct90) := le_trans zero_le_one (le_max_left _ _)
      calc (s.card : ℝ) ≤ CoreArithmeticNs1442 * (j : ℝ) ^ (g * (g + 1) / 2) := h
        _ ≤ max 1 (max CoreArithmeticNs1442 CardStruct90) * (j : ℝ) ^ (g * (g + 1) / 2) :=
            mul_le_mul_of_nonneg_right hK h_le_hyp_1098
        _ ≤ _ := mul_le_mul_of_nonneg_left hj1 hK0
  · have h := hKC j l hl s hs (lin_indep_matrix_eq_of_mvpoly_poly_lem hM hl IsConvexMeasureExistsPred82 s hs hli)
    have hK : CardStruct90 ≤ max 1 (max CoreArithmeticNs1442 CardStruct90) := (le_max_right _ _).trans (le_max_right _ _)
    calc (s.card : ℝ) ≤ CardStruct90 * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := h
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by linarith)

end Arithmetic2.AbelianHeights
