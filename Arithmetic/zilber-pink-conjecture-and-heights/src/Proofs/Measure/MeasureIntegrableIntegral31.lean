module
public import Proofs.Measure.MeasureIntegralMvpoly
public import Proofs.Measure.MeasurableMeasureIntegralLe7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

private theorem aux_lem_23450 {g M j l : ℕ}
    {G : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ}
    (hG : G.IsWeightedHomogeneous (aux_sym_2530 g M) (j, l)) : G.IsHomogeneous (j + l) := by
  intro d hd
  have h1 := congrArg (fun p : ℕ × ℕ => p.1 + p.2) (hG hd)
  simp only [Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum] at h1 ⊢
  rw [← h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases i with c | c <;> simp [aux_sym_2530]

private theorem subset_of_mvpoly_complex_lem_3 {g M j : ℕ}
    {G : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ}
    (hG : G.IsWeightedHomogeneous (aux_sym_2530 g M) (j, 0)) :
    (G.vars : Set (aux_sym_10374 g M ⊕ aux_sym_10374 g M)) ⊆ Set.range Sum.inl := by
  intro v aux_sym_6589
  rcases v with c | c
  · exact ⟨c, rfl⟩
  · exfalso
    obtain ⟨d, hd, h_step_37899⟩ := (mem_vars_iff_mem_support _).mp aux_sym_6589
    have h : ∑ i ∈ d.support, (d i • aux_sym_2530 g M i).2 = 0 := by
      have h0 := hG (mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum] at h0
      rw [← Prod.snd_sum, h0]
    have hle : (d (Sum.inr c) • aux_sym_2530 g M (Sum.inr c)).2 ≤
        ∑ i ∈ d.support, (d i • aux_sym_2530 g M i).2 :=
      Finset.single_le_sum (f := fun i => (d i • aux_sym_2530 g M i).2)
        (fun i _ => Nat.zero_le _) h_step_37899
    have aux_sym_6589 : (d (Sum.inr c) • aux_sym_2530 g M (Sum.inr c)).2 = d (Sum.inr c) := by
      simp [aux_sym_2530]
    have hpos := Finsupp.mem_support_iff.mp h_step_37899
    omega

private def mvpolyAlgHomComplexDef_7 (g M : ℕ) :
    MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ →ₐ[ℂ]
      MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ :=
  rename (Sum.elim Sum.inl Sum.inl)

private theorem matrix_complex_eq_of_mvpoly_lem {g M j : ℕ}
    {G : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ}
    (hG : G.IsWeightedHomogeneous (aux_sym_2530 g M) (j, 0)) :
    (mvpolyAlgHomComplexDef_7 g M G).IsWeightedHomogeneous (auxDef_1708 g M) j ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
        aeval (matrixComplexDef_149 M τ z) G = aeval (aux_sym_2204 M τ) (mvpolyAlgHomComplexDef_7 g M G) := by
  obtain ⟨G', rfl⟩ :=
    exists_rename_eq_of_vars_subset_range G Sum.inl Sum.inl_injective (subset_of_mvpoly_complex_lem_3 hG)
  have hG' : G'.IsHomogeneous j := by
    have := aux_lem_23450 hG
    rw [add_zero] at this
    exact (IsHomogeneous.rename_isHomogeneous_iff Sum.inl_injective).mp this
  have aux_sym_8919 : mvpolyAlgHomComplexDef_7 g M (rename Sum.inl G') = rename Sum.inl G' := by
    simp only [mvpolyAlgHomComplexDef_7, rename_rename, Sum.elim_comp_inl]
  refine ⟨?_, fun τ z => ?_⟩
  · rw [aux_sym_8919]
    intro d hd
    obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
    have hw := hG' hu
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
    rw [Finsupp.weight_apply] at hw
    simpa [auxDef_1708] using hw
  · rw [aux_sym_8919, aeval_rename, aeval_rename]
    congr 1

private theorem card_le_of_lin_indep_complex_lem_3 {P D : Type*} (F : P → D → ℂ) (s : Finset P)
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
    have h_step_21558 : LinearIndependent ℂ (fun G : s => (⟨F G.1, hmem G⟩ : W)) :=
      LinearIndependent.of_comp W.subtype hli
    have h1 := h_step_21558.fintype_card_le_finrank
    have hW := finrank_span_le_card (R := ℂ) ({fun _ => (1 : ℂ)} : Set (D → ℂ))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at hW
    rw [Fintype.card_coe] at h1
    exact h1.trans hW
  · rcases s.eq_empty_or_nonempty with h | ⟨G, hG⟩
    · simp [h]
    · exact absurd (funext fun p => (hD ⟨p⟩).elim) (hli.ne_zero ⟨G, hG⟩)

private theorem card_le_of_mvpoly_matrix_lem_3 {g M j : ℕ} (hj : 1 ≤ j) {aux_sym_3673 : ℝ}
    (hS : ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (auxDef_1708 g M) k) →
      LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ} =>
        aeval (aux_sym_2204 M τ.1) G.1) →
      (s.card : ℝ) ≤ aux_sym_3673 * (k : ℝ) ^ (g * (g + 1) / 2))
    (s : Finset (MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ))
    (hs : ∀ G ∈ s, G.IsWeightedHomogeneous (aux_sym_2530 g M) (j, 0))
    (hli : LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ} × (Fin g → ℂ) =>
          aeval (matrixComplexDef_149 M p.1.1 p.2) G.1)) :
    (s.card : ℝ) ≤ aux_sym_3673 * (j : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  set v : MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ →
      {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ} → ℂ :=
    fun H τ => aeval (aux_sym_2204 M τ.1) H with aux_sym_6589
  have h_step_55727 : LinearIndependent ℂ (fun G : s => v (mvpolyAlgHomComplexDef_7 g M G.1)) := by
    apply LinearIndependent.of_comp
      (LinearMap.funLeft ℂ ℂ (Prod.fst : {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ} ×
        (Fin g → ℂ) → {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ}))
    convert hli using 1
    funext G p
    simp [LinearMap.funLeft_apply, aux_sym_6589, (matrix_complex_eq_of_mvpoly_lem (hs G.1 G.2)).2]
  have hinj : Set.InjOn (mvpolyAlgHomComplexDef_7 g M) s := by
    intro G₁ h₁ G₂ h₂ h
    have := h_step_55727.injective (a₁ := ⟨G₁, h₁⟩) (a₂ := ⟨G₂, h₂⟩) (by simp [h])
    exact congrArg Subtype.val this
  have h_step_53383 : LinearIndependent ℂ (fun H : s.image (mvpolyAlgHomComplexDef_7 g M) => v H.1) := by
    have := LinearIndepOn.image_of_comp (s := (s : Set _)) (mvpolyAlgHomComplexDef_7 g M) v
      (show LinearIndepOn ℂ (v ∘ mvpolyAlgHomComplexDef_7 g M) (s : Set _) from h_step_55727)
    rw [← Finset.coe_image] at this
    exact this
  have h := hS j hj (s.image (mvpolyAlgHomComplexDef_7 g M)) (by
    intro H hH
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hH
    exact (matrix_complex_eq_of_mvpoly_lem (hs G hG)).1) h_step_53383
  rwa [Finset.card_image_of_injOn hinj] at h

private theorem continuous_of_mvpoly_matrix_lem {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ)
    (G : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) :
    Continuous (mvpolyMatrixComplexDef_22 M τ G) := by
  have hp : Continuous fun z => matrixComplexDef_149 M τ z := by
    refine continuous_pi fun v => ?_
    rcases v with c | c
    · exact continuous_const
    · exact (MeasurableMeasureNs59.complex_deriv_lem_25 hτ.2 c).continuous
  exact (MvPolynomial.continuous_eval G).comp hp

private theorem sum_mem_of_mvpoly_matrix_lem {g M l : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ)
    {ι : Type*} (t : Finset ι) (c : ι → ℂ)
    (G : ι → MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) :
    mvpolyMatrixComplexDef_47 M l τ (∑ i ∈ t, c i • G i) =
      ∑ i ∈ t, c i • mvpolyMatrixComplexDef_47 M l τ (G i) := by
  funext a
  have key : ∀ e : (Fin g → ℝ) → ℂ, Continuous e →
      ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
          mvpolyMatrixComplexDef_22 M τ (∑ i ∈ t, c i • G i) (fun k => (M : ℂ) * x k) * e x =
        ∑ i ∈ t, c i * ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
          mvpolyMatrixComplexDef_22 M τ (G i) (fun k => (M : ℂ) * x k) * e x := by
    intro e he
    have hint : ∀ i, IntegrableOn (fun x : Fin g → ℝ =>
        mvpolyMatrixComplexDef_22 M τ (G i) (fun k => (M : ℂ) * x k) * e x)
        (Set.univ.pi fun _ : Fin g => Set.Icc (0 : ℝ) 1) := by
      intro i
      refine ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc) ?_
      refine Continuous.continuousOn (((continuous_of_mvpoly_matrix_lem hτ (G i)).comp ?_).mul he)
      exact continuous_pi fun k => continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply k))
    have aux_sym_8119 : ∀ z, mvpolyMatrixComplexDef_22 M τ (∑ i ∈ t, c i • G i) z =
        ∑ i ∈ t, c i * mvpolyMatrixComplexDef_22 M τ (G i) z := by
      intro z
      simp [mvpolyMatrixComplexDef_22, map_sum, smul_eq_mul]
    have h_step_55675 : (fun x : Fin g → ℝ =>
        mvpolyMatrixComplexDef_22 M τ (∑ i ∈ t, c i • G i) (fun k => (M : ℂ) * x k) * e x) =
        fun x => ∑ i ∈ t, c i * (mvpolyMatrixComplexDef_22 M τ (G i) (fun k => (M : ℂ) * x k) * e x) := by
      funext x
      rw [aux_sym_8119, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [h_step_55675, integral_finsetSum _ fun i _ => (hint i).const_mul (c i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have he : Continuous fun x : Fin g → ℝ => Complex.exp (-(2 * Real.pi * Complex.I) *
      ∑ k, (((a k : ℕ) : ℤ) : ℂ) * x k) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _
      fun k _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply k))))
  have := key _ he
  simp only [mvpolyMatrixComplexDef_47, integralComplexExpDef_2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact this

private theorem matrix_lin_indep_of_mvpoly_lem {g M j l : ℕ} (hM : 0 < M) (hl : 1 ≤ l)
    (aux_sym_5944 : mvpolyMatrixComplexDef_13)
    (s : Finset (MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ))
    (hs : ∀ G ∈ s, G.IsWeightedHomogeneous (aux_sym_2530 g M) (j, l))
    (hli : LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ} × (Fin g → ℂ) =>
          aeval (matrixComplexDef_149 M p.1.1 p.2) G.1)) :
    LinearIndependent ℂ (fun G : s =>
      fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ} =>
        mvpolyMatrixComplexDef_47 M l τ.1 G.1) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  apply hli c
  funext p
  obtain ⟨⟨τ, hτ⟩, z⟩ := p
  have hG : (∑ i : s, c i • i.1).IsWeightedHomogeneous (aux_sym_2530 g M) (j, l) := by
    rw [← mem_weightedHomogeneousSubmodule]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (hs i.1 i.2))
  have h_step_36023 : mvpolyMatrixComplexDef_47 M l τ (∑ i : s, c i • i.1) = 0 := by
    rw [sum_mem_of_mvpoly_matrix_lem hτ]
    have := congrFun hc ⟨τ, hτ⟩
    simpa [Finset.sum_apply] using this
  have := congrFun (aux_sym_5944 g M j l _ τ hM hl hG hτ h_step_36023) z
  simpa [mvpolyMatrixComplexDef_22, map_sum, Finset.sum_apply] using this

theorem aux_lem_30921 : auxDef_9832 := by
  intro hS aux_sym_5944 hC g M
  obtain ⟨aux_sym_3673, h_step_46499⟩ := hS g M
  obtain ⟨aux_sym_6304, hKC⟩ := hC g M
  refine ⟨max 1 (max aux_sym_3673 aux_sym_6304), fun j l s hs hli => ?_⟩
  have hbase : (1 : ℝ) ≤ ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) :=
    one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 _)
  have hconst : s.card ≤ 1 →
      (s.card : ℝ) ≤ max 1 (max aux_sym_3673 aux_sym_6304) * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := by
    intro h
    have h' : (s.card : ℝ) ≤ 1 := by exact_mod_cast h
    have := le_max_left (1 : ℝ) (max aux_sym_3673 aux_sym_6304)
    nlinarith
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine hconst (card_le_of_lin_indep_complex_lem_3
      (fun (G : MvPolynomial (aux_sym_10374 g 0 ⊕ aux_sym_10374 g 0) ℂ)
        (p : {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ} × (Fin g → ℂ)) =>
          aeval (matrixComplexDef_149 0 p.1.1 p.2) G) s hli fun G _ p p' => ?_)
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have hp : p = p' :=
        Prod.ext (Subtype.ext (Matrix.ext fun i => Fin.elim0 i)) (funext fun i => Fin.elim0 i)
      rw [hp]
    · have aux_sym_2202 : matrixComplexDef_149 0 p.1.1 p.2 = matrixComplexDef_149 0 p'.1.1 p'.2 := by
        funext v
        rcases v with c | c <;> exact (c.1 ⟨0, hg⟩).elim0
      rw [aux_sym_2202]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine hconst (card_le_of_lin_indep_complex_lem_3
        (fun (G : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ)
          (p : {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ} × (Fin g → ℂ)) =>
            aeval (matrixComplexDef_149 M p.1.1 p.2) G) s hli fun G hG p p' => ?_)
      have aux_sym_9176 : G = C (G.coeff 0) := by
        by_cases h0 : G = 0
        · simp [h0]
        · exact totalDegree_eq_zero_iff_eq_C.mp
            ((aux_lem_23450 (hs G hG)).totalDegree h0)
      rw [aux_sym_9176]
      simp
    · have h := card_le_of_mvpoly_matrix_lem_3 hj (fun k hk => h_step_46499 k hk) s hs hli
      have hj1 :
          (j : ℝ) ^ (g * (g + 1) / 2) ≤ ((j + 0 + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := by
        calc (j : ℝ) ^ (g * (g + 1) / 2) ≤ ((j + 0 + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) _
          _ ≤ _ :=
            pow_le_pow_right₀ (by exact_mod_cast Nat.le_add_left 1 _) (Nat.le_add_right _ _)
      have h_step_3961 : (0 : ℝ) ≤ (j : ℝ) ^ (g * (g + 1) / 2) := by positivity
      have hK : aux_sym_3673 ≤ max 1 (max aux_sym_3673 aux_sym_6304) := (le_max_left _ _).trans (le_max_right _ _)
      have hK0 : (0 : ℝ) ≤ max 1 (max aux_sym_3673 aux_sym_6304) := le_trans zero_le_one (le_max_left _ _)
      calc (s.card : ℝ) ≤ aux_sym_3673 * (j : ℝ) ^ (g * (g + 1) / 2) := h
        _ ≤ max 1 (max aux_sym_3673 aux_sym_6304) * (j : ℝ) ^ (g * (g + 1) / 2) :=
            mul_le_mul_of_nonneg_right hK h_step_3961
        _ ≤ _ := mul_le_mul_of_nonneg_left hj1 hK0
  · have h := hKC j l hl s hs (matrix_lin_indep_of_mvpoly_lem hM hl aux_sym_5944 s hs hli)
    have hK : aux_sym_6304 ≤ max 1 (max aux_sym_3673 aux_sym_6304) := (le_max_right _ _).trans (le_max_right _ _)
    calc (s.card : ℝ) ≤ aux_sym_6304 * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := h
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by linarith)

end aux_sym_5167.aux_sym_6953
