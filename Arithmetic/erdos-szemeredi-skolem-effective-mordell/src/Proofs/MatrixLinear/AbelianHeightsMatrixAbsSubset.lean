module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrixPart4

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology MatrixLinearNs262

private theorem matrix_abs_subset_lem_2 {g : ℕ} :
    {τ : Matrix (Fin g) (Fin g) ℂ | Siegel τ} ⊆ matrixAbsDef g := by
  intro τ hτ
  have hT : τᵀ = τ := hτ.1
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hT, Matrix.map_add _ Complex.add_im]
  exact hτ.2.add hτ.2

private theorem matrix_eq_lem_2258 (g : ℕ) :
    Siegel (Matrix.diagonal fun _ : Fin g => Complex.I) := by
  refine ⟨Matrix.isSymm_diagonal _, ?_⟩
  rw [Matrix.diagonal_map (by simp)]
  convert (Matrix.PosDef.one : (1 : Matrix (Fin g) (Fin g) ℝ).PosDef) using 1
  simp [Matrix.diagonal_one]

variable {g : ℕ} {σ : Type}

private theorem matrix_linear_prop_of_mvpoly_poly_lem_470 (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (P : MvPolynomial σ ℚ) (τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ}) :
    aeval (R := ℚ) (fun s (τ' : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ}) => F s τ'.1) P τ =
      aeval (fun s => F s τ.1) P := by
  change (Pi.evalAlgHom ℚ (fun _ => ℂ) τ) (aeval _ P) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem matrix_linear_iff_of_mvpoly_poly_lem_32 (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (P : MvPolynomial σ ℚ) :
    P ∈ mvpolyPolyIdealDef_58 F ↔ ∀ τ, Siegel τ → aeval (fun s => F s τ) P = 0 := by
  unfold mvpolyPolyIdealDef_58
  rw [RingHom.mem_ker]
  constructor
  · intro h τ hτ
    have := congrFun h ⟨τ, hτ⟩
    rwa [matrix_linear_prop_of_mvpoly_poly_lem_470] at this
  · intro h
    funext τ
    rw [matrix_linear_prop_of_mvpoly_poly_lem_470]
    exact h τ.1 τ.2

private theorem cont_eq_of_mvpoly_poly_lem_22 (h_step_hyp_25136 : IsMvpolyPolyContEqPred2)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, IsDiffMatrixMatrixMemPred (F s) ∧ ContinuousOn (F s) (matrixAbsDef g))
    (P : MvPolynomial σ ℚ) :
    IsDiffMatrixMatrixMemPred (fun τ => aeval (fun s => F s τ) P) ∧
      ContinuousOn (fun τ => aeval (fun s => F s τ) P) (matrixAbsDef g) := by
  simpa only [aeval_map_algebraMap] using h_step_hyp_25136 g σ F hF (MvPolynomial.map (algebraMap ℚ ℂ) P)

private theorem matrix_linear_mem_of_mvpoly_poly_lem_4 (h_step_hyp_25136 : IsMvpolyPolyContEqPred2)
    (hSI : IsMatrixAbsEventuallyPred) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, IsDiffMatrixMatrixMemPred (F s) ∧ ContinuousOn (F s) (matrixAbsDef g))
    (P : MvPolynomial σ ℚ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_15398 : Siegel τ₀)
    (h : ∀ᶠ τ in 𝓝[{τ | Siegel τ}] τ₀, aeval (fun s => F s τ) P = 0) :
    P ∈ mvpolyPolyIdealDef_58 F :=
  (matrix_linear_iff_of_mvpoly_poly_lem_32 F P).2 (hSI g _ (cont_eq_of_mvpoly_poly_lem_22 h_step_hyp_25136 hF P).1 τ₀ h_step_hyp_15398 h)

private theorem matrix_linear_exists_of_mvpoly_poly_lem_72 (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    {P : MvPolynomial σ ℚ} (hP : P ∉ mvpolyPolyIdealDef_58 F) :
    ∃ τ, Siegel τ ∧ aeval (fun s => F s τ) P ≠ 0 := by
  by_contra h
  push Not at h
  exact hP ((matrix_linear_iff_of_mvpoly_poly_lem_32 F P).2 h)

private theorem polynomial_rings_eventually_of_mvpoly_poly_lem_8 (h_step_hyp_25136 : IsMvpolyPolyContEqPred2)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, IsDiffMatrixMatrixMemPred (F s) ∧ ContinuousOn (F s) (matrixAbsDef g))
    (P : MvPolynomial σ ℚ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_15398 : Siegel τ₀)
    (h : aeval (fun s => F s τ₀) P ≠ 0) :
    ∀ᶠ τ in 𝓝[{τ | Siegel τ}] τ₀, aeval (fun s => F s τ) P ≠ 0 :=
  Filter.Tendsto.eventually_ne
    (((cont_eq_of_mvpoly_poly_lem_22 h_step_hyp_25136 hF P).2.mono matrix_abs_subset_lem_2) τ₀ h_step_hyp_15398) h

private theorem prime_prop_of_cont_matrix_lem (h_step_hyp_25136 : IsMvpolyPolyContEqPred2)
    (hSI : IsMatrixAbsEventuallyPred) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, IsDiffMatrixMatrixMemPred (F s) ∧ ContinuousOn (F s) (matrixAbsDef g)) :
    (mvpolyPolyIdealDef_58 F).IsPrime := by
  refine ⟨?_, fun {P Q} hPQ => ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial σ ℚ) ∈ mvpolyPolyIdealDef_58 F := htop ▸ Submodule.mem_top
    have := (matrix_linear_iff_of_mvpoly_poly_lem_32 F 1).1 h1 _ (matrix_eq_lem_2258 g)
    simp at this
  · by_contra hcon
    push Not at hcon
    obtain ⟨hP, hQ⟩ := hcon
    obtain ⟨τ₀, h_step_hyp_15398, h_step_hyp_43780⟩ := matrix_linear_exists_of_mvpoly_poly_lem_72 F hQ
    refine hP (matrix_linear_mem_of_mvpoly_poly_lem_4 h_step_hyp_25136 hSI hF P h_step_hyp_15398 ?_)
    filter_upwards [polynomial_rings_eventually_of_mvpoly_poly_lem_8 h_step_hyp_25136 hF Q h_step_hyp_15398 h_step_hyp_43780, self_mem_nhdsWithin] with τ hτ h_mem_hyp_1942
    have := (matrix_linear_iff_of_mvpoly_poly_lem_32 F (P * Q)).1 hPQ τ h_mem_hyp_1942
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hτ

private theorem abs_ne_zero_of_mvpoly_poly_lem_26 (h_step_hyp_25136 : IsMvpolyPolyContEqPred2)
    (hSI : IsMatrixAbsEventuallyPred) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, IsDiffMatrixMatrixMemPred (F s) ∧ ContinuousOn (F s) (matrixAbsDef g))
    (Q : MvPolynomial σ ℚ) (hQ : Q ∉ mvpolyPolyIdealDef_58 F) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : Siegel τ) :
    τ ∈ closure {τ' | Siegel τ' ∧ aeval (fun s => F s τ') Q ≠ 0} := by
  by_contra polynomial_rings_eq_lem_148
  rw [mem_closure_iff_nhds] at polynomial_rings_eq_lem_148
  push Not at polynomial_rings_eq_lem_148
  obtain ⟨t, ht, hempty⟩ := polynomial_rings_eq_lem_148
  refine hQ (matrix_linear_mem_of_mvpoly_poly_lem_4 h_step_hyp_25136 hSI hF Q hτ ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht, self_mem_nhdsWithin] with τ' h1 h2
  by_contra h3
  have : τ' ∈ t ∩ {τ' | Siegel τ' ∧ aeval (fun s => F s τ') Q ≠ 0} := ⟨h1, h2, h3⟩
  rw [hempty] at this
  exact this

private theorem matrix_linear_prop_of_mvpoly_poly_lem_512 [Finite σ] (h_step_hyp_7418 : IsMvpolyPolyContExistsPred)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, IsDiffMatrixMatrixMemPred (F s) ∧ ContinuousOn (F s) (matrixAbsDef g))
    (hprime : (mvpolyPolyIdealDef_58 F).IsPrime) (P Q : MvPolynomial σ ℚ)
    (hQ : Q ∉ mvpolyPolyIdealDef_58 F)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ mvpolyPolyIdealDef_58 F)
      (algebraMap (MvPolynomial σ ℚ ⧸ mvpolyPolyIdealDef_58 F)
          (FractionRing (MvPolynomial σ ℚ ⧸ mvpolyPolyIdealDef_58 F))
          (Ideal.Quotient.mk _ P) /
        algebraMap (MvPolynomial σ ℚ ⧸ mvpolyPolyIdealDef_58 F)
          (FractionRing (MvPolynomial σ ℚ ⧸ mvpolyPolyIdealDef_58 F))
          (Ideal.Quotient.mk _ Q))) :
    ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | Siegel τ} ∧ ∀ τ, Siegel τ →
      aeval (fun s => F s τ) Q * v τ = aeval (fun s => F s τ) P := by
  have := hprime
  set I := mvpolyPolyIdealDef_58 F
  set K := FractionRing (MvPolynomial σ ℚ ⧸ I)
  set φ : MvPolynomial σ ℚ →+* K :=
    (algebraMap (MvPolynomial σ ℚ ⧸ I) K).comp (Ideal.Quotient.mk I) with hφ
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hint
  obtain ⟨p₀, hp₀⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective p
  obtain ⟨contDef_4, mvpoly_poly_coeff_eq_lem_106, -, h_step_hyp_18768⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic (Polynomial.mem_lifts p |>.2 ⟨p₀, hp₀⟩) matrix_linear_eq_lem_7668
  have hpL : contDef_4.eval₂ φ (φ P / φ Q) = 0 := by
    rw [← mvpoly_poly_coeff_eq_lem_106, Polynomial.eval₂_map] at hp
    exact hp
  have det_exists_lem_30 : ∀ R, φ R = 0 → R ∈ I := fun R hR => by
    rw [hφ, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff] at hR
    exact Ideal.Quotient.eq_zero_iff_mem.1 hR
  have h_ne_zero_hyp_738 : φ Q ≠ 0 := fun h => hQ (det_exists_lem_30 Q h)
  have hrel : (contDef_4.scaleRoots Q).eval P ∈ I := by
    apply det_exists_lem_30
    rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (φ P) h_ne_zero_hyp_738, Polynomial.scaleRoots_eval₂_mul,
      hpL, mul_zero]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ τ, Siegel τ → aeval (fun s => F s τ) Q ≠ 0 →
      contDef_4.eval₂ (aeval (fun s => F s τ)).toRingHom
        (aeval (fun s => F s τ) P / aeval (fun s => F s τ) Q) = 0 := by
    intro τ hτ h_mem_hyp_746
    set ψ : MvPolynomial σ ℚ →+* ℂ := (aeval (fun s => F s τ)).toRingHom with hψ
    have h0 : ψ ((contDef_4.scaleRoots Q).eval P) = 0 := (matrix_linear_iff_of_mvpoly_poly_lem_32 F _).1 hrel τ hτ
    have h_ne_zero_hyp_1134 : ψ Q ≠ 0 := h_mem_hyp_746
    rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (ψ P) h_ne_zero_hyp_1134,
      Polynomial.scaleRoots_eval₂_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ h_ne_zero_hyp_1134)
  obtain ⟨τ₀, h_step_hyp_15398, h_step_hyp_43780⟩ := matrix_linear_exists_of_mvpoly_poly_lem_72 F hQ
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_46874⟩ := h_step_hyp_7418 g σ F hF (MvPolynomial.map (algebraMap ℚ ℂ) P)
    (MvPolynomial.map (algebraMap ℚ ℂ) Q) (contDef_4.map (MvPolynomial.map (algebraMap ℚ ℂ)))
    (h_step_hyp_18768.map _) ⟨τ₀, h_step_hyp_15398, by rwa [aeval_map_algebraMap]⟩ (fun τ hτ h_mem_hyp_746 => by
      rw [aeval_map_algebraMap] at h_mem_hyp_746
      rw [Polynomial.map_map, Polynomial.eval_map, aeval_map_algebraMap, aeval_map_algebraMap]
      convert witt_subspace_prop_of_mvpoly_poly_lem_138 τ hτ h_mem_hyp_746 using 2
      ext <;> simp)
  refine ⟨v, core_arithmetic_eq_lem_15176, fun τ hτ => ?_⟩
  simpa only [aeval_map_algebraMap] using h_step_hyp_46874 τ hτ

private theorem matrix_linear_eq_lem_3630 {α R : Type} [CommSemiring R]
    (w : α → ℕ) (m : ℕ) (d : α →₀ ℕ) (c : R) :
    weightedHomogeneousComponent w m (monomial d c) =
      if Finsupp.weight w d = m then monomial d c else 0 := by
  classical
  ext d'
  rw [coeff_weightedHomogeneousComponent, apply_ite (fun p : MvPolynomial α R => p.coeff d')]
  by_cases hd : d = d' <;> split_ifs <;> simp_all [coeff_monomial]

private theorem matrix_linear_eq_lem_7436 {α β : Type} (ρ : α → β) (w : β → ℕ) (d : α →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain ρ d) = Finsupp.weight (w ∘ ρ) d := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index] <;> simp [add_mul]

private theorem mvpoly_poly_eq_lem_2536 {α β : Type} (ρ : α → β) (w : α → ℕ)
    (w' : β → ℕ) (hw : ∀ a, w' (ρ a) = w a) (m : ℕ) (P : MvPolynomial α ℚ) :
    rename ρ (MvPolynomial.map (algebraMap ℚ ℂ) (weightedHomogeneousComponent w m P)) =
      weightedHomogeneousComponent w' m (rename ρ (MvPolynomial.map (algebraMap ℚ ℂ) P)) := by
  have hw' : w' ∘ ρ = w := funext hw
  refine MvPolynomial.induction_on' P (fun d c => ?_) (fun p q hp hq => ?_)
  · by_cases h : Finsupp.weight w d = m
    · simp [matrix_linear_eq_lem_3630, h, matrix_linear_eq_lem_7436, hw', rename_monomial,
        map_monomial]
    · simp [matrix_linear_eq_lem_3630, h, matrix_linear_eq_lem_7436, hw', rename_monomial,
        map_monomial]
  · simp only [map_add, hp, hq]

variable {M : ℕ}

private theorem matrix_eq_lem_834 (τ : Matrix (Fin g) (Fin g) ℂ)
    (s : CoreArithmeticNs3768 g M ⊕ (Frame g M ⊕ Empty)) :
    matrixDef_196 M τ (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) s) =
      matrixMatrixDef_120 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ := by
  rcases s with c | f | e
  · rfl
  · rfl
  · exact e.elim

private theorem matrix_linear_eq_lem_7312 (s : CoreArithmeticNs3768 g M ⊕ (Frame g M ⊕ Empty)) :
    polynomialRingsDef_156 g M (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) s) =
      mvpolyPolyIdealDef_50 g M (Empty.elim : Empty → ℕ) s := by
  rcases s with c | f | e
  · rfl
  · rfl
  · exact e.elim

private theorem matrix_mem_of_mvpoly_poly_lem (h_step_hyp_20798 : IsMvpolyPolyEqZeroPred6) (hg : 1 ≤ g)
    (h2 : 2 ∣ M) (hM : 0 < M) (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ (Frame g M ⊕ Empty)) ℚ)
    (hP : P ∈ MatrixLinearNs262.mvpolyPolyIdealDef_176 M
      (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ)) (m : ℕ) :
    weightedHomogeneousComponent (mvpolyPolyIdealDef_50 g M (Empty.elim : Empty → ℕ)) m P ∈
      MatrixLinearNs262.mvpolyPolyIdealDef_176 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) := by
  have zmodDef_48 : ∀ τ (G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ (Frame g M ⊕ Empty)) ℚ),
      aeval (matrixDef_196 M τ) (rename (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim))
          (MvPolynomial.map (algebraMap ℚ ℂ) G)) =
        aeval (fun s => matrixMatrixDef_120 M
          (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ) G := by
    intro τ G
    rw [aeval_rename, aeval_map_algebraMap,
      show matrixDef_196 M τ ∘ Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) = _ from
        funext (matrix_eq_lem_834 τ)]
  have hP' := (matrix_linear_iff_of_mvpoly_poly_lem_32 _ P).1 hP
  refine (matrix_linear_iff_of_mvpoly_poly_lem_32 _ _).2 fun τ hτ => ?_
  rw [← zmodDef_48, mvpoly_poly_eq_lem_2536 _ _ _ matrix_linear_eq_lem_7312]
  exact h_step_hyp_20798 g M hg h2 hM _ (fun τ' hτ' => by rw [zmodDef_48]; exact hP' τ' hτ') m τ hτ

private theorem cont_matrix_prop_lem (h_step_hyp_61504 : IsContEqPred12)
    (s : CoreArithmeticNs3768 g M ⊕ (Frame g M ⊕ Empty)) :
    IsDiffMatrixMatrixMemPred (matrixMatrixDef_120 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s) ∧
      ContinuousOn (matrixMatrixDef_120 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s)
        (matrixAbsDef g) := by
  rcases s with c | f | e
  · exact (h_step_hyp_61504 g M).1 c
  · exact (h_step_hyp_61504 g M).2 f
  · exact e.elim

private theorem matrix_linear_prop_of_mvpoly_poly_lem_98 {f : Frame g M}
    {q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℚ)}
    (hq : ∀ τ, Siegel τ →
      (q.map (aeval (R := ℚ) (matrixDef_668 M τ)).toRingHom).eval (matrixDetMatrixDef_8 M τ f) = 0) :
    q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr (Sum.inl f))) ∈
      MatrixLinearNs262.mvpolyPolyIdealDef_176 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) := by
  refine (matrix_linear_iff_of_mvpoly_poly_lem_32 _ _).2 fun τ hτ => ?_
  have h := hq τ hτ
  rw [Polynomial.eval_map] at h
  change (aeval (fun s => matrixMatrixDef_120 M
    (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ)).toRingHom _ = 0
  rw [Polynomial.hom_eval₂]
  convert h using 2
  · ext <;> simp [matrixMatrixDef_120]
  · simp [matrixMatrixDef_120]

public theorem matrix_linear_eq_lem_13100 : IsMatrixLinearEqPred1512 := by
  intro h_step_hyp_46816 h_step_hyp_20798 hSI h_step_hyp_61504 h_step_hyp_25136 h_step_hyp_7418 g hg
  obtain ⟨M₀, h_step_hyp_8892, h_step_hyp_9702⟩ := h_step_hyp_46816 g hg
  refine ⟨M₀ * 2, by positivity, fun M hM hdvd => ?_⟩
  have h_dvd_hyp_66 : M₀ ∣ M := dvd_of_mul_right_dvd hdvd
  have h_dvd_hyp_262 : 2 ∣ M := dvd_of_mul_left_dvd hdvd
  have hF := cont_matrix_prop_lem (g := g) (M := M) h_step_hyp_61504
  have hprime := prime_prop_of_cont_matrix_lem h_step_hyp_25136 hSI hF
  refine ⟨hprime, fun P hP m => matrix_mem_of_mvpoly_poly_lem h_step_hyp_20798 (by omega) h_dvd_hyp_262 hM P hP m,
    ?_, fun s => (hF s).2.mono matrix_abs_subset_lem_2,
    fun Q hQ τ hτ => abs_ne_zero_of_mvpoly_poly_lem_26 h_step_hyp_25136 hSI hF Q hQ τ hτ,
    fun P Q hQ hint => matrix_linear_prop_of_mvpoly_poly_lem_512 h_step_hyp_7418 hF hprime P Q hQ hint⟩
  rintro (f | e)
  · obtain ⟨q, hqm, -, hq⟩ := h_step_hyp_9702 M hM h_dvd_hyp_66 f
    exact ⟨q, hqm, matrix_linear_prop_of_mvpoly_poly_lem_98 hq⟩
  · exact e.elim

end Arithmetic2.AbelianHeights
