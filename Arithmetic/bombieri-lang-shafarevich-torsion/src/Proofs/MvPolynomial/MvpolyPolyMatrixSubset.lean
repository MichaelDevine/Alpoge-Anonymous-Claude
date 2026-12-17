module
public import Proofs.MvPolynomial.MvpolyPolyMatrix89

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial Filter Topology MvpolyPolyNs6

private theorem matrix_complex_subset_lem {g : ℕ} :
    {τ : Matrix (Fin g) (Fin g) ℂ | AuxNs1421 τ} ⊆ matrixComplexDef_18 g := by
  intro τ hτ
  have hT : τᵀ = τ := hτ.1
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hT, Matrix.map_add _ Complex.add_im]
  exact hτ.2.add hτ.2

private theorem matrix_complex_lem_36 (g : ℕ) :
    AuxNs1421 (Matrix.diagonal fun _ : Fin g => Complex.I) := by
  refine ⟨Matrix.isSymm_diagonal _, ?_⟩
  rw [Matrix.diagonal_map (by simp)]
  convert (Matrix.PosDef.one : (1 : Matrix (Fin g) (Fin g) ℝ).PosDef) using 1
  simp [Matrix.diagonal_one]

variable {g : ℕ} {σ : Type}

private theorem matrix_complex_of_mvpoly_lem_3 (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (P : MvPolynomial σ ℚ) (τ : {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ}) :
    aeval (R := ℚ) (fun s (τ' : {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ}) => F s τ'.1) P τ =
      aeval (fun s => F s τ.1) P := by
  change (Pi.evalAlgHom ℚ (fun _ => ℂ) τ) (aeval _ P) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem aeval_iff_of_mvpoly_matrix_lem_2 (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (P : MvPolynomial σ ℚ) :
    P ∈ mvpolyMatrixIdealDef_4 F ↔ ∀ τ, AuxNs1421 τ → aeval (fun s => F s τ) P = 0 := by
  unfold mvpolyMatrixIdealDef_4
  rw [RingHom.mem_ker]
  constructor
  · intro h τ hτ
    have := congrFun h ⟨τ, hτ⟩
    rwa [matrix_complex_of_mvpoly_lem_3] at this
  · intro h
    funext τ
    rw [matrix_complex_of_mvpoly_lem_3]
    exact h τ.1 τ.2

private theorem continuous_aeval_of_mvpoly_lem_4 (h_step_22247 : mvpolyMatrixComplexDef_56)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, matrixComplexDerivDef_11 (F s) ∧ ContinuousOn (F s) (matrixComplexDef_18 g))
    (P : MvPolynomial σ ℚ) :
    matrixComplexDerivDef_11 (fun τ => aeval (fun s => F s τ) P) ∧
      ContinuousOn (fun τ => aeval (fun s => F s τ) P) (matrixComplexDef_18 g) := by
  simpa only [aeval_map_algebraMap] using h_step_22247 g σ F hF (MvPolynomial.map (algebraMap ℚ ℂ) P)

private theorem mem_of_mvpoly_matrix_lem (h_step_22247 : mvpolyMatrixComplexDef_56)
    (hSI : matrixComplexEventuallyDef) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, matrixComplexDerivDef_11 (F s) ∧ ContinuousOn (F s) (matrixComplexDef_18 g))
    (P : MvPolynomial σ ℚ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_step_13602 : AuxNs1421 τ₀)
    (h : ∀ᶠ τ in 𝓝[{τ | AuxNs1421 τ}] τ₀, aeval (fun s => F s τ) P = 0) :
    P ∈ mvpolyMatrixIdealDef_4 F :=
  (aeval_iff_of_mvpoly_matrix_lem_2 F P).2 (hSI g _ (continuous_aeval_of_mvpoly_lem_4 h_step_22247 hF P).1 τ₀ h_step_13602 h)

private theorem aeval_ne_zero_of_mvpoly_matrix_lem (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    {P : MvPolynomial σ ℚ} (hP : P ∉ mvpolyMatrixIdealDef_4 F) :
    ∃ τ, AuxNs1421 τ ∧ aeval (fun s => F s τ) P ≠ 0 := by
  by_contra h
  push Not at h
  exact hP ((aeval_iff_of_mvpoly_matrix_lem_2 F P).2 h)

private theorem ne_zero_of_complex_lem_17 (h_step_22247 : mvpolyMatrixComplexDef_56)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, matrixComplexDerivDef_11 (F s) ∧ ContinuousOn (F s) (matrixComplexDef_18 g))
    (P : MvPolynomial σ ℚ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_step_13602 : AuxNs1421 τ₀)
    (h : aeval (fun s => F s τ₀) P ≠ 0) :
    ∀ᶠ τ in 𝓝[{τ | AuxNs1421 τ}] τ₀, aeval (fun s => F s τ) P ≠ 0 :=
  Filter.Tendsto.eventually_ne
    (((continuous_aeval_of_mvpoly_lem_4 h_step_22247 hF P).2.mono matrix_complex_subset_lem) τ₀ h_step_13602) h

private theorem of_matrix_complex_lem_53 (h_step_22247 : mvpolyMatrixComplexDef_56)
    (hSI : matrixComplexEventuallyDef) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, matrixComplexDerivDef_11 (F s) ∧ ContinuousOn (F s) (matrixComplexDef_18 g)) :
    (mvpolyMatrixIdealDef_4 F).IsPrime := by
  refine ⟨?_, fun {P Q} hPQ => ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial σ ℚ) ∈ mvpolyMatrixIdealDef_4 F := htop ▸ Submodule.mem_top
    have := (aeval_iff_of_mvpoly_matrix_lem_2 F 1).1 h1 _ (matrix_complex_lem_36 g)
    simp at this
  · by_contra hcon
    push Not at hcon
    obtain ⟨hP, hQ⟩ := hcon
    obtain ⟨τ₀, h_step_13602, h_step_38679⟩ := aeval_ne_zero_of_mvpoly_matrix_lem F hQ
    refine hP (mem_of_mvpoly_matrix_lem h_step_22247 hSI hF P h_step_13602 ?_)
    filter_upwards [ne_zero_of_complex_lem_17 h_step_22247 hF Q h_step_13602 h_step_38679, self_mem_nhdsWithin] with τ hτ h_step_24743
    have := (aeval_iff_of_mvpoly_matrix_lem_2 F (P * Q)).1 hPQ τ h_step_24743
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hτ

private theorem aeval_ne_zero_of_mvpoly_matrix_lem_2 (h_step_22247 : mvpolyMatrixComplexDef_56)
    (hSI : matrixComplexEventuallyDef) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, matrixComplexDerivDef_11 (F s) ∧ ContinuousOn (F s) (matrixComplexDef_18 g))
    (Q : MvPolynomial σ ℚ) (hQ : Q ∉ mvpolyMatrixIdealDef_4 F) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : AuxNs1421 τ) :
    τ ∈ closure {τ' | AuxNs1421 τ' ∧ aeval (fun s => F s τ') Q ≠ 0} := by
  by_contra aux_sym_446
  rw [mem_closure_iff_nhds] at aux_sym_446
  push Not at aux_sym_446
  obtain ⟨t, ht, hempty⟩ := aux_sym_446
  refine hQ (mem_of_mvpoly_matrix_lem h_step_22247 hSI hF Q hτ ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht, self_mem_nhdsWithin] with τ' h1 h2
  by_contra h3
  have : τ' ∈ t ∩ {τ' | AuxNs1421 τ' ∧ aeval (fun s => F s τ') Q ≠ 0} := ⟨h1, h2, h3⟩
  rw [hempty] at this
  exact this

private theorem matrix_complex_eq_of_mvpoly_lem_7 [Finite σ] (h_step_6509 : mvpolyPolyMatrixDef_6)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, matrixComplexDerivDef_11 (F s) ∧ ContinuousOn (F s) (matrixComplexDef_18 g))
    (hprime : (mvpolyMatrixIdealDef_4 F).IsPrime) (P Q : MvPolynomial σ ℚ)
    (hQ : Q ∉ mvpolyMatrixIdealDef_4 F)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ mvpolyMatrixIdealDef_4 F)
      (algebraMap (MvPolynomial σ ℚ ⧸ mvpolyMatrixIdealDef_4 F)
          (FractionRing (MvPolynomial σ ℚ ⧸ mvpolyMatrixIdealDef_4 F))
          (Ideal.Quotient.mk _ P) /
        algebraMap (MvPolynomial σ ℚ ⧸ mvpolyMatrixIdealDef_4 F)
          (FractionRing (MvPolynomial σ ℚ ⧸ mvpolyMatrixIdealDef_4 F))
          (Ideal.Quotient.mk _ Q))) :
    ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | AuxNs1421 τ} ∧ ∀ τ, AuxNs1421 τ →
      aeval (fun s => F s τ) Q * v τ = aeval (fun s => F s τ) P := by
  have := hprime
  set I := mvpolyMatrixIdealDef_4 F
  set K := FractionRing (MvPolynomial σ ℚ ⧸ I)
  set φ : MvPolynomial σ ℚ →+* K :=
    (algebraMap (MvPolynomial σ ℚ ⧸ I) K).comp (Ideal.Quotient.mk I) with hφ
  obtain ⟨p, aux_sym_6094, hp⟩ := hint
  obtain ⟨p₀, hp₀⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective p
  obtain ⟨aux_sym_1102, aux_sym_5060, -, h_step_16576⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic (Polynomial.mem_lifts p |>.2 ⟨p₀, hp₀⟩) aux_sym_6094
  have hpL : aux_sym_1102.eval₂ φ (φ P / φ Q) = 0 := by
    rw [← aux_sym_5060, Polynomial.eval₂_map] at hp
    exact hp
  have aux_sym_5181 : ∀ R, φ R = 0 → R ∈ I := fun R hR => by
    rw [hφ, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff] at hR
    exact Ideal.Quotient.eq_zero_iff_mem.1 hR
  have h_step_21179 : φ Q ≠ 0 := fun h => hQ (aux_sym_5181 Q h)
  have hrel : (aux_sym_1102.scaleRoots Q).eval P ∈ I := by
    apply aux_sym_5181
    rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (φ P) h_step_21179, Polynomial.scaleRoots_eval₂_mul,
      hpL, mul_zero]
  have aux_sym_5102 : ∀ τ, AuxNs1421 τ → aeval (fun s => F s τ) Q ≠ 0 →
      aux_sym_1102.eval₂ (aeval (fun s => F s τ)).toRingHom
        (aeval (fun s => F s τ) P / aeval (fun s => F s τ) Q) = 0 := by
    intro τ hτ h_step_9247
    set ψ : MvPolynomial σ ℚ →+* ℂ := (aeval (fun s => F s τ)).toRingHom with hψ
    have h0 : ψ ((aux_sym_1102.scaleRoots Q).eval P) = 0 := (aeval_iff_of_mvpoly_matrix_lem_2 F _).1 hrel τ hτ
    have h_step_31180 : ψ Q ≠ 0 := h_step_9247
    rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (ψ P) h_step_31180,
      Polynomial.scaleRoots_eval₂_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ h_step_31180)
  obtain ⟨τ₀, h_step_13602, h_step_38679⟩ := aeval_ne_zero_of_mvpoly_matrix_lem F hQ
  obtain ⟨v, aux_sym_6589, h_step_41411⟩ := h_step_6509 g σ F hF (MvPolynomial.map (algebraMap ℚ ℂ) P)
    (MvPolynomial.map (algebraMap ℚ ℂ) Q) (aux_sym_1102.map (MvPolynomial.map (algebraMap ℚ ℂ)))
    (h_step_16576.map _) ⟨τ₀, h_step_13602, by rwa [aeval_map_algebraMap]⟩ (fun τ hτ h_step_9247 => by
      rw [aeval_map_algebraMap] at h_step_9247
      rw [Polynomial.map_map, Polynomial.eval_map, aeval_map_algebraMap, aeval_map_algebraMap]
      convert aux_sym_5102 τ hτ h_step_9247 using 2
      ext <;> simp)
  refine ⟨v, aux_sym_6589, fun τ hτ => ?_⟩
  simpa only [aeval_map_algebraMap] using h_step_41411 τ hτ

private theorem finsupp_eq_lem_43 {α R : Type} [CommSemiring R]
    (w : α → ℕ) (m : ℕ) (d : α →₀ ℕ) (c : R) :
    weightedHomogeneousComponent w m (monomial d c) =
      if Finsupp.weight w d = m then monomial d c else 0 := by
  classical
  ext d'
  rw [coeff_weightedHomogeneousComponent, apply_ite (fun p : MvPolynomial α R => p.coeff d')]
  by_cases hd : d = d' <;> split_ifs <;> simp_all [coeff_monomial]

private theorem aux_eq_lem_8657 {α β : Type} (ρ : α → β) (w : β → ℕ) (d : α →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain ρ d) = Finsupp.weight (w ∘ ρ) d := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index] <;> simp [add_mul]

private theorem mvpoly_alg_hom_lem_38 {α β : Type} (ρ : α → β) (w : α → ℕ)
    (w' : β → ℕ) (hw : ∀ a, w' (ρ a) = w a) (m : ℕ) (P : MvPolynomial α ℚ) :
    rename ρ (MvPolynomial.map (algebraMap ℚ ℂ) (weightedHomogeneousComponent w m P)) =
      weightedHomogeneousComponent w' m (rename ρ (MvPolynomial.map (algebraMap ℚ ℂ) P)) := by
  have hw' : w' ∘ ρ = w := funext hw
  refine MvPolynomial.induction_on' P (fun d c => ?_) (fun p q hp hq => ?_)
  · by_cases h : Finsupp.weight w d = m
    · simp [finsupp_eq_lem_43, h, aux_eq_lem_8657, hw', rename_monomial,
        map_monomial]
    · simp [finsupp_eq_lem_43, h, aux_eq_lem_8657, hw', rename_monomial,
        map_monomial]
  · simp only [map_add, hp, hq]

variable {M : ℕ}

private theorem matrix_complex_lem_8 (τ : Matrix (Fin g) (Fin g) ℂ)
    (s : aux_sym_10374 g M ⊕ (Frame g M ⊕ Empty)) :
    aux_sym_2204 M τ (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) s) =
      matrixComplexDef_69 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ := by
  rcases s with c | f | e
  · rfl
  · rfl
  · exact e.elim

private theorem aux_lem_17162 (s : aux_sym_10374 g M ⊕ (Frame g M ⊕ Empty)) :
    auxDef_1708 g M (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) s) =
      auxDef_3269 g M (Empty.elim : Empty → ℕ) s := by
  rcases s with c | f | e
  · rfl
  · rfl
  · exact e.elim

private theorem matrix_complex_mem_of_mvpoly_lem (h_step_18403 : mvpolyComplexAevalDef) (hg : 1 ≤ g)
    (h2 : 2 ∣ M) (hM : 0 < M) (P : MvPolynomial (aux_sym_10374 g M ⊕ (Frame g M ⊕ Empty)) ℚ)
    (hP : P ∈ MvpolyPolyNs6.mvpolyMatrixIdealDef_10 M
      (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ)) (m : ℕ) :
    weightedHomogeneousComponent (auxDef_3269 g M (Empty.elim : Empty → ℕ)) m P ∈
      MvpolyPolyNs6.mvpolyMatrixIdealDef_10 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) := by
  have aux_sym_1515 : ∀ τ (G : MvPolynomial (aux_sym_10374 g M ⊕ (Frame g M ⊕ Empty)) ℚ),
      aeval (aux_sym_2204 M τ) (rename (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim))
          (MvPolynomial.map (algebraMap ℚ ℂ) G)) =
        aeval (fun s => matrixComplexDef_69 M
          (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ) G := by
    intro τ G
    rw [aeval_rename, aeval_map_algebraMap,
      show aux_sym_2204 M τ ∘ Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) = _ from
        funext (matrix_complex_lem_8 τ)]
  have hP' := (aeval_iff_of_mvpoly_matrix_lem_2 _ P).1 hP
  refine (aeval_iff_of_mvpoly_matrix_lem_2 _ _).2 fun τ hτ => ?_
  rw [← aux_sym_1515, mvpoly_alg_hom_lem_38 _ _ _ aux_lem_17162]
  exact h_step_18403 g M hg h2 hM _ (fun τ' hτ' => by rw [aux_sym_1515]; exact hP' τ' hτ') m τ hτ

private theorem matrix_complex_lem_13 (h_step_54421 : continuousDef_22)
    (s : aux_sym_10374 g M ⊕ (Frame g M ⊕ Empty)) :
    matrixComplexDerivDef_11 (matrixComplexDef_69 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s) ∧
      ContinuousOn (matrixComplexDef_69 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s)
        (matrixComplexDef_18 g) := by
  rcases s with c | f | e
  · exact (h_step_54421 g M).1 c
  · exact (h_step_54421 g M).2 f
  · exact e.elim

private theorem matrix_complex_mem_of_mvpoly_lem_3 {f : Frame g M}
    {q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℚ)}
    (hq : ∀ τ, AuxNs1421 τ →
      (q.map (aeval (R := ℚ) (matrixComplexDef_138 M τ)).toRingHom).eval (auxDef_8630 M τ f) = 0) :
    q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr (Sum.inl f))) ∈
      MvpolyPolyNs6.mvpolyMatrixIdealDef_10 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) := by
  refine (aeval_iff_of_mvpoly_matrix_lem_2 _ _).2 fun τ hτ => ?_
  have h := hq τ hτ
  rw [Polynomial.eval_map] at h
  change (aeval (fun s => matrixComplexDef_69 M
    (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ)).toRingHom _ = 0
  rw [Polynomial.hom_eval₂]
  convert h using 2
  · ext <;> simp [matrixComplexDef_69]
  · simp [matrixComplexDef_69]

public theorem aux_lem_31117 : auxDef_10687 := by
  intro h_step_41361 h_step_18403 hSI h_step_54421 h_step_22247 h_step_6509 g hg
  obtain ⟨M₀, h_step_7816, h_step_8535⟩ := h_step_41361 g hg
  refine ⟨M₀ * 2, by positivity, fun M hM hdvd => ?_⟩
  have h_step_14117 : M₀ ∣ M := dvd_of_mul_right_dvd hdvd
  have h_step_55673 : 2 ∣ M := dvd_of_mul_left_dvd hdvd
  have hF := matrix_complex_lem_13 (g := g) (M := M) h_step_54421
  have hprime := of_matrix_complex_lem_53 h_step_22247 hSI hF
  refine ⟨hprime, fun P hP m => matrix_complex_mem_of_mvpoly_lem h_step_18403 (by omega) h_step_55673 hM P hP m,
    ?_, fun s => (hF s).2.mono matrix_complex_subset_lem,
    fun Q hQ τ hτ => aeval_ne_zero_of_mvpoly_matrix_lem_2 h_step_22247 hSI hF Q hQ τ hτ,
    fun P Q hQ hint => matrix_complex_eq_of_mvpoly_lem_7 h_step_6509 hF hprime P Q hQ hint⟩
  rintro (f | e)
  · obtain ⟨q, hqm, -, hq⟩ := h_step_8535 M hM h_step_14117 f
    exact ⟨q, hqm, matrix_complex_mem_of_mvpoly_lem_3 hq⟩
  · exact e.elim

end aux_sym_5167.aux_sym_6953
