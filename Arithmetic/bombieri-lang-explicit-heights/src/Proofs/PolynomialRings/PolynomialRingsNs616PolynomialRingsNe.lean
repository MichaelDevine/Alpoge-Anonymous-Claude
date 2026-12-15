import Proofs.PolynomialRings.PolynomialRingsNs616PolynomialRingsEqPart2

noncomputable section

namespace Arithmetic2.SearchHeights.PolynomialRingsNs616

open MvPolynomial V.SchemeSetting

theorem polynomial_rings_ne_zero_lem_2 {n : ℕ} (p : MvPolynomial ℕ ℤ) (w : ℕ → ℂ) (a : ℂ)
    (u : ℕ → MvPowerSeries (Fin n) ℂ)
    (hu : ∀ l, u l - MvPowerSeries.C (w l) ∈ Ideal.span (Set.range MvPowerSeries.X))
    (h₀ : aeval (computable_eq_lem_6 a w) p = 0) (h₁ : aeval (computable_eq_lem_6 a w) (pderiv 0 p) ≠ 0) :
    ∃ b : MvPowerSeries (Fin n) ℂ, aeval (computable_eq_lem_6 b u) p = 0 ∧ MvPowerSeries.constantCoeff b = a := by
  set I : Ideal (MvPowerSeries (Fin n) ℂ) := Ideal.span (Set.range MvPowerSeries.X)
  have hI : ∀ c ∈ I, MvPowerSeries.constantCoeff c = 0 := by
    intro c hc
    refine (Ideal.span_le (I := RingHom.ker MvPowerSeries.constantCoeff)).2 ?_ hc
    rintro _ ⟨l, rfl⟩
    simp
  have hw : ∀ l, MvPowerSeries.constantCoeff (u l) = w l := by
    intro l
    have := hI _ (hu l)
    rwa [map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at this
  have hc : (⇑MvPowerSeries.constantCoeff ∘ computable_eq_lem_6 (MvPowerSeries.C a) u) = computable_eq_lem_6 a w := by
    funext l
    cases l with
    | zero => simp
    | succ l => exact hw l
  have hm : (⇑(Ideal.Quotient.mk I) ∘ computable_eq_lem_6 (MvPowerSeries.C a) u) =
      ⇑((Ideal.Quotient.mk I).comp MvPowerSeries.C) ∘ computable_eq_lem_6 a w := by
    funext l
    cases l with
    | zero => rfl
    | succ l => exact Ideal.Quotient.eq.2 (hu l)
  have h₁' : (aeval (computable_eq_lem_6 Polynomial.X fun l => Polynomial.C (u l)) p).eval (MvPowerSeries.C a) ∈
      I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, poly_eq_of_mvpoly_lem_158, polynomial_rings_eq_of_mvpoly_poly_lem_934, hm,
      ← polynomial_rings_eq_of_mvpoly_poly_lem_934 ((Ideal.Quotient.mk I).comp MvPowerSeries.C), h₀, map_zero]
  have h₂' : IsUnit (Ideal.Quotient.mk I ((Polynomial.derivative
      (aeval (computable_eq_lem_6 Polynomial.X fun l => Polynomial.C (u l)) p)).eval (MvPowerSeries.C a))) := by
    refine IsUnit.map _ ?_
    rw [poly_deriv_eq_of_mvpoly_lem_54, poly_eq_of_mvpoly_lem_158, MvPowerSeries.isUnit_iff_constantCoeff,
      polynomial_rings_eq_of_mvpoly_poly_lem_934, hc]
    exact isUnit_iff_ne_zero.2 h₁
  obtain ⟨b, hb, hb'⟩ := matrix_linear_mem_of_ideal_deriv_lem I _ _ h₁' h₂'
  refine ⟨b, ?_, ?_⟩
  · rw [← poly_eq_of_mvpoly_lem_158]
    exact hb
  · have := hI _ hb'
    rwa [map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at this

theorem _root_.Arithmetic2.SearchHeights.polynomial_rings_eq_lem_7192 : PolynomialRingsNs616 := by
  intro hC N T Q x hT h_le_hyp_10528 hR
  classical
  have : IsDomain (MvPowerSeries (Fin T.length) ℂ) := NoZeroDivisors.to_isDomain _
  let t : Fin T.length → MvPowerSeries (Fin T.length) ℂ :=
    fun l => MvPowerSeries.C (x (T.get l)) + MvPowerSeries.X l
  let u : ℕ → MvPowerSeries (Fin T.length) ℂ := fun l => if h : l < T.length then t ⟨l, h⟩ else 0
  have hu : ∀ l, u l - MvPowerSeries.C (IsCoreArithmeticExistsPred22 T x l) ∈ Ideal.span (Set.range MvPowerSeries.X) := by
    intro l
    by_cases h : l < T.length
    · have hp : IsCoreArithmeticExistsPred22 T x l = x (T.get ⟨l, h⟩) := by simp [IsCoreArithmeticExistsPred22, h]
      simp only [u, h, ↓reduceDIte, hp, t, add_sub_cancel_left]
      exact Ideal.subset_span ⟨_, rfl⟩
    · have hp : IsCoreArithmeticExistsPred22 T x l = 0 := by simp [IsCoreArithmeticExistsPred22, h]
      simp [u, h, hp]
  have hcu : (⇑MvPowerSeries.constantCoeff ∘ u) = IsCoreArithmeticExistsPred22 T x := by
    funext l
    by_cases h : l < T.length
    · simp [u, h, t, IsCoreArithmeticExistsPred22]
    · simp [u, h, IsCoreArithmeticExistsPred22]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, i < N → i ∉ T → ∃ b : MvPowerSeries (Fin T.length) ℂ,
      aeval (computable_eq_lem_6 b u) (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (Q.getD i [])) = 0 ∧ MvPowerSeries.constantCoeff b = x i := by
    intro i hi h_mem_hyp_4128
    obtain ⟨h₀, h₁⟩ := (hR i hi).resolve_left h_mem_hyp_4128
    rw [matrix_linear_eq_lem_226 hC] at h₀
    rw [matrix_linear_eq_lem_226 hC, mvpoly_poly_deriv_eq_lem_174 hC] at h₁
    exact polynomial_rings_ne_zero_lem_2 _ _ _ u hu h₀ h₁
  choose! φ hφ hφ' using witt_subspace_prop_of_mvpoly_poly_lem_138
  let Φ : ℕ → MvPowerSeries (Fin T.length) ℂ := fun i =>
    if h : i ∈ T then t ⟨T.idxOf i, List.idxOf_lt_length_iff.2 h⟩ else φ i
  have h_mem_hyp_2332 : ∀ l : Fin T.length, Φ (T.get l) = t l := by
    intro l
    simp only [Φ, List.get_mem, ↓reduceDIte]
    exact congrArg t (Fin.ext (List.get_idxOf hT l))
  have h_mem_hyp_3572 : IsCoreArithmeticExistsPred22 T Φ = u := by
    funext l
    by_cases h : l < T.length
    · rw [show u l = t ⟨l, h⟩ by simp [u, h], ← h_mem_hyp_2332]
      simp [IsCoreArithmeticExistsPred22, h]
    · simp [IsCoreArithmeticExistsPred22, u, h]
  have hconst : ∀ i < N, MvPowerSeries.constantCoeff (Φ i) = x i := by
    intro i hi
    by_cases h_mem_hyp_4128 : i ∈ T
    · simp only [Φ, h_mem_hyp_4128, ↓reduceDIte, t, map_add, MvPowerSeries.constantCoeff_C,
        MvPowerSeries.constantCoeff_X, add_zero]
      exact congrArg x (List.idxOf_get _)
    · simp only [Φ, h_mem_hyp_4128, ↓reduceDIte]
      exact hφ' i hi h_mem_hyp_4128
  have := RingHom.ker_isPrime
    (aeval Φ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPowerSeries (Fin T.length) ℂ).toRingHom
  obtain ⟨z, hz⟩ := lin_indep_matrix_eq_lem_10 (RingHom.ker
    (aeval Φ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPowerSeries (Fin T.length) ℂ).toRingHom)
  have hz' : ∀ f : MvPolynomial ℕ ℤ, aeval z f = 0 ↔ aeval Φ f = 0 := by
    intro f
    rw [← MvPolynomial.aeval_map_algebraMap (A := ℚ) z f, hz, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_map_algebraMap]
  refine ⟨z, ?_, ?_, ?_⟩
  ·
    rw [ArtinGaloisNs1996, algebraicIndependent_iff]
    intro g hg
    have h : aeval Φ (rename T.get g) = 0 := by
      have := (hz (rename T.get g)).1 (by rw [aeval_rename]; exact hg)
      simpa using this
    rw [aeval_rename] at h
    have hΦ : Φ ∘ T.get = t := funext h_mem_hyp_2332
    rw [hΦ] at h
    exact (algebraicIndependent_iff.1 (polynomial_rings_eq_lem_1418 fun l => x (T.get l))) g h
  ·
    intro i hi
    by_cases h_mem_hyp_4128 : i ∈ T
    · exact Or.inl h_mem_hyp_4128
    have h_inj_hyp_114 : Φ i = φ i := by simp [Φ, h_mem_hyp_4128]
    refine Or.inr ⟨?_, ?_⟩
    · rw [matrix_linear_eq_lem_226 hC, polynomial_rings_eq_of_mvpoly_poly_lem_1054, hz', ← polynomial_rings_eq_of_mvpoly_poly_lem_1054, h_mem_hyp_3572, h_inj_hyp_114]
      exact hφ i hi h_mem_hyp_4128
    · rw [matrix_linear_eq_lem_226 hC, polynomial_rings_eq_of_mvpoly_poly_lem_1054, Ne, hz', ← polynomial_rings_eq_of_mvpoly_poly_lem_1054, h_mem_hyp_3572, mvpoly_poly_deriv_eq_lem_174 hC]
      intro h0
      have := congrArg MvPowerSeries.constantCoeff h0
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_934, map_zero, polynomial_rings_eq_zero_lem_10, hconst i hi, hcu] at this
      have h₂ := ((hR i hi).resolve_left h_mem_hyp_4128).2
      rw [matrix_linear_eq_lem_226 hC, mvpoly_poly_deriv_eq_lem_174 hC] at h₂
      exact h₂ this
  ·
    intro f hf
    have h : aeval Φ (rename (Fin.val : Fin N → ℕ) f) = 0 := by
      rw [← hz', aeval_rename]
      exact hf
    have := congrArg MvPowerSeries.constantCoeff h
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_934, map_zero, aeval_rename] at this
    have h_eq_hyp_9734 : ((⇑MvPowerSeries.constantCoeff ∘ Φ) ∘ Fin.val) = fun i : Fin N => x i :=
      funext fun i => hconst i i.2
    rwa [h_eq_hyp_9734] at this

end Arithmetic2.SearchHeights.PolynomialRingsNs616
