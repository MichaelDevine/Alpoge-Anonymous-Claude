import Proofs.PolynomialRings.PolynomialRingsNs616PolynomialRingsEqPart2

noncomputable section

namespace Arithmetic2.SearchHeights.PolynomialRingsNs1872

open MvPolynomial V.SchemeSetting PolynomialRingsNs616

theorem mvpoly_poly_eq_lem_592 {ι : Type} [Countable ι] : Countable (MvPolynomial ι ℚ) :=
  Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

theorem mvpoly_poly_eq_lem_1260 {σ : Type} (g : MvPolynomial σ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ g' : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) g' = C (d : ℚ) * g := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (S := ℚ) g.coeffs
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  have : C ((b : ℤ) : ℚ) * g ∈ Set.range (map (σ := σ) (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_C_mul]
    by_cases h0 : g.coeff m = 0
    · rw [h0, mul_zero]
      exact ⟨0, map_zero _⟩
    · obtain ⟨y, hy⟩ := hb _ (coeff_mem_coeffs m h0)
      exact ⟨y, by rw [hy, Algebra.smul_def]; rfl⟩
  obtain ⟨g', hg'⟩ := this
  exact ⟨g', hg'⟩

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_124 {N : ℕ} {η x : ℕ → ℂ} (hB : Below N η x) (g : MvPolynomial (Fin N) ℚ)
    (hg : aeval (fun i : Fin N => η i) g = 0) : aeval (fun i : Fin N => x i) g = 0 := by
  obtain ⟨d, hd, g', hg'⟩ := mvpoly_poly_eq_lem_1260 g
  have e : ∀ v : Fin N → ℂ, aeval v g' = d * aeval v g := by
    intro v
    rw [← aeval_map_algebraMap (A := ℚ), hg', map_mul, aeval_C]
    simp
  have := hB g' (by rw [e, hg, mul_zero])
  rw [e] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hd)

theorem polynomial_rings_prop_lem_862 (hC : IsMvpolyPolyDerivIffPred) (T : List ℕ) (η : ℕ → ℂ) (q : SearchProcedure) (a : ℂ)
    (h : MatrixLinearNs602 q a (IsCoreArithmeticExistsPred22 T η)) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))) a := by
  set R₀ := Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))
  have hmem : ∀ l, IsCoreArithmeticExistsPred22 T η l ∈ R₀ := by
    intro l
    by_cases hl : l < T.length
    · have hp : IsCoreArithmeticExistsPred22 T η l = η (T.get ⟨l, hl⟩) := by simp [IsCoreArithmeticExistsPred22, hl]
      rw [hp]
      exact Algebra.subset_adjoin ⟨_, rfl⟩
    · have hp : IsCoreArithmeticExistsPred22 T η l = 0 := by simp [IsCoreArithmeticExistsPred22, hl]
      rw [hp]
      exact R₀.zero_mem
  let v : ℕ → R₀ := fun l => ⟨IsCoreArithmeticExistsPred22 T η l, hmem l⟩
  have hk : ∀ p : MvPolynomial ℕ ℤ, (Polynomial.aeval a).toRingHom
      (aeval (computable_eq_lem_6 Polynomial.X fun l => Polynomial.C (v l)) p) = aeval (computable_eq_lem_6 a (IsCoreArithmeticExistsPred22 T η)) p := by
    intro p
    have hf : (⇑(Polynomial.aeval a).toRingHom ∘ fun l => Polynomial.C (v l)) = IsCoreArithmeticExistsPred22 T η := by
      funext l
      simp [v]
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_934, polynomial_rings_eq_zero_lem_10, hf]
    simp
  refine ⟨aeval (computable_eq_lem_6 Polynomial.X fun l => Polynomial.C (v l)) (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) q), fun hP => ?_, ?_⟩
  · have := congrArg (fun r => (Polynomial.aeval a).toRingHom (Polynomial.derivative r)) hP
    simp only [poly_deriv_eq_of_mvpoly_lem_54, hk, map_zero] at this
    apply h.2
    rw [matrix_linear_eq_lem_226 hC, mvpoly_poly_deriv_eq_lem_174 hC]
    exact this
  · exact (hk _).trans ((matrix_linear_eq_lem_226 hC _ q).symm.trans h.1)

theorem abs_finite_lem_14 (hC : IsMvpolyPolyDerivIffPred) (q : SearchProcedure) (u : ℕ → ℂ) :
    {a | MatrixLinearNs602 q a u}.Finite := by
  let P : Polynomial ℂ := aeval (computable_eq_lem_6 Polynomial.X fun l => Polynomial.C (u l)) (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) q)
  have core_arithmetic_eq_lem_15176 : ∀ a, q.val (computable_eq_lem_6 a u) = P.eval a := fun a => by rw [matrix_linear_eq_lem_226 hC, poly_eq_of_mvpoly_lem_158]
  have hd : ∀ a, (q.tendsto_exists_lem 0).val (computable_eq_lem_6 a u) = (Polynomial.derivative P).eval a := fun a => by
    rw [matrix_linear_eq_lem_226 hC, mvpoly_poly_deriv_eq_lem_174 hC, poly_deriv_eq_of_mvpoly_lem_54, poly_eq_of_mvpoly_lem_158]
  by_cases hP : P = 0
  · refine Set.finite_empty.subset fun a ha => ?_
    apply ha.2
    rw [hd, hP]
    simp
  · exact (Polynomial.finite_setOfPred_isRoot hP).subset fun a ha => by
      simpa [Polynomial.IsRoot, core_arithmetic_eq_lem_15176] using ha.1

end Arithmetic2.SearchHeights.PolynomialRingsNs1872
