import Proofs.CoreArithmetic.CoreArithmeticNs3638CoreArithmeticStruct238
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixIff8
import Proofs.PolynomialRings.KMvpolyPolyNe
import Proofs.ComplexAnalytic.PolynomialRingsNs410AbelianHeightsNs112

namespace CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs3638

open CoreArithmeticNs1168.K PolynomialRingsNs410 SchemesCurvesGaloisNs4

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {m g k : ℕ} {c : WittSubspaceNs1084 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))}

theorem polynomial_rings_exists_of_mvpoly_poly_lem_38 (Z : AbelianHeightsBoundsNs2 c u k)
    (period : ∀ l, Z.cover l = 0 → ∀ a, coreArithmeticDef_2378 Z (a + l) = ex (256 * sym a l) • coreArithmeticDef_2378 Z a)
    (artin_galois_prop_lem_1672 : ∀ i, ComplexAnalyticNs154 Z.Ω 256 fun a => coreArithmeticDef_2378 Z a i) (ne : ∀ a, (fun p => coreArithmeticDef_2378 Z a (.inl p)) ≠ 0)
    {v : CoreArithmeticStruct238 g m → ℂ} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (h : ∀ P : MvPolynomial (CoreArithmeticStruct238 g m) ℂ, (∀ a (c : ℂ), MvPolynomial.eval (c • coreArithmeticDef_2378 Z a) P = 0) →
      MvPolynomial.eval v P = 0) :
    ∃ (a : V (Fin g)) (c : ℂ), v = c • coreArithmeticDef_2378 Z a := by
  classical
  obtain ⟨R, hR⟩ := Z.absDef_314.polynomial_rings_prop_lem_1754
  choose f hf e using artin_galois_prop_lem_1672
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin g → ℂ) → CoreArithmeticStruct238 g m → ℂ, ∀ z i, ψ z i = f i z := ⟨_, fun _ _ => rfl⟩
  have h_eq_hyp_6418 : Differentiable ℂ ψ := differentiable_pi.2 fun i => by
    simpa only [hψ] using hf i
  have value (a : V (Fin g)) :
      coreArithmeticDef_2378 Z a = ex (((256 : ℝ) : ℂ) * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Z.Ω a)) • ψ (R a) := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hψ, hR]
    exact e i a
  have theta (z : Fin g → ℂ) (b : MatrixLinearNs1568 (Fin g) 4) : ψ z (.inr b) = abelianHeightsDef_556 4 Z.Ω ((4 : ℂ) • z) b := by
    obtain ⟨a, rfl⟩ := R.surjective z
    have h2 : suppCoeffDef 4 Z.Ω (4 • a) =
        ex (((256 : ℝ) : ℂ) * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Z.Ω a)) • abelianHeightsDef_556 4 Z.Ω ((4 : ℂ) • convex_measure_exists_lem_240 Z.Ω a) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, Z.absDef_314.complex_analytic_eq_lem_190, Prod.smul_fst, matrix_linear_eq_lem_558, matrix_linear_eq_lem_5394]
      congr 2
      · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
        push_cast
        ring
    have h1 := congrFun (value a) (.inr b)
    rw [Pi.smul_apply, smul_eq_mul, coreArithmeticDef_2378, Sum.elim_inr, h2, Pi.smul_apply, smul_eq_mul] at h1
    rw [← hR] at h1
    exact (mul_left_cancel₀ (matrix_linear_ne_zero_lem_362 _) h1).symm
  have ne' (z : Fin g → ℂ) : ψ z ≠ 0 := by
    obtain ⟨a, rfl⟩ := R.surjective z
    intro h0
    refine ne a (funext fun p => ?_)
    have h1 := congrFun (value a) (.inl p)
    rw [h0, smul_zero] at h1
    exact h1
  obtain ⟨B, hB, cover⟩ := PolynomialRingsNs410.compact_norm_exists_lem_6 (n := Fin g)
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Z.ne_zero
  have compact : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ z ∈ Set.univ, ∃ w ∈ C, ∃ c : ℂ, ψ z = c • ψ w := by
    refine ⟨(fun x => R ((k : ℝ) • x)) '' B, hB.image (R.continuous.comp (continuous_const_smul _)),
      Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨a, rfl⟩ := R.surjective z
    obtain ⟨x, hx, l, hl⟩ := cover ((k : ℝ)⁻¹ • a)
    have ha : (k : ℝ) • x + k • polynomial_rings_ne_zero_of_matrix_abs_lem l = a := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← smul_add, ← hl, smul_inv_smul₀ k₀]
    have p := period (k • polynomial_rings_ne_zero_of_matrix_abs_lem l) (Z.exponent l) ((k : ℝ) • x)
    rw [ha, value, value, smul_smul, ← eq_inv_smul_iff₀ (matrix_linear_ne_zero_lem_362 _), smul_smul] at p
    exact ⟨_, ⟨x, hx, rfl⟩, _, p⟩
  have E := core_arithmetic_eq_lem_1250 Z.absDef_314 (by decide : Even 4) four_ne_zero
  let π : (CoreArithmeticStruct238 g m → ℂ) →L[ℂ] (MatrixLinearNs1568 (Fin g) 4 → ℂ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (.inr b)
  have comp : (fun z => π (ψ z)) = fun z => abelianHeightsDef_556 4 Z.Ω ((4 : ℂ) • z) :=
    funext fun z => funext fun b => theta z b
  have core_arithmetic_eq_lem_19028 (z : Fin g → ℂ) (_ : z ∈ Set.univ) (t : Fin g → ℂ) (c : ℂ) (ht : fderiv ℂ ψ z t = c • ψ z) : t = 0 := by
    have d1 : HasFDerivAt (fun z => abelianHeightsDef_556 4 Z.Ω ((4 : ℂ) • z))
        ((fderiv ℂ (abelianHeightsDef_556 4 Z.Ω) ((4 : ℂ) • z)).comp ((4 : ℂ) • ContinuousLinearMap.id ℂ (Fin g → ℂ))) z :=
      (E.differentiable _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul (4 : ℂ))
    have d2 : HasFDerivAt (fun z => π (ψ z)) (π.comp (fderiv ℂ ψ z)) z :=
      π.hasFDerivAt.comp z (h_eq_hyp_6418 z).hasFDerivAt
    rw [comp] at d2
    have d3 := DFunLike.congr_fun (d1.unique d2) t
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, ht, map_smul] at d3
    have h4 := E.deriv_eq_zero_fld ((4 : ℂ) • z) ((4 : ℂ) • t) c (by
      rw [map_smul, d3]
      exact congrArg (c • ·) (congrFun comp z))
    exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
  have cone : Cone Set.univ ψ := ⟨isOpen_univ, isPreconnected_univ,
    analytic_prop_of_diff_on_diff_lem_2 isOpen_univ h_eq_hyp_6418.differentiableOn, fun z _ => ne' z, compact, core_arithmetic_eq_lem_19028⟩
  obtain ⟨z, -, c, hc⟩ := cone.complex_analytic_iff_of_mvpoly_poly_lem_6 core_arithmetic_eq_lem_15176 fun P hP => h P fun a c => by
    rw [value, smul_smul]
    exact hP _ trivial _
  obtain ⟨a, rfl⟩ := R.surjective z
  refine ⟨a, c * (ex (((256 : ℝ) : ℂ) * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Z.Ω a)))⁻¹, ?_⟩
  rw [hc, value, smul_smul, mul_assoc, inv_mul_cancel₀ (matrix_linear_ne_zero_lem_362 _), mul_one]

end CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs3638
