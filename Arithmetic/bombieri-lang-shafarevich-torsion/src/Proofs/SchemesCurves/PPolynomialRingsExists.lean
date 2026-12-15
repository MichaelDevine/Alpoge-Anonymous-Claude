import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.AbelianHeights.ArtinGaloisNs2700ComplexAnalytic130
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P
open CategoryTheory AlgebraicGeometry ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix Module Additive NumberField
open Arithmetic2.AbelianHeights (AbelianVariety)

theorem ArtinGaloisNs2700.polynomial_rings_exists_lem {K : Ground} {A : AbelianVariety K} (g : CoreArithmeticNs92 K) (P : CanonicalHeights.WittSubspaceNs42 A) : g • up A P = up A P := SchemesCurvesNs36.ArtinGaloisNs1088.ext (by
  show Spec.map (CommRingCat.ofHom (g.1 : Q →+* Q)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Q)) ≫ (toMul P).left =
    Spec.map (CommRingCat.ofHom (algebraMap K Q)) ≫ (toMul P).left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, SchemesCurvesNs36.schemes_curves_eq_lem_3324])

theorem schemes_curves_prop_lem_1272 (core_arithmetic_eq_lem_17394 : CanonicalHeights.IsMatrixLinearLePred100) (hk : CanonicalHeights.IsMatrixLinearExistsPred430) (matrix_linear_eq_lem_4822 : CanonicalHeights.IsFinrankInjEqZeroPred) (polynomial_rings_ne_zero_lem_28 : CanonicalHeights.MatrixStruct44) (matrix_linear_nonempty_lem_12 : CanonicalHeights.IsPolynomialRingsExistsPred100) (mvpolyPolySuppDef_10 : CanonicalHeights.IsInjExistsPred36) (norm_le_of_matrix_abs_lem_2 : CanonicalHeights.IsSumExistsPred130) (ind : CanonicalHeights.ComplexAnalyticStruct) (schemes_curves_eq_lem_254 : CanonicalHeights.IsMatrixExistsPred226) (gen : CanonicalHeights.PolynomialRingsNs1888)
    (artin_galois_exists_lem_806 : CanonicalHeights.IsArtinGaloisExistsPred554) (rat : CanonicalHeights.MvpolyPolyAnalyticStruct4) : CanonicalHeights.IsPrimeSpectrumIdealNormIdealExistsPred42 := by
  intro K _ A m c s hA t H t0 ge idealSubmoduleDef
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := matrix_linear_nonempty_lem_12 _ s.e s.W s.κ s.ε s.θ s.finrankDef_12
  have finrankDef_12 := artin_galois_exists_lem_806 K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, -, matrix_linear_eq_lem_9940, -⟩ := norm_le_of_matrix_abs_lem_2 K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, -, core_arithmetic_le_lem_3792, -⟩ := hF (ψ 4) (e1 4).1
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, -⟩ := (mvpolyPolySuppDef_10 K A m c).2.2 s.y s.emb.mvpolyPolySuppDef_10
  obtain ⟨N, MatrixLinearNs996, idealNormIdealDiscrDef_2, hN⟩ := matrix_linear_eq_lem_4822 _ T _ s.k _ _ x _ τ finrankDef_12 K (CoreArithmeticNs1034 A) (fun γ => DistribMulAction.toAddEquiv (CoreArithmeticNs1034 A) (galois_mem_lem_4 le_rfl γ)) (F (ψ 4))
    (up A '' {P | c.abelianHeightsDef_12 P ≤ t}) (17 * t) H (core_arithmetic_le_lem_3792 matrix_linear_eq_lem_9940) (mul_nonneg (by norm_num) t0) idealSubmoduleDef (by
      rintro _ ⟨P, hP, rfl⟩
      obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt (ψ 4) (e1 4).1 _ 1 core_arithmetic_le_lem_4728 (e1 4).2 P
      have hP' : c.abelianHeightsDef_12 P ≤ t := hP
      rw [Nat.cast_one] at r2
      exact ⟨fun γ => ArtinGaloisNs2700.polynomial_rings_exists_lem _ P, r1, r2.trans (by linarith)⟩)
  obtain ⟨S, s1, s2⟩ := ArtinGaloisNs2700.complexAnalyticDef_130 K N MatrixLinearNs996
  refine ⟨S, fun w hw γ hγ ⟨p, hp, e, h1, h2⟩ n P hn hP => ?_, ?_⟩
  · obtain ⟨v, v1, v2, v3⟩ := ArtinGaloisNs2700.norm_lt_of_prime_lem e
    have nd : ∀ n : ℕ, (n : 𝓞 K) ∉ w.asIdeal → ¬ p ∣ n := fun n a d => a ((h1 _).2 (by simpa using (v3 n).1 d))
    obtain ⟨σ, hσ⟩ : ∃ σ : Q ≃ₐ[K] Q, σ = AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) hγ := ⟨_, rfl⟩
    have key : ∀ P' ∈ AddSubgroup.closure {P' | ∃ (f : InjTypeclass A) (b : CoreArithmeticNs1034 A) (n' : ℕ), IsMonHom f ∧ b ∈ core_arithmetic_eq_lem_154 s.y (AddSubgroup.closure (up A '' {P | c.abelianHeightsDef_12 P ≤ t})) ∧
        ¬ p ∣ n' ∧ n' • b = 0 ∧ P' = push f b}, galois_mem_lem_4 le_rfl σ • P' = P' := fun P' h => by
      induction h using AddSubgroup.closure_induction with
      | mem _ h =>
        obtain ⟨f, b, n', f1, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, rfl⟩ := h
        have polynomial_rings_exists_lem_690 : galois_mem_lem_4 le_rfl σ • b = b := hN v v1 ((v3 N).2 (nd N (s1 w hw))) σ n' b (fun z a => by rw [v2] at a ⊢; rw [hσ]; exact h2 z a) ((v3 n').2 polynomial_rings_eq_lem_4406) polynomial_rings_eq_lem_3516
          (((polynomial_rings_ne_zero_lem_28 (CoreArithmeticNs1034 A) _ _ s.y (x ∘ F (ψ 4)) σ.toRingEquiv (DistribMulAction.toAddEquiv (CoreArithmeticNs1034 A) (galois_mem_lem_4 le_rfl σ)) (fun a => ⟨c1 a, (finrankDef_12.ext L hL).ne _⟩) c2 core_arithmetic_le_lem_2850
            (matrix_linear_eq_lem_12938 (galois_mem_lem_4 le_rfl σ))).1 _).2 mvpoly_poly_eq_lem_1986)
        rw [← (schemes_curves_eq_lem_254 K A m c s f f1).2.1, polynomial_rings_exists_lem_690]
      | zero => exact smul_zero _
      | add _ _ _ _ a b => rw [smul_add, a, b]
      | neg _ _ a => rw [smul_neg, a]
    have := key P (gen K A m c s _ ge p n hp.out (nd n hn) P hP)
    rw [hσ] at this
    exact this
  · exact ArtinGaloisNs2700.abelian_heights_le_lem_14 _ _ _ _ _ finrank_pos s.fd.2 (core_arithmetic_eq_lem_17394.1 1 5 _ _ (by decide) (lt_ack_right 5 A.dim).le) (le_trans (le_add_left (by decide)) (core_arithmetic_eq_lem_17394.2.1 5 _))
      ((core_arithmetic_eq_lem_17394.2.2.1 5 _ _ le_rfl).trans ((core_arithmetic_eq_lem_17394.2.2.2.2.1 _ (by decide) _ (ack_pos 5 A.dim)).trans (ArtinGaloisNs2700.abelian_heights_le_lem_112 A.dim))) H t _ _
      ((hk _ Unit _ 0).1.trans (idealSubmoduleDef 0 Fin.elim0)) t0 idealNormIdealDiscrDef_2 s2

end CanonicalHeights.P
