import Proofs.PolynomialRings.SMatrixEq2784

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.S
open Matrix Complex Filter Topology MvPolynomial
open CombinatoricsGraphNs1064 (IsAbsPropPred2)
open CombinatoricsGraphNs1064.P (E CoreArithmeticNs3660 core_arithmetic_mem_lem_278 artin_galois_eq_lem_7100 core_arithmetic_mem_lem_812 polynomial_rings_mem_lem_578 mvpoly_poly_coeff_le_lem_62)
variable {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) {x y : IsPolynomialRingsEqPred490 D.n ℝ} {f : IsMatrixDetPrimeExistsPred2 D} {k m r : ℕ} {S : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {s : ℂ}

theorem polynomial_rings_eq_lem_6128 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (it : IsDiffAnalyticSubmoduleNeZeroPred) (val_le_lem_110 : IsLogHeightSeparableExistsPred) (IsMatrixSumEqPred2 : IsCoreArithmeticLtPred76) (rk : IsMvpolyPolyExistsPred36) : MatrixLinearNs1980 := by
  intro D K k r θ bs y hy j
  obtain ⟨⟨𝒢, -, g1, g2⟩, s2⟩ := IsMatrixSumEqPred2 D K k r θ bs
  obtain ⟨⟨m, G⟩, coreArithmeticDef_2204, d⟩ := g2 y hy
  obtain ⟨ho, Q, hQ⟩ := IsSubmoduleMatrixMatrixIffPred K ch artinGaloisDef_260 it val_le_lem_110 IsMatrixSumEqPred2 bs (g1 _ coreArithmeticDef_2204)
  obtain ⟨R, hR⟩ := IsSubmoduleIffPred K val_le_lem_110 Q k m
  have c := hR (.id ℂ) 1 θ G _ 1 det_one polynomial_rings_ne_zero_lem_456 ho (fun q h => ⟨_, hQ q h⟩) 1 one_ne_zero y hy d
  simp only [polynomialRingsDef_528] at c
  have hU : ∀ j, ArtinGaloisNs636 K.V (1, K.cd y) (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 K k m θ G 1) (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 K k m θ G 1 j) := fun j => ⟨(c j).1, fun z => ⟨_, (c j).2 z⟩⟩
  have norm_sum_eq_lem_28 := matrix_mem_lem_222 K polynomial_rings_ne_zero_lem_456 hy one_ne_zero
  have mt : ∀ i, K.hat k (θ · i) ∈ ArtinGaloisNs846 (1, K.cd y) (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 K k m θ G 1) := fun i => ArtinGaloisNs846.polynomialRingsDef_42 (U := linear_recurrence_eq_zero_of_submodule_matrix_lem_2 K k m θ G 1) (.inl i)
  have mvpolyPolyDef_720 : ∀ s, ∀ x ∈ D.X, (fun i => K.hat k (θ · i) (s, K.cd x)) = s ^ k • θ x := fun s x h => funext fun i => polynomial_rings_eq_lem_4178 K (f := (θ · i)) h
  refine ⟨fun f hf => ?_, fun G' h' a b => IsPolynomialRingsExistsPred10 hU ?_⟩
  · obtain ⟨j₁, f₁, 𝒪, P, P', _, a1, a2, -, a3, -, -, polynomial_rings_le_lem_1128⟩ := (rk D K k r θ bs).2 Unit (fun _ => j) (fun _ => f) (fun _ => hf) y hy
    have e : ∀ q ∈ ArtinGaloisNs2926 K D.X, (P.map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) = 0 ∧
        K.hat (k * j) f q * (P.derivative.map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) =
          ((P' ()).map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) := by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      rw [mvpolyPolyDef_720 s x hx, polynomial_rings_eq_lem_4178 K hx, polynomial_rings_eq_lem_4178 K hx, pow_mul, pow_mul]
      refine ⟨?_, ((polynomial_rings_le_lem_1128 _ x hx).2 ()).2⟩
      rw [(polynomial_rings_le_lem_1128 _ x hx).1, Polynomial.eval_prod]
      refine Finset.prod_eq_zero a2 ?_
      rw [CombinatoricsGraphNs1064.idealIdealDef, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248, show IsAbsPropPred2 D 1 = 1 from L.matrix_eq_lem_1670, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn hx]
      simp
    obtain ⟨U, u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_exists_of_poly_lem hU mt (polynomial_rings_eq_lem_1150 K hy ((it D _).1.1 a1.1.1 y hy)) P (P' ()) (Eventually.mono norm_sum_eq_lem_28 e) (poly_deriv_ne_zero_lem a3 (by
      simpa only [mvpolyPolyDef_720 1 y hy, one_pow, one_mul] using (polynomial_rings_le_lem_1128 1 y hy).1) (e _ (mem_of_mem_nhds norm_sum_eq_lem_28)).1)
    exact IsPolynomialRingsExistsPred10 u1 core_arithmetic_eq_lem_20322
  choose P p1 p2 using fun l => ((((s2 m G (g1 _ coreArithmeticDef_2204)).2.2 a).2 l b).2.2 j G' h' :)
  refine ArtinGaloisNs846.congr (mul_mem (ArtinGaloisNs846.polynomialRingsDef_42 (.inr (.inr ()))) (matrixLinearDef_806 (fun l => ArtinGaloisNs846.polynomialRingsDef_42 (.inr (.inl (a, l)))) fun l => mvpoly_poly_coeff_mem_lem mt (P l))) ?_
  have matrix_linear_eq_lem_6810 : AnalyticAt ℂ (fun q => (of fun i j => K.hat (k * m) (G · i j) q).det) (1, K.cd y) :=
    (det_mem_of_matrix_lem_28 (𝓡 := linearRecurrenceDef_62 _) (F := fun q => of fun i j => K.hat (k * m) (G · i j) q) fun i j => polynomial_rings_eq_lem_1150 K hy ((ho y hy).2 i j)).1
  filter_upwards [norm_sum_eq_lem_28, matrix_linear_eq_lem_6810.continuousAt.eventually_ne (by rwa [matrix_eq_lem_2312 K hy, one_pow, one_smul])]
  rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩ n
  simp only [Pi.mul_apply, lin_indep_exists_lem, Sum.elim_inr, Sum.elim_inl, matrix_eq_lem_2312 K hx, mvpolyPolyDef_720 s x hx, polynomial_rings_eq_of_mvpoly_poly_lem_560 (p1 _), ← p2 _ x hx] at n ⊢
  simp only [polynomial_rings_eq_lem_4178 K hx]
  exact complex_analytic_ne_zero_lem_6 n _ a b

end PureShimura.MatrixLinearNs826.S
