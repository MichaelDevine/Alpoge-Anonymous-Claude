import Proofs.MatrixLinear.QMatrixLinearNs1998
import Proofs.MatrixLinear.PolynomialRingsNs2224PolynomialRingsEq
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.CoreArithmetic.MatrixLinearNs1876ArtinGaloisExists
import Proofs.CoreArithmetic.KSumEq62

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q.PolynomialRingsNs1638
open Matrix PureShimura MixedShimura
open CoreArithmeticNs1418 (matrix_linear_prop_of_surj_lem_4 E)
open PureShimuraBounds.B (artin_galois_le_lem_3564 combinatorics_graph_eq_lem_3564 artin_galois_eq_lem_5532)
open ArtinGaloisNs78.MatrixLinearNs1188 (mvpoly_poly_card_le_lem_2 matrix_linear_le_lem_1934)
open PolynomialRingsNs2224 (matrix_linear_exists_lem_22)
open PureShimuraBounds.K (coreArithmeticDef_1832 absDef CoreArithmeticNs1070)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g r R N : ℕ}
theorem artin_galois_le_of_submodule_sum_lem {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V} {T : Set (IsPolynomialRingsEqPred490 n ℚ)} (φ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] V) (b : ℕ)
    (h : ∀ y ∈ T, (b.factorial : ℚ) • φ y ∈ S) {x : IsPolynomialRingsEqPred490 n ℚ} (u : x ∈ Submodule.span ℚ T) : φ x ∈ Submodule.span ℚ S :=
  (Submodule.span_le (p := (Submodule.span ℚ S).comap φ)).2 (fun y v => by
    have := (Submodule.span ℚ S).smul_mem (b.factorial : ℚ)⁻¹ (Submodule.subset_span (h y v))
    rwa [inv_smul_smul₀ (Nat.cast_ne_zero.2 b.factorial_ne_zero)] at this) u
theorem IsCombinatoricsGraphNePred {k : ℕ} {y z : IsPolynomialRingsEqPred490 n ℚ} (h_le_hyp_9428 : CoreArithmeticNs1418.ContainsSpecialLinear R) (l : n ≤ R) (h : AbelianHeightsNs252 R y) (h' : ∀ i, PureShimuraBounds.AbelianHeightsNs252 (E k R) (z i)) :
    PureShimuraBounds.AbelianHeightsNs252 (E (k + 1) R) (∑ i, y i * z i) :=
  artin_galois_le_lem_3564 (artin_galois_eq_lem_5532 (B := R * E k R) _ fun i => combinatorics_graph_eq_lem_3564 (h i) (h' i)) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 h_le_hyp_9428 (.pow (.add (.mul (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 k R)) (.coreArithmeticDef_56 le_rfl))
    (.mul (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 k R)) (.coreArithmeticDef_56 le_rfl))) (.coreArithmeticDef_56 ((Finset.card_fin n).trans_le (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 k l)))))

variable {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} {e : CoreArithmeticNs40 D μ₀ r B 𝔲} {U : MatrixLinearNs1520 n}
theorem mvpoly_poly_eq_zero_lem_76 (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) (s : IsMatrixExistsPred86 e R) (lie : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (sp : U ≤ Submodule.span ℚ {x ∈ U | AbelianHeightsNs252 R x})
    (l : (E 1 R).factorial * E 1 R ≤ N) : OptimalSubvarieties.MatrixLinearNs466 (e.IsSubmoduleAbsExistsPred58 U).1 N := ⟨1, fun _ => one_mulVec _, fun A h => by
  obtain ⟨x, u, rfl⟩ : A ∈ U.map e.ρ := (LieSubalgebra.lieSpan_le (K := ⟨U.map e.ρ, by
    rintro _ _ ⟨x, u, rfl⟩ ⟨y, v, rfl⟩; exact ⟨_, lie x u y v, (e.matrix_linear_le_of_matrix_lem_2 x).2.2 y⟩⟩)).2 (fun _ v => v) h
  refine artin_galois_le_of_submodule_sum_lem e.ρ (E 1 R) (fun y v => ?_) (sp u)
  obtain ⟨k, hk⟩ := mvpoly_poly_card_le_lem_2 (f := fun u : _ × _ => e.ρ y u.1 u.2) (b := E 1 R) fun u => by
    have := IsCombinatoricsGraphNePred (k := 0) s.2.2.1.1.1 s.1.1 v.2 fun i => matrix_linear_le_lem_1934 norm_le_lem_130 (s.2.2.2.2.1 i u.1 u.2)
    rwa [matrix_linear_exists_lem_22 e.ρ y, Matrix.sum_apply]
  refine ⟨(e.IsSubmoduleAbsExistsPred58 U).1.smul_mem _ (LieSubalgebra.subset_lieSpan ⟨_, v.1, rfl⟩), of fun u v => k (u, v),
    fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 l), ?_⟩
  have o : MatrixLinearNs2372.combinatoricsGraphDef_32 (1 : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1⟩
theorem matrix_linear_eq_lem_5842 (a : CoreArithmeticStruct268) (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) (li : PureShimuraBounds.B.SumStruct4) (s : IsMatrixExistsPred86 e R) (sp : U ≤ Submodule.span ℚ {x ∈ U | AbelianHeightsNs252 R x}) :
    MatrixLinearNs806.MatrixLinearNs1724 (e.IsSubmoduleAbsExistsPred58 U).2 (E 5 R) := by
  have h_le_hyp_9428 : CoreArithmeticNs1418.ContainsSpecialLinear R := s.2.2.1.1.1
  have matrixDef_32 : g ≤ R := le_self_add.trans s.2.1
  have cd : Fintype.card (MatrixLinearNs2372.artinGaloisDef_1040 g × MatrixLinearNs2372.artinGaloisDef_1040 g) ≤ E 1 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact matrix_linear_prop_of_surj_lem_4 h_le_hyp_9428 (.mul (.add (.coreArithmeticDef_56 matrixDef_32) (.coreArithmeticDef_56 matrixDef_32)) (.add (.coreArithmeticDef_56 matrixDef_32) (.coreArithmeticDef_56 matrixDef_32)))
  obtain ⟨G, hG, ht⟩ := li _ _ _ (of fun p i => B.ρ (Pi.single i 1) p.1 p.2) (h_le_hyp_9428.E 1) cd
    ((Fintype.card_fin _).trans_le (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 s.2.2.1.2.1.2.1.1)) fun p j => artin_galois_le_lem_3564 (matrix_linear_le_lem_1934 norm_le_lem_130 (s.2.2.1.2.2.2 j p.1 p.2)) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 R)
  generalize hP : (of fun (p : MatrixLinearNs2372.artinGaloisDef_1040 g × MatrixLinearNs2372.artinGaloisDef_1040 g) i => B.ρ (Pi.single i 1) p.1 p.2) = P at hG
  have ev : ∀ x u v, B.ρ x u v = (P *ᵥ x) (u, v) := fun x u v => by
    rw [matrix_linear_exists_lem_22, ← hP]; simp [Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  choose c hc using fun i => (B.sum_prod_eq_lem_184.2.1 _).1 (MixedShimura.L.matrix_linear_eq_lem_10482 a (e.matrix_linear_le_of_matrix_lem_2 (Pi.single i 1)).1)
  have h : ∀ i j, PureShimuraBounds.AbelianHeightsNs252 (E 3 R) (MatrixLinearNs806.card_abs_prod_le_lem B.e (c i) (e.α *ᵥ Pi.single i 1) j) := fun i j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp only [MatrixLinearNs806.card_abs_prod_le_lem, Function.comp, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    · rw [show c i = G *ᵥ (P *ᵥ c i) from B.sum_prod_eq_lem_184.1 (Matrix.ext fun u v => by rw [ev, ev, mulVec_mulVec, mulVec_mulVec, hG])]
      refine artin_galois_le_lem_3564 (artin_galois_eq_lem_5532 (B := E 2 R * R) _ fun p => combinatorics_graph_eq_lem_3564 (CoreArithmeticNs1418.abs_le_lem_1444 1 1 R ▸ ht j p) ?_) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) h_le_hyp_9428 (.pow (.add
        (.mul (.coreArithmeticDef_56 le_rfl) (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 2 R))) (.mul (.coreArithmeticDef_56 le_rfl) (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 2 R)))) (.coreArithmeticDef_56 (CoreArithmeticNs1418.up cd))))
      rw [← ev _ p.1 p.2, hc]
      exact matrix_linear_le_lem_1934 norm_le_lem_130 (s.2.2.2.2.1 i _ _)
    · simpa using artin_galois_le_lem_3564 (matrix_linear_le_lem_1934 norm_le_lem_130 (s.2.2.2.1 j i)) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 3 R)
  have linear_recurrence_eq_lem_486 : ∀ x : IsPolynomialRingsEqPred490 n ℚ, B.ρ (∑ i, x i • c i) = OptimalSubvarieties.artin_galois_mem_lem_1100 (e.ρ x) := fun x => by
    rw [map_sum, matrix_linear_exists_lem_22 e.ρ x]
    ext p q; simp [hc, OptimalSubvarieties.artin_galois_mem_lem_1100, Matrix.sum_apply]
  have linear_recurrence_eq_lem_500 : ∀ x : IsPolynomialRingsEqPred490 n ℚ, Fintype.linearCombination ℚ (fun i => MatrixLinearNs806.card_abs_prod_le_lem B.e (c i) (e.α *ᵥ Pi.single i 1)) x =
      MatrixLinearNs806.card_abs_prod_le_lem B.e (∑ i, x i • c i) (e.α *ᵥ x) := fun x => funext fun j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp [Fintype.linearCombination_apply, MatrixLinearNs806.card_abs_prod_le_lem, mulVec, dotProduct, mul_comm, Pi.single_apply]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, w, y, u, rfl⟩
  rw [show y = ∑ i, x i • c i from B.sum_prod_eq_lem_184.1 (u.trans (linear_recurrence_eq_lem_486 x).symm), ← linear_recurrence_eq_lem_500]
  refine artin_galois_le_of_submodule_sum_lem _ (E 4 R) (fun y v => ?_) (sp w)
  obtain ⟨k, hk⟩ := mvpoly_poly_card_le_lem_2 fun j => IsCombinatoricsGraphNePred h_le_hyp_9428 s.1.1 v.2 fun i => h i j
  exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, v.1, _, linear_recurrence_eq_lem_486 y, linear_recurrence_eq_lem_500 y⟩), k, funext fun j => by
    rw [Pi.smul_apply, Fintype.linearCombination_apply, Finset.sum_apply]; exact (hk j).1.symm,
    fun j => (hk j).2.trans (Nat.cast_le.2 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 4) h_le_hyp_9428 (.mul (.core_arithmetic_eq_lem_178 (.coreArithmeticDef_56 le_rfl)) (.coreArithmeticDef_56 le_rfl))))⟩

theorem matrix_linear_prop_lem_1622 (a : CoreArithmeticStruct268) (l1 : IsFinrankIffPred4) (h_step_hyp_23984 : MatrixLinearNs1186) (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) (li : PureShimuraBounds.B.SumStruct4) (matrix_linear_le_lem_2338 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticExistsPred210) {F : ℕ → ℕ} (G : PureShimuraBounds.PolynomialRingsNs712 F) :
    IsSubmoduleAbsLePred2 (PureShimuraBounds.IsCombinatoricsGraphLePred60 F) := by
  rintro n D μ₀ p g r B 𝔲 e R U polynomial_rings_eq_lem_2330 lie sp ⟨μ, m⟩
  have h_le_hyp_9428 : PureShimuraBounds.ContainsSpecialLinear R := polynomial_rings_eq_lem_2330.2.2.1.1.1
  have no := (((l1 g r B).2 _ _).1 ((h_step_hyp_23984 n D μ₀ p g r B 𝔲 e).2.2.1 U lie μ m).1).1
  have artinGaloisDef_678 := polynomial_rings_eq_lem_2330.2.2.1.2.2.1
  obtain ⟨c, cl, hc⟩ := matrix_linear_le_lem_2338 B.E R h_le_hyp_9428 ⟨artinGaloisDef_678.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (artinGaloisDef_678.2.1.2 i j k))⟩
  obtain ⟨N, WittSubspaceWeightNs10, N2⟩ := (hc _ _ (matrix_linear_eq_lem_5842 a norm_le_lem_130 li polynomial_rings_eq_lem_2330 sp)).1 _ no.2
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 G h_le_hyp_9428) (E 1 R) 1 := ⟨core_arithmetic_le_lem_354 G (m := 0) h_le_hyp_9428 le_rfl⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 G h_le_hyp_9428) (E 5 R) 1 := ⟨core_arithmetic_le_lem_354 G (m := 0) h_le_hyp_9428 le_rfl⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 G h_le_hyp_9428) c 4 := ⟨cl.trans (PureShimuraBounds.K.core_arithmetic_le_lem_2526 G (n := 4) (by norm_num) R)⟩
  exact ⟨mvpoly_poly_eq_zero_lem_76 norm_le_lem_130 polynomial_rings_eq_lem_2330 lie sp (absDef (coreArithmeticDef_1832 G h_le_hyp_9428) _ 99), N, WittSubspaceWeightNs10.trans (absDef (coreArithmeticDef_1832 G h_le_hyp_9428) _ 99), N2⟩
end MixedShimuraBounds.Q.PolynomialRingsNs1638
