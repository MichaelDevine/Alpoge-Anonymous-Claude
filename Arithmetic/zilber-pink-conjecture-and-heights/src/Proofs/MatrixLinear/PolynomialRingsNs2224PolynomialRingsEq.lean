import Proofs.MatrixLinear.ArtinGaloisNs2390ArtinGaloisExists
import Proofs.MatrixLinear.MatrixLinearNs1188MvpolyPolyMem
import Proofs.MatrixLinear.LMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.PolynomialRingsNs2224
open Matrix PureShimura MixedShimura Set MvPolynomial
open OptimalSubvarieties.PolynomialRingsNs58 (computable_eq_lem_108 witt_subspace_mem_lem_272 combinatorics_graph_eq_lem_5790 abs_le_lem_6)
open CoreArithmeticNs1418 (PolynomialRingsNs2300 PolynomialRingsNs232 Le matrix_linear_prop_of_surj_lem_4 E)
open ArtinGaloisNs298.A (artin_galois_prop_lem_2422 computable_eq_lem_1272 card_prop_lem_70 IsCoreArithmeticLePred110 LinearRecurrenceNatNs8)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
open ArtinGaloisNs2390 (artin_galois_exists_lem_690)
open PureShimuraBounds.B (artin_galois_le_lem_3564 combinatorics_graph_eq_lem_3564 artin_galois_eq_lem_5532)
open ArtinGaloisNs78.MatrixLinearNs1188 (mvpoly_poly_card_le_lem_2 matrix_linear_le_lem_1934)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {P κ : Type} {X W Y : Set P} {θ : P → κ → ℂ} {ω δ : ℕ}
theorem polynomial_rings_eq_lem_3250 (s : W ⊆ X) (h : ∀ p ∈ X, p ∉ W → ∃ Q, PolynomialRingsNs232 univ δ Q ∧ eval (θ p) Q ≠ 0 ∧ ∀ q ∈ W, eval (θ q) Q = 0) :
    PolynomialRingsNs2300 X θ univ δ W := ⟨{Q | PolynomialRingsNs232 univ δ Q ∧ ∀ q ∈ W, eval (θ q) Q = 0}, fun _ h => h.1, Set.ext fun p =>
  ⟨fun m => ⟨s m, fun _ u => u.2 p m⟩, fun m => by_contra fun n => let ⟨Q, a, b, c⟩ := h p m.1 n; b (m.2 Q ⟨a, c⟩)⟩⟩
theorem convex_measure_eq_lem_120 [Fintype κ] (fx : CoreArithmeticNs1418.SchemesCurvesNs450) {𝒯} (finrankDef_12 : MatrixLinearNs2372.F.ArtinGaloisNs80 X θ 𝒯) (hX : MatrixLinearNs2372.F.Subvariety X (polynomial_rings_iff_lem_218 θ) X) (l : Fintype.card κ + 2 ≤ ω)
    (dX : ArtinGaloisNs298.ArtinGaloisNs3186 θ (MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) X) ω X) (c : PolynomialRingsNs2300 X θ univ δ W) (l1 : ω ^ IsCoreArithmeticLePred110 (Fintype.card κ) + 1 ≤ δ)
    (sqrtNormIntegralDef : Fintype.card κ + 2 ≤ δ) (s : Y ⊆ W) (t : ∀ z ∈ W, ∃ y ∈ Y, ConvexMeasureNs1122 (θ y) (θ z)) :
    PureShimuraBounds.B.TensorLiouvilleUltraNs Y θ (δ ^ IsCoreArithmeticLePred110 (Fintype.card κ)) := fun U F Q h q => by
  classical
  obtain ⟨-, polynomial_rings_not_lem_24, convexMeasureDef_106, -⟩ := fx.val_fld_2810 _ _ _ (fx.val_fld_4112 _ _ _ _ _ finrankDef_12).1
  have h_le_hyp_6934 : PolynomialRingsNs2300 X θ univ δ {z ∈ X | θ z ∈ U} := polynomial_rings_eq_lem_3250 (fun _ u => u.1) fun p u n => by
    obtain ⟨f, f1, f2⟩ := not_forall₂.1 fun v => n ⟨u, (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 v⟩
    have ev : ∀ v, eval v (∑ i, C (f fun j => if i = j then 1 else 0) * MvPolynomial.X i) = f v := fun v => by
      rw [LinearMap.pi_apply_eq_sum_univ f v]; simp [mul_comm]
    exact ⟨_, ⟨⟨1, by omega, IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _⟩, fun _ => trivial⟩, (ev _).trans_ne f2,
      fun z v => (ev _).trans ((Submodule.mem_dualAnnihilator f).1 f1 _ v.2)⟩
  have coreArithmeticDef_800 := artin_galois_prop_lem_2422 c h_le_hyp_6934
  have core_arithmetic_eq_lem_17984 : Y ⊆ X := s.trans (computable_eq_lem_108 (artin_galois_exists_lem_690 c))
  refine ((ncard_coe_finset Q).ge.trans (ncard_le_ncard_of_injOn (fun x => {z ∈ X | ConvexMeasureNs1122 (θ x) (θ z)}) (fun x m => ?_)
    (fun x m x' m' e => (q x m).2.2 x' m' (e.ge ⟨core_arithmetic_eq_lem_17984 (q x' m').1, combinatorics_graph_eq_lem_5790 _⟩).2) (polynomial_rings_not_lem_24 _ (artin_galois_exists_lem_690 coreArithmeticDef_800)).1)).trans
    (computable_eq_lem_1272 fx finrankDef_12 (card_prop_lem_70 fx finrankDef_12 hX l dX) l1 sqrtNormIntegralDef coreArithmeticDef_800).1
  have u := core_arithmetic_eq_lem_17984 (q x m).1
  have o : x ∈ {z ∈ X | ConvexMeasureNs1122 (θ x) (θ z)} := ⟨u, combinatorics_graph_eq_lem_5790 _⟩
  have k : ∀ {Z}, MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 θ) Z → x ∈ Z → {z ∈ X | ConvexMeasureNs1122 (θ x) (θ z)} ⊆ Z := fun z v w i => (witt_subspace_mem_lem_272 z u i.1 i.2).2 v
  refine ⟨⟨⟨abs_le_lem_6 finrankDef_12.ne u, ⟨x, o⟩, fun Z Z' z z' v => (v o).imp (k z) (k z')⟩, k (artin_galois_exists_lem_690 coreArithmeticDef_800) ⟨s (q x m).1, u, (q x m).2.1⟩⟩,
    fun Z z v => ?_⟩
  obtain ⟨_, ⟨y, core_arithmetic_le_lem_1694, rfl⟩, y2⟩ := (convexMeasureDef_106 ((fun y => {z ∈ X | ConvexMeasureNs1122 (θ y) (θ z)}) '' {y ∈ (F : Set P) | y ∈ Y})
    ((F.finite_toSet.subset (sep_subset _ _)).image _) (forall_mem_image.2 fun y i => abs_le_lem_6 finrankDef_12.ne (core_arithmetic_eq_lem_17984 i.2))).2 Z z.1 fun w i => by
      obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := t w (z.2 i).1
      obtain ⟨y', a, b, d⟩ := h y core_arithmetic_le_lem_1694 ((witt_subspace_mem_lem_272 (artin_galois_exists_lem_690 h_le_hyp_6934) (core_arithmetic_eq_lem_17984 core_arithmetic_le_lem_1694) (z.2 i).2.1 y2).1 (z.2 i).2).2
      exact ⟨_, ⟨y', ⟨a, b⟩, rfl⟩, (witt_subspace_mem_lem_272 (abs_le_lem_6 finrankDef_12.ne (core_arithmetic_eq_lem_17984 b)) (core_arithmetic_eq_lem_17984 core_arithmetic_le_lem_1694) (z.2 i).2.1 y2).2 ⟨core_arithmetic_eq_lem_17984 core_arithmetic_le_lem_1694, d⟩⟩
  exact fun w i => (witt_subspace_mem_lem_272 (abs_le_lem_6 finrankDef_12.ne u) (core_arithmetic_eq_lem_17984 core_arithmetic_le_lem_1694.2) (y2 i).1 (y2 i).2).2 ((witt_subspace_mem_lem_272 (abs_le_lem_6 finrankDef_12.ne u) (core_arithmetic_eq_lem_17984 core_arithmetic_le_lem_1694.2) u (y2 (v o)).2).1 o)
end

theorem artin_galois_le_of_submodule_sum_lem {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {S : Set V} {z : ι → V} {b : ℕ}
    (h : ∀ i, (b.factorial : ℚ) • z i ∈ S) (x : ι → ℚ) : ∑ i, x i • z i ∈ Submodule.span ℚ S := sum_mem fun i _ => by
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 b.factorial_ne_zero : (b.factorial : ℚ) ≠ 0) (z i)]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (h i)))
theorem matrix_linear_exists_lem_22 {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℕ} (φ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] V) (x : IsPolynomialRingsEqPred490 n ℚ) : φ x = ∑ i, x i • φ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
  simp only [map_smul]

variable {n g r R N : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} {e : CoreArithmeticNs40 D μ₀ r B 𝔲}
theorem mvpoly_poly_eq_zero_lem_76 (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) (s : IsMatrixExistsPred86 e R) (l : R.factorial * R ≤ N) : OptimalSubvarieties.MatrixLinearNs466 (e.IsSubmoduleAbsExistsPred58 ⊤).1 N := ⟨1, fun _ => one_mulVec _, fun A h => by
  obtain ⟨x, rfl⟩ : A ∈ LinearMap.range e.ρ := (LieSubalgebra.lieSpan_le (K := ⟨LinearMap.range e.ρ, by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, (e.matrix_linear_le_of_matrix_lem_2 x).2.2 y⟩⟩)).2 (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩) h
  rw [matrix_linear_exists_lem_22]
  refine artin_galois_le_of_submodule_sum_lem (b := R) (fun i => ?_) x
  obtain ⟨k, hk⟩ := mvpoly_poly_card_le_lem_2 fun u : _ × _ => matrix_linear_le_lem_1934 norm_le_lem_130 (s.2.2.2.2.1 i u.1 u.2)
  refine ⟨(e.IsSubmoduleAbsExistsPred58 ⊤).1.smul_mem _ (LieSubalgebra.subset_lieSpan ⟨_, trivial, rfl⟩), of fun u v => k (u, v),
    fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 l), ?_⟩
  have o : MatrixLinearNs2372.combinatoricsGraphDef_32 (1 : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1⟩
theorem matrix_linear_eq_lem_5842 (a : CoreArithmeticStruct268) (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) (li : PureShimuraBounds.B.SumStruct4) (s : IsMatrixExistsPred86 e R) : MatrixLinearNs806.MatrixLinearNs1724 (e.IsSubmoduleAbsExistsPred58 ⊤).2 (E 4 R) := by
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
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, -, y, u, rfl⟩
  obtain rfl : y = ∑ i, x i • c i := B.sum_prod_eq_lem_184.1 (by
    rw [u, map_sum, matrix_linear_exists_lem_22 e.ρ x]
    ext p q; simp [hc, OptimalSubvarieties.artin_galois_mem_lem_1100, Matrix.sum_apply])
  rw [show MatrixLinearNs806.card_abs_prod_le_lem B.e (∑ i, x i • c i) (e.α *ᵥ x) = ∑ i, x i • MatrixLinearNs806.card_abs_prod_le_lem B.e (c i) (e.α *ᵥ Pi.single i 1) from funext fun j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp [MatrixLinearNs806.card_abs_prod_le_lem, mulVec, dotProduct, mul_comm, Pi.single_apply]]
  refine artin_galois_le_of_submodule_sum_lem (b := E 3 R) (fun i => ?_) x
  obtain ⟨k, hk⟩ := mvpoly_poly_card_le_lem_2 (h i)
  exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, hc i, rfl⟩), k, funext fun j => (hk j).1.symm,
    fun j => (hk j).2.trans (Nat.cast_le.2 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 3) h_le_hyp_9428 (.mul (.core_arithmetic_eq_lem_178 (.coreArithmeticDef_56 le_rfl)) (.coreArithmeticDef_56 le_rfl))))⟩
end MixedShimuraBounds.PolynomialRingsNs2224
