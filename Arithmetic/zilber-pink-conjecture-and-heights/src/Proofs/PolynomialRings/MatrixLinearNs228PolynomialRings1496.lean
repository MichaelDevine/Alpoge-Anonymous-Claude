import Proofs.WittSubspace.MixedShimuraArtinGaloisDvd
import Proofs.PolynomialRings.MatrixLinearNs812ProdExists32

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura.MatrixLinearNs228
open PureShimura MvPolynomial Finset
theorem _root_.WittSubspaceNs918.polynomial_rings_prop_lem_1496 {inf_place_fld_8 : ℕ} (lb : WittSubspaceNs918.MatrixLinearNs380 inf_place_fld_8) (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (wp : MatrixLinearNs806.IsProdExistsPred6) (wz : MatrixLinearNs806.ArtinGaloisStruct120) (st : MatrixLinearNs2372.IsMvpolyPolyExistsPred148) (core_arithmetic_eq_lem_9840 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs820) (polynomial_rings_eq_of_matrix_lem_166 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred322) (polynomial_rings_iff_lem_218 : MatrixLinearNs642.MvpolyPolyCoeffStruct60) :
    WittSubspaceNs918.IsAbsMemPred24 inf_place_fld_8 := fun g M ⟨m0, l⟩ r 𝔲 𝒟 abelian_heights_eq_lem_2914 B κ _ θ 𝒯 b W c => by
  classical
  obtain ⟨_, _, G⟩ := lb.good g M ⟨m0, l⟩
  obtain ⟨Λ, k, n, H, t, ht, H0, w⟩ := MatrixLinearNs806.MatrixLinearNs812.prod_exists_lem_32 a.G.f.val_fld_3636 st a.G.f.val_fld_5364 core_arithmetic_eq_lem_9840 polynomial_rings_eq_of_matrix_lem_166 polynomial_rings_iff_lem_218 x.matrix_linear_prop_lem_1014 x.lv B.sum_prod_eq_lem_184 abelian_heights_eq_lem_2914 G.polynomial_rings_prop_lem_952
  obtain ⟨k', w'⟩ := MatrixLinearNs806.PolynomialRingsNs860.polynomial_rings_exists_lem_494 x.loc b m0 abelian_heights_eq_lem_2914
  obtain ⟨_, w⟩ := wp _ _ _ _ B.card_prod_le_lem_40 _ _ _ _ _ _ _ _ _ w w'
  obtain ⟨T, s, e⟩ := wz _ _ _ _ _ _ w W ⟨c.1, Set.Subset.antisymm (fun _ ⟨γ, u, v⟩ => c.2.le ⟨γ, ((x.lv _ 3).1 γ).2 ((((x.lv _ M).1 γ).1 u).imp_right
    fun o i j => (Int.natCast_dvd_natCast.2 abelian_heights_eq_lem_2914).trans (o i j)), v⟩)
    fun z u => ⟨1, one_mem _, z, u, by simp [arithmeticAction]⟩⟩
  have X : ∀ q ∈ B.X r, B.π (OptimalSubvarieties.tau_2 q.1) ∈ B.CoreArithmeticNs3580.X := fun q u => B.sum_prod_eq_lem_184.2.2.2.2.1.1 u.1.2
  refine ⟨{f ∈ _ | ∀ q ∈ B.X r, B.IsMatrixLinearLePred q ∈ W → f q = 0}, Set.sep_subset _ _, Set.ext fun p => and_congr_right fun u =>
    ⟨fun v f o => o.2 p u v, fun v => e.ge ⟨(B.card_prod_le_lem_40.2.1 _ _).2 ⟨X p u, u.2⟩, fun f o => ?_⟩⟩⟩
  obtain ⟨d, P, hP, -, rfl⟩ := s o
  obtain ⟨γ, m, matrixLinearDef_936, g1⟩ := 𝒟.gen p.1 u.1 (univ.image fun c => Finsupp.single (none, c) 1) (by
    simp [OptimalSubvarieties.IsDegMemPred, OptimalSubvarieties.suppCoeffDef])
  choose j hj using fun c => g1 _ (mem_image_of_mem _ (mem_univ c))
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (b.model.ne _ u.2)
  obtain ⟨a₀, a0⟩ := Function.ne_iff.1 (𝒟.model.ne _ u.1)
  have linear_recurrence_eq_lem_486 : ∀ q ∈ B.X r, ∀ c, ∏ l, 𝒟.θ q.1 (j c l) = MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (OptimalSubvarieties.tau_2 q.1) c * γ.prod fun k e => OptimalSubvarieties.co M q.1 k ^ e := fun q u c => by
    rw [← (((a.b.hB1 g r).1 _ u.1).2.2.2 M (none, c)).2]
    exact (Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ => pow_add _).trans (by
      rw [← hj, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _]; simp)
  have linear_recurrence_eq_lem_500 : ∀ q ∈ B.X r, (H (B.π (OptimalSubvarieties.tau_2 q.1)) ^ k') ^ d * eval (CoreArithmeticNs3622.artin_galois_exists_lem_240 𝒟.θ θ q) (aeval (fun I : (Fin k' → Fin n → _) × (Fin k → κ) =>
      ((∏ i, ∏ l, ∏ o, .X (j (I.1 i l) o, i₀)) * ∏ i, .X (a₀, I.2 i) : MvPolynomial _ ℂ)) P) =
      ((((γ.prod fun k e => OptimalSubvarieties.co M q.1 k ^ e) * θ q.2 i₀ ^ m) ^ n) ^ k' * 𝒟.θ q.1 a₀ ^ k) ^ d * eval (MatrixLinearNs806.artin_galois_exists_lem_240 B.e (fun x (I : Fin k' → Fin n → _) =>
        ∏ i, H x * ∏ l : Fin n, MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (t x) (I i l)) (fun x (I : Fin k → κ) => ∏ i, θ x (I i)) (B.IsMatrixLinearLePred q)) P := fun q u => by
    rw [show ∀ x G, eval x (aeval G P) = eval (fun I => eval x (G I)) P from fun _ _ => eval₂Hom_bind₁ _ _ _ _, ← polynomial_rings_eq_of_mvpoly_poly_lem_560 hP, ← polynomial_rings_eq_of_mvpoly_poly_lem_560 hP]
    refine congrArg (eval · P) (funext fun I => ?_)
    simp [CoreArithmeticNs3622.artin_galois_exists_lem_240, MatrixLinearNs806.artin_galois_exists_lem_240, CoreArithmeticNs3622.IsMatrixLinearLePred, MatrixLinearNs806.card_abs_prod_le_lem, prod_mul_distrib, linear_recurrence_eq_lem_486 q u, show (t fun i => B.π (OptimalSubvarieties.tau_2 q.1) i) = OptimalSubvarieties.tau_2 q.1 from ht _ u.1.2]
    ring
  generalize hQ : (aeval _ P : MvPolynomial (Fin 𝒟.n × κ) ℂ) = Q at linear_recurrence_eq_lem_500
  have q0 : eval (CoreArithmeticNs3622.artin_galois_exists_lem_240 𝒟.θ θ p) Q = 0 := v (fun q => eval (CoreArithmeticNs3622.artin_galois_exists_lem_240 𝒟.θ θ q) Q) ⟨⟨_, Q, hQ ▸ hP.aeval _ fun I => (matrix_linear_eq_lem_2 fun _ => matrix_linear_eq_lem_2 fun _ =>
    matrix_linear_eq_lem_2 fun _ => isHomogeneous_X _ _).mul (matrix_linear_eq_lem_2 fun _ => isHomogeneous_X _ _), fun _ => trivial, rfl⟩, fun q u z => (mul_eq_zero.1
      ((linear_recurrence_eq_lem_500 q u).trans (mul_eq_zero_of_right _ ((e.le z).2 _ o)))).resolve_left (pow_ne_zero _ (pow_ne_zero _ (H0 _ (X q u))))⟩
  exact (mul_eq_zero.1 ((linear_recurrence_eq_lem_500 p u).symm.trans (mul_eq_zero_of_right _ q0))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _
    (pow_ne_zero _ (mul_ne_zero (prod_ne_zero_iff.2 fun k v => pow_ne_zero _ (matrixLinearDef_936 k v)) (pow_ne_zero _ i0)))) (pow_ne_zero _ a0)))
end MixedShimura.MatrixLinearNs228
end
