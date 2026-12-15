import Proofs.MatrixLinear.MatrixLinearNs1090FinrankSubmoduleMatrix
import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLinearIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1090
open Matrix Set PureShimura.L PureShimura.MatrixLinearNs806

theorem top : IsMatrixLinearEqPred862 := fun em mvpoly_poly_eq_lem_1152 hu combinatoricsGraphDef_234 IsIntegralExistsPred ne h => ⟨ne, fun S D ℓ _ y m => by
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := (h S).1 D ℓ y m
  refine ⟨(g2 1 one_pos).imp fun s d σ f => ?_, fun s => ?_⟩
  · obtain ⟨u, a, -⟩ := d σ f
    obtain ⟨⟨g, b, -⟩, c⟩ := g1 σ u a
    refine ⟨g, ⟨u, a, b⟩, fun g' ⟨u', a', b'⟩ => ?_⟩
    have := artin_galois_eventually_lem_6 (A := 1) (B := 1) b b' fun N q => by rw [mul_one, one_mul]; exact matrix_eq_lem_450 (c u' a' N q)
    rwa [matrix_eq_lem_1458, mul_one, one_mul] at this
  obtain ⟨H, e, p⟩ := coreArithmeticDef_2204 s
  obtain ⟨j, i⟩ := em ℓ
  have pa := (h S).2 D ℓ y m j i s
  rw [show {b : IsPolynomialRingsEqPred490 D.n ℚ | ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 b = 0} = D.cen (D.submoduleDef_14 y) from Set.ext fun _ => (MatrixLinearNs806.ArtinGaloisNs1886.matrix_linear_iff_lem_232 m).symm]
  rw [e] at pa ⊢
  choose 𝔥 h1 h2 using fun g : {g ∈ H | CoreArithmeticNs1746 ℓ 2 (g - 1)} => hu _ D.L (g.1.map j)
    ⟨(p _ g.2.1).1.1.map j.mapMatrix, artin_galois_eq_lem_9362 j (p _ g.2.1).1.2⟩ (mvpoly_poly_eq_lem_1152 ℓ j _ _ g.2.2)
  have st : ∀ W, CoreArithmeticNs50 (⋃ g, 𝔥 g) W ↔ CoreArithmeticNs50 ((·.map j) '' {g ∈ H | CoreArithmeticNs1746 ℓ 2 (g - 1)}) W := fun W =>
    ⟨fun a => forall_mem_image.2 fun g u => (h2 ⟨g, u⟩ W).1 (fun x t => a x (mem_iUnion.2 ⟨_, t⟩)) _ rfl,
      fun a x t => (mem_iUnion.1 t).elim fun g t => (h2 g W).2 (fun _ o => a _ ⟨g, g.2, o.symm⟩) x t⟩
  have fx : ∀ a : IsPolynomialRingsEqPred490 D.n ℚ_[ℓ], (∀ g ∈ H, g *ᵥ a = a) → ∀ x ∈ ⋃ g, 𝔥 g, x *ᵥ (j ∘ a) = 0 := fun a f x t => (mem_iUnion.1 t).elim fun g t =>
    (h1 g x t).2 _ ((sum_eq_lem_322 j _ a).symm.trans (congrArg _ (f _ g.2.1)))
  have hd := fun b (u : b ∈ D.cen (D.submoduleDef_14 y)) g w => (p g w).2.2.2 b ((MatrixLinearNs806.ArtinGaloisNs1886.matrix_linear_iff_lem_232 m).1 u)
  have submoduleDef_248 : (fun x : IsPolynomialRingsEqPred490 D.n ℚ => mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) = fun x i => (x i : ℂ) := funext fun x => funext fun i => Complex.ofReal_ratCast (x i)
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := combinatoricsGraphDef_234 D y m (⋃ g, 𝔥 g) (fun x t => ⟨(mem_iUnion.1 t).elim fun g t => (h1 g x t).1,
    (Submodule.span_le (p := LinearMap.ker x.mulVecLin)).2 (forall_mem_image.2 fun b u => (congrArg (x *ᵥ ·)
      ((congrFun submoduleDef_248 b).trans (funext fun i => (map_ratCast j (b i)).symm))).trans (fx _ (hd b u) x t))⟩) fun T P a f =>
    pa T P a fun g u d => a.convexMeasureDef_370.2 (fun k => (st _).1 (a.convexMeasureDef_370.1 f k)) _ ⟨g, ⟨u, d⟩, rfl⟩
  refine ⟨fun a => ⟨fun f => matrix_linear_mem_of_submodule_lem_112.2 fun ψ => ?_, fun u g w => (Submodule.span_le (p := LinearMap.eqLocus g.mulVecLin .id)).2
    (forall_mem_image.2 fun b t => hd b t g w) u⟩, IsIntegralExistsPred ℓ j _ H (fun g w => ⟨(p g w).2.1, (p g w).2.2.1⟩) fun W a =>
      (linear_recurrence_eq_lem_500 W ((st W).2 a)).imp fun W' b => ⟨b.1, (st W').1 b.2⟩⟩
  obtain ⟨r, t⟩ := j.toRatAlgHom.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j.injective)
  have := linear_recurrence_eq_lem_486 _ (fx a f)
  rw [core_arithmetic_le_lem, submoduleDef_248] at this
  exact (congrArg (· ∈ _) (funext fun i => congrArg ψ (LinearMap.congr_fun t (a i)))).mp (matrix_linear_mem_of_submodule_lem_112.1 this (ψ ∘ₗ r))⟩

end PureShimura.MatrixLinearNs1090
