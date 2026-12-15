import Proofs.PolynomialRings.MixedShimuraBoundsMatrixLinear486
import Proofs.CoreArithmetic.WittSubspaceNs918CoreArithmeticEq
import Proofs.PolynomialRings.MMvpolyPolyMem
import Proofs.MatrixLinear.MixedShimuraAbsExists138

set_option autoImplicit false
namespace MixedShimuraBounds.MatrixLinearNs2856
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622
theorem artinGaloisDef_58 (a : CoreArithmeticStruct268) {g r M : ℕ} {B : CoreArithmeticNs3622 g} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} {𝒯} (b : B.D.Base M θ 𝒯) (M0 : 0 < M)
    (h3 : 3 ∣ M) (go : ∃ c 𝒯, OptimalSubvarieties.CoreArithmeticNs3170 g M c 𝒯) (mvpolyPolyDef_182 : ∃ 𝒯, MatrixLinearNs2372.F.ArtinGaloisNs80 (B.X r) (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) 𝒯) 
    (al : ∀ (l : B.L r) x, ArtinGaloisNs1668 l x → MatrixLinearNs2372.F.Subvariety (B.X r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) ∧
      MatrixLinearNs2372.F.dim (B.X r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) = finrankDef_12 l x) : MatrixLinearNs2280 B r M θ := by
  refine ⟨⟨M0, h3, go, _, b⟩, mvpolyPolyDef_182, fun x u z v => ?_, al⟩
  obtain ⟨c, 𝒮, go⟩ := go
  obtain ⟨_, mvpolyPolyDef_182⟩ := mvpolyPolyDef_182
  have coreArithmeticDef_2492 := a.b.val_fld_5832 g r M c 𝒮 go
  refine ⟨fun p => ?_, ?_⟩
  · obtain ⟨p1, p2⟩ := MixedShimura.M.polynomial_rings_eq_lem_4870 p (mvpolyPolyDef_182.ne _ v)
    obtain ⟨γ, c, e⟩ := coreArithmeticDef_2492.sep _ u.1 _ v.1 p1
    obtain ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    exact ⟨γ, c, δ, d, x, rfl, Prod.ext e e'⟩
  · rintro ⟨γ, c, δ, d, y, rfl, rfl⟩
    exact MixedShimura.T.polynomial_rings_mem_lem_270 (((coreArithmeticDef_2492.mem γ).1 c).2 _ u.1) ((b.sep _ u.2 _ v.2).2 ⟨δ, d, rfl⟩)
theorem IsMatrixSumEqPred2 {r : ℕ} : ∀ S ∈ (⊥ : OptimalSubvarieties.Sub r), S.IsSymm := fun S u => by rw [show S = 0 from u]; exact Matrix.isSymm_zero
theorem core_arithmetic_eq_lem_23888 (a : CoreArithmeticStruct268) (f : WittSubspaceNs918.SchemesCurvesNs450 7) : IsPolynomialRingsEqPred1482 := fun g M l r B κ _ θ 𝒯 b =>
  have h3 := WittSubspaceNs918.primeCardDef l
  (f.lb.matrix_linear_eq_zero_lem_420 g M l r ⊥ IsMatrixSumEqPred2).elim fun 𝒟 =>
    artinGaloisDef_58 a b l.1 h3 (f.lb.good g M l) (f.core_arithmetic_eq_lem_23704 g M l r ⊥ 𝒟 h3 B κ θ 𝒯 b).1 (f.polynomial_rings_mem_lem_68 g M l r ⊥ 𝒟 h3 B κ θ 𝒯 b)
theorem val_le_of_submodule_lem_8 (a : CoreArithmeticStruct268) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (core_arithmetic_eq_lem_23704 : IsWittSubspaceIffPred12) (al : IsMatrixLinearEqPred1630) : IsPolynomialRingsDvdPred4 := fun g =>
  OptimalSubvarieties.ConvexMeasureNs412.mono (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_284 g) (a.b.val_fld_5882 g)) (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_23704 g) (polynomial_rings_mem_lem_68 a convex_measure_eq_lem_2560 core_arithmetic_eq_lem_23704 al g)))
    fun _ M0 ⟨⟨go, mu⟩, core_arithmetic_eq_lem_23704, al⟩ h3 r B κ _ θ 𝒯 b => (mu r ⊥ IsMatrixSumEqPred2).elim fun 𝒟 =>
      artinGaloisDef_58 a b M0 h3 go (core_arithmetic_eq_lem_23704 r ⊥ 𝒟 h3 B κ θ 𝒯 b).1 (al r ⊥ 𝒟 h3 B κ θ 𝒯 b)
end MixedShimuraBounds.MatrixLinearNs2856
