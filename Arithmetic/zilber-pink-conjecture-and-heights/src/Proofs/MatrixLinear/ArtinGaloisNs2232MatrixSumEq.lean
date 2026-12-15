import Proofs.CoreArithmetic.MixedShimuraBoundsAbsExistsPred10
import Proofs.PolynomialRings.MatrixLinearNs1010PolynomialRingsEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3696SubmoduleEq418

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs2232
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MixedShimura.MatrixLinearNs1010 Matrix
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ}

theorem IsMatrixSumEqPred2 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 (⊥ : OptimalSubvarieties.Sub r) := fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero
variable (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (t : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (h : MatrixLinearNs2280 B r M θ)
include a y t l1 h
theorem matrix_linear_eq_lem_4574 : MatrixLinearNs2372.F.IsAbsExistsPred300 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (CoreArithmeticNs3754 M ⊥) := by
  obtain ⟨𝒯, mvpolyPolyDef_182⟩ := h.mod
  have abelian_heights_eq_lem_2914 := h.core_arithmetic_eq_of_matrix_lem_476.2.1
  have schemesCurvesDef_666 : ∀ S, CoreArithmeticNs3754 M ⊥ S → MatrixLinearNs2372.F.Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) S := by
    rintro _ ⟨l, x, n, -, rfl⟩
    exact (h.alg l x n).1
  clear h
  refine ⟨schemesCurvesDef_666, fun W w => ?_⟩
  have core_arithmetic_eq_lem_9530 : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨x₁, h₁⟩ := w.2.1
  obtain ⟨𝔭, p1, p2⟩ := (a.l.val_fld_3830 g r).2.1
  obtain ⟨_, ⟨⟨l, x, n, u, rfl⟩, core_arithmetic_mem_lem_1062⟩, polynomial_rings_eq_lem⟩ := (a.G.f.val_fld_4112 _ _ _ _ _ mvpolyPolyDef_182).1.wf {S | CoreArithmeticNs3754 M ⊥ S ∧ W ⊆ S}
    ⟨_, ⟨(𝔭, ⊤), x₁, ⟨(p2 _ (core_arithmetic_eq_lem_9530 h₁).1).1.matrix_linear_prop_lem_2132 a.l, MixedShimura.L.matrix_linear_mem_lem_328 (core_arithmetic_eq_lem_9530 h₁), fun _ _ _ _ => trivial, fun _ _ => PureShimura.L.matrix_linear_mem_lem_2534⟩,
      fun A h => (p1 A).2 (((l1 g r B).1 ⊥ IsMatrixSumEqPred2 x₁ (core_arithmetic_eq_lem_9530 h₁)).2.1.1.2.1 A h), rfl⟩,
      fun v h => artin_galois_mem_lem_1248 ⟨(p2 _ (core_arithmetic_eq_lem_9530 h₁).1).2.1.ge (core_arithmetic_eq_lem_9530 h).1, MixedShimura.L.matrix_linear_mem_lem_328 (core_arithmetic_eq_lem_9530 h), PureShimura.L.matrix_linear_mem_lem_2534⟩⟩ fun S h => (schemesCurvesDef_666 S h.1).1
  refine ⟨_, ⟨⟨l, x, n, u, rfl⟩, core_arithmetic_mem_lem_1062⟩, ?_⟩
  rintro _ ⟨⟨k, z, n', u', rfl⟩, h_step_hyp_51380⟩
  have : Countable (CoreArithmeticNs1920 B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (matrixLinearDef_768 B.D.n) := Units.val_injective.countable
  have : Countable (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℤ) := inferInstanceAs (Countable (MatrixLinearNs2372.artinGaloisDef_1040 (g + r) → MatrixLinearNs2372.artinGaloisDef_1040 (g + r) → ℤ))
  have : Countable (MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)) := Subtype.countable
  have PolynomialRingsNs1846 := (((l1 g r B).2 l x).2 n).2.1
  have PolynomialRingsNs1210 := (((l1 g r B).2 k z).2 n').2.1
  have key : ∀ p : OptimalSubvarieties.artin_galois_eq_lem_4852 g r M × B.D.core_arithmetic_eq_of_matrix_lem_476 M, (submoduleAbsDef l x ∩ matrix_linear_eq_lem_120 p.1.1 p.2.1 '' submoduleAbsDef k z).Nonempty →
      CoreArithmeticNs3754 M ⊥ (CoreArithmeticNs3622.abelian_heights_le_lem_94 M (submoduleAbsDef l x ∩ matrix_linear_eq_lem_120 p.1.1 p.2.1 '' submoduleAbsDef k z)) := fun p ⟨v, h, h'⟩ => by
    obtain ⟨k', m, e, sumDef_606⟩ := complex_analytic_le_lem_22 a y t abelian_heights_eq_lem_2914 p.1.2 p.2.2 n'
    obtain ⟨a1, a2, -⟩ := (((l1 g r B).2 l x).2 n).2.2.1 v h
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (((l1 g r B).2 k' _).2 m).2.2.1 v (e.le h')
    obtain ⟨c1, c2⟩ := MixedShimura.L.matrix_linear_eq_lem_10312 a a1 mvpoly_poly_eq_lem_1986
    exact ⟨_, v, c1, le_inf u (sumDef_606 _ u'), by rw [c2, a2, polynomial_rings_eq_lem_4406, e]⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, c⟩ := PureShimura.WittSubspaceNs26.polynomial_rings_exists_lem_576 a.G.f.val_fld_3504 mvpolyPolyDef_182 w ((Set.to_countable
    {p : OptimalSubvarieties.artin_galois_eq_lem_4852 g r M × B.D.core_arithmetic_eq_of_matrix_lem_476 M | (submoduleAbsDef l x ∩ matrix_linear_eq_lem_120 p.1.1 p.2.1 '' submoduleAbsDef k z).Nonempty}).image
      fun p => CoreArithmeticNs3622.abelian_heights_le_lem_94 M (submoduleAbsDef l x ∩ matrix_linear_eq_lem_120 p.1.1 p.2.1 '' submoduleAbsDef k z)) (by rintro _ ⟨p, hp, rfl⟩; exact (schemesCurvesDef_666 _ (key p hp)).1) fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨p, hp, o, o'⟩ := artin_galois_exists_lem_600 a PolynomialRingsNs1846 (core_arithmetic_mem_lem_1062 core_arithmetic_eq_lem_15176)
    obtain ⟨γ, h1, δ, h2, q, hq, e⟩ := matrix_linear_eq_lem_8302 a PolynomialRingsNs1210 (matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 (h_step_hyp_51380 core_arithmetic_eq_lem_15176)) o)
    have m : p ∈ submoduleAbsDef l x ∩ matrix_linear_eq_lem_120 γ δ '' submoduleAbsDef k z := ⟨hp, q, hq, e.symm⟩
    exact ⟨_, ⟨(⟨γ, h1⟩, ⟨δ, h2⟩), ⟨p, m⟩, rfl⟩, matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 m) o'⟩
  refine Set.Subset.trans (polynomial_rings_eq_lem ⟨key p hp, c⟩ (matrix_linear_subset_lem_24 Set.inter_subset_left)) ((matrix_linear_subset_lem_24 ?_).trans (matrix_linear_eq_lem_8302 a PolynomialRingsNs1210))
  rintro _ ⟨-, q, hq, rfl⟩
  exact ⟨_, p.1.2, _, p.2.2, q, hq, rfl⟩
omit y in
theorem top : MatrixLinearNs2372.F.Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (B.X r) := by
  obtain ⟨𝔭, -, q⟩ := (a.l.val_fld_3830 g r).2.1
  obtain ⟨τ, hτ⟩ := (a.G.f.val_fld_574 g).2.2.2
  have m : (_, B.D.y₀) ∈ B.X r := ⟨((a.l.val_fld_1226 g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
  have A : ∀ p ∈ B.X r, ConvexMeasureNs1540 (𝔭, ⊤) p := fun p u => ⟨(q p.1 u.1).1, MixedShimura.L.matrix_linear_mem_lem_328 u, fun _ _ _ _ => trivial, PureShimura.L.matrix_linear_mem_lem_2534⟩
  obtain ⟨n, e⟩ := ((l1 g r B).2 _ _).1 (A _ m)
  have s := (h.alg _ _ n).1
  obtain ⟨T, -, c⟩ := s.1
  rwa [Set.Subset.antisymm (fun _ u => (c.le u).1) fun p u => artin_galois_mem_lem_1248 (M := M) ((e p).2 (A p u))] at s
omit y in
theorem matrix_linear_eq_lem_1876 : MatrixLinearNs2372.F.IsAbsExistsPred300 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (PolynomialRingsNs272 M ⊥) := by
  obtain ⟨𝒯, mvpolyPolyDef_182⟩ := h.mod
  obtain ⟨L1, L2⟩ := l1 g r B
  have schemesCurvesDef_666 : ∀ S, PolynomialRingsNs272 M ⊥ S → MatrixLinearNs2372.F.Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) S := by
    rintro _ ⟨l, x, n, -, rfl⟩
    exact (h.alg l x ((L2 _ _).1 n).1).1
  refine ⟨schemesCurvesDef_666, fun W w => ?_⟩
  have core_arithmetic_eq_lem_9530 : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  have h_exists_hyp_290 : ∀ p ∈ W, PolynomialRingsNs272 M ⊥ (coreArithmeticDef_62 M ⊥ p) := fun p m => ⟨_, p, (L1 ⊥ IsMatrixSumEqPred2 p (core_arithmetic_eq_lem_9530 m)).1, le_sup_right, rfl⟩
  have cs : ∀ (E : Type) [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E] [Countable E], Countable (Submodule ℚ E) := fun E _ _ _ _ =>
    Function.Surjective.countable (f := fun s : Finset E => Submodule.span ℚ (s : Set E)) IsNoetherian.noetherian
  have : Countable (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℚ) := inferInstanceAs (Countable (MatrixLinearNs2372.artinGaloisDef_1040 (g + r) → MatrixLinearNs2372.artinGaloisDef_1040 (g + r) → ℚ))
  have := cs (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℚ)
  have : Countable (MatrixLinearNs2372.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := cs (IsPolynomialRingsEqPred490 B.E.n ℚ)
  have : Countable (B.L r) := inferInstanceAs (Countable (MatrixLinearNs2372.Lie (g + r) × Submodule ℚ (IsPolynomialRingsEqPred490 B.E.n ℚ)))
  obtain ⟨_, ⟨p, m, rfl⟩, c⟩ := PureShimura.WittSubspaceNs26.polynomial_rings_exists_lem_576 a.G.f.val_fld_3504 mvpolyPolyDef_182 w (𝒞 := coreArithmeticDef_62 M ⊥ '' W) ((Set.countable_range
    fun l : B.L r => CoreArithmeticNs3622.abelian_heights_le_lem_94 M {z | ConvexMeasureNs1540 l z}).mono (Set.forall_mem_image.2 fun p m =>
      Set.mem_range.2 ⟨tensorLiouvilleDef_70 ⊥ p, congrArg (CoreArithmeticNs3622.abelian_heights_le_lem_94 M) (Set.ext ((L2 _ _).1 (L1 ⊥ IsMatrixSumEqPred2 p (core_arithmetic_eq_lem_9530 m)).1).2).symm⟩)) (Set.forall_mem_image.2 fun p m => (schemesCurvesDef_666 _ (h_exists_hyp_290 p m)).1)
    fun p m => ⟨_, ⟨p, m, rfl⟩, artin_galois_mem_lem_1248 ((L2 _ _).2 ((L2 _ _).1 (L1 ⊥ IsMatrixSumEqPred2 p (core_arithmetic_eq_lem_9530 m)).1).1).1⟩
  refine ⟨_, ⟨h_exists_hyp_290 p m, c⟩, ?_⟩
  rintro _ ⟨⟨l, q, k, u, rfl⟩, s⟩
  obtain ⟨l', i, j⟩ := CoreArithmeticNs3696.core_arithmetic_exists_lem_986 a t l1 h.core_arithmetic_eq_of_matrix_lem_476.2.1 k (s m)
  exact CoreArithmeticNs3696.matrix_linear_eq_lem_8302 a ((L2 _ _).2 ((L2 _ _).1 k).1).2.1 ((CoreArithmeticNs3696.submodule_exists_lem_20 (artin_galois_le_lem_2424 a i.1 (j ⊥ u)) p).trans i.2)
end MixedShimuraBounds.ArtinGaloisNs2232
