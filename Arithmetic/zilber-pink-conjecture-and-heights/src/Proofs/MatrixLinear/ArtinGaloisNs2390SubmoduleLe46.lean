import Proofs.MatrixLinear.ArtinGaloisNs2390ArtinGaloisExists
import Proofs.ArtinGalois.MixedShimuraArtinGaloisEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3696SubmoduleEq418
import Proofs.PolynomialRings.PureShimuraPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs2390
open Matrix PureShimura MixedShimura Set
open MixedShimura.CoreArithmeticNs3622 (ConvexMeasureNs1540 ArtinGaloisNs1668 submoduleAbsDef tensorLiouvilleDef_70 PolynomialRingsNs272 artin_galois_exists_lem_240)
open OptimalSubvarieties.PolynomialRingsNs58 (computable_eq_lem_108 witt_subspace_mem_lem_272 combinatorics_graph_eq_lem_5790)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g r M : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r}
theorem submodule_le_lem_46 (𝔥 : MatrixLinearNs2372.Lie (g + r)) : OptimalSubvarieties.subsetEqualIndicator g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, h, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 h]; simp)
theorem submodule_eq_lem_274 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 (⊥ : OptimalSubvarieties.Sub r) := fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero
def matrixLinearDef_396 (e : CoreArithmeticNs40 D μ₀ r B 𝔲) : CoreArithmeticNs40 D.IsWittSubspaceLePred2 μ₀ r B ⊥ := ⟨e.ρ, e.α, e.σ, ⟨submodule_eq_lem_274, fun A => ⟨fun h => ⟨0, zero_mem _,
  ((LieSubalgebra.mem_bot _).1 (submodule_le_lem_46 ⊥ h)).trans (map_zero _).symm⟩, fun ⟨x, u, h⟩ => by
    rw [h, show x = 0 from u, map_zero]; exact zero_mem _⟩⟩, e.matrix_linear_le_of_matrix_lem_2, e.inj, e.pt, e.col, e.polynomial_rings_ne_zero_of_matrix_abs_lem⟩

variable {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ}
theorem sound (a : CoreArithmeticStruct268) (t : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (lm : MatrixLinearNs2280 B r M θ) : MatrixLinearNs2372.F.IsAbsExistsPred300 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (PolynomialRingsNs272 M ⊥) := by
  obtain ⟨𝒯, finrankDef_12⟩ := lm.mod
  obtain ⟨L1, L2⟩ := l1 g r B
  have := @MixedShimura.AbelianHeightsNs16.card_le_of_mvpoly_poly_lem_20
  have : Countable (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have : Countable (MatrixLinearNs2372.Lie (g + r)) := (Function.Surjective.countable (f := fun s : Finset (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℚ) =>
    LieSubalgebra.lieSpan ℚ _ (Submodule.span ℚ (s : Set (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℚ)))) fun U => (IsNoetherian.noetherian U.toSubmodule).imp
      fun s h => by simp only [h]; exact U.lieSpan_eq)
  refine CoreArithmeticNs192.PolynomialRingsNs1144.submodule_lt_lem (fun V v _ => PureShimura.WittSubspaceNs26.polynomial_rings_exists_lem_576 a.G.f.val_fld_3504 finrankDef_12 v) ((countable_range fun l : B.L r => CoreArithmeticNs3622.abelian_heights_le_lem_94 M {z | ConvexMeasureNs1540 l z}).mono ?_) ?_
    fun p u => have w := (L1 ⊥ submodule_eq_lem_274 p u).1; ⟨_, ⟨⟨_, p, w, submodule_le_lem_46 _, rfl⟩, MixedShimura.artin_galois_mem_lem_1248 ((((L2 _ _).1 w).2 _).2 w)⟩, ?_⟩
  · rintro _ ⟨l, x, h, -, rfl⟩; exact ⟨l, congrArg _ (Set.ext ((L2 l x).1 h).2).symm⟩
  · rintro _ ⟨l, x, h, -, rfl⟩; exact (lm.alg l x ((L2 _ _).1 h).1).1
  · rintro _ ⟨⟨l, q, h, -, rfl⟩, m⟩
    obtain ⟨l', k, -⟩ := CoreArithmeticNs3696.core_arithmetic_exists_lem_986 a t l1 lm.core_arithmetic_eq_of_matrix_lem_476.2.1 h m
    exact CoreArithmeticNs3696.matrix_linear_eq_lem_8302 a ((L2 _ _).2 ((L2 _ _).1 h).1).2.1 ((CoreArithmeticNs3696.submodule_exists_lem_20 (artin_galois_le_lem_2424 a k.1 (submodule_le_lem_46 _)) p).trans k.2)

theorem matrix_deriv_eq_lem_10 (a : CoreArithmeticStruct268) (t : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (h_step_hyp_23984 : MatrixLinearNs1186) : IsComplexAnalyticMemPred4 := by
  intro n D μ₀ p g r B 𝔲 e M κ _ θ Γ lm gp
  have s0 := sound a t l1 lm
  obtain ⟨⟨-, abelian_heights_eq_lem_2914, -⟩, ⟨𝒯, finrankDef_12⟩, sep, -⟩ := lm
  beta_reduce
  generalize artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ = Θ at s0 finrankDef_12 sep ⊢
  obtain ⟨-, -, d3, core_arithmetic_le_lem_3474⟩ := h_step_hyp_23984 n D.IsWittSubspaceLePred2 μ₀ p g r B ⊥ (matrixLinearDef_396 e)
  have m : ∀ μ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have combinatorics_graph_eq_lem_5482 : ∀ μ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ μ' ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, MatrixLinearNs2372.ConvexMeasureNs1122 (Θ (e.σ μ)) (Θ (e.σ μ')) ↔ Eqv D.IsWittSubspaceLePred2 Γ μ μ' := fun μ u μ' v =>
    (sep _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).1
  have matrix_linear_le_lem_1054 : ∀ W ⊆ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, IsAbsExistsPred10 (B.X r) Θ e.σ W = CoreArithmeticNs3622.abelian_heights_le_lem_94 M (e.σ '' W) := fun W s => Subset.antisymm
    (fun z ⟨u, x, v, q⟩ => MixedShimura.matrix_linear_subset_lem_24 (singleton_subset_iff.2 (mem_image_of_mem _ v)) ((sep _ (m x (s v)) _ u).1 q)) (by
      rintro _ ⟨γ, u, δ, v, _, ⟨x, w, rfl⟩, rfl⟩
      obtain ⟨η, -, -, k, -⟩ := (t g r B).1 γ (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u) δ (MatrixLinearNs806.core_arithmetic_le_lem_6248 abelian_heights_eq_lem_2914 v)
      have z := (k _ (m x (s w))).1
      exact ⟨z, x, w, (sep _ (m x (s w)) _ z).2 ⟨γ, u, δ, v, _, rfl, rfl⟩⟩)
  have ul : ∀ {W Z}, W ⊆ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ → MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 Θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → IsAbsExistsPred10 (B.X r) Θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (witt_subspace_mem_lem_272 c (m x (s u)) t q).2 (h x u)
  have sU : ∀ U, MixedShimura.AbelianHeightsNs16.CoreArithmeticNs1540 D.IsWittSubspaceLePred2 U → (MixedShimura.IsAbsExistsPred6 D.IsWittSubspaceLePred2 μ₀ U).Nonempty → PolynomialRingsNs272 M ⊥ (IsAbsExistsPred10 (B.X r) Θ e.σ (MixedShimura.IsAbsExistsPred6 D.IsWittSubspaceLePred2 μ₀ U)) ∧
      IsAbsExistsPred10 (B.X r) Θ e.σ (OptimalSubvarieties.IsAbsExistsPred14 (Eqv D.IsWittSubspaceLePred2 Γ) (MixedShimura.IsAbsExistsPred6 D.IsWittSubspaceLePred2 μ₀ U)) = IsAbsExistsPred10 (B.X r) Θ e.σ (MixedShimura.IsAbsExistsPred6 D.IsWittSubspaceLePred2 μ₀ U) := fun U u ⟨μ, v⟩ =>
    have s : PolynomialRingsNs272 M ⊥ (IsAbsExistsPred10 (B.X r) Θ e.σ (MixedShimura.IsAbsExistsPred6 D.IsWittSubspaceLePred2 μ₀ U)) := ⟨_, _, (d3 U u.1 μ v).1, submodule_le_lem_46 _,
      (matrix_linear_le_lem_1054 (MixedShimura.IsAbsExistsPred6 D.IsWittSubspaceLePred2 μ₀ U) fun _ x => x.1).trans (congrArg (CoreArithmeticNs3622.abelian_heights_le_lem_94 M) (d3 U u.1 μ v).2.2.symm)⟩
    have c : OptimalSubvarieties.IsAbsExistsPred14 (Eqv D.IsWittSubspaceLePred2 Γ) (MixedShimura.IsAbsExistsPred6 D.IsWittSubspaceLePred2 μ₀ U) ⊆ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := fun x ⟨y, q, w⟩ => by
      obtain ⟨γ, i, rfl⟩ := complex_analytic_iff_lem_30.1 w
      exact MixedShimura.AbelianHeightsNs16.LinearRecurrenceNs94.convex_measure_mem_lem_12 (γ := γ) (gp.1.1 γ i) q.1
    ⟨s, Subset.antisymm (ul c (s0.1 _ s).1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (combinatorics_graph_eq_lem_5482 _ q.1.1 _ (c v)).2 q.2⟩)
      (matrix_linear_le_lem_562 fun x v => ⟨x, v, MixedShimura.AbelianHeightsNs16.matrix_linear_subset_lem_6 x⟩)⟩
  refine ⟨s0, ⟨m, fun μ u μ' v => (combinatorics_graph_eq_lem_5482 μ u μ' v).trans complex_analytic_iff_lem_30, ?_, fun Z z s => ?_⟩,
    fun c h => ⟨fun δ V v => by rw [matrix_linear_le_lem_1054 V (computable_eq_lem_108 (polynomial_rings_eq_lem_5104 (D := D.IsWittSubspaceLePred2) v))]; exact (h δ).1 V v, fun δ => (h δ).2⟩⟩
  · rintro _ ⟨U, u, u', v, rfl⟩
    rw [(sU U ⟨u, u'⟩ v).2]
    exact (sU U ⟨u, u'⟩ v).1
  · have := @MixedShimura.AbelianHeightsNs16.card_le_of_mvpoly_poly_lem_20
    have c := s0.1 Z s
    obtain ⟨_, ⟨U, ⟨u, v, l⟩, rfl⟩, q⟩ := PureShimura.WittSubspaceNs26.polynomial_rings_exists_lem_576 a.G.f.val_fld_3504 finrankDef_12 (𝒞 := (fun U => IsAbsExistsPred10 (B.X r) Θ e.σ (MixedShimura.IsAbsExistsPred6 D.IsWittSubspaceLePred2 μ₀ U)) ''
      {U | MixedShimura.AbelianHeightsNs16.CoreArithmeticNs1540 D.IsWittSubspaceLePred2 U ∧ (MixedShimura.IsAbsExistsPred6 D.IsWittSubspaceLePred2 μ₀ U).Nonempty ∧ ∀ x ∈ MixedShimura.IsAbsExistsPred6 D.IsWittSubspaceLePred2 μ₀ U, e.σ x ∈ Z}) c ((to_countable _).image _)
      (forall_mem_image.2 fun U u => (s0.1 _ (sU U u.1 u.2.1).1).1) fun T i => by
        obtain ⟨j, x, v, q⟩ := z i
        replace i := (witt_subspace_mem_lem_272 c.1 (m x v) j q).1 i
        obtain ⟨l, y, h, -, rfl⟩ := s
        obtain ⟨l', w, -⟩ := CoreArithmeticNs3696.core_arithmetic_exists_lem_986 a t l1 abelian_heights_eq_lem_2914 h i
        obtain ⟨U, u, u', k⟩ := core_arithmetic_le_lem_3474 l' x v w.1 (submodule_le_lem_46 _)
        have o := k.ge ⟨v, ((((l1 g r B).2 _ _).1 w.1).2 _).2 w.1⟩
        exact ⟨_, ⟨U, ⟨⟨u, u'⟩, ⟨x, o⟩, fun y z => w.2 (k.le z).2⟩, rfl⟩, j, x, o, q⟩
    exact ⟨_, ⟨U, u.1, u.2, v, rfl⟩, (q.antisymm (ul (W := MixedShimura.IsAbsExistsPred6 D.IsWittSubspaceLePred2 μ₀ U) (fun _ x => x.1) c.1 l)).trans (sU U u v).2.symm⟩
end MixedShimuraBounds.ArtinGaloisNs2390
