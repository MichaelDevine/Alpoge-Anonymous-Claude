import Proofs.MatrixLinear.AbelianHeightsNs16CoreArithmeticEq
import Proofs.MatrixLinear.MixedShimuraAbsExists138

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.IsSaturated
open Matrix PureShimura MixedShimura Set Module
open MixedShimura.CoreArithmeticNs3622 hiding up
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 ArtinGaloisNs80 ArtinGaloisStruct628 core_arithmetic_eq_lem_236)
open OptimalSubvarieties.PolynomialRingsNs58 (computable_eq_lem_108 witt_subspace_mem_lem_272)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r M : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} {Γ : Subgroup (matrixLinearDef_768 n)}

theorem mvpoly_poly_exists_lem_76 {A : Type} {X : Set A} {𝓕 𝓖 : Set (A → ℂ)} (e : MatrixLinearNs2372.F.Closed2 X 𝓕 = MatrixLinearNs2372.F.Closed2 X 𝓖) :
    MatrixLinearNs2372.F.Subvariety X 𝓕 = MatrixLinearNs2372.F.Subvariety X 𝓖 ∧ MatrixLinearNs2372.F.dim X 𝓕 = MatrixLinearNs2372.F.dim X 𝓖 ∧ (ArtinGaloisStruct628 X 𝓖 → ArtinGaloisStruct628 X 𝓕) := by
  have e1 : MatrixLinearNs2372.F.Subvariety X 𝓕 = MatrixLinearNs2372.F.Subvariety X 𝓖 := by unfold MatrixLinearNs2372.F.Subvariety; rw [e]
  have e2 : MatrixLinearNs2372.F.chains_2 X 𝓕 = MatrixLinearNs2372.F.chains_2 X 𝓖 := by unfold MatrixLinearNs2372.F.chains_2; rw [e1]
  exact ⟨e1, by unfold MatrixLinearNs2372.F.dim; rw [e2], fun n => ⟨by rw [e]; exact n.empty, by rw [e]; exact n.union, by rw [e]; exact n.wf,
    by rw [e2]; exact n.bdd⟩⟩
theorem matrix_linear_iff_lem_1214 (e : CoreArithmeticNs40 D μ₀ r B 𝔲) : ∀ μ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
theorem submoduleDef_184 : MixedShimura.IsAbsExistsPred6 D μ₀ ⊤ = MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => PureShimura.L.matrix_linear_mem_of_submodule_lem_112.2 fun _ => trivial
theorem sum_eq_lem_20 (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) (p : μ₀ ∈ MixedShimura.matrix_linear_nonempty_lem_12 D) (e : CoreArithmeticNs40 D μ₀ r B 𝔲) (gp : e.IsComplexAnalyticIffPred M Γ) {κ : Type} [Fintype κ] {θ : B.P r → κ → ℂ} {𝒯}
    (finrankDef_12 : ArtinGaloisNs80 (B.X r) θ 𝒯) (par : ∀ x ∈ B.X r, ∀ z ∈ B.X r, ConvexMeasureNs1122 (θ x) (θ z) ↔ z ∈ CoreArithmeticNs3622.abelian_heights_le_lem_94 M (submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) x))
    (sf : ∀ x ∈ B.X r, x ∈ submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) x) (cS : MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 θ) (CoreArithmeticNs3622.abelian_heights_le_lem_94 M (e.σ '' MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀)))
    (core_arithmetic_eq_lem_3772 : ∀ W, MatrixLinearNs2372.F.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (polynomial_rings_iff_lem_218 fun μ => θ (e.σ μ)) W → MatrixLinearNs2372.F.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (IsNormAbsExistsPred8 D μ₀) W)
    (polynomial_rings_eq_lem_776 : ∀ W, MatrixLinearNs2372.F.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D μ₀ Γ) W → MatrixLinearNs2372.F.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (polynomial_rings_iff_lem_218 fun μ => θ (e.σ μ)) W) :
    ArtinGaloisNs80 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (fun μ => θ (e.σ μ)) 𝒯 ∧
      MatrixLinearNs2372.F.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D μ₀ Γ) = MatrixLinearNs2372.F.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (polynomial_rings_iff_lem_218 fun μ => θ (e.σ μ)) := by
  have m := matrix_linear_iff_lem_1214 e
  have hl := (((mvpolyPolyIdealDef_138 _ D μ₀ p Γ gp.1).1 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2
  refine ⟨⟨fun μ u => finrankDef_12.ne _ (m μ u), fun μ u => finrankDef_12.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ (m μ u), fun x x0 x1 core_arithmetic_le_lem_5742 => ?_⟩, funext fun W => propext ⟨polynomial_rings_eq_lem_776 W, fun c =>
    ((mvpolyPolyIdealDef_138 _ D μ₀ p Γ gp.1).1 W).2 ⟨core_arithmetic_eq_lem_3772 W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := hl.le ⟨x, computable_eq_lem_108 c u, q⟩
      (witt_subspace_mem_lem_272 c (computable_eq_lem_108 c u) v ((par _ (m x (computable_eq_lem_108 c u)) _ (m y v)).2 ((gp.2.2 x (computable_eq_lem_108 c u) y v).2.2 q))).2 u)
        fun x u => ⟨x, u, AbelianHeightsNs16.matrix_linear_subset_lem_6 x⟩⟩⟩⟩
  obtain ⟨τ, t, s, s0, rfl⟩ := finrankDef_12.image x x0 x1 fun k P h z => core_arithmetic_le_lem_5742 k P h fun μ u => z _ (m μ u)
  obtain ⟨T, T1, MatrixLinearNs352⟩ := cS
  have o : τ ∈ CoreArithmeticNs3622.abelian_heights_le_lem_94 M (e.σ '' MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) := MatrixLinearNs352.ge ⟨t, fun f v => by
    obtain ⟨k, P, h, -, rfl⟩ := T1 v
    have := core_arithmetic_le_lem_5742 k P h fun μ u => (MatrixLinearNs352.le (artin_galois_mem_lem_1248 ⟨μ, u, rfl⟩)).2 _ v
    rwa [OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)] at this⟩
  obtain ⟨γ, b, δ, b', _, ⟨μ, u, rfl⟩, q⟩ := o
  obtain ⟨s', h_step_hyp_57694, e'⟩ := (par _ (m μ u) _ t).2 ⟨γ, b, δ, b', _, sf _ (m μ u), q⟩
  exact ⟨μ, u, s * s', mul_ne_zero s0 h_step_hyp_57694, by rw [e', mul_smul]⟩
theorem submodule_eq_lem_274 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 (⊥ : OptimalSubvarieties.Sub r) := fun S u => by rw [show S = 0 from u]; exact isSymm_zero
def matrixLinearDef_396 (a : CoreArithmeticStruct268) (e : CoreArithmeticNs40 D μ₀ r B 𝔲) : CoreArithmeticNs40 D.IsWittSubspaceLePred2 μ₀ r B ⊥ :=
  ⟨e.ρ, e.α, e.σ, ⟨submodule_eq_lem_274, fun _ => ⟨fun h => ⟨0, zero_mem _, ((LieSubalgebra.mem_bot _).1 (submodule_le_lem_46 a ⊥ h)).trans (map_zero _).symm⟩,
    fun ⟨x, u, h⟩ => by rw [h, show x = 0 from u, map_zero]; exact zero_mem _⟩⟩, e.matrix_linear_le_of_matrix_lem_2, e.inj, e.pt, e.col, e.polynomial_rings_ne_zero_of_matrix_abs_lem⟩
theorem matrix_linear_eq_lem_10468 (a : CoreArithmeticStruct268) (convex_measure_eq_lem_2560 : IsAbsIffPred12) {x z : B.P r} (hp : x ∈ B.X r) (v : z ∈ submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g (⊥ : OptimalSubvarieties.Sub r), ⊥) x) : z = x := by
  obtain ⟨v1, v2⟩ := (abs_exists_lem_138 a convex_measure_eq_lem_2560 submodule_eq_lem_274 hp).1 v
  obtain ⟨S, s1, s2⟩ := (((a.l.val_fld_3830 g r).2.2 _ hp.1).2.2.2.2.2 _ submodule_eq_lem_274).2.2.2.le v1
  have : S = 0 := by simpa [OptimalSubvarieties.submoduleMatrixSubmoduleDef] using s1
  exact Prod.ext (by rw [s2, this]; simp [OptimalSubvarieties.IsMatrixCoeffMatrixEqZeroPred]) v2

theorem core_arithmetic_exists_lem_414 (a : CoreArithmeticStruct268) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (l1 : IsFinrankIffPred4) (emb : IsComplexAnalyticExistsPred32) (h_step_hyp_23984 : MatrixLinearNs1186) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) (grp : IsMatrixLinearExistsPred648) (core_arithmetic_eq_lem_3772 : IsMatrixExistsPred140) (polynomial_rings_eq_lem_776 : IsWittSubspaceEqPred1246)
    (mod : IsArtinGaloisIffPred40) (alg : IsMatrixLinearEqPred1630) (core_arithmetic_eq_lem_23704 : IsWittSubspaceIffPred12) (p : μ₀ ∈ MixedShimura.matrix_linear_nonempty_lem_12 D) : ∃ Γ₀, MixedShimura.SchemesCurvesGaloisNs D μ₀ Γ₀ ∧
      ArtinGaloisStruct628 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D μ₀ Γ₀) ∧ ArtinGaloisStruct628 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D.IsWittSubspaceLePred2 μ₀ Γ₀) ∧ ∃ c, ∀ W,
        MatrixLinearNs2372.F.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D μ₀ Γ₀) W → MatrixLinearNs2372.F.Subvariety (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D.IsWittSubspaceLePred2 μ₀ Γ₀) W →
          MatrixLinearNs2372.F.dim (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D.IsWittSubspaceLePred2 μ₀ Γ₀) W = MatrixLinearNs2372.F.dim (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D μ₀ Γ₀) W + c := by
  classical
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := AbelianHeightsNs16.core_arithmetic_eq_of_matrix_lem_476 (AbelianHeightsNs16.core_arithmetic_eq_of_matrix_lem_476 (AbelianHeightsNs16.core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_23704 g) (grp n D μ₀ p g r B 𝔲 e)) (AbelianHeightsNs16.core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_3772 g) (polynomial_rings_eq_lem_776 g)))
    (AbelianHeightsNs16.core_arithmetic_eq_of_matrix_lem_476 (AbelianHeightsNs16.core_arithmetic_eq_of_matrix_lem_476 (mod g) (alg g)) (a.b.val_fld_5882 g))
  have abelian_heights_eq_lem_2914 := dvd_mul_right 3 M
  obtain ⟨⟨⟨core_arithmetic_eq_lem_23704, Γ₀, gp⟩, core_arithmetic_eq_lem_3772, polynomial_rings_eq_lem_776⟩, ⟨mod, alg⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨_, θ, 𝒯, bs⟩ := poly_prop_of_coeff_lem_4 B.D _ (mul_pos three_pos M0) abelian_heights_eq_lem_2914
  obtain ⟨l1, sqrtNormIntegralDef⟩ := l1 g r B
  have sf := fun 𝔲 y x h => ((sqrtNormIntegralDef _ _).2 (l1 𝔲 y x h).2.1).1
  have K : ∀ (D : SchemesCurvesNs262 n) 𝔲 (e : CoreArithmeticNs40 D μ₀ r B 𝔲) (𝒟 : OptimalSubvarieties.TensorLiouvilleNs16 g r (3 * M) 𝔲), μ₀ ∈ MixedShimura.matrix_linear_nonempty_lem_12 D → e.IsComplexAnalyticIffPred (3 * M) Γ₀ →
      ((∃ 𝒯, ArtinGaloisNs80 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (fun μ => artin_galois_exists_lem_240 𝒟.θ θ (e.σ μ)) 𝒯) ∧
        MatrixLinearNs2372.F.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D μ₀ Γ₀) = MatrixLinearNs2372.F.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (polynomial_rings_iff_lem_218 fun μ => artin_galois_exists_lem_240 𝒟.θ θ (e.σ μ))) ∧
      ∀ μ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) (e.σ μ) ⊆ e.σ '' MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := fun D 𝔲 e 𝒟 p gp => by
    obtain ⟨⟨h_step_hyp_59978, finrankDef_12⟩, par⟩ := mod r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ bs
    have d3 := (h_step_hyp_23984 n D μ₀ p g r B 𝔲 e).2.2.1 ⊤ fun _ _ _ _ => trivial
    rw [submoduleDef_184] at d3
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := d3 μ₀ (mem_connectedComponentIn p)
    have cS := (alg r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ bs _ _ ((sqrtNormIntegralDef _ _).1 linear_recurrence_eq_lem_486).1 (linear_recurrence_eq_lem_500 le_top)).1.1
    rw [linear_recurrence_eq_lem_320] at cS
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := sum_eq_lem_20 mvpolyPolyIdealDef_138 p e gp finrankDef_12 par (sf 𝔲 e.IsMatrixSumEqPred2.1) cS (core_arithmetic_eq_lem_3772 r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ bs n D μ₀ e Γ₀ p gp)
      (polynomial_rings_eq_lem_776 r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ bs n D μ₀ e Γ₀ p gp)
    refine ⟨⟨⟨_, witt_subspace_eq_lem_336⟩, core_arithmetic_exists_lem_182⟩, fun μ u => ?_⟩
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := d3 μ u
    have := (((sqrtNormIntegralDef _ _).2 (l1 𝔲 e.IsMatrixSumEqPred2.1 _ (matrix_linear_iff_lem_1214 e μ u)).2.1).2.2.2 _ ((sqrtNormIntegralDef _ _).1 linear_recurrence_eq_lem_486).1).2.1
    rw [inf_eq_left.2 (show (OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) ≤ e.IsSubmoduleAbsExistsPred58 ⊤ from ⟨linear_recurrence_eq_lem_500 le_top, bot_le⟩)] at this
    exact this.le.trans (inter_subset_right.trans linear_recurrence_eq_lem_320.le)
  have m := matrix_linear_iff_lem_1214 e
  obtain ⟨𝒟⟩ := mu r 𝔲 e.IsMatrixSumEqPred2.1
  obtain ⟨h_step_hyp_46420⟩ := mu r ⊥ submodule_eq_lem_274
  obtain ⟨⟨⟨h_step_hyp_5426, m₁⟩, e₁⟩, w₁⟩ := K D 𝔲 e 𝒟 p gp
  obtain ⟨⟨⟨h_step_hyp_48706, m₀⟩, e₀⟩, -⟩ := K D.IsWittSubspaceLePred2 ⊥ (matrixLinearDef_396 a e) h_step_hyp_46420 p ⟨gp.1, gp.2.1, fun μ u μ' u' => ⟨(gp.2.2 μ u μ' u').1,
    (Eq.to_iff (congrArg (fun Z => e.σ μ' ∈ CoreArithmeticNs3622.abelian_heights_le_lem_94 (3 * M) Z) (eq_singleton_iff_unique_mem.2
      ⟨sf ⊥ submodule_eq_lem_274 _ (m μ u), fun z v => matrix_linear_eq_lem_10468 a convex_measure_eq_lem_2560 (m μ u) v⟩))).trans (gp.2.2 μ u μ' u').1⟩⟩
  change ArtinGaloisNs80 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (fun μ => artin_galois_exists_lem_240 h_step_hyp_46420.θ θ (e.σ μ)) h_step_hyp_48706 at m₀
  change MatrixLinearNs2372.F.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D.IsWittSubspaceLePred2 μ₀ Γ₀) = MatrixLinearNs2372.F.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (polynomial_rings_iff_lem_218 fun μ => artin_galois_exists_lem_240 h_step_hyp_46420.θ θ (e.σ μ)) at e₀
  refine ⟨Γ₀, gp.1, (mvpoly_poly_exists_lem_76 e₁).2.2 (a.G.f.val_fld_4112 _ _ _ _ _ m₁).1, (mvpoly_poly_exists_lem_76 e₀).2.2 (a.G.f.val_fld_4112 _ _ _ _ _ m₀).1, finrank ℚ 𝔲, fun W c w => ?_⟩
  have hl := (((mvpolyPolyIdealDef_138 _ D μ₀ p Γ₀ gp.1).1 W).1 c).2
  rw [(mvpoly_poly_exists_lem_76 e₀).1] at w
  rw [e₁] at c
  rw [(mvpoly_poly_exists_lem_76 e₀).2.1, (mvpoly_poly_exists_lem_76 e₁).2.1]
  obtain ⟨t₀, g₀⟩ := mvpoly_poly_coeff_eq_zero_lem_46 a.G a.k m₀
  obtain ⟨t₁, g₁⟩ := mvpoly_poly_coeff_eq_zero_lem_46 a.G a.k m₁
  obtain ⟨s, c'⟩ := ((a.G.f.val_fld_1230 _ _ _ _).1 W c).1
  obtain ⟨_, _, K, -, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, -, -, core_arithmetic_le_of_matrix_zmod_lem⟩ := OptimalSubvarieties.tensor_liouville_exists_lem_94 (s ∪ (t₀ ∪ t₁))
  simp only [Finset.coe_union, Set.union_subset_iff] at core_arithmetic_le_of_matrix_zmod_lem
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (a.G.f.val_fld_3504 _ _ _ _ _ m₀).1 W K w (Set.countable_coe_iff.1 linear_recurrence_eq_lem_320)
  have hq := (core_arithmetic_exists_lem_182 witt_subspace_eq_lem_336).1
  obtain ⟨CoreArithmeticNs1878, IsValProdExistsPred⟩ := (core_arithmetic_eq_lem_23704 r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ bs).2.1 K
  obtain ⟨CoreArithmeticNs3668, CoreArithmeticNs1234⟩ := (core_arithmetic_eq_lem_23704 r ⊥ h_step_hyp_46420 abelian_heights_eq_lem_2914 B _ _ _ bs).2.1 K
  have lo : ∀ {κ : Type} (Θ : B.P r → κ → ℂ), ∀ μ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀,
      μ ∈ core_arithmetic_eq_lem_236 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (fun μ => Θ (e.σ μ)) K q ↔ e.σ μ ∈ core_arithmetic_eq_lem_236 (B.X r) Θ K (e.σ q) := fun Θ μ u =>
    ⟨fun h => ⟨m μ u, by rintro _ ⟨k, P, p1, p2, rfl⟩ z; exact h.2 _ ⟨k, P, p1, p2, rfl⟩ z⟩,
      fun h => ⟨u, by rintro _ ⟨k, P, p1, p2, rfl⟩ z; exact h.2 _ ⟨k, P, p1, p2, rfl⟩ z⟩⟩
  have i0 := OptimalSubvarieties.abs_eq_lem_836 ((CoreArithmeticNs3668 _).2 ⟨OptimalSubvarieties.core_arithmetic_mem_lem_608 _ _ _ (e.σ q), fun x u z v => (matrix_linear_eq_lem_10468 a convex_measure_eq_lem_2560 u.1 v).symm ▸ u⟩) (OptimalSubvarieties.artin_galois_mem_lem_1320 _ _ (m q hq))
  have core_arithmetic_le_lem_4728 := OptimalSubvarieties.abs_eq_lem_836 ((CoreArithmeticNs1878 _).1 (OptimalSubvarieties.core_arithmetic_mem_lem_608 _ _ _ (e.σ q))).1 (OptimalSubvarieties.artin_galois_mem_lem_1320 _ _ (m q hq))
  have j : core_arithmetic_eq_lem_236 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (fun μ => artin_galois_exists_lem_240 h_step_hyp_46420.θ θ (e.σ μ)) K q ⊆ core_arithmetic_eq_lem_236 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (fun μ => artin_galois_exists_lem_240 𝒟.θ θ (e.σ μ)) K q :=
    fun μ u => (lo _ μ u.1).2 (core_arithmetic_le_lem_4728 (i0 ((lo _ μ u.1).1 u)))
  have j' := OptimalSubvarieties.abs_eq_lem_836 (OptimalSubvarieties.polynomial_rings_prop_lem_1004 (Subfield.closure_le.2 core_arithmetic_le_of_matrix_zmod_lem.1) c') witt_subspace_eq_lem_336
  have r1 := (IsValProdExistsPred _ (m q hq)).2.2 fun z v => by
    obtain ⟨μ, u, rfl⟩ := w₁ q hq v
    exact i0 ((lo _ μ u).1 (core_arithmetic_exists_lem_182 (hl.le ⟨q, witt_subspace_eq_lem_336, (gp.2.2 q hq μ u).2.1 (artin_galois_mem_lem_1248 v)⟩)))
  have abelianHeightsDef_526 := CoreArithmeticNs1234 _ (m q hq)
  have d0 := (g₀ K linear_recurrence_eq_lem_500 core_arithmetic_le_of_matrix_zmod_lem.2.1 q hq).2
  have d1 := (g₁ K linear_recurrence_eq_lem_500 core_arithmetic_le_of_matrix_zmod_lem.2.2 q hq).2
  rw [← core_arithmetic_exists_lem_182.antisymm (j.trans j')] at d0
  rw [← (core_arithmetic_exists_lem_182.trans j).antisymm j'] at d1
  rw [finrank_bot, add_zero] at abelianHeightsDef_526
  exact d0.trans ((abelianHeightsDef_526.1.antisymm abelianHeightsDef_526.2.1).trans (r1.trans (congrArg (· + _) d1.symm)))

end MixedShimuraBounds.IsSaturated
