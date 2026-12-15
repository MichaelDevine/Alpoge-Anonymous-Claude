import Proofs.PolynomialRings.MixedShimuraBoundsPolynomialRingsPred48
import Proofs.PolynomialRings.JConvexMeasureEq
import Proofs.MatrixLinear.MatrixLinearNs1036SumEq1106

set_option autoImplicit false
noncomputable section
namespace MixedShimura.J
open PureShimura MixedShimura.L CoreArithmeticNs3622 MatrixLinearNs2372.F Matrix Metric MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122 IsMvpolyPolyMatrixExistsPred142)
open OptimalSubvarieties (subsetEqualIndicator MatrixLinearNs1276)
open OptimalSubvarieties.N (artin_galois_subset_lem_16 witt_subspace_mem_lem_272 matrix_linear_eq_lem_3008)
open CoreArithmeticNs1418 (PolynomialRingsNs232)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} {κ κ' S : Type}
def PolynomialRingsNs1604 (d : ℕ) (p : B.P r) : Prop := ArtinGaloisNs298.IsAbsLePred72 p.1 ∧ PureShimuraBounds.ConvexMeasureNs1340 B.D d p.2
theorem PolynomialRingsNs1604.convex_measure_mem_lem_12 {d} {p : B.P r} (h : PolynomialRingsNs1604 d p) : p ∈ B.X r := ⟨h.1.1, h.2.elim fun _ u => u.2.1⟩
def CoreArithmeticNs1612 (Θ : B.P r → κ → ℂ) (𝔲 : OptimalSubvarieties.Sub r) (Q : S → ℕ → B.P r → Prop) (d C : ℕ) : Prop :=
  ∀ (e : ℕ) (β : Type) (f : β → MvPolynomial κ ℂ), 0 < e → e ≤ d → (∀ i, PolynomialRingsNs232 Set.univ d (f i)) → ∀ s (k N : ℕ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, PolynomialRingsNs1604 d p ∧ (∀ i, eval (Θ p) (f i) = 0) ∧ finrankDef_12 (tensorLiouvilleDef_70 𝔲 p) p = k ∧ Q s N p) → C * (N : ℝ) ^ (1 / (e : ℝ)) < F.card →
    ∃ x : ℂ → B.P r, ArtinGaloisNs2220 x ∧ x 0 ∈ F ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ i, eval (Θ (x t)) (f i) = 0) ∧
      ∀ l, ArtinGaloisNs1668 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleAbsDef l (x 0)) → IsMvpolyPolyMatrixExistsPred142 (1 + finrankDef_12 (l ⊓ tensorLiouvilleDef_70 𝔲 (x 0)) (x 0)) fun t => diff_deriv_eq_lem (x t)
theorem IsMvpolyPolyCoeffEventuallyPred {N c e : ℕ} {Y : ℝ} (e0 : 0 < e) (MatrixLinearNs1718 : 1 ≤ Y) (h_step_hyp_23068 : N ≤ Y) :
    (((N + 2) ^ (c + 1) : ℕ) : ℝ) ^ (1 / (((c + 1) * e : ℕ) : ℝ)) ≤ 3 * Y ^ (1 / (e : ℝ)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul (c + 1), one_div, mul_inv,
    mul_inv_cancel_left₀ (by positivity), one_div]
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (show _ ≤ 3 * Y by push_cast; linarith) (by positivity)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by linarith)]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 e0))).trans_eq (Real.rpow_one _)) (Real.rpow_nonneg (by linarith) _)
variable (a : CoreArithmeticStruct268) (x₀ : CoreArithmeticStruct38) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) {Φ : ℕ → ℕ} {𝒮 : WittSubspaceNs1120} {𝒟 : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲} {d : ℕ}
include a l1
theorem polynomial_rings_exists_lem_302 (h : MixedShimuraBounds.IsNcardAbsExistsPred44 Φ 𝒮) (lv : ArtinGaloisNs298.ConvexMeasureSitesNs 6 g M) (φ : CoreArithmeticNs1898 𝒮 ⟨r, 𝔲, 𝒟, B⟩) (scheme_eq_lem_284 : MixedShimuraBounds.CombinatoricsGraphNs938 ⟨r, 𝔲, 𝒟, B⟩ d) : CoreArithmeticNs1612 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((𝒮.C B.D).θ M)) 𝔲
    (fun (_ : Unit) N p => ∃ l, ConvexMeasureNs1540 l p ∧ MatrixLinearNs466 l N ∧ submoduleAbsDef l p ⊆ submoduleAbsDef (tensorLiouvilleDef_70 𝔲 p) p) d (Φ d) := fun e β f e0 core_arithmetic_exists_lem_920 hf _ k N F n1 hF hc => by
  have IsMatrixSumEqPred2 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲 := 𝒟.symm
  choose! l mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', x, u1, rfl, u, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := h g M lv _ φ d scheme_eq_lem_284 e β N F l f e0 core_arithmetic_exists_lem_920 n1 hf
    (fun p m => ⟨(hF p m).1.1, (hF p m).1.2, mvpoly_poly_eq_lem_1986 p m, polynomial_rings_eq_lem_4406 p m, (hF p m).2.1⟩) hc
  change ℂ → B.P r at x
  change B.P r at p'
  change x 0 ∈ submoduleAbsDef (l p') p' at u
  have L := (l1 g r B).2
  obtain ⟨polynomial_rings_not_lem_24, convexMeasureDef_106, -⟩ := ((L _ _).2 ((L _ _).1 (mvpoly_poly_eq_lem_1986 p' m')).1).2.2.1 _ u
  refine ⟨x, u1, m, core_arithmetic_eq_lem_20322, fun k v w => tendsto_exists_of_mono_lem_8 (wittMvpolyPolyDef_84 k v w) (Nat.add_le_add_left ?_ 1)⟩
  obtain ⟨⟨v1, v2⟩, v3, matrix_linear_le_lem_1238⟩ := And.intro (matrix_linear_eq_lem_10312 a v polynomial_rings_not_lem_24) (matrix_linear_eq_lem_10312 a v ((L _ _).1 ((l1 g r B).1 𝔲 IsMatrixSumEqPred2 _ (hF _ m).1.convex_measure_mem_lem_12).1).1)
  refine polynomial_rings_le_lem_1016 l1 v1 v3 ?_
  rw [v2, matrix_linear_le_lem_1238, convexMeasureDef_106, ← statement_type_bridge a l1 IsMatrixSumEqPred2 (hF _ m').1.convex_measure_mem_lem_12 (polynomial_rings_eq_lem_3516 p' m' u) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  exact Set.inter_subset_inter_right _ (polynomial_rings_eq_lem_3516 p' m')
theorem polynomial_rings_eq_lem_4662 (y₀ : CoreArithmeticStruct132) (two : MeasurableExpNormStruct) (h : MixedShimuraBounds.IsMvpolyPolyLePred68 Φ 𝒮) (lv : ArtinGaloisNs298.ConvexMeasureSitesNs 6 g M) (φ : CoreArithmeticNs1898 𝒮 ⟨r, 𝔲, 𝒟, B⟩) (scheme_eq_lem_284 : MixedShimuraBounds.CombinatoricsGraphNs938 ⟨r, 𝔲, 𝒟, B⟩ d)
    {B₂ : CoreArithmeticNs3622 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : MatrixLinearNs806.MatrixLinearStruct24 e) (polynomialRingsDef_692 : MixedShimuraBounds.MatrixLinearNs2200 B₂ d) : CoreArithmeticNs1612 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((𝒮.C B.D).θ M)) 𝔲
      (fun s : {s : B.P r // PolynomialRingsNs1604 d s} => IsMatrixLinearExistsPred64 e 𝔲 s.1) d (Φ d) := fun n β f e0 core_arithmetic_exists_lem_920 hf ⟨s, hs⟩ _ N F WittSubspaceWeightNs10 hF hc => by
  have IsMatrixSumEqPred2 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲 := 𝒟.symm
  obtain ⟨E₂, e₂, q₂⟩ := y₀.pd B.E B.E
  obtain ⟨absDef_436, -⟩ := two g r B B B₂ e E₂ e₂ q q₂
  choose! l mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', x, x1, rfl, u, core_arithmetic_le_lem_5742, wittMvpolyPolyDef_84⟩ := h g M lv _ φ d scheme_eq_lem_284 B₂ e s q polynomialRingsDef_692 hs.1 hs.2 n β N F l f e0 core_arithmetic_exists_lem_920 WittSubspaceWeightNs10 hf
    (fun p m => ⟨(hF p m).1.1, (hF p m).1.2, mvpoly_poly_eq_lem_1986 p m, polynomial_rings_eq_lem_4406 p m, (hF p m).2.1⟩) hc
  change ℂ → B.P r at x
  change B.P r at p'
  change combinatoricsGraphDef_306 e s (x 0) ∈ submoduleAbsDef (l p') (combinatoricsGraphDef_306 e s p') at u
  refine ⟨x, x1, m, core_arithmetic_le_lem_5742, fun k v w => ?_⟩
  have L := (l1 _ (r + r) B₂).2
  have ad := (((L _ _).1 (mvpoly_poly_eq_lem_1986 p' m')).2 _).1 u
  obtain ⟨polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := (L _ _).1 ad
  obtain ⟨v3, matrix_linear_le_lem_1238⟩ := matrix_linear_eq_lem_10312 a v (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 IsMatrixSumEqPred2 _ (hF _ m).1.convex_measure_mem_lem_12).1).1
  obtain ⟨⟨k₂, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩, k₃, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ := And.intro (absDef_436 s hs.convex_measure_mem_lem_12 k _ v) (absDef_436 s hs.convex_measure_mem_lem_12 _ _ v3)
  obtain ⟨v1, v2⟩ := matrix_linear_eq_lem_10312 a linear_recurrence_eq_lem_486 polynomial_rings_not_lem_24
  refine tendsto_exists_of_mono_lem_8 (wittMvpolyPolyDef_84 k₂ linear_recurrence_eq_lem_486 fun t o => linear_recurrence_eq_lem_500.ge ⟨_, w t o, rfl⟩) (Nat.add_le_add_left ((polynomial_rings_le_lem_1016 l1 v1 linear_recurrence_eq_lem_320 ?_).trans linear_recurrence_eq_lem_372.le) 1)
  rw [v2, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_844, matrix_linear_le_lem_1238, ← statement_type_bridge a l1 IsMatrixSumEqPred2 (hF _ m').1.convex_measure_mem_lem_12 (polynomial_rings_eq_lem_3516 p' m' _ (hF _ m).1.convex_measure_mem_lem_12 ad) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  rintro _ ⟨⟨o, matrix_linear_le_lem_2040, rfl⟩, polynomial_rings_le_lem_1078⟩
  exact ⟨o, ⟨matrix_linear_le_lem_2040, polynomial_rings_eq_lem_3516 p' m' o ((((l1 g r B).2 _ _).2 v).2.1 matrix_linear_le_lem_2040) ((convexMeasureDef_106 _).1 polynomial_rings_le_lem_1078)⟩, rfl⟩
include x₀ poly_exists_lem_24
theorem combinatorics_graph_prop_lem_174 (h3 : 3 ∣ M) {c₀ 𝒯} (hg : OptimalSubvarieties.CoreArithmeticNs3170 g M c₀ 𝒯) (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (M0 : 0 < M) {η : B.P r → κ → ℂ} {Θ : B.P r → κ' → ℂ}
    (mvpolyPolyDef_182 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, ConvexMeasureNs1122 (Θ x) (Θ z) ↔ z ∈ abelian_heights_le_lem_94 M (submoduleAbsDef (subsetEqualIndicator g 𝔲, ⊥) x))
    (core_arithmetic_eq_lem_10620 : ∀ p ∈ B.X r, dim (B.X r) (polynomial_rings_iff_lem_218 Θ) (coreArithmeticDef_62 M 𝔲 p) + Module.finrank ℚ 𝔲 = finrankDef_12 (tensorLiouvilleDef_70 𝔲 p) p)
    (co : ∀ γ, MatrixLinearNs1276 γ → ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, CoreArithmeticNs262 (B.X r) (polynomial_rings_iff_lem_218 Θ) fun x z => x ∈ B.X r ∧ z = matrix_linear_eq_lem_120 γ δ x)
    (ju : ∀ V (Z : OptimalSubvarieties.CoreArithmeticStepNs2 g r M 𝔲) (x : ℂ → B.P r), Closed2 (B.X r) (polynomial_rings_iff_lem_218 Θ) V → ArtinGaloisNs2220 x → (x 0).1 ∈ Z.CoreArithmeticNs16 →
      (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) → (∀ l, ArtinGaloisNs1668 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleAbsDef l (x 0)) →
        IsMvpolyPolyMatrixExistsPred142 (1 + finrankDef_12 (l ⊓ tensorLiouvilleDef_70 𝔲 (x 0)) (x 0)) fun t => diff_deriv_eq_lem (x t)) → CoreArithmeticNs78 (B.X r) Θ (coreArithmeticDef_62 M 𝔲) V (x 0))
    (red : ∀ z ∈ B.X r, ∃ γ, MatrixLinearNs1276 γ ∧ ∃ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, PolynomialRingsNs1604 d (matrix_linear_eq_lem_120 γ δ z)) {Γ : Finset (MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r))}
    (hΓ : ∀ γ, MatrixLinearNs1276 γ → ∃ γ' ∈ Γ, MatrixLinearNs1276 γ' ∧ γ'⁻¹ * γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) {T : Finset (matrixLinearDef_768 B.D.n)}
    (t2 : ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ δ' ∈ T, δ' ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ δ'⁻¹ * δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M) {C ω : ℕ}
    (nu : Γ.card * T.card * Fintype.card (OptimalSubvarieties.complexAnalyticDef_96 r → MatrixLinearNs2372.MatrixLinearNs1568 g M) * C * 3 ≤ ω) {V} (hV : Closed2 (B.X r) (polynomial_rings_iff_lem_218 Θ) V)
    (core_arithmetic_eq_lem_15206 : ∀ γ, MatrixLinearNs1276 γ → ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ Z : OptimalSubvarieties.CoreArithmeticStepNs2 g r M 𝔲, (∀ i, (Z.β' i).degree = 4 * M) → ∃ (β : Type) (f : β → MvPolynomial κ ℂ),
      (∀ k, PolynomialRingsNs232 Set.univ d (f k)) ∧ ∀ z ∈ B.X r, (∀ k, eval (η z) (f k) = 0) ↔ z ∈ matrix_linear_eq_lem_120 γ δ '' V ∧ z.1 ∈ Z.Z)
    {Q : S → ℕ → B.P r → Prop} (hC : CoreArithmeticNs1612 η 𝔲 Q d C) (e : ℕ) {n : ℕ} (n0 : 0 < n) (nd : (e + 1) * n ≤ d) (s) (k N : ℕ) (Y : ℝ)
    (F : Finset (B.P r)) (MatrixLinearNs1718 : 1 ≤ Y) (h_step_hyp_23068 : N ≤ Y) (h1 : ∀ p ∈ F, p ∈ V ∧ dim (B.X r) (polynomial_rings_iff_lem_218 Θ) (coreArithmeticDef_62 M 𝔲 p) = k ∧
      ∀ z ∈ submoduleAbsDef (subsetEqualIndicator g 𝔲, ⊥) p, ∀ γ, MatrixLinearNs1276 γ → ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, Q s ((N + 2) ^ (e + 1)) (matrix_linear_eq_lem_120 γ δ z))
    (h2 : ∀ p ∈ F, ∀ q ∈ F, ConvexMeasureNs1122 (Θ p) (Θ q) → p = q) (h4 : ω * Y ^ (1 / (n : ℝ)) < F.card) : ∃ p ∈ F, CoreArithmeticNs78 (B.X r) Θ (coreArithmeticDef_62 M 𝔲) V p := by
  classical
  have coreArithmeticDef_2492 := a.b.val_fld_5832 g r M c₀ 𝒯 hg
  have tr : ∀ γ, MatrixLinearNs1276 γ → ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ W, Closed2 (B.X r) (polynomial_rings_iff_lem_218 Θ) W → Closed2 (B.X r) (polynomial_rings_iff_lem_218 Θ) (matrix_linear_eq_lem_120 γ δ '' W) ∧
      (Subvariety (B.X r) (polynomial_rings_iff_lem_218 Θ) W → Subvariety (B.X r) (polynomial_rings_iff_lem_218 Θ) (matrix_linear_eq_lem_120 γ δ '' W)) ∧
        dim (B.X r) (polynomial_rings_iff_lem_218 Θ) (matrix_linear_eq_lem_120 γ δ '' W) = dim (B.X r) (polynomial_rings_iff_lem_218 Θ) W := fun γ i δ d W hW => by
    obtain ⟨a1, -, -, a2, a3⟩ := (a.G.f.val_fld_874 _ _ _ _ (co γ i δ d)).2 W hW
    rw [show IsAbsExistsPred156 (fun x z => x ∈ B.X r ∧ z = matrix_linear_eq_lem_120 γ δ x) W = matrix_linear_eq_lem_120 γ δ '' W from Set.ext fun T' => exists_congr
      fun T => and_congr_right fun h => (and_iff_right (artin_galois_subset_lem_16 hW h)).trans eq_comm] at a1 a2 a3
    exact ⟨a1, a2, congrArg sSup a3⟩
  have mm := fun γ i δ d x h => artin_galois_mem_lem_78 (γ := γ) (δ := δ) (x := x) (B := B) poly_exists_lem_24 l1 D.symm i d h
  have s2 := (a.b.val_fld_2866 g r M c₀ 𝒯 hg 𝔲 D).2
  choose Z₀ core_arithmetic_le_lem_1694 y2 using OptimalSubvarieties.C.deg_ne_zero_lem (g := g) (M := M) D.symm
  choose Z h_val_hyp_172 IsConvexMeasureExistsPred82 using fun (γ : Γ.filter MatrixLinearNs1276) (o : OptimalSubvarieties.complexAnalyticDef_96 r → MatrixLinearNs2372.MatrixLinearNs1568 g M) => OptimalSubvarieties.MatrixLinearNs1036.deg_mem_lem a.G a.l (OptimalSubvarieties.MatrixLinearNs1036.val_iff_lem_12 a.G a.l a.b) M0
    (dvd_trans ⟨2, rfl⟩ hg.polynomial_rings_prop_lem_952.2.1) coreArithmeticDef_2492 (Z₀ o) (Finset.mem_filter.1 γ.2).2
  obtain ⟨⟨⟨γ₀, δ₀⟩, h_eq_hyp_7248⟩, F', u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := OptimalSubvarieties.N.sum_le_of_card_lem_18 (β := (Γ.filter MatrixLinearNs1276 × T.filter (· ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3)) × (OptimalSubvarieties.complexAnalyticDef_96 r → MatrixLinearNs2372.MatrixLinearNs1568 g M))
    (y := (((N + 2) ^ (e + 1) : ℕ) : ℝ) ^ (1 / (((e + 1) * n : ℕ) : ℝ))) (fun _ => (C : ℝ)) (fun i p => ∃ q ∈ B.X r,
      ConvexMeasureNs1122 (Θ p) (Θ q) ∧ finrankDef_12 (tensorLiouvilleDef_70 𝔲 q) q = finrankDef_12 (tensorLiouvilleDef_70 𝔲 p) p ∧ (matrix_linear_eq_lem_120 i.1.1.1 i.1.2.1 q).1 ∈ (Z i.1.1 i.2).CoreArithmeticNs16 ∩ (Z i.1.1 i.2).Z ∧
        PolynomialRingsNs1604 d (matrix_linear_eq_lem_120 i.1.1.1 i.1.2.1 q) ∧ Q s ((N + 2) ^ (e + 1)) (matrix_linear_eq_lem_120 i.1.1.1 i.1.2.1 q)) (fun p hp => by
    obtain ⟨a1, -, a3⟩ := h1 p hp
    have m := artin_galois_subset_lem_16 hV a1
    choose o ho using (coreArithmeticDef_2492.off _ m.1).2
    obtain ⟨polynomial_rings_eq_lem_3516, -, -, _, -, polynomial_rings_exists_lem_690⟩ := s2 _ _ (y2 o _ m.1 ho)
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ : ∃ z ∈ submoduleAbsDef (subsetEqualIndicator g 𝔲, ⊥) p, z.1 ∈ (Z₀ o).Z := ⟨(_, p.2), ⟨(((a.l.val_fld_3830 g r).2.2 _ m.1).2.2.2.2.2 𝔲 D.symm).2.2.2.ge
      ⟨_, (polynomial_rings_exists_lem_690.self_of_nhdsWithin m.1).1, rfl⟩, Set.mem_of_eq_of_mem (congrArg (fun τ => MatrixLinearNs806.card_abs_prod_le_lem B.e (B.π τ) p.2)
        (by ext i j; simp [OptimalSubvarieties.tau_2, OptimalSubvarieties.IsMatrixCoeffMatrixEqZeroPred])) (WittSubspaceNs26.matrix_linear_mem_lem_1500 (matrix_linear_mem_lem_328 m))⟩, (polynomial_rings_exists_lem_690.self_of_nhdsWithin m.1).2⟩
    obtain ⟨matrix_linear_mem_lem_616, -, polynomialRingsDef_754⟩ := core_arithmetic_prop_lem_1610 a l1 D.symm m matrix_linear_mem_lem_1776
    obtain ⟨γ, g1, δ, g2, coreArithmeticDef_2204⟩ := red z matrix_linear_mem_lem_616
    obtain ⟨⟨γ', artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184⟩, δ', matrix_linear_eq_lem_266, matrix_linear_eq_lem_11610, finrank_eq_lem_10⟩ := And.intro (hΓ γ g1) (t2 δ g2)
    obtain ⟨witt_subspace_eq_lem_336, -, core_arithmetic_exists_lem_182⟩ := mm _ (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l artin_galois_eq_lem_4184) _ (core_arithmetic_le_lem_6248 x₀.lv _ h3 finrank_eq_lem_10) z matrix_linear_mem_lem_616
    have matrix_linear_ne_zero_lem_334 := IsConvexMeasureExistsPred82 ⟨γ', Finset.mem_filter.2 ⟨artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩⟩ o _ artin_galois_eq_lem_4184 _ ⟨polynomial_rings_eq_lem_3516 matrix_linear_mem_lem_1776.1, matrix_linear_ne_zero_lem_38⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩⟩, ⟨δ', Finset.mem_filter.2 ⟨matrix_linear_eq_lem_266, matrix_linear_eq_lem_11610⟩⟩), o), _, witt_subspace_eq_lem_336, (mvpolyPolyDef_182 p m _ witt_subspace_eq_lem_336).2 ⟨_, artin_galois_eq_lem_4184, _, finrank_eq_lem_10, z, matrix_linear_mem_lem_1776, rfl⟩, core_arithmetic_exists_lem_182.trans polynomialRingsDef_754, ?_⟩
    rw [← submodule_eq_lem_418 a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l artin_galois_eq_lem_4184) artin_galois_eq_lem_1364 _ _ matrix_linear_mem_lem_616]
    refine ⟨matrix_linear_ne_zero_lem_334, ?_⟩
    rw [mul_inv_cancel_left, mul_inv_cancel_left]
    exact ⟨coreArithmeticDef_2204, a3 z matrix_linear_mem_lem_1776 γ g1 δ g2⟩) (lt_of_le_of_lt (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_left (IsMvpolyPolyCoeffEventuallyPred n0 MatrixLinearNs1718 h_step_hyp_23068) (Nat.cast_nonneg _)).trans ?_
      rw [← mul_assoc, show (3 : ℝ) = (3 : ℕ) by norm_num, ← Nat.cast_mul, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right C (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Finset.card_filter_le _ _) (Finset.card_filter_le _ _))))).trans nu)) (Real.rpow_nonneg (by linarith) _)) h4)
  choose! q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 polynomial_rings_eq_lem_2634 core_arithmetic_eq_lem_8902 using core_arithmetic_eq_lem_20322
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := And.intro (Finset.mem_filter.1 γ₀.2).2 (Finset.mem_filter.1 δ₀.2).2
  have coreArithmeticDef_584 := fun p m => h1 p (u1 m)
  obtain ⟨β, f, f1, f2⟩ := core_arithmetic_eq_lem_15206 _ core_arithmetic_le_lem_4728 _ core_arithmetic_le_lem_2850 (Z γ₀ h_eq_hyp_7248) fun i => (h_val_hyp_172 _ _ i).trans (by rw [core_arithmetic_le_lem_1694, mul_one])
  obtain ⟨x, v1, v2, v3, matrix_linear_le_lem_1238⟩ := hC _ β f (Nat.mul_pos e.succ_pos n0) nd f1 s (k + Module.finrank ℚ 𝔲) _
    (F'.image fun p => matrix_linear_eq_lem_120 γ₀.1 δ₀.1 (q p)) (Nat.one_le_pow _ _ (by omega)) (Finset.forall_mem_image.2 fun p m => ⟨polynomial_rings_eq_lem_2634 p m,
      (f2 _ (polynomial_rings_eq_lem_2634 p m).convex_measure_mem_lem_12).2 ⟨⟨_, witt_subspace_mem_lem_272 hV (coreArithmeticDef_584 p m).1 (witt_subspace_eq_lem_336 p m) (core_arithmetic_exists_lem_182 p m), rfl⟩, (core_arithmetic_exists_lem_1208 p m).2⟩,
      by rw [(mm _ core_arithmetic_le_lem_4728 _ core_arithmetic_le_lem_2850 _ (witt_subspace_eq_lem_336 p m)).2.2, matrix_linear_ne_zero_lem_334 p m, ← core_arithmetic_eq_lem_10620 p (artin_galois_subset_lem_16 hV (coreArithmeticDef_584 p m).1), (coreArithmeticDef_584 p m).2.1], core_arithmetic_eq_lem_8902 p m⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (u1 hp) p' (u1 hp') (by
        obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩ := core_arithmetic_exists_lem_182 p hp
        obtain ⟨b', polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrix_linear_eq_lem_3008 (core_arithmetic_exists_lem_182 p' hp')
        rw [← norm_exists_lem_180 a core_arithmetic_le_lem_4728 δ₀.1 (witt_subspace_eq_lem_336 p' hp'), ← show _ = matrix_linear_eq_lem_120 _ _ (q p') from e, norm_exists_lem_180 a core_arithmetic_le_lem_4728 _ (witt_subspace_eq_lem_336 p hp), mvpoly_poly_eq_lem_1986, smul_smul] at polynomial_rings_eq_lem_3516
        exact ⟨_, mul_ne_zero polynomial_rings_eq_lem_4406 matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_3516⟩)])
  obtain ⟨p, m, e0⟩ := Finset.mem_image.1 v2
  have c1 := (tr _ core_arithmetic_le_lem_4728 _ core_arithmetic_le_lem_2850 V hV).1
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112⟩ := ju _ (Z γ₀ h_eq_hyp_7248) x c1 v1 (e0 ▸ (core_arithmetic_exists_lem_1208 p m).1) (fun t o => (f2 _ (matrix_linear_mem_lem_678 v1 t o)).1 (v3 t o)) matrix_linear_le_lem_1238
  obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := tr _ (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l core_arithmetic_le_lem_4728) _ (inv_mem core_arithmetic_le_lem_2850) W abelianHeightsDef_260.1
  have pm := artin_galois_subset_lem_16 hV (coreArithmeticDef_584 p m).1
  refine ⟨p, u1 m, _, mvpoly_poly_eq_lem_1986 abelianHeightsDef_260, witt_subspace_mem_lem_272 (mvpoly_poly_eq_lem_1986 abelianHeightsDef_260).1 ⟨_, complexAnalyticDef_38, e0 ▸ norm_exists_lem_180 a core_arithmetic_le_lem_4728 _ (witt_subspace_eq_lem_336 p m)⟩ pm (matrix_linear_eq_lem_3008 (core_arithmetic_exists_lem_182 p m)),
    Set.image_subset_iff.2 fun z o => (complexAnalyticDef_128 o).elim fun z' h => ?_, complexAnalyticDef_66.trans polynomial_rings_eq_lem_4406.ge, Set.forall_mem_image.2 fun z o => ?_⟩
  · rw [Set.mem_preimage, ← h.2, norm_exists_lem_180 a core_arithmetic_le_lem_4728 _ (artin_galois_subset_lem_16 hV h.1)]
    exact h.1
  · obtain ⟨polynomial_rings_eq_lem_3516, -, polynomial_rings_exists_lem_690⟩ := mm _ (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l core_arithmetic_le_lem_4728) _ (inv_mem core_arithmetic_le_lem_2850) z (artin_galois_subset_lem_16 abelianHeightsDef_260.1 o)
    have core_arithmetic_le_lem_4402 := (mm _ core_arithmetic_le_lem_4728 _ core_arithmetic_le_lem_2850 _ (witt_subspace_eq_lem_336 p m)).2.2
    rw [e0] at core_arithmetic_le_lem_4402
    have := And.intro (And.intro (core_arithmetic_eq_lem_10620 _ polynomial_rings_eq_lem_3516) (core_arithmetic_eq_lem_10620 z (artin_galois_subset_lem_16 abelianHeightsDef_260.1 o))) (And.intro (And.intro (core_arithmetic_eq_lem_10620 p pm) (core_arithmetic_eq_lem_10620 _ (artin_galois_subset_lem_16 abelianHeightsDef_260.1 complexAnalyticDef_38)))
      (And.intro (h_le_hyp_11112 z o) (matrix_linear_ne_zero_lem_334 p m)))
    omega
end MixedShimura.J
