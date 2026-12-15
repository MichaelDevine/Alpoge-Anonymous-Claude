import Proofs.CombinatoricsGraph.ArtinGaloisNs2082MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AbelianHeightsNs516.PolynomialRingsNs1318
open Matrix PureShimura MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs1136 B.ArtinGaloisNs2082 MvPolynomial
variable {D : PolynomialRingsNs280} {Γ Λ : Subgroup (matrixLinearDef_768 D.n)} {k j r : ℕ} {f : MatrixLinearNs718 D.L D.y₀ → ℂ} {θ : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ} {J J' : IsPolynomialRingsEqPred490 D.n ℝ}
  {B B' : MatrixLinearNs718 D.L D.y₀}
variable (Γ k) in
def MatrixLinearNs20 : Submodule ℂ (MatrixLinearNs718 D.L D.y₀ → ℂ) where
  carrier := {f | IsForm D.L D.y₀ Γ k f}
  add_mem' := combinatorics_graph_eq_lem_4378
  zero_mem' := core_arithmetic_eq_zero_lem_604
  smul_mem' := fun c f h => by
    have := combinatorics_graph_eq_lem_1122 (f := fun _ => c) (k := 0) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖c‖ ^ 2, fun _ _ _ => by simp⟩ h
    rw [zero_add] at this
    exact this
theorem val_le_lem_24 (l : Λ ≤ Γ) (h : IsForm D.L D.y₀ Γ k f) : IsForm D.L D.y₀ Λ k f := ⟨h.1, h.2, fun γ u => h.3 γ (l u), h.4⟩
theorem polynomial_rings_eq_of_mvpoly_poly_lem_298 (h : ∀ i, IsForm D.L D.y₀ Γ k (θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous j) :
    IsForm D.L D.y₀ Γ (k * j) fun B => eval (θ · B) P := by
  rw [show (fun B => eval (θ · B) P) = ∑ m ∈ P.support, P.coeff m • ∏ i ∈ m.support, θ i ^ m i from funext fun B => by simp [eval_eq]]
  refine (MatrixLinearNs20 Γ (k * j)).sum_mem fun m u => (MatrixLinearNs20 Γ _).smul_mem _ ?_
  rw [← show ∑ i ∈ m.support, m i = j from by_contra fun z => mem_support_iff.1 u (p.coeff_eq_zero z), Finset.mul_sum]
  exact sum_prod_mem_lem_116 _ fun i => abs_sum_prod_mem_lem_16 (h i) _
def MatrixLinearNs1620 (f : MatrixLinearNs718 D.L D.y₀ → ℂ) (J : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∀ B, IsFrame D.L D.y₀ J B → f B = 0
theorem coreArithmeticDef_72 (lv : F.CanonicalHeights) (l : Λ ≤ Γ) (g : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1) (h : (Λ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 1)).FiniteIndex) : SchemesCurvesGaloisNs D.L D.y₀ Γ :=
  ⟨fun _ u => AbelianHeightsNs16.polynomial_rings_eq_lem_90 lv (g u), _, Set.finite_range fun q : D.core_arithmetic_eq_of_matrix_lem_476 1 ⧸ Λ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 1) => q.out.1, fun γ u =>
    ⟨_, ⟨(⟨γ, AbelianHeightsNs16.matrix_linear_iff_lem_886 lv u⟩ : D.core_arithmetic_eq_of_matrix_lem_476 1), rfl⟩, l (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)))⟩⟩
theorem fin (lv : F.CanonicalHeights) (polynomial_rings_iff_lem_218 : AbelianHeightsNs16.MvpolyPolyCoeffStruct60) (deriv_norm_integral_le_lem : PureShimuraBounds.B.CombinatoricsGraphNs734) (a : SchemesCurvesGaloisNs D.L D.y₀ Γ) {ι : Type} (g : ι → MatrixLinearNs718 D.L D.y₀ → ℂ)
    (h : ∀ i, ∃ k, IsForm D.L D.y₀ Γ k (g i)) : ∃ s : Set ι, s.Finite ∧ ∀ J ∈ D.X, (∀ i ∈ s, MatrixLinearNs1620 (g i) J) → ∀ i, MatrixLinearNs1620 (g i) J := by
  obtain ⟨_, ⟨s, u, rfl⟩, m⟩ := (deriv_norm_integral_le_lem D Γ a).1.wf ((fun s : Set ι => {J ∈ D.X | ∀ i ∈ s, MatrixLinearNs1620 (g i) J}) '' {s | s.Finite})
    ⟨_, ∅, Set.finite_empty, rfl⟩ (Set.forall_mem_image.2 fun s _ => (polynomial_rings_iff_lem_218 D Γ (fun γ u => AbelianHeightsNs16.matrix_linear_iff_lem_886 lv (a.1 γ u)) _).1
      ⟨g '' s, Set.forall_mem_image.2 fun i _ => h i, Set.ext fun J => and_congr_right fun _ =>
        ⟨fun z => Set.forall_mem_image.2 z, fun z i v => z _ ⟨i, v, rfl⟩⟩⟩)
  exact ⟨s, u, fun J x y i => (m ⟨insert i s, u.insert i, rfl⟩ (fun _ z => ⟨z.1, fun i v => z.2 i (.inr v)⟩) ⟨x, y⟩).2 i (.inl rfl)⟩
variable (fr : AbelianHeightsNs16.IsMatrixLinearExistsPred404)
include fr
theorem IsCoreArithmeticEqPred2 (u : IsFrame D.L D.y₀ J B) (v : IsFrame D.L D.y₀ J B') (k : ℕ) : ∃ s : ℂ, s ≠ 0 ∧ ∀ Γ f, IsForm D.L D.y₀ Γ k f → f B' = s * f B := by
  obtain ⟨B₀, T, d, _, -, -, -, h⟩ := fr D
  obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, -⟩ := ((h J u.1).2.2.2.2.2 B u).2
  obtain ⟨w', complexAnalyticDef_38, complexAnalyticDef_128, -⟩ := ((h J u.1).2.2.2.2.2 B' v).2
  refine ⟨w.det ^ k / w'.det ^ k, div_ne_zero (pow_ne_zero k polynomial_rings_lt_lem_158) (pow_ne_zero k complexAnalyticDef_38), fun Γ f a => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero k complexAnalyticDef_38), mul_comm (w.det ^ k)]
  exact ((congrArg (f · * _) complexAnalyticDef_128).trans (a.wt _ _ (h J u.1).1 w' complexAnalyticDef_38)).trans ((congrArg (f · * _) abelianHeightsDef_260).trans (a.wt _ _ (h J u.1).1 w polynomial_rings_lt_lem_158)).symm
variable (h : ∀ i, IsForm D.L D.y₀ Γ k (θ i))
include h
theorem matrix_linear_ne_zero_lem_838 (u : IsFrame D.L D.y₀ J B) {x} : x ∈ cone_2 D.L D.y₀ θ {J} ↔ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B :=
  ⟨by
    rintro ⟨_, rfl, B', v, s, s0, rfl⟩
    obtain ⟨t, t0, e⟩ := IsCoreArithmeticEqPred2 fr u v k
    exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => by rw [e Γ _ (h i), mul_assoc]⟩, fun e => ⟨J, rfl, B, u, e⟩⟩
theorem convex_measure_lt_of_zmod_lem_2 (σ : ℂ ≃+* ℂ) (u : IsFrame D.L D.y₀ J B) (v : IsFrame D.L D.y₀ J' B') {s : ℂ} (s0 : s ≠ 0) (e : ∀ i, σ (θ i B) = s * θ i B') :
    (σ ∘ ·) '' cone_2 D.L D.y₀ θ {J} = cone_2 D.L D.y₀ θ {J'} := Set.ext fun x => by
  simp only [Set.mem_image, matrix_linear_ne_zero_lem_838 fr h u, matrix_linear_ne_zero_lem_838 fr h v]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, t0, rfl⟩, rfl⟩
    exact ⟨σ t * s, mul_ne_zero (by simpa using t0) s0, funext fun i => by simp [e, mul_assoc]⟩
  · rintro ⟨t, t0, rfl⟩
    exact ⟨_, ⟨σ.symm (t * s⁻¹), by simp [t0, s0], rfl⟩, funext fun i => by simp [e, mul_assoc, s0]⟩
end PureShimuraBounds.AbelianHeightsNs516.PolynomialRingsNs1318
