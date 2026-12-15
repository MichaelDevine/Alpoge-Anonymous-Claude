module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs2214
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1838
open MvPolynomial

variable (S : MatrixLinearNs708)

theorem polynomial_rings_exists_lem_88 {H₀ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)} (hfi : (H₀.addSubgroupOf ⊤).FiniteIndex) :
    ∃ R : Set (S.G.CoreArithmeticNs62 S.E), R.Finite ∧ ∀ p, ∃ c ∈ R, -c + p ∈ H₀ := by
  have : Finite (↥(⊤ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)) ⧸ H₀.addSubgroupOf ⊤) :=
    AddSubgroup.finite_quotient_of_finiteIndex
  refine ⟨Set.range fun a : ↥(⊤ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)) ⧸ H₀.addSubgroupOf ⊤ =>
    ((Quotient.out a : ↥(⊤ : AddSubgroup (S.G.CoreArithmeticNs62 S.E))) : S.G.CoreArithmeticNs62 S.E), Set.finite_range _, fun p => ?_⟩
  let a : ↥(⊤ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)) ⧸ H₀.addSubgroupOf ⊤ :=
    QuotientAddGroup.mk ⟨p, AddSubgroup.mem_top p⟩
  refine ⟨_, ⟨a, rfl⟩, ?_⟩
  have h : (QuotientAddGroup.mk (Quotient.out a) : ↥(⊤ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)) ⧸ H₀.addSubgroupOf ⊤) =
      QuotientAddGroup.mk ⟨p, AddSubgroup.mem_top p⟩ := Quotient.out_eq a
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
  simpa using h

theorem polynomial_rings_exists_lem_202 {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.CoreArithmeticNs62 K₀} (IsConvexMeasureExistsPred82 : S.abelianHeightsDef_224 Z = Set.univ) {R : Set (S.G.CoreArithmeticNs62 S.E)} (hR : R.Finite)
    (A : S.G.CoreArithmeticNs62 S.E → Set (S.G.CoreArithmeticNs62 S.E)) (hcov : ∀ p, ∃ c ∈ R, p ∈ A c) : ∃ c ∈ R, S.IsMvpolyPolyEqZeroPred46 (A c) Z := by
  classical
  by_contra hno
  push Not at hno
  have hq : ∀ c ∈ R, ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p ∈ A c, aeval p.1.rep q = 0) ∧ aeval Z.1.rep q ≠ 0 := by
    intro c hc
    have h := hno c hc
    unfold MatrixLinearNs708.IsMvpolyPolyEqZeroPred46 at h
    push Not at h
    exact h
  choose! q e h_step_hyp_14030 hqv h_exp_le_hyp_120 using hq
  have core_arithmetic_eq_lem_7230 : S.IsMvpolyPolyEqZeroPred46 Set.univ Z := IsConvexMeasureExistsPred82 ▸ (MatrixLinearNs708.matrix_linear_iff_lem_322 S Z Z).2 fun _ _ _ h => h
  have h0 := core_arithmetic_eq_lem_7230 (∏ c ∈ hR.toFinset, q c) (∑ c ∈ hR.toFinset, e c)
    (IsHomogeneous.prod _ _ _ fun c hc => h_step_hyp_14030 c (hR.mem_toFinset.1 hc)) fun p _ => by
      obtain ⟨c, hc, hcp⟩ := hcov p
      rw [map_prod]
      exact Finset.prod_eq_zero (hR.mem_toFinset.2 hc) (hqv c hc p hcp)
  rw [map_prod] at h0
  exact (Finset.prod_ne_zero_iff.2 fun c hc => h_exp_le_hyp_120 c (hR.mem_toFinset.1 hc)) h0

theorem polynomial_rings_prop_lem_654 (hCE : ArtinGaloisNs1264) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.CoreArithmeticNs62 K₀} (IsConvexMeasureExistsPred82 : S.abelianHeightsDef_224 Z = Set.univ) :
    MatrixLinearNs18 (⊤ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)) := by
  obtain ⟨H₀, -, hfi, log_height_le_lem_26, K₁, _, _, _, _, Z₀, -, h_le_hyp_14048⟩ := hCE S ⊤ fun _ _ => AddSubgroup.mem_top _
  obtain ⟨R, hR, hcov⟩ := polynomial_rings_exists_lem_88 S hfi
  obtain ⟨c, -, polynomial_rings_eq_lem_148⟩ := polynomial_rings_exists_lem_202 S IsConvexMeasureExistsPred82 hR (fun c => S.abelianHeightsDef_224 (Z₀ + S.const K₁ c)) fun p => by
    obtain ⟨c, hc, hcp⟩ := hcov p
    refine ⟨c, hc, ?_⟩
    rw [MatrixLinearNs708.ArtinGaloisNs2250.artin_galois_eq_lem_1690, h_le_hyp_14048, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact hcp
  have mvpoly_poly_submodule_exists_lem_6 := (MatrixLinearNs708.matrix_linear_iff_lem_322 S _ Z).1 polynomial_rings_eq_lem_148
  have hmem : ∀ p, -c + p ∈ H₀ := fun p => by
    have h_step_hyp_16092 : p ∈ S.abelianHeightsDef_224 Z := IsConvexMeasureExistsPred82 ▸ Set.mem_univ p
    have hp : p ∈ S.abelianHeightsDef_224 (Z₀ + S.const K₁ c) := fun q e hq h => h_step_hyp_16092 q e hq (mvpoly_poly_submodule_exists_lem_6 q e hq h)
    rw [MatrixLinearNs708.ArtinGaloisNs2250.artin_galois_eq_lem_1690, h_le_hyp_14048, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hp
    exact hp
  have core_arithmetic_eq_lem_7230 : ∀ p, p ∈ H₀ := fun p => by
    have h := H₀.sub_mem (hmem p) (hmem 0)
    rwa [add_zero, add_sub_cancel_left] at h
  intro m hm s _
  obtain ⟨s', -, hs'⟩ := log_height_le_lem_26 m hm s (core_arithmetic_eq_lem_7230 s)
  exact ⟨s', AddSubgroup.mem_top s', hs'⟩

theorem polynomial_rings_prop_lem_300 (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E) (p : S.G.CoreArithmeticNs62 S.E) :
    S.Integral O p := by
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (p.1.rep l)) Finset.univ_nonempty
  have coeff_ne_zero_of_val_lem : p.1.rep o ≠ 0 := by
    intro h0
    apply (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p).matrix_linear_ne_zero_lem_18
    funext l
    have h := ho l (Finset.mem_univ l)
    rw [h0, map_zero] at h
    exact (Valuation.zero_iff _).1 (le_antisymm h zero_le)
  refine (MatrixLinearNs708.artin_galois_mem_lem_652 S O (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p)).2 ⟨o, hΛ o, coeff_ne_zero_of_val_lem, fun l => ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (ho l (Finset.mem_univ l)) zero_le

end Corollaries.LogCotangent.PolynomialRingsNs1838
