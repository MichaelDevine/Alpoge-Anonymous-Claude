import Proofs.PolynomialRings.AbelianSettingMatrixLinearNs134

namespace AbelianSetting

namespace MatrixLinearNs2172

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries.LogCotangent

variable {K : Ground} {A : AbelianVariety K} {r n : ℕ} {c : A.WittSubspaceNs1084 (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : PolynomialRingsNs1216 ρ} {G : ω.PolynomialRingsNs1508}
  {f : Additive (A.CoreArithmeticNs62 (algebraMap K Algebraic2)) ≃+ G.CoreArithmeticNs62 Algebraic2}

theorem polynomial_rings_iff_lem_156 (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).ConvexMeasureNs74 x ↔ c.SchemesCurvesNs798 P x) (y : Fin (r + 1) → Algebraic2) :
    (∃ P, c.SchemesCurvesNs798 P y) ↔ MatrixLinearNs134 ρ y := by
  constructor
  · rintro ⟨P, hP⟩
    have h := (hf P y).2 hP
    exact ⟨PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.matrix_linear_ne_zero_lem_18 h, PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 hρ h⟩
  · rintro ⟨hy, h_lt_hyp_1766⟩
    obtain ⟨o, ho⟩ := Function.ne_iff.1 hy
    obtain ⟨Q, hQ⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ h_lt_hyp_1766 ⟨o, hΛ o, ho⟩
    refine ⟨(f.symm Q).toMul, (hf _ y).1 ?_⟩
    have e : f (.ofMul (f.symm Q).toMul) = Q := f.apply_symm_apply Q
    rw [e]
    exact hQ

theorem matrix_linear_exists_lem_1376 (hf : ∀ P x, (f (.ofMul P)).ConvexMeasureNs74 x ↔ c.SchemesCurvesNs798 P x)
    (P : A.CoreArithmeticNs62 (algebraMap K Algebraic2)) : ∃ y, c.SchemesCurvesNs798 P y :=
  ⟨_, (hf P _).1 (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (f (.ofMul P)))⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_532 (core_arithmetic_eq_lem_16682 : SchemesCurvesNs708) (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).ConvexMeasureNs74 x ↔ c.SchemesCurvesNs798 P x) {Y : Set A.X.left} (hY : IsClosed Y)
    (h_le_hyp_6506 : IsIrreducible Y) (S : Set (MvPolynomial (Fin (r + 1)) K))
    (h_mem_hyp_274 : ∀ P y, c.SchemesCurvesNs798 P y → (Set.range P.left ⊆ Y ↔ ∀ p ∈ S, aeval y p = 0)) :
    IsMvpolyPolyPropPred50 ρ S Algebraic2 := by
  obtain ⟨witt_subspace_eq_zero_lem_174, h_cont_eq_hyp⟩ := core_arithmetic_eq_lem_16682 K A r c
  have matrix_linear_exists_lem_288 : ∀ y : Fin (r + 1) → Algebraic2, IsMvpolyPolyPropPred232 ρ S y → ∃ P, c.SchemesCurvesNs798 P y ∧ Set.range P.left ⊆ Y := by
    intro y hy
    obtain ⟨P, hP⟩ := (polynomial_rings_iff_lem_156 hρ hΛ hf y).2 hy.1
    exact ⟨P, hP, (h_mem_hyp_274 P y hP).2 hy.2⟩
  refine ⟨?_, fun p q a b hp hq hpq => ?_⟩
  · by_contra hno
    push_neg at hno
    obtain ⟨x, hx⟩ := h_le_hyp_6506.nonempty
    have := h_cont_eq_hyp Y ∅ hY isClosed_empty fun P hP => by
      obtain ⟨y, hy⟩ := matrix_linear_exists_lem_1376 hf P
      exact absurd ⟨(polynomial_rings_iff_lem_156 hρ hΛ hf y).1 ⟨P, hy⟩, (h_mem_hyp_274 P y hy).1 hP⟩ (hno y)
    exact this hx
  · obtain ⟨PolynomialRingsNs1074, h_step_hyp_16092, hp'⟩ := witt_subspace_eq_zero_lem_174 p a hp
    obtain ⟨ArtinGaloisNs1780, h_step_hyp_58618, hq'⟩ := witt_subspace_eq_zero_lem_174 q b hq
    have hsub : Y ⊆ PolynomialRingsNs1074 ∪ ArtinGaloisNs1780 := h_cont_eq_hyp Y _ hY (h_step_hyp_16092.union h_step_hyp_58618) fun P hP => by
      obtain ⟨y, hy⟩ := matrix_linear_exists_lem_1376 hf P
      have h0 := hpq y ⟨(polynomial_rings_iff_lem_156 hρ hΛ hf y).1 ⟨P, hy⟩, (h_mem_hyp_274 P y hy).1 hP⟩
      rw [map_mul] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact ((hp' P y hy).2 h).trans Set.subset_union_left
      · exact ((hq' P y hy).2 h).trans Set.subset_union_right
    rcases isPreirreducible_iff_isClosed_union_isClosed.1 h_le_hyp_6506.isPreirreducible PolynomialRingsNs1074 ArtinGaloisNs1780 h_step_hyp_16092 h_step_hyp_58618 hsub with h | h
    · refine .inl fun y hy => ?_
      obtain ⟨P, hP, h_step_hyp_49020⟩ := matrix_linear_exists_lem_288 y hy
      exact (hp' P y hP).1 (h_step_hyp_49020.trans h)
    · refine .inr fun y hy => ?_
      obtain ⟨P, hP, h_step_hyp_49020⟩ := matrix_linear_exists_lem_288 y hy
      exact (hq' P y hP).1 (h_step_hyp_49020.trans h)

theorem irred_eq_lem_2 (A : AbelianVariety K) : IsIrreducible (Set.univ : Set A.X.left) := by
  haveI := A.integral
  haveI := GeometricallyIrreducible.irreducibleSpace_of_subsingleton A.X.hom
  exact IrreducibleSpace.isIrreducible_univ _

theorem polynomial_rings_prop_lem_1138 (core_arithmetic_eq_lem_16682 : SchemesCurvesNs708) (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).ConvexMeasureNs74 x ↔ c.SchemesCurvesNs798 P x) : IsMvpolyPolyPropPred50 ρ ∅ Algebraic2 :=
  polynomial_rings_prop_of_mvpoly_poly_lem_532 core_arithmetic_eq_lem_16682 hρ hΛ hf isClosed_univ (irred_eq_lem_2 A) ∅ fun _ _ _ => by simp

end MatrixLinearNs2172

end AbelianSetting
