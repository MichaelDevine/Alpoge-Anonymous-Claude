module

public import Proofs.CoreArithmetic.ArtinGaloisNs748CardLePred12

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs3676.CoreArithmeticNs3790

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

variable {𝔏 : Type*} [CoreArithmeticExtendNs4 𝔏] {X : Type*} [MetricSpace X]


variable (S : CoreArithmeticNs3676 𝔏 X)

theorem mono_exists_lem_14 (ConvexMeasureNs1540 : Set (FilteredRingGrading 𝔏)) (n : X) {k k' : ℕ} (h : k ≤ k') :
    S.coreArithmeticDef_120 ConvexMeasureNs1540 n k ⊆ S.coreArithmeticDef_120 ConvexMeasureNs1540 n k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans fun m hm => Or.inl hm

theorem core_arithmetic_subset_lem_42 (ConvexMeasureNs1540 : Set (FilteredRingGrading 𝔏)) {n m : X} {j : ℕ} (hm : m ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 n j) (i : ℕ) :
    S.coreArithmeticDef_120 ConvexMeasureNs1540 m i ⊆ S.coreArithmeticDef_120 ConvexMeasureNs1540 n (j + i) := by
  induction i with
  | zero =>
    intro μ hμ
    have h : μ = m := hμ
    subst h
    exact hm
  | succ i ih =>
    rintro μ (hμ | ⟨n', hn', z, hz, rfl⟩)
    · exact Or.inl (ih hμ)
    · exact Or.inr ⟨n', ih hn', z, hz, rfl⟩

theorem core_arithmetic_exists_lem_1300 {ConvexMeasureNs1540 : Set (FilteredRingGrading 𝔏)} {Λ μ : X} (hμ : μ ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 Λ 2) :
    μ = Λ ∨ (∃ z ∈ ConvexMeasureNs1540, μ = S.R Λ z) ∨ ∃ z ∈ ConvexMeasureNs1540, ∃ w ∈ ConvexMeasureNs1540, μ = S.R (S.R Λ z) w := by
  rcases hμ with (hμ | ⟨n', hn', z, hz, rfl⟩) | ⟨n', hn', w, hw, rfl⟩
  · exact Or.inl hμ
  · have h : n' = Λ := hn'
    subst h
    exact Or.inr (Or.inl ⟨z, hz, rfl⟩)
  · rcases hn' with hn' | ⟨n'', hn'', z, hz, rfl⟩
    · have h : n' = Λ := hn'
      subst h
      exact Or.inr (Or.inl ⟨w, hw, rfl⟩)
    · have h : n'' = Λ := hn''
      subst h
      exact Or.inr (Or.inr ⟨z, hz, w, hw, rfl⟩)

theorem abs_le_lem_290 {m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : FilteredRingGrading 𝔏} (hy : IsCardLePred12 y) :
    |S.b y m - S.b y m'| ≤ norm_integral_eq_of_measurable_lem y * dist m m' := by
  have h0 : IsCardLePred12 (0 : FilteredRingGrading 𝔏) := FilteredRingGrading.convex_measure_eq_zero_lem_854
  have h := S.core_arithmetic_le_lem_1526 m hm m' hm' y 0 hy h0
  rw [S.mvpoly_poly_eq_lem_1076 m hm, S.mvpoly_poly_eq_lem_1076 m' hm', sub_zero, sub_zero] at h
  exact h

end ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs3676.CoreArithmeticNs3790

