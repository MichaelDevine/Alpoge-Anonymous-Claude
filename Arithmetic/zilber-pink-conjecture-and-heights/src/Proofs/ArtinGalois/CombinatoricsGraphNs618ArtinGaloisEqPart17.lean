module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs706

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150.CombinatoricsGraphNs180
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]

variable {c₂ cF : ℕ} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type} [Fintype κ] [DecidableEq κ]

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {MatrixLinearNs298 : ℝ}
  {MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c (CoreArithmeticNs706 x y) Unit (ArtinGaloisStruct256 w AlgebraicNumbers x y) (convexMeasureDef_696 w.D (AlgebraicNumbers y)) (AlgebraicNumbers x) (coreArithmeticDef_1582 AlgebraicNumbers x y)}

variable {lo hi : ℝ}

variable {lo hi : ℝ}

theorem artin_galois_eq_lem_5472 (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) (hK : K.IsArtinGaloisPropPred120 AlgebraicNumbers a) (hX : MatrixLinearNs1134 fun o γ => X γ o)
    (h_step_hyp_56438 : IsArtinGaloisPropPred126 x y hxy X a τ MatrixLinearNs298 MatrixLinearNs2022) {o : ℝ} (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a o) (X' : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers x)) (hX' : MatrixLinearNs1134 X') :
    w.ArtinGaloisNs2986 sc MatrixLinearNs2022.a (fun α => α.elim (w.artinGaloisDef_1058 1 X') fun γ => w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U γ))
      (Λ.IsConvexMeasureExistsPred2 (Function.update X x X')) := by
  have hω : w.ArtinGaloisNs846 sc.ω := K.exp_eventually_lem_18.2.2.1.artin_galois_le_lem_506
  obtain ⟨-, -, -, -, -, h_le_hyp_1910, h_log_le_hyp_854, h_sum_hyp_320⟩ := h_step_hyp_56438
  have hXm : ∀ γ, MatrixLinearNs1134 (X γ) := (convex_measure_iff_lem_316.mp hX).1
  have hU : ∀ γ, MatrixLinearNs1134 (Function.update X x X' γ) := by
    intro γ
    by_cases h : γ = x
    · subst h; simpa using hX'
    · rw [Function.update_of_ne h]; exact hXm γ
  have h2 := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs2986.tensor_liouville_eq_of_matrix_lem w hω (IsCoreArithmeticExistsPred320 x y hxy).symm (fun i => (hK.1 i).1)
    (Λ.artin_galois_eq_lem_7010 hU)
  simp only [Equiv.symm_symm] at h2
  have ha : MatrixLinearNs2022.a = fun i => a (IsCoreArithmeticExistsPred320 x y hxy i.1, i.2) := funext h_sum_hyp_320
  have hV : (fun α : Option (CoreArithmeticNs706 x y ⊕ Unit) => α.elim (w.artinGaloisDef_1058 1 X') fun γ => w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U γ)) =
      fun β => w.artinGaloisDef_1058 1 (Function.update X x X' (IsCoreArithmeticExistsPred320 x y hxy β)) := by
    funext α
    rcases α with _ | (γ | u)
    · simp [IsCoreArithmeticExistsPred320]
    · simp [IsCoreArithmeticExistsPred320, h_log_le_hyp_854, Function.update_of_ne γ.2.1]
    · cases u; simp [IsCoreArithmeticExistsPred320, h_le_hyp_1910, Function.update_of_ne hxy.symm]
  rw [ha, hV]
  exact h2

open scoped Classical in
theorem artin_galois_prop_lem_2512 (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) (hK : K.IsArtinGaloisPropPred120 AlgebraicNumbers a) (hX : MatrixLinearNs1134 fun o γ => X γ o)
    (h_step_hyp_56438 : IsArtinGaloisPropPred126 x y hxy X a τ MatrixLinearNs298 MatrixLinearNs2022) {a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha' : a' = a ∘ Equiv.swap (x, τ) (y, τ)) {o' : ℝ} (Λ' : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a' o') :
    w.ArtinGaloisNs2986 sc (MatrixLinearNs2022.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ)) MatrixLinearNs2022.V (Λ'.IsConvexMeasureExistsPred2 X) := by
  have hω : w.ArtinGaloisNs846 sc.ω := K.exp_eventually_lem_18.2.2.1.artin_galois_le_lem_506
  obtain ⟨-, -, h_dvd_hyp_166, -, -, h_le_hyp_1910, h_log_le_hyp_854, h_sum_hyp_320⟩ := h_step_hyp_56438
  have hXm : ∀ γ, MatrixLinearNs1134 (X γ) := (convex_measure_iff_lem_316.mp hX).1
  have hs : ∀ i, ConvexMeasureNs1910 sc.n (a' i) := by
    subst ha'; intro i; exact (hK.1 _).1
  have h2 := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs2986.tensor_liouville_eq_of_matrix_lem w hω (IsCoreArithmeticExistsPred320 x y hxy).symm hs (Λ'.artin_galois_eq_lem_7010 hXm)
  simp only [Equiv.symm_symm] at h2
  have hV : MatrixLinearNs2022.V = fun β => w.artinGaloisDef_1058 1 (X (IsCoreArithmeticExistsPred320 x y hxy β)) := by
    funext α
    rcases α with _ | (γ | u)
    · simp [ArtinGaloisNs2146.V, IsCoreArithmeticExistsPred320, h_dvd_hyp_166]
    · simp [ArtinGaloisNs2146.V, IsCoreArithmeticExistsPred320, h_log_le_hyp_854]
    · cases u; simp [ArtinGaloisNs2146.V, IsCoreArithmeticExistsPred320, h_le_hyp_1910]
  have hinj : Function.Injective
      (fun j : Option (CoreArithmeticNs706 x y ⊕ Unit) × (L ≃ₐ[ℚ] L) => (IsCoreArithmeticExistsPred320 x y hxy j.1, j.2)) := by
    rintro ⟨j₁, j₂⟩ ⟨k₁, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext ((IsCoreArithmeticExistsPred320 x y hxy).injective h.1) h.2
  have ha : MatrixLinearNs2022.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ) = fun i => a' (IsCoreArithmeticExistsPred320 x y hxy i.1, i.2) := by
    subst ha'
    funext i
    have h_step_hyp_14074 := hinj.map_swap (none, τ) (some (.inr ()), τ) i
    simp only at h_step_hyp_14074
    simp only [Function.comp_apply, h_sum_hyp_320]
    rw [h_step_hyp_14074]
    rfl
  rw [ha, hV]
  exact h2

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150.CombinatoricsGraphNs180
