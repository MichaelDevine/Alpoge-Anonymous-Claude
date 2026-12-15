module

public import Proofs.MatrixLinear.HeightsMatrixLinearNs1638
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart3
public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart9
import Proofs.CoreArithmetic.HeightsHeightGap

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)

private theorem convex_measure_exists_lem_78 {σ : Type} [Fintype σ] {z : σ → ℕ → ℝ} (hz : ∀ α, R.ConvexMeasureNs764 (z α)) :
    ∃ Z, R.ConvexMeasureNs52 Z z :=
  (ConvexMeasureNs2052.convex_measure_eq_lem_696 (σ := Empty) (Z := fun α => α.elim) (fun α => α.elim) hz).imp fun _ => And.left

private theorem convex_measure_exists_lem_138 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
    {Q : ∀ m, (Fin m → convexMeasureDef_416) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ m Z z, R.ConvexMeasureNs52 Z z → R.ArtinGaloisNs1996 (Q m Z z)) : R.ArtinGaloisNs1996 fun P => ∀ m (z : Fin m → ℕ → ℝ),
      (∀ α, z α ∈ 𝔖) → (∀ α, R.ConvexMeasureNs764 (z α)) → ∃ Z, R.ConvexMeasureNs52 Z z ∧ Q m Z z P := by
  refine .all fun m => .core_arithmetic_mem_lem_4 (Set.countable_pi fun _ => count) fun z _ => .core_arithmetic_eq_lem_240 fun hz => ?_
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := convex_measure_exists_lem_78 hz
  exact (h m Z z IsConvexMeasureExistsPred82).mono fun P hP => ⟨Z, IsConvexMeasureExistsPred82, hP⟩

private theorem convex_measure_exists_lem_412 {𝔖 : Set (ℕ → ℝ)} {Q : ∀ m, (Fin m → convexMeasureDef_416) → (Fin m → ℕ → ℝ) → Prop}
    (h : ∀ m (z : Fin m → ℕ → ℝ), (∀ α, z α ∈ 𝔖) → (∀ α, R.ConvexMeasureNs764 (z α)) → ∃ Z, R.ConvexMeasureNs52 Z z ∧ Q m Z z)
    {σ : Type} [Fintype σ] {Z : σ → convexMeasureDef_416} {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (hz : ∀ α, z α ∈ 𝔖) :
    ∃ (m : ℕ) (e : σ ≃ Fin m) (Z₀ : Fin m → convexMeasureDef_416), R.ConvexMeasureNs52 Z₀ (z ∘ e.symm) ∧ R.ConvexMeasureNs52 (Z₀ ∘ e) z ∧
      Q m Z₀ (z ∘ e.symm) := by
  let e := Fintype.equivFin σ
  obtain ⟨Z₀, h_le_hyp_14048, hQ⟩ := h _ (z ∘ e.symm) (fun _ => hz _) fun _ => IsConvexMeasureExistsPred82.2.1 _
  exact ⟨_, e, Z₀, h_le_hyp_14048, by simpa [Function.comp_def] using h_le_hyp_14048.comp e.toEmbedding, hQ⟩

variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count

private theorem convex_measure_eq_lem_6462 : R.ArtinGaloisNs1996 fun P => S.matrixLinearDef_14.ConvexMeasureStruct78 (.fin P) 𝔖 := by
  have absSumDef_26 := convex_measure_exists_lem_138 count (Q := fun _ Z _ P => S.matrixLinearDef_14.CoreArithmeticNs130 (.fin P) (Set.range (S.K Z)))
    fun _ _ _ IsConvexMeasureExistsPred82 => CoreArithmeticNs1304.core_arithmetic_eq_lem_614 (.convex_measure_eq_lem_6540 IsConvexMeasureExistsPred82)
  refine (absSumDef_26.core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eq_lem_17078).mono fun P ⟨h, hP⟩ σ _ Z z IsConvexMeasureExistsPred82 hz => ?_
  obtain ⟨m, e, Z₀, h_le_hyp_14048, h_step_hyp_40950, clean⟩ := convex_measure_exists_lem_412 h IsConvexMeasureExistsPred82 hz
  exact S.matrixLinearDef_14.convex_measure_prop_lem_1806 hP h_step_hyp_40950 IsConvexMeasureExistsPred82 (S.matrixLinearDef_14.convex_measure_prop_lem_484 (.convex_measure_eq_lem_6540 h_le_hyp_14048) e clean)

private theorem abs_exists_lem_348 : R.ArtinGaloisNs1996 fun P => ∀ (Z : Fin 2 → convexMeasureDef_416) z, R.ConvexMeasureNs52 Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    S.matrixLinearDef_14.CoreArithmeticNs130 (.fin P) (Set.range (S.matrixLinearDef_14.K ![Z 0 + Z 1, Z 0])) := by
  have absSumDef_26 : R.ArtinGaloisNs1996 fun P => ∀ z ∈ {z : Fin 2 → ℕ → ℝ | ∀ α, z α ∈ 𝔖}, (∀ α, R.ConvexMeasureNs764 (z α)) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      ∃ Z, R.ConvexMeasureNs52 Z z ∧ S.matrixLinearDef_14.CoreArithmeticNs130 (.fin P) (Set.range (S.K ![Z 0 + Z 1, Z 0])) := by
    refine .core_arithmetic_mem_lem_4 (Set.countable_pi fun _ => count) fun z _ => .core_arithmetic_eq_lem_240 fun hz => .core_arithmetic_eq_lem_240 fun abelian_heights_eq_lem_3072 => ?_
    obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := convex_measure_exists_lem_78 hz
    exact (CoreArithmeticNs1304.core_arithmetic_eq_lem_614 (ConvexMeasureNs1562.convex_measure_prop_of_exp_lem_20 IsConvexMeasureExistsPred82 abelian_heights_eq_lem_3072)).mono fun P hP => ⟨Z, IsConvexMeasureExistsPred82, hP⟩
  refine (absSumDef_26.core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eq_lem_17078).mono fun P ⟨h, hP⟩ Z z IsConvexMeasureExistsPred82 hz abelian_heights_eq_lem_3072 => ?_
  obtain ⟨Z₀, h_le_hyp_14048, clean⟩ := h z hz IsConvexMeasureExistsPred82.2.1 abelian_heights_eq_lem_3072
  exact S.matrixLinearDef_14.convex_measure_prop_of_exp_lem_18 hP h_le_hyp_14048 IsConvexMeasureExistsPred82 abelian_heights_eq_lem_3072 clean

private theorem convex_measure_mem_lem_454 (hn : 0 < R.n) : R.ArtinGaloisNs1996 fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    CoreArithmeticNs1304.HeightGap R w w' → S.matrixLinearDef_14.CoreArithmeticNs24 (.fin P) 𝔖 w w' := by
  have absSumDef_26 := convex_measure_exists_lem_138 count (Q := fun _ Z z P => ∀ α γ, α ≠ γ → CoreArithmeticNs1304.HeightGap R (z α) (z γ) →
      S.matrixLinearDef_14.IsConvexMeasureExistsPred62 (.fin P) (IsAbelianHeightsLePred24 P) Z α γ)
    fun _ _ _ IsConvexMeasureExistsPred82 => .all fun _ => .all fun _ => .core_arithmetic_eq_lem_240 fun coeff_ne_zero_of_val_lem => .core_arithmetic_eq_lem_240 fun abelian_heights_eq_lem_3072 => CoreArithmeticNs1304.core_arithmetic_eq_lem_23910 hn IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem abelian_heights_eq_lem_3072
  refine (absSumDef_26.core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eventually_lem_30).mono fun P ⟨h, coreArithmeticDef_804⟩ w hw w' hw' abelian_heights_eq_lem_3072 σ _ _ Z z α γ a coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 hα hγ IsCombinatoricsGraphLtPred14 ha => ?_
  subst hα hγ
  have hz : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h₁ : δ = α
    · rwa [h₁]
    by_cases h₂ : δ = γ
    · rwa [h₂]
    exact IsCombinatoricsGraphLtPred14 δ h₁ h₂
  obtain ⟨m, e, Z₀, h_le_hyp_14048, h_step_hyp_40950, step⟩ := convex_measure_exists_lem_412 h IsConvexMeasureExistsPred82 hz
  have size := Exists.intro _ (abelian_heights_eq_lem_3072.core_arithmetic_prop_lem_3572 h_step_hyp_40950 coeff_ne_zero_of_val_lem coreArithmeticDef_804)
  exact S.matrixLinearDef_14.convex_measure_prop_lem_1030 (ConvexMeasureNs2052.core_arithmetic_eq_lem_7640 coreArithmeticDef_804) h_step_hyp_40950 IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem size (S.matrixLinearDef_14.convex_measure_prop_lem_950 (.convex_measure_eq_lem_6540 h_le_hyp_14048) e coeff_ne_zero_of_val_lem
    size (step _ _ (e.injective.ne coeff_ne_zero_of_val_lem) (by simpa using abelian_heights_eq_lem_3072))) a ha

omit count in
theorem IsMatrixLinearPropPred (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.coreArithmeticDef_804 i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.convexMeasureDef_102 ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.matrixLinearDef_14.CoreArithmeticNs3170 𝔖 P := fun _ count =>
  ((S.convex_measure_eq_lem_6462 count).core_arithmetic_eq_lem_264 ((S.abs_exists_lem_348 count).core_arithmetic_eq_lem_264 (S.convex_measure_mem_lem_454 count hn))).core_arithmetic_eventually_of_abs_lem
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
