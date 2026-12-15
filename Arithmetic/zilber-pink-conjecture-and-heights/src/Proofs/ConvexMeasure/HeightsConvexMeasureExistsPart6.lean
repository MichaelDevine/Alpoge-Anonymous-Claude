module
public import Proofs.MatrixLinear.HeightsMatrixLinearNs1638Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart6
public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart19
import Proofs.LinearRecurrence.HeightsHeightGap

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)

private theorem convex_measure_exists_lem_224 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) (m : ℕ)
    {Q : (Fin m → convexMeasureDef_416) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ Z z, R.ConvexMeasureNs52 Z z → R.ArtinGaloisNs1996 (Q Z z)) : R.ArtinGaloisNs1996 fun P => ∀ z : Fin m → ℕ → ℝ,
      (∀ α, z α ∈ 𝔖) → (∀ α, R.ConvexMeasureNs764 (z α)) → ∃ Z, R.ConvexMeasureNs52 Z z ∧ Q Z z P := by
  have : Countable 𝔖 := count.to_subtype
  have key : ∀ y : Fin m → 𝔖, R.ArtinGaloisNs1996 fun P => (∀ α, R.ConvexMeasureNs764 (y α : ℕ → ℝ)) →
      ∃ Z, R.ConvexMeasureNs52 Z (fun α => (y α : ℕ → ℝ)) ∧ Q Z (fun α => (y α : ℕ → ℝ)) P := fun y =>
    ConvexMeasureNs2052.ArtinGaloisNs1996.core_arithmetic_eq_lem_240 fun hy => by
      obtain ⟨Z, IsConvexMeasureExistsPred82, -⟩ := ConvexMeasureNs2052.convex_measure_eq_lem_696 (R := R) (σ := Empty) (Z := fun e => e.elim) (fun e => e.elim) hy
      exact (h Z _ IsConvexMeasureExistsPred82).mono fun P hP => ⟨Z, IsConvexMeasureExistsPred82, hP⟩
  exact (ConvexMeasureNs2052.ArtinGaloisNs1996.all key).mono fun P hP z hz hs => hP (fun α => ⟨z α, hz α⟩) hs

private theorem convex_measure_eq_lem_6462 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.ArtinGaloisNs1996 fun P => S.matrixLinearDef_14.ConvexMeasureStruct78 (.fin P) 𝔖 := by
  have hm : ∀ m : ℕ, R.ArtinGaloisNs1996 fun P => ∀ z : Fin m → ℕ → ℝ, (∀ α, z α ∈ 𝔖) → (∀ α, R.ConvexMeasureNs764 (z α)) →
      ∃ Z, R.ConvexMeasureNs52 Z z ∧ S.matrixLinearDef_14.CoreArithmeticNs130 (.fin P) (Set.range (S.matrixLinearDef_14.K Z)) :=
    fun m => convex_measure_exists_lem_224 count m fun Z _ IsConvexMeasureExistsPred82 =>
      CoreArithmeticNs1304.core_arithmetic_eq_lem_614 (S := S) (ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 IsConvexMeasureExistsPred82)
  refine ((ConvexMeasureNs2052.ArtinGaloisNs1996.all hm).core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eq_lem_17078).mono fun P hP => ?_
  intro σ _ Z z IsConvexMeasureExistsPred82 hz
  obtain ⟨hP, h_step_hyp_7150⟩ := hP
  let e := Fintype.equivFin σ
  have h_step_hyp_56416 : R.ConvexMeasureNs52 (Z ∘ e.symm) (z ∘ e.symm) := IsConvexMeasureExistsPred82.comp e.symm.toEmbedding
  obtain ⟨Z₀, h_le_hyp_14048, hc⟩ := hP _ (z ∘ e.symm) (fun α => hz _) h_step_hyp_56416.2.1
  have h := S.matrixLinearDef_14.convex_measure_prop_lem_484 (ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 h_step_hyp_56416) e (S.matrixLinearDef_14.convex_measure_prop_lem_1806 h_step_hyp_7150 h_le_hyp_14048 h_step_hyp_56416 hc)
  have e' : (Z ∘ e.symm) ∘ e = Z := by funext β; simp
  rwa [e'] at h

private theorem abs_exists_lem_348 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.ArtinGaloisNs1996 fun P => ∀ (Z : Fin 2 → convexMeasureDef_416) z, R.ConvexMeasureNs52 Z z → (∀ α, z α ∈ 𝔖) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      S.matrixLinearDef_14.CoreArithmeticNs130 (.fin P) (Set.range (S.matrixLinearDef_14.K ![Z 0 + Z 1, Z 0])) := by
  have h2 := convex_measure_exists_lem_224 count 2 (Q := fun Z z P =>
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      S.matrixLinearDef_14.CoreArithmeticNs130 (.fin P) (Set.range (S.matrixLinearDef_14.K ![Z 0 + Z 1, Z 0])))
    fun Z z IsConvexMeasureExistsPred82 => ConvexMeasureNs2052.ArtinGaloisNs1996.core_arithmetic_eq_lem_240 fun hz => CoreArithmeticNs1304.core_arithmetic_eq_lem_614 (S := S) (ConvexMeasureNs1562.convex_measure_prop_of_exp_lem_20 IsConvexMeasureExistsPred82 hz)
  refine (h2.core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eq_lem_17078).mono fun P hP Z z IsConvexMeasureExistsPred82 hz matrix_eq_zero_lem_168 => ?_
  obtain ⟨Z₀, h_le_hyp_14048, hc⟩ := hP.1 z hz IsConvexMeasureExistsPred82.2.1
  exact S.matrixLinearDef_14.convex_measure_prop_of_exp_lem_18 hP.2 h_le_hyp_14048 IsConvexMeasureExistsPred82 matrix_eq_zero_lem_168 (hc matrix_eq_zero_lem_168)

private theorem convex_measure_mem_lem_454 (hn : 0 < R.n) {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.ArtinGaloisNs1996 fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖, CoreArithmeticNs1304.HeightGap R w w' → S.matrixLinearDef_14.CoreArithmeticNs24 (.fin P) 𝔖 w w' := by
  have hm : ∀ m : ℕ, R.ArtinGaloisNs1996 fun P => ∀ z : Fin m → ℕ → ℝ, (∀ α, z α ∈ 𝔖) → (∀ α, R.ConvexMeasureNs764 (z α)) →
      ∃ Z, R.ConvexMeasureNs52 Z z ∧ ∀ α γ : Fin m, α ≠ γ → CoreArithmeticNs1304.HeightGap R (z α) (z γ) →
        S.matrixLinearDef_14.IsConvexMeasureExistsPred62 (.fin P) (IsAbelianHeightsLePred24 P) Z α γ :=
    fun m => convex_measure_exists_lem_224 count m fun Z z IsConvexMeasureExistsPred82 =>
      ConvexMeasureNs2052.ArtinGaloisNs1996.all fun α => ConvexMeasureNs2052.ArtinGaloisNs1996.all fun γ =>
      ConvexMeasureNs2052.ArtinGaloisNs1996.core_arithmetic_eq_lem_240 fun coeff_ne_zero_of_val_lem => ConvexMeasureNs2052.ArtinGaloisNs1996.core_arithmetic_eq_lem_240 fun abelian_heights_eq_lem_3072 => CoreArithmeticNs1304.core_arithmetic_eq_lem_23910 hn IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem abelian_heights_eq_lem_3072
  refine (((ConvexMeasureNs2052.ArtinGaloisNs1996.all hm).core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eq_lem_17078).core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eventually_lem_30).mono fun P hP => ?_
  obtain ⟨⟨hP, h_step_hyp_7150⟩, h_le_hyp_860⟩ := hP
  intro w hw w' hw' abelian_heights_eq_lem_3072 σ _ _ Z z α γ a coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 hα hγ hz hI
  have hz' : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h1 : δ = α
    · rwa [h1, hα]
    by_cases h2 : δ = γ
    · rwa [h2, hγ]
    exact hz δ h1 h2
  have h_step_hyp_16898 : CoreArithmeticNs1304.HeightGap R (z α) (z γ) := by rw [hα, hγ]; exact abelian_heights_eq_lem_3072
  let e := Fintype.equivFin σ
  have h_step_hyp_56416 : R.ConvexMeasureNs52 (Z ∘ e.symm) (z ∘ e.symm) := IsConvexMeasureExistsPred82.comp e.symm.toEmbedding
  obtain ⟨Z₀, h_le_hyp_14048, hs⟩ := hP _ (z ∘ e.symm) (fun β => hz' _) h_step_hyp_56416.2.1
  have h_step_hyp_40418 : CoreArithmeticNs1304.HeightGap R ((z ∘ e.symm) (e α)) ((z ∘ e.symm) (e γ)) := by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact h_step_hyp_16898
  have h_ne_hyp_290 : e α ≠ e γ := e.injective.ne coeff_ne_zero_of_val_lem
  have h1 := S.matrixLinearDef_14.convex_measure_prop_lem_1030 h_step_hyp_7150 h_le_hyp_14048 h_step_hyp_56416 h_ne_hyp_290 ⟨_, h_step_hyp_40418.core_arithmetic_prop_lem_3572 h_le_hyp_14048 h_ne_hyp_290 h_le_hyp_860⟩ (hs _ _ h_ne_hyp_290 h_step_hyp_40418)
  have h2 := S.matrixLinearDef_14.convex_measure_prop_lem_950 (ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 h_step_hyp_56416) e coeff_ne_zero_of_val_lem ⟨z α, by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact h_step_hyp_16898.core_arithmetic_prop_lem_3572 IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem h_le_hyp_860⟩ h1
  have e' : (Z ∘ e.symm) ∘ e = Z := by funext β; simp
  rw [e'] at h2
  exact h2 a hI

variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count

omit count in
theorem IsMatrixLinearPropPred (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.coreArithmeticDef_804 i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.convexMeasureDef_102 ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.matrixLinearDef_14.CoreArithmeticNs3170 𝔖 P := by
  intro 𝔖 count
  obtain ⟨𝒢, h𝒢, h_step_hyp_56812, h_step_hyp_58940⟩ := ((convex_measure_eq_lem_6462 S count).core_arithmetic_eq_lem_264
    ((abs_exists_lem_348 S count).core_arithmetic_eq_lem_264 (convex_measure_mem_lem_454 S hn count))).core_arithmetic_eventually_of_abs_lem
  exact ⟨𝒢, h𝒢, h_step_hyp_56812, h_step_hyp_58940⟩
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
