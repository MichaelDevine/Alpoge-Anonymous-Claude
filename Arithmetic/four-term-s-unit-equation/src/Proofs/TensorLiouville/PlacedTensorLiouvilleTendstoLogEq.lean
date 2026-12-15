module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoEqLog

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs62
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem tendsto_log_eq_lem_28 {𝒰 : Filter ℕ} {u lam : ℕ → ℕ} (val_fld_4140 : Tendsto lam 𝒰 atTop)
    (hu : ∃ c : ℝ, ∀ᶠ J in 𝒰, (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Tendsto (fun J => lam J * Real.log (u J)) 𝒰 atTop := by
  obtain ⟨c, hc⟩ := hu
  have h₁ : Tendsto (fun J => (lam J : ℝ) * (1 / (|c| + 1))) 𝒰 atTop :=
    (tendsto_natCast_atTop_atTop.comp val_fld_4140).atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [hc, val_fld_4140.eventually_ge_atTop 1] with J matrix_eq_zero_lem_168 h1
  have h_eq_hyp_8490 : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have hl : 0 ≤ Real.log (u J) := Real.log_natCast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self c]

theorem tensor_liouville_nonempty_of_tendsto_log_lem (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (val_fld_4140 : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.ConvexMeasureNs446 𝒰 u lam) := by
  let σ : ConvexMeasureNs1342 := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), tendsto_log_eq_lem_28 val_fld_4140 hu⟩
  have hl : ConvexMeasureNs644.MatrixLinearNs364 σ lam := ⟨val_fld_4140, hu.imp fun c hc => hc.mono fun J matrix_eq_zero_lem_168 => by
    have := mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 (Nat.cast_nonneg (α := ℝ) (lam J))
    change (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J))
    nlinarith⟩
  have e : ∀ J, (lam J : ℝ) ^ 2 * Real.log (u J) = lam J * σ.u J := fun J => by simp only [σ]; ring
  obtain ⟨R⟩ := (ConvexMeasureNs644.matrix_linear_ne_zero_lem_22 d σ).convex_measure_nonempty_lem_12
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ := CoreArithmeticExtendNs4.ConvexMeasureStruct94 σ.𝒰 (fun _ => A.M.Sub Unit) 1 (ConvexMeasureNs644.convex_measure_le_lem_568 A)
  obtain ⟨a, ha⟩ := ConvexMeasureNs644.convex_measure_eq_lem_5202 R
  obtain ⟨mv, h_cont_hyp_126⟩ := a.convex_measure_eq_lem_3660
  have zmod_eq_lem_226 : ∀ c y (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16), A.TensorLiouvilleNs118 lam c y → ∀ n,
      (ConvexMeasureNs644.norm_iff_lem R 𝔘).nu_2 (ConvexMeasureNs644.IsSubmoduleIffPred 𝔘 lam fun J => A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (g J) (y J)) =
        a.convexMeasureDef_598 g ((ConvexMeasureNs644.norm_iff_lem R 𝔘).nu_2 (ConvexMeasureNs644.IsSubmoduleIffPred 𝔘 lam y)) ∧
      (ConvexMeasureNs644.norm_iff_lem R 𝔘).b (ConvexMeasureNs644.IsSubmoduleIffPred 𝔘 lam fun J => A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (g J) (y J)) (a.convexMeasureDef_598 g n) =
        (ConvexMeasureNs644.norm_iff_lem R 𝔘).b (ConvexMeasureNs644.IsSubmoduleIffPred 𝔘 lam y) n := fun c y g hy n => by
    obtain ⟨γ₀, γ, h₀, h₁, -, h₂⟩ := ConvexMeasureNs644.convex_measure_exists_lem_92 R 𝔘 a ha g
    have : (ConvexMeasureNs644.IsSubmoduleIffPred 𝔘 lam fun J => A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (g J) (y J)) = γ (ConvexMeasureNs644.IsSubmoduleIffPred 𝔘 lam y) :=
      FilteredRingGrading.ext (funext fun β => by rw [h₁, ConvexMeasureNs644.convex_measure_eq_lem_5400 𝔘 hl hy g h₀])
    rw [this]
    exact h₂ _ n
  refine ⟨{ 𝔏 := 𝔏, v := ConvexMeasureNs644.norm_iff_lem R 𝔘, cls := ConvexMeasureNs644.IsSubmoduleIffPred 𝔘 lam, mv := mv
            core_arithmetic_mem_lem_602 := fun g n hn => (h_cont_hyp_126 g n).symm ▸ ConvexMeasureNs644.convex_measure_mem_lem_158 R a ha g hn
            prop_fld_38 := fun g n => (h_cont_hyp_126 g n).symm ▸ a.convex_measure_eq_lem_7024 g n.pt.2
            convex_measure_eq_lem_3182 := fun g => (h_cont_hyp_126 g _).trans (a.convex_measure_eq_lem_6376 g)
            tendsto_eq_lem_532 := fun c y z => ConvexMeasureNs644.tendsto_eq_lem_532 𝔘 hl
            tendsto_eq_lem_386 := fun c y => ConvexMeasureNs644.tendsto_eq_lem_386 𝔘 hl
            convex_measure_eq_lem_6310 := fun c y z => ConvexMeasureNs644.convex_measure_eq_lem_6310 𝔘 hl
            tendsto_eq_lem_468 := fun c y z ξ hy hz => ConvexMeasureNs644.tendsto_eq_lem_468 𝔘 hl hy hz ξ
            artin_galois_eq_lem_2948 := fun c y g hy => (zmod_eq_lem_226 c y g hy Chain2.o).1.trans (h_cont_hyp_126 g _).symm
            core_arithmetic_eq_lem_3396 := fun c y g n hy => (h_cont_hyp_126 g n).symm ▸ (zmod_eq_lem_226 c y g hy n).2
            prop_fld_834 := fun c y z r' r x ξ h hx => ?_
            prop_fld_1602 := fun c y z κ hy hz h => ConvexMeasureNs644.convex_measure_le_lem_172 R 𝔘 hl hy hz (by simpa only [e] using h) }⟩
  simp only [e]
  refine ConvexMeasureNs644.tendsto_eq_of_log_lem R 𝔘 hl h (hx.congr' ?_)
  filter_upwards [val_fld_4140.eventually_ge_atTop 1] with J h1
  have : (lam J : ℝ) ≠ 0 := by positivity
  simp only [σ]
  rw [mul_div_mul_left _ _ this]

end ConvexMeasureNs62
end PlacedTensorLiouville
