module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoEqLogPart2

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
  have pos : (0 : ℝ) < max c 1 := lt_max_of_lt_right one_pos
  refine tendsto_atTop_mono' 𝒰 ?_ ((tendsto_natCast_atTop_atTop.comp val_fld_4140).atTop_div_const pos)
  filter_upwards [hc, val_fld_4140.eventually_ge_atTop 1] with J matrix_eq_zero_lem_168 h1
  have one : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have sq : (lam J : ℝ) ^ 2 ≤ max c 1 * Real.log (u J) :=
    matrix_eq_zero_lem_168.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_natCast_nonneg _))
  rw [Function.comp_apply, div_le_iff₀ pos]
  nlinarith [mul_le_mul_of_nonneg_left sq (by positivity : (0 : ℝ) ≤ lam J)]

theorem tensor_liouville_nonempty_of_tendsto_log_lem (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (val_fld_4140 : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.ConvexMeasureNs446 𝒰 u lam) := by
  let σ : ConvexMeasureNs1342 := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), tendsto_log_eq_lem_28 val_fld_4140 hu⟩
  have hl : ConvexMeasureNs644.MatrixLinearNs364 σ lam := ⟨val_fld_4140, hu.imp fun c hc => hc.mono fun J matrix_eq_zero_lem_168 =>
    (show (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J)) by
      nlinarith [mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 (Nat.cast_nonneg (lam J) : (0 : ℝ) ≤ lam J)])⟩
  obtain ⟨PolynomialRingsNs756⟩ := (ConvexMeasureNs644.matrix_linear_ne_zero_lem_22 d σ).convex_measure_nonempty_lem_12
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ : ∃ (N : Type) (_ : CoreArithmeticExtendNs4 N), Nonempty (CoreArithmeticExtendNs4.TensorLiouvilleNs12 σ.𝒰 (fun _ => A.M.Sub Unit) N) :=
    CoreArithmeticExtendNs4.ConvexMeasureStruct94 σ.𝒰 _ 1 fun _ => A.mass.le
  obtain ⟨a, ha⟩ := ConvexMeasureNs644.convex_measure_eq_lem_5202 PolynomialRingsNs756
  obtain ⟨mv, h_cont_hyp_126⟩ := a.convex_measure_eq_lem_3660
  have IsSumEqZeroPred6 : ∀ (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) (c : ℕ) (y : ℕ → A.M.F), A.TensorLiouvilleNs118 lam c y → ∀ n,
      (ConvexMeasureNs644.norm_iff_lem PolynomialRingsNs756 𝔘).nu_2 (ConvexMeasureNs644.IsSubmoduleIffPred 𝔘 lam fun J => A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (g J) (y J)) =
          a.convexMeasureDef_598 g ((ConvexMeasureNs644.norm_iff_lem PolynomialRingsNs756 𝔘).nu_2 (ConvexMeasureNs644.IsSubmoduleIffPred 𝔘 lam y)) ∧
        (ConvexMeasureNs644.norm_iff_lem PolynomialRingsNs756 𝔘).b (ConvexMeasureNs644.IsSubmoduleIffPred 𝔘 lam fun J => A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (g J) (y J)) (a.convexMeasureDef_598 g n) =
          (ConvexMeasureNs644.norm_iff_lem PolynomialRingsNs756 𝔘).b (ConvexMeasureNs644.IsSubmoduleIffPred 𝔘 lam y) n := by
    intro g c y hy n
    obtain ⟨γ₀, γ, h_mem_hyp_1784, core_arithmetic_exists_lem_630, -, hnb⟩ := ConvexMeasureNs644.convex_measure_exists_lem_92 PolynomialRingsNs756 𝔘 a ha g
    have e : ConvexMeasureNs644.IsSubmoduleIffPred 𝔘 lam (fun J => A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (g J) (y J)) = γ (ConvexMeasureNs644.IsSubmoduleIffPred 𝔘 lam y) := by
      ext β
      rw [ConvexMeasureNs644.convex_measure_eq_lem_5400 𝔘 hl hy g h_mem_hyp_1784 β, core_arithmetic_exists_lem_630]
    rw [e]
    exact hnb _ n
  exact ⟨{
    𝔏 := 𝔏
    v := ConvexMeasureNs644.norm_iff_lem PolynomialRingsNs756 𝔘
    cls := ConvexMeasureNs644.IsSubmoduleIffPred 𝔘 lam
    mv := mv
    core_arithmetic_mem_lem_602 := fun g n hn => (congrArg (· ∈ (ConvexMeasureNs644.norm_iff_lem PolynomialRingsNs756 𝔘).B) (h_cont_hyp_126 g n)).mpr (ConvexMeasureNs644.convex_measure_mem_lem_158 PolynomialRingsNs756 a ha g hn)
    prop_fld_38 := fun g n => (congrArg (ConvexMeasureNs644.norm_iff_lem PolynomialRingsNs756 𝔘).convex_measure_eq_lem_7024 (h_cont_hyp_126 g n)).trans (a.convex_measure_eq_lem_7024 g n.pt.2)
    convex_measure_eq_lem_3182 := fun g => (h_cont_hyp_126 g _).trans (a.convex_measure_eq_lem_6376 g)
    tendsto_eq_lem_532 := fun _ _ _ hy hz => ConvexMeasureNs644.tendsto_eq_lem_532 𝔘 hl hy hz
    tendsto_eq_lem_386 := fun _ _ hy => ConvexMeasureNs644.tendsto_eq_lem_386 𝔘 hl hy
    convex_measure_eq_lem_6310 := fun _ _ _ hy hz => ConvexMeasureNs644.convex_measure_eq_lem_6310 𝔘 hl hy hz
    tendsto_eq_lem_468 := fun _ _ _ ξ hy hz => ConvexMeasureNs644.tendsto_eq_lem_468 𝔘 hl hy hz ξ
    artin_galois_eq_lem_2948 := fun c y g hy => (IsSumEqZeroPred6 g c y hy Chain2.o).1.trans (h_cont_hyp_126 g _).symm
    core_arithmetic_eq_lem_3396 := fun c y g n hy => (congrArg ((ConvexMeasureNs644.norm_iff_lem PolynomialRingsNs756 𝔘).b _) (h_cont_hyp_126 g n)).trans (IsSumEqZeroPred6 g c y hy n).2
    prop_fld_834 := fun _ _ _ _ _ x _ h hx => by
      have hx' : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 _) :=
        hx.congr' (hl.matrix_linear_ne_zero_lem_18.mono fun J matrix_eq_zero_lem_168 => (mul_div_mul_left _ _ (Nat.cast_ne_zero.2 matrix_eq_zero_lem_168)).symm)
      refine (ConvexMeasureNs644.tendsto_eq_of_log_lem PolynomialRingsNs756 𝔘 hl h hx').congr fun J => ?_
      exact (show _ / (_ * (_ * _)) = _ by ring)
    prop_fld_1602 := fun _ _ _ κ hy hz h n hn h0 =>
      ConvexMeasureNs644.convex_measure_le_lem_172 PolynomialRingsNs756 𝔘 hl hy hz (h.mono fun J matrix_eq_zero_lem_168 => matrix_eq_zero_lem_168.trans_eq (by change _ = κ * (_ * (_ * _)); ring)) n hn h0 }⟩

end ConvexMeasureNs62
end PlacedTensorLiouville
