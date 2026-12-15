module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLePart2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTendsto26Part2
import Proofs.TensorLiouville.CombinatoricsGraphNs506MatrixLinearExpansionPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

structure CoreArithmeticExtendNs4.TensorLiouvilleNs12 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CoreArithmeticExtendNs4 (L i)]
    (N : Type u) [CoreArithmeticExtendNs4 N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  prop_fld_402 : ∀ a, val (cls a) = tendstoDef_26 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), mass_2 (L i) ≤ C

theorem CoreArithmeticExtendNs4.tensor_liouville_exists_lem_48 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CoreArithmeticExtendNs4 (L i)]
    (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), mass_2 (L i) ≤ C) :
    ∃ (N : Type u) (_ : CoreArithmeticExtendNs4 N), Nonempty (CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N) := by
  let _ := CombinatoricsGraphNs506.TensorLiouvilleNs176.tensorLiouvilleDef_80 h
  exact ⟨_, inferInstance, ⟨⟨CombinatoricsGraphNs506.TensorLiouvilleNs176.IsSubmoduleIffPred 𝒰 L, CombinatoricsGraphNs506.TensorLiouvilleNs176.surj_iff_lem_4,
    fun _ => rfl, C, h⟩⟩⟩

theorem CoreArithmeticExtendNs4.ConvexMeasureStruct94 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CoreArithmeticExtendNs4 (L i)]
    (C : ℝ)
    (h : ∀ i, mass_2 (L i) ≤ C) : ∃ (N : Type u) (_ : CoreArithmeticExtendNs4 N), Nonempty (CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N) :=
  CoreArithmeticExtendNs4.tensor_liouville_exists_lem_48 𝒰 L C (.of_forall h)

namespace CoreArithmeticExtendNs4.TensorLiouvilleNs12
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L i)] {N : Type u} [CoreArithmeticExtendNs4 N]
  (U : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N)

theorem tendsto_eq_lem_292 (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) := by
  obtain ⟨C, hC⟩ := U.bdd
  exact U.prop_fld_402 a ▸ tendsto_eq_lem_214 𝒰 (hC.mono fun i hi =>
    (abs_of_nonneg (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 _)).trans_le ((CoreArithmeticExtendNs4.convex_measure_le_lem_156 _).trans hi))

theorem tendsto_eq_lem_432 (a b : ∀ i, L i) :
    Tendsto (fun i => ConvexMeasureNs2062.rel (a i) (b i)) 𝒰 (𝓝 (ConvexMeasureNs2062.rel (U.cls a) (U.cls b))) := by
  simpa only [ConvexMeasureNs2062.rel, InfHomClass.map_inf, Pi.inf_apply] using
    (U.tendsto_eq_lem_292 a).sub (U.tendsto_eq_lem_292 (a ⊓ b))

theorem tendsto_eq_lem_616 (a b : ∀ i, L i) :
    Tendsto (fun i => ConvexMeasureNs2062.convexMeasureDef_34 (a i) (b i)) 𝒰 (𝓝 (ConvexMeasureNs2062.convexMeasureDef_34 (U.cls a) (U.cls b))) := by
  simpa only [ConvexMeasureNs2062.convexMeasureDef_34, InfHomClass.map_inf, SupHomClass.map_sup, Pi.inf_apply,
    Pi.sup_apply] using
    (U.tendsto_eq_lem_292 (a ⊔ b)).sub (U.tendsto_eq_lem_292 (a ⊓ b))

theorem tendsto_iff_lem_10 {a b : ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => ConvexMeasureNs2062.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => by simpa [ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 h] using U.tendsto_eq_lem_432 a b,
    fun h => ConvexMeasureNs2062.convex_measure_le_lem_1886 (tendsto_nhds_unique (U.tendsto_eq_lem_432 a b) h).le⟩

theorem core_arithmetic_eq_lem_25524 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  ConvexMeasureNs2062.convex_measure_eq_lem_270 <| tendsto_nhds_unique (U.tendsto_eq_lem_616 a b) <|
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi, ConvexMeasureNs2062.convex_measure_eq_zero_lem_548])

theorem tensor_liouville_eq_lem_266 : U.cls ⊤ = ⊤ :=
  let ⟨_, hb⟩ := U.surj ⊤
  top_unique (hb ▸ OrderHomClass.mono U.cls le_top)

theorem tensor_liouville_exists_lem_110 : U.cls ⊥ = ⊥ :=
  let ⟨_, hb⟩ := U.surj ⊥
  bot_unique (hb ▸ OrderHomClass.mono U.cls bot_le)

include U in
theorem tendsto_eq_lem_452 : Tendsto (fun i => mass_2 (L i)) 𝒰 (𝓝 (mass_2 N)) := by
  simpa [mass_2, U.tensor_liouville_eq_lem_266] using U.tendsto_eq_lem_292 ⊤

theorem convex_measure_eq_lem_2872 {L' : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L' i)] {N' : Type u} [CoreArithmeticExtendNs4 N']
    (U' : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  choose rep hrep using U.surj
  have key a b : ConvexMeasureNs2062.rel (U'.cls fun i => f i (a i)) (U'.cls fun i => f i (b i)) ≤
      C * ConvexMeasureNs2062.rel (U.cls a) (U.cls b) :=
    le_of_tendsto_of_tendsto (U'.tendsto_eq_lem_432 _ _) ((U.tendsto_eq_lem_432 a b).const_mul C)
      (hf.mono fun i hi => by
        unfold ConvexMeasureNs2062.rel
        linarith [hi.2 _ (a i ⊓ b i) inf_le_left, ConvexMeasureNs2062.convex_measure_le_lem_2072 (hi.1.map_inf_le (a i) (b i))])
  have le a b (h : U.cls a ≤ U.cls b) : U'.cls (fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) :=
    ConvexMeasureNs2062.convex_measure_le_lem_1886 ((key a b).trans (by rw [ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 h, mul_zero]))
  have mono : Monotone fun x => U'.cls fun i => f i (rep x i) :=
    fun y x h => le (rep y) (rep x) (by rwa [hrep, hrep])
  refine ⟨⟨_, mono⟩, fun a => le_antisymm (le _ _ (hrep _).le) (le _ _ (hrep _).ge),
    fun x y h => ?_⟩
  simpa only [OrderHom.coe_mk, hrep, ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, sup_eq_left.2 h, sup_eq_left.2 (mono h)]
    using key (rep x) (rep y)

end CoreArithmeticExtendNs4.TensorLiouvilleNs12

end PlacedTensorLiouville
