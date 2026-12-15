module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLe
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTendsto26
import Proofs.TensorLiouville.CombinatoricsGraphNs506MatrixLinearExpansion

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

structure CoreArithmeticExtendNs4.TensorLiouvilleNs12 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CoreArithmeticExtendNs4 (L i)] (N : Type u) [CoreArithmeticExtendNs4 N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  prop_fld_402 : ∀ a, val (cls a) = tendstoDef_26 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), mass_2 (L i) ≤ C
theorem CoreArithmeticExtendNs4.tensor_liouville_exists_lem_48 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CoreArithmeticExtendNs4 (L i)] (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), mass_2 (L i) ≤ C) :
    ∃ (N : Type u) (_ : CoreArithmeticExtendNs4 N), Nonempty (CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N) :=
  letI := CombinatoricsGraphNs506.TensorLiouvilleNs176.tensorLiouvilleDef_80 h
  ⟨CombinatoricsGraphNs506.TensorLiouvilleNs176 𝒰 L, this, ⟨⟨CombinatoricsGraphNs506.TensorLiouvilleNs176.IsSubmoduleIffPred 𝒰 L, CombinatoricsGraphNs506.TensorLiouvilleNs176.surj_iff_lem_4, fun _ => rfl, C, h⟩⟩⟩
theorem CoreArithmeticExtendNs4.ConvexMeasureStruct94 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CoreArithmeticExtendNs4 (L i)] (C : ℝ)
    (h : ∀ i, mass_2 (L i) ≤ C) : ∃ (N : Type u) (_ : CoreArithmeticExtendNs4 N), Nonempty (CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N) :=
  CoreArithmeticExtendNs4.tensor_liouville_exists_lem_48 𝒰 L C (.of_forall h)
namespace CoreArithmeticExtendNs4.TensorLiouvilleNs12
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L i)] {N : Type u} [CoreArithmeticExtendNs4 N]
  (U : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N)
theorem tendsto_eq_lem_292 (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) :=
  let ⟨_, hC⟩ := U.bdd
  U.prop_fld_402 a ▸ CombinatoricsGraphNs506.tendsto_eq_lem_88 hC a
theorem tendsto_eq_lem_432 (a b : ∀ i, L i) :
    Tendsto (fun i => ConvexMeasureNs2062.rel (a i) (b i)) 𝒰 (𝓝 (ConvexMeasureNs2062.rel (U.cls a) (U.cls b))) := by
  rw [ConvexMeasureNs2062.rel, ← InfHomClass.map_inf]
  exact (U.tendsto_eq_lem_292 a).sub (U.tendsto_eq_lem_292 (a ⊓ b))
theorem tendsto_eq_lem_616 (a b : ∀ i, L i) :
    Tendsto (fun i => ConvexMeasureNs2062.convexMeasureDef_34 (a i) (b i)) 𝒰 (𝓝 (ConvexMeasureNs2062.convexMeasureDef_34 (U.cls a) (U.cls b))) := by
  simpa only [ConvexMeasureNs2062.convex_measure_le_lem_906] using (U.tendsto_eq_lem_432 a b).add (U.tendsto_eq_lem_432 b a)
theorem tendsto_iff_lem_10 {a b : ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => ConvexMeasureNs2062.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 h ▸ U.tendsto_eq_lem_432 a b,
    fun h => ConvexMeasureNs2062.convex_measure_le_lem_1886 (tendsto_nhds_unique (U.tendsto_eq_lem_432 a b) h).le⟩
theorem core_arithmetic_eq_lem_25524 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  ConvexMeasureNs2062.convex_measure_eq_lem_270 (tendsto_nhds_unique (U.tendsto_eq_lem_616 a b) (CombinatoricsGraphNs506.MatrixLinearExpansionNs.tensor_liouville_eq_lem_8 h))
theorem tensor_liouville_eq_lem_266 : U.cls ⊤ = ⊤ :=
  let ⟨_, ha⟩ := U.surj ⊤
  top_unique (ha.ge.trans (OrderHomClass.mono U.cls le_top))
theorem tensor_liouville_exists_lem_110 : U.cls ⊥ = ⊥ :=
  let ⟨_, ha⟩ := U.surj ⊥
  bot_unique ((OrderHomClass.mono U.cls bot_le).trans ha.le)
include U in
theorem tendsto_eq_lem_452 : Tendsto (fun i => mass_2 (L i)) 𝒰 (𝓝 (mass_2 N)) := by
  have h := U.tendsto_eq_lem_292 ⊤
  rwa [U.tensor_liouville_eq_lem_266] at h
theorem convex_measure_eq_lem_2872 {L' : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L' i)] {N' : Type u} [CoreArithmeticExtendNs4 N'] (U' : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  have key : ∀ a b, U.cls a ≤ U.cls b → (U'.cls fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) := fun a b hab => by
    refine U'.tendsto_iff_lem_10.2 (squeeze_zero' (.of_forall fun _ => ConvexMeasureNs2062.convex_measure_le_lem_3808 ..) (hf.mono fun i hi => ?_)
      (by simpa using (U.tendsto_iff_lem_10.1 hab).const_mul C))
    exact (sub_le_sub_left (ConvexMeasureNs2062.convex_measure_le_lem_2072 (hi.1.map_inf_le _ _)) _).trans (hi.2 _ _ inf_le_left)
  choose r hr using U.surj
  have hF : ∀ a, (U'.cls fun i => f i (r (U.cls a) i)) = U'.cls fun i => f i (a i) := fun a =>
    le_antisymm (key _ _ (hr _).le) (key _ _ (hr _).ge)
  refine ⟨⟨fun x => U'.cls fun i => f i (r x i), fun x y hxy => key _ _ (by rwa [hr, hr])⟩, hF, fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := U.surj x
  obtain ⟨b, rfl⟩ : ∃ b, U.cls (a ⊓ b) = y := ⟨r y, by rw [InfHomClass.map_inf, hr, inf_eq_right.2 hxy]⟩
  change val (U'.cls fun i => f i (r (U.cls a) i)) - val (U'.cls fun i => f i (r (U.cls (a ⊓ b)) i)) ≤ _
  rw [hF, hF]
  exact le_of_tendsto_of_tendsto ((U'.tendsto_eq_lem_292 _).sub (U'.tendsto_eq_lem_292 _))
    (((U.tendsto_eq_lem_292 a).sub (U.tendsto_eq_lem_292 (a ⊓ b))).const_mul C) (hf.mono fun i hi => hi.2 _ _ inf_le_left)
end CoreArithmeticExtendNs4.TensorLiouvilleNs12

end PlacedTensorLiouville
