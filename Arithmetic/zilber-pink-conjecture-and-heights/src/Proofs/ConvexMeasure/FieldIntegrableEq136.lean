module
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart5

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

theorem integrable_eq_lem_136 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} (c : CoreArithmeticNs2430 M) (f : MatrixLinearNs1896 M → ℝ) (htop : f (MatrixLinearNs1896.const ⊤) = 0)
    (hbot : f (MatrixLinearNs1896.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have h_step_hyp_38428 : ∀ 𝔟 : MatrixLinearNs1896 M, 𝔟 ≤ MatrixLinearNs1896.const ⊤ := fun 𝔟 =>
    MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => by rw [MatrixLinearNs1896.convex_measure_eq_lem_7372]; exact le_top
  have h_step_hyp_53572 : ∀ 𝔟 : MatrixLinearNs1896 M, MatrixLinearNs1896.const ⊥ ≤ 𝔟 := fun 𝔟 =>
    MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => by rw [MatrixLinearNs1896.convex_measure_eq_lem_694]; exact bot_le
  have witt_subspace_eq_zero_lem_174 : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have : c.step a = MatrixLinearNs1896.const ⊤ :=
        le_antisymm (h_step_hyp_38428 _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      rw [this, htop]
    · have : c.step a = MatrixLinearNs1896.const ⊥ :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) (h_step_hyp_53572 _)
      rw [this, hbot]
  have hmeas : Measurable fun a => f (c.step a) := by
    intro s _
    have hpre : (fun a => f (c.step a)) ⁻¹' s =
        ⋃ 𝔟 ∈ Set.range c.step ∩ f ⁻¹' s, c.step ⁻¹' {𝔟} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff,
        exists_prop]
      exact ⟨fun h => ⟨c.step a, ⟨⟨a, rfl⟩, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, rfl⟩ => h⟩
    rw [hpre]
    refine Set.Finite.measurableSet_biUnion (c.fin.subset Set.inter_subset_left) fun 𝔟 _ => ?_
    refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
    exact le_antisymm (hx ▸ c.anti hz.1) (hy ▸ c.anti hz.2)
  obtain ⟨C, hC⟩ := ((c.fin.image fun 𝔟 => |f 𝔟|).bddAbove)
  have hbound : ∀ a, |f (c.step a)| ≤ C := fun a => hC ⟨c.step a, ⟨a, rfl⟩, rfl⟩
  have hg : MeasureTheory.Integrable ((Set.Icc lo hi).indicator fun _ => C) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ Set.Icc lo hi
  · rw [Set.indicator_of_mem ha, Real.norm_eq_abs]
    exact hbound a
  · rw [Set.indicator_of_notMem ha, witt_subspace_eq_zero_lem_174 a ha, norm_zero]

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem integrable_eq_of_zmod_lem (c : CoreArithmeticNs2430 M) (x : OnePoint (PrimeZmodPrimeStruct P)) (q : ℕ) :
    MeasureTheory.Integrable fun a => Z.nat_deg_exists_lem (c.step a) x q :=
  integrable_eq_lem_136 c (fun 𝔟 => Z.nat_deg_exists_lem 𝔟 x q) (Z.core_arithmetic_eq_zero_lem_884 x q) (Z.core_arithmetic_eq_zero_lem_308 x q)

theorem mono_zmod_le_lem (c : CoreArithmeticNs2430 M) (x : OnePoint (PrimeZmodPrimeStruct P)) (q : ℕ) : 0 ≤ Z.CoreArithmeticNs28 c x q :=
  MeasureTheory.integral_nonneg fun a => Z.val_eq_zero_lem_16 (c.deg a) x q

theorem mono_eq_of_zmod_lem_2 (c : CoreArithmeticNs2430 M) (x : OnePoint (PrimeZmodPrimeStruct P)) : Monotone fun q => Z.CoreArithmeticNs28 c x q := fun _ _ h_card_le_hyp_322 =>
  MeasureTheory.integral_mono (Z.integrable_eq_of_zmod_lem c x _) (Z.integrable_eq_of_zmod_lem c x _)
    fun a => Z.det_mono_ne_zero_lem (c.deg a) x h_card_le_hyp_322

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
