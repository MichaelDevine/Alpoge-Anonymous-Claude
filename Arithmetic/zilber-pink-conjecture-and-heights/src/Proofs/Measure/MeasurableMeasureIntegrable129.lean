module
public import Proofs.Matrix.MatrixDetIdealEq2

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

theorem integrable_lem_55 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} (c : AuxStruct209 M) (f : AuxNs4727 M → ℝ) (htop : f (AuxNs4727.const ⊤) = 0)
    (hbot : f (AuxNs4727.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have h_step_33931 : ∀ 𝔟 : AuxNs4727 M, 𝔟 ≤ AuxNs4727.const ⊤ := fun 𝔟 =>
    AuxNs4727.aux_iff_lem_16.2 fun e => by rw [AuxNs4727.aux_eq_lem_15885]; exact le_top
  have h_step_47418 : ∀ 𝔟 : AuxNs4727 M, AuxNs4727.const ⊥ ≤ 𝔟 := fun 𝔟 =>
    AuxNs4727.aux_iff_lem_16.2 fun e => by rw [AuxNs4727.aux_eq_lem_1469]; exact bot_le
  have aux_sym_6647 : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have : c.step a = AuxNs4727.const ⊤ :=
        le_antisymm (h_step_33931 _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      rw [this, htop]
    · have : c.step a = AuxNs4727.const ⊥ :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) (h_step_47418 _)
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
  · rw [Set.indicator_of_notMem ha, aux_sym_6647 a ha, norm_zero]

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem measure_integrable_lem_4 (c : AuxStruct209 M) (x : OnePoint (aux_sym_7243 P)) (q : ℕ) :
    MeasureTheory.Integrable fun a => Z.aux_sym_61 (c.step a) x q :=
  integrable_lem_55 c (fun 𝔟 => Z.aux_sym_61 𝔟 x q) (Z.aux_eq_zero_lem_1809 x q) (Z.aux_eq_zero_lem_620 x q)

theorem aux_le_lem_9833 (c : AuxStruct209 M) (x : OnePoint (aux_sym_7243 P)) (q : ℕ) : 0 ≤ Z.aux_sym_83 c x q :=
  MeasureTheory.integral_nonneg fun a => Z.aux_lem_29087 (c.deg a) x q

theorem aux_mono_lem_40 (c : AuxStruct209 M) (x : OnePoint (aux_sym_7243 P)) : Monotone fun q => Z.aux_sym_83 c x q := fun _ _ h_step_40849 =>
  MeasureTheory.integral_mono (Z.measure_integrable_lem_4 c x _) (Z.measure_integrable_lem_4 c x _)
    fun a => Z.aux_mono_lem_2 (c.deg a) x h_step_40849

end aux_sym_5890

end aux_sym_9833.Field
