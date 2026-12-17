module
public import Proofs.Measure.MeasurableMeasureIntegrable129

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

theorem card_ne_of_finset_lem {K : Type} [Field K] (V : Finset (OnePoint K)) : Pairwise fun v w : Fin V.card =>
    aux_sym_439 (V.equivFin.symm v).1 0 0 * aux_sym_439 (V.equivFin.symm w).1 0 1 ≠
      aux_sym_439 (V.equivFin.symm v).1 0 1 * aux_sym_439 (V.equivFin.symm w).1 0 0 := by
  intro v w hvw
  have aux_sym_8036 : (V.equivFin.symm v).1 ≠ (V.equivFin.symm w).1 := fun h =>
    hvw (V.equivFin.symm.injective (Subtype.ext h))
  generalize (V.equivFin.symm v).1 = s at aux_sym_8036 ⊢
  generalize (V.equivFin.symm w).1 = t at aux_sym_8036 ⊢
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp_all [aux_sym_439, eq_comm]

theorem measure_integrable_lem_3 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} (c : AuxStruct209 M) (f : AuxNs4727 M → ℝ)
    (htop : f (AuxNs4727.const ⊤) = 0) (hbot : f (AuxNs4727.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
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

theorem aux_sym_3816 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) (V : Finset (OnePoint (aux_sym_7243 P))) (q : ℕ) :
    (Z.auxDef_10034 𝔟).aux_sym_92 + ∑ x ∈ V, Z.aux_sym_61 𝔟 x q ≤ 𝔟.aux_sym_92 := by
  classical
  obtain ⟨hfd, hrk, -, hsub⟩ := Z.aux_le_lem_5633 h
  have aux_sym_6395 : ∀ s : OnePoint (aux_sym_7243 P), (aux_sym_439 s).det ≠ 0 := fun s => by
    rw [det_eq_lem_43]; exact one_ne_zero
  set Q : ℕ := ∑ _i : Fin V.card, q with hQ
  have hK := (Z.auxDef_10034 𝔟).tendsto_nhds_lem_122 (fun i : Fin V.card => aux_sym_439 (V.equivFin.symm i).1)
    (fun _ => aux_sym_6395 _) (card_ne_of_finset_lem V) (fun _ => q)
    (fun i => Z.aux_sym_3935 𝔟 (V.equivFin.symm i).1 q)
  have hL : ∑ i : Fin V.card, aux_sym_3844.aux_sym_6360 (M := R) ((Z.auxDef_10034 𝔟).aux_sym_3864 (aux_sym_439 (V.equivFin.symm i).1) q ⊓
      Z.aux_sym_3935 𝔟 (V.equivFin.symm i).1 q) = Q * 𝔟.aux_sym_332 - ∑ x ∈ V, Z.aux_sym_61 𝔟 x q := by
    have hs : ∑ i : Fin V.card, Z.aux_sym_61 𝔟 (V.equivFin.symm i).1 q = ∑ x ∈ V, Z.aux_sym_61 𝔟 x q := by
      rw [← Finset.sum_coe_sort V (fun x => Z.aux_sym_61 𝔟 x q)]
      exact Equiv.sum_comp V.equivFin.symm (fun x => Z.aux_sym_61 𝔟 x.1 q)
    rw [← hs, hQ, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inf_eq_right.2 (Z.aux_le_lem_9788 h _ q), aux_sym_61]
    ring
  rw [hL] at hK
  have hle : ∀ e : ℕ, aux_sym_3844.aux_sym_6360 (M := M) (𝔟.b (e + Q)) ≤ aux_sym_3844.aux_sym_6360 (M := R) ((Z.auxDef_10034 𝔟).b (e + Q) ⊓
      ⨅ i : Fin V.card, (Z.aux_sym_3935 𝔟 (V.equivFin.symm i).1 q).aux_sym_254
        (matrixDef_76 (aux_sym_439 (V.equivFin.symm i).1) q (e + Q))) := by
    intro e
    refine (Z.aux_sym_9838 _).symm.le.trans (aux_sym_3844.aux_sym_4351.monotone (le_inf (hsub (e + Q)) (le_iInf fun i => ?_)))
    rw [← AuxStruct26.Sub.iff_of_matrix_lem_7]
    exact le_iSup (fun m => (Z.auxDef_9907 𝔟 m).map (matrixDef_76 (aux_sym_439 (V.equivFin.symm i).1) q m)) (e + Q)
  have hX := h.tendsto_nhds_lem_8.comp (Filter.tendsto_add_atTop_nat Q)
  have hY : Filter.Tendsto (fun e : ℕ => e * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (M := R) ((Z.auxDef_10034 𝔟).b e)) Filter.atTop
      (nhds (Z.auxDef_10034 𝔟).aux_sym_92) := by
    have := hfd.tendsto_nhds_lem_8
    rwa [hrk] at this
  have hlim := le_of_tendsto_of_tendsto' (hY.sub hX) (hK.sub_const ((Q : ℝ) * 𝔟.aux_sym_332)) fun e => by
    have := hle e
    simp only [Function.comp]
    push_cast
    linarith
  linarith

theorem AuxNs2327 (c : AuxStruct209 M) (V : Finset (OnePoint (aux_sym_7243 P))) (q : ℕ) :
    (Z.auxDef_5548 c).aux_sym_92 + ∑ x ∈ V, Z.aux_sym_83 c x q ≤ c.aux_sym_92 := by
  have h_step_23599 : MeasureTheory.Integrable fun a => (Z.auxDef_10034 (c.step a)).aux_sym_92 :=
    measure_integrable_lem_3 (Z.auxDef_5548 c) AuxNs4727.aux_sym_92 (AuxNs4727.aux_eq_zero_lem_212 _).2 (AuxNs4727.aux_eq_zero_lem_212 _).2
  have hc : MeasureTheory.Integrable fun a => (c.step a).aux_sym_92 :=
    measure_integrable_lem_3 c AuxNs4727.aux_sym_92 (AuxNs4727.aux_eq_zero_lem_212 _).2 (AuxNs4727.aux_eq_zero_lem_212 _).2
  have hs : MeasureTheory.Integrable fun a => ∑ x ∈ V, Z.aux_sym_61 (c.step a) x q :=
    MeasureTheory.integrable_finsetSum V fun x _ => Z.measure_integrable_lem_4 c x q
  unfold AuxStruct209.aux_sym_92 aux_sym_83
  change (∫ a, (Z.auxDef_10034 (c.step a)).aux_sym_92) + _ ≤ _
  rw [← MeasureTheory.integral_finsetSum V fun x _ => Z.measure_integrable_lem_4 c x q,
    ← MeasureTheory.integral_add h_step_23599 hs]
  exact MeasureTheory.integral_mono (h_step_23599.add hs) hc fun a => Z.aux_sym_3816 (c.deg a) V q

end aux_sym_5890

end aux_sym_9833.Field
