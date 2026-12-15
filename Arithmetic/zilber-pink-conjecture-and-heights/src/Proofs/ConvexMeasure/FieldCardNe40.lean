module
public import Proofs.ConvexMeasure.FieldIntegrableEq136

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

theorem card_ne_lem_40 {K : Type} [Field K] (V : Finset (OnePoint K)) : Pairwise fun v w : Fin V.card =>
    matrixDef_26 (V.equivFin.symm v).1 0 0 * matrixDef_26 (V.equivFin.symm w).1 0 1 ≠
      matrixDef_26 (V.equivFin.symm v).1 0 1 * matrixDef_26 (V.equivFin.symm w).1 0 0 := by
  intro v w hvw
  have coeff_ne_zero_of_val_lem : (V.equivFin.symm v).1 ≠ (V.equivFin.symm w).1 := fun h =>
    hvw (V.equivFin.symm.injective (Subtype.ext h))
  generalize (V.equivFin.symm v).1 = s at coeff_ne_zero_of_val_lem ⊢
  generalize (V.equivFin.symm w).1 = t at coeff_ne_zero_of_val_lem ⊢
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp_all [matrixDef_26, eq_comm]

theorem integrable_eq_lem_176 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} (c : CoreArithmeticNs2430 M) (f : MatrixLinearNs1896 M → ℝ)
    (htop : f (MatrixLinearNs1896.const ⊤) = 0) (hbot : f (MatrixLinearNs1896.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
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

theorem sum_le_lem_506 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (V : Finset (OnePoint (PrimeZmodPrimeStruct P))) (q : ℕ) :
    (Z.coreArithmeticDef_2102 𝔟).matrix_linear_le_lem_12 + ∑ x ∈ V, Z.nat_deg_exists_lem 𝔟 x q ≤ 𝔟.matrix_linear_le_lem_12 := by
  classical
  obtain ⟨hfd, hrk, -, hsub⟩ := Z.core_arithmetic_le_lem_3686 h
  have diff_det_eq_of_matrix_lem_6 : ∀ s : OnePoint (PrimeZmodPrimeStruct P), (matrixDef_26 s).det ≠ 0 := fun s => by
    rw [det_ne_zero_lem_108]; exact one_ne_zero
  set Q : ℕ := ∑ _i : Fin V.card, q with hQ
  have hK := (Z.coreArithmeticDef_2102 𝔟).tendsto_eq_of_matrix_det_lem (fun i : Fin V.card => matrixDef_26 (V.equivFin.symm i).1)
    (fun _ => diff_det_eq_of_matrix_lem_6 _) (card_ne_lem_40 V) (fun _ => q)
    (fun i => Z.zmodZmodDef_112 𝔟 (V.equivFin.symm i).1 q)
  have hL : ∑ i : Fin V.card, ConvexMeasureNs826.matrixLinearDef_900 (M := R) ((Z.coreArithmeticDef_2102 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 (V.equivFin.symm i).1) q ⊓
      Z.zmodZmodDef_112 𝔟 (V.equivFin.symm i).1 q) = Q * 𝔟.artinGaloisDef_56 - ∑ x ∈ V, Z.nat_deg_exists_lem 𝔟 x q := by
    have hs : ∑ i : Fin V.card, Z.nat_deg_exists_lem 𝔟 (V.equivFin.symm i).1 q = ∑ x ∈ V, Z.nat_deg_exists_lem 𝔟 x q := by
      rw [← Finset.sum_coe_sort V (fun x => Z.nat_deg_exists_lem 𝔟 x q)]
      exact Equiv.sum_comp V.equivFin.symm (fun x => Z.nat_deg_exists_lem 𝔟 x.1 q)
    rw [← hs, hQ, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inf_eq_right.2 (Z.convex_measure_le_of_zmod_lem_164 h _ q), nat_deg_exists_lem]
    ring
  rw [hL] at hK
  have hle : ∀ e : ℕ, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.b (e + Q)) ≤ ConvexMeasureNs826.matrixLinearDef_900 (M := R) ((Z.coreArithmeticDef_2102 𝔟).b (e + Q) ⊓
      ⨅ i : Fin V.card, (Z.zmodZmodDef_112 𝔟 (V.equivFin.symm i).1 q).tensorLiouvilleDef_10
        (matrixMatrixDef_86 (matrixDef_26 (V.equivFin.symm i).1) q (e + Q))) := by
    intro e
    refine (Z.convex_measure_eq_lem_6836 _).symm.le.trans (ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (le_inf (hsub (e + Q)) (le_iInf fun i => ?_)))
    rw [← CoreArithmeticNs170.Sub.matrix_iff_lem_18]
    exact le_iSup (fun m => (Z.coreArithmeticDef_2066 𝔟 m).map (matrixMatrixDef_86 (matrixDef_26 (V.equivFin.symm i).1) q m)) (e + Q)
  have hX := h.tendsto_prop_of_matrix_lem.comp (Filter.tendsto_add_atTop_nat Q)
  have hY : Filter.Tendsto (fun e : ℕ => e * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (M := R) ((Z.coreArithmeticDef_2102 𝔟).b e)) Filter.atTop
      (nhds (Z.coreArithmeticDef_2102 𝔟).matrix_linear_le_lem_12) := by
    have := hfd.tendsto_prop_of_matrix_lem
    rwa [hrk] at this
  have hlim := le_of_tendsto_of_tendsto' (hY.sub hX) (hK.sub_const ((Q : ℝ) * 𝔟.artinGaloisDef_56)) fun e => by
    have := hle e
    simp only [Function.comp]
    push_cast
    linarith
  linarith

theorem ArtinGaloisNs1000 (c : CoreArithmeticNs2430 M) (V : Finset (OnePoint (PrimeZmodPrimeStruct P))) (q : ℕ) :
    (Z.coreArithmeticDef_1148 c).matrix_linear_le_lem_12 + ∑ x ∈ V, Z.CoreArithmeticNs28 c x q ≤ c.matrix_linear_le_lem_12 := by
  have h_step_hyp_26672 : MeasureTheory.Integrable fun a => (Z.coreArithmeticDef_2102 (c.step a)).matrix_linear_le_lem_12 :=
    integrable_eq_lem_176 (Z.coreArithmeticDef_1148 c) MatrixLinearNs1896.matrix_linear_le_lem_12 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).2 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).2
  have hc : MeasureTheory.Integrable fun a => (c.step a).matrix_linear_le_lem_12 :=
    integrable_eq_lem_176 c MatrixLinearNs1896.matrix_linear_le_lem_12 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).2 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).2
  have hs : MeasureTheory.Integrable fun a => ∑ x ∈ V, Z.nat_deg_exists_lem (c.step a) x q :=
    MeasureTheory.integrable_finsetSum V fun x _ => Z.integrable_eq_of_zmod_lem c x q
  unfold CoreArithmeticNs2430.matrix_linear_le_lem_12 CoreArithmeticNs28
  change (∫ a, (Z.coreArithmeticDef_2102 (c.step a)).matrix_linear_le_lem_12) + _ ≤ _
  rw [← MeasureTheory.integral_finsetSum V fun x _ => Z.integrable_eq_of_zmod_lem c x q,
    ← MeasureTheory.integral_add h_step_hyp_26672 hs]
  exact MeasureTheory.integral_mono (h_step_hyp_26672.add hs) hc fun a => Z.sum_le_lem_506 (c.deg a) V q

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
