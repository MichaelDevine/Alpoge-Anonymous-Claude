module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem integrable_exp_eq_lem (η : ℝ) (ψ : ℕ → ℕ) (s n : ℕ) (hψ : ∀ j, ψ j ≤ n) (a b : ℝ) :
    IntervalIntegrable (fun u => coreArithmeticDef_2130 η (fun j => (ψ j : ℝ)) s u * Real.exp (-u)) MeasureTheory.volume a b := by
  have hm : Measurable (coreArithmeticDef_2130 η (fun j => (ψ j : ℝ)) s) := by
    unfold coreArithmeticDef_2130
    have hfl : Measurable (fun u : ℝ => ⌊(u - s * η) / η⌋₊) :=
      ((measurable_id.sub_const _).div_const _).nat_floor
    exact Measurable.ite measurableSet_Ici ((measurable_from_nat (f := fun j : ℕ => (ψ j : ℝ))).comp hfl) measurable_const
  have hc : IntervalIntegrable (coreArithmeticDef_2130 η (fun j => (ψ j : ℝ)) s) MeasureTheory.volume a b := by
    refine (intervalIntegrable_const (c := (n : ℝ))).mono_fun hm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun u => ?_
    simp only [coreArithmeticDef_2130]
    split_ifs
    · simp only [Real.norm_eq_abs, Nat.abs_cast]
      exact_mod_cast hψ _
    · simp
  exact hc.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn

theorem ArtinGaloisNs1672.log_sum_mem_lem_14 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}
    (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant) : ∑ p ∈ R.artinGaloisDef_1540, ArtinGaloisNs846.w.galoisLogCardDef p = Real.log Q := by
  obtain ⟨MatrixLinearNs1438, hQp⟩ : ∃ MatrixLinearNs1438 : Nat.Primes, (MatrixLinearNs1438 : ℕ) = Q := ⟨⟨Q, R.prime_fld⟩, rfl⟩
  subst hQp
  have : Fact (MatrixLinearNs1438 : ℕ).Prime := ⟨MatrixLinearNs1438.2⟩
  have h_step_hyp_58940 : CoreArithmeticNs3170 L MatrixLinearNs1438 := R.discr_dvd_fld_2
  have hfin : Finite (𝓞 L →+* PrimeZmodPrimeStruct MatrixLinearNs1438) := by
    apply Nat.finite_of_card_ne_zero
    rw [finrank_card_eq_of_discr_lem (L := L) (MatrixLinearNs1438 : ℕ) R.discr_dvd_fld_2]
    exact Module.finrank_pos.ne'
  let _ : Fintype (𝓞 L →+* PrimeZmodPrimeStruct MatrixLinearNs1438) := Fintype.ofFinite _
  have hD : (Fintype.card ArtinGaloisNs846.w.D : ℝ) ≠ 0 := by
    rw [← Module.finrank_eq_card_basis ArtinGaloisNs846.w.b]
    exact_mod_cast Module.finrank_pos.ne'
  have hcard : R.artinGaloisDef_1540.card = Fintype.card ArtinGaloisNs846.w.D := by
    rw [← Module.finrank_eq_card_basis ArtinGaloisNs846.w.b, ← finrank_card_eq_of_discr_lem (L := L) (MatrixLinearNs1438 : ℕ) R.discr_dvd_fld_2,
      Nat.card_eq_fintype_card, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun ι _ => (⟨⟨MatrixLinearNs1438, ι⟩, h_step_hyp_58940⟩ : CoreArithmeticNs226 L)) ?_ ?_ ?_
    · intro ι _
      exact Finset.mem_filter.2 ⟨(R.mem_supp _).2 (Or.inr rfl), rfl⟩
    · intro ι _ ι' _ h
      exact eq_of_heq (Pair.mk.inj (Subtype.mk.inj h)).2
    · intro p hp
      obtain ⟨⟨P, ι⟩, g⟩ := p
      have hP : P = MatrixLinearNs1438 := Subtype.ext (Finset.mem_filter.1 hp).2
      subst hP
      exact ⟨ι, Finset.mem_univ _, rfl⟩
  have h_abs_hyp_36 : ∀ p ∈ R.artinGaloisDef_1540, ArtinGaloisNs846.w.galoisLogCardDef p = Real.log (MatrixLinearNs1438 : ℕ) / Fintype.card ArtinGaloisNs846.w.D := by
    intro p hp
    simp only [Ext.galoisLogCardDef, (Finset.mem_filter.1 hp).2]
  rw [Finset.sum_congr rfl h_abs_hyp_36, Finset.sum_const, hcard, nsmul_eq_mul]
  field_simp

theorem ArtinGaloisNs1672.log_sum_eq_lem_18 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B}
    {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ} (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant) :
    ∑ ν : Fin ArtinGaloisNs846.N, sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (R.S (.inl ν)) = ∑ b, sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (ArtinGaloisNs846.CoreArithmeticNs2796 b) := by
  have hI : ∀ ν τ, IntervalIntegrable
      (fun u => coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u * Real.exp (-u))
      MeasureTheory.volume 0 (Real.log ArtinGaloisNs846.x) := fun ν τ =>
    integrable_exp_eq_lem ArtinGaloisNs846.η (ArtinGaloisNs846.ψ ν τ) (ArtinGaloisNs846.start ν) (ArtinGaloisNs846.num ν) (ArtinGaloisNs846.prop_fld_628 ν τ) _ _
  have hb : ∀ b, sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (ArtinGaloisNs846.CoreArithmeticNs2796 b) =
      ∑ τ, ∑ ν ∈ Finset.univ.filter (fun ν => ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b),
        ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u * Real.exp (-u) := by
    intro b
    unfold sumIntegralDef_10
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← intervalIntegral.integral_finsetSum fun ν _ => hI ν τ]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [ArtinGaloisNs692.CoreArithmeticNs2796, artinGaloisDef_1222, Finset.sum_mul]
  calc ∑ ν : Fin ArtinGaloisNs846.N, sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (R.S (.inl ν))
      = ∑ τ, ∑ ν : Fin ArtinGaloisNs846.N,
          ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u * Real.exp (-u) := by
        simp only [sumIntegralDef_10, ArtinGaloisNs1672.S]
        exact Finset.sum_comm
    _ = ∑ τ, ∑ b, ∑ ν ∈ Finset.univ.filter (fun ν => ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b),
          ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u * Real.exp (-u) :=
        Finset.sum_congr rfl fun τ _ => (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ b, sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (ArtinGaloisNs846.CoreArithmeticNs2796 b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => (hb b).symm

theorem ArtinGaloisNs1672.convex_measure_exists_lem_22 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}
    (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant) :
    ∃ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 := by
  have := ArtinGaloisNs846.val_fld_724
  obtain ⟨E, J, -, hE, -⟩ := disjoint_exists_lem_62 ((R.ArtinGaloisNs1844 → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) × (Fin ArtinGaloisNs846.I → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q')) ∅
  exact ⟨fun k o => (E o).1 k, fun b o => (E o).2 b, hE⟩

end ArtinDedekindLSeries
