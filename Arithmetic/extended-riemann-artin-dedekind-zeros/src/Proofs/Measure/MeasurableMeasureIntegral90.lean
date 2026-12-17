module

public import Proofs.Measure.MeasureGaloisNumberField61

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem measure_exp_lem (η : ℝ) (ψ : ℕ → ℕ) (s n : ℕ) (hψ : ∀ j, ψ j ≤ n) (a b : ℝ) :
    IntervalIntegrable (fun u => aux_sym_7892 η (fun j => (ψ j : ℝ)) s u * Real.exp (-u)) MeasureTheory.volume a b := by
  have hm : Measurable (aux_sym_7892 η (fun j => (ψ j : ℝ)) s) := by
    unfold aux_sym_7892
    have hfl : Measurable (fun u : ℝ => ⌊(u - s * η) / η⌋₊) :=
      ((measurable_id.sub_const _).div_const _).nat_floor
    exact Measurable.ite measurableSet_Ici ((measurable_from_nat (f := fun j : ℕ => (ψ j : ℝ))).comp hfl) measurable_const
  have hc : IntervalIntegrable (aux_sym_7892 η (fun j => (ψ j : ℝ)) s) MeasureTheory.volume a b := by
    refine (intervalIntegrable_const (c := (n : ℝ))).mono_fun hm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun u => ?_
    simp only [aux_sym_7892]
    split_ifs
    · simp only [Real.norm_eq_abs, Nat.abs_cast]
      exact_mod_cast hψ _
    · simp
  exact hc.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn

theorem AuxNs3715.log_sum_eq_lem_16 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}
    (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105) : ∑ p ∈ R.finsetDef_428, AuxStruct101.w.logCardDef_9 p = Real.log Q := by
  obtain ⟨aux_sym_5514, hQp⟩ : ∃ aux_sym_5514 : Nat.Primes, (aux_sym_5514 : ℕ) = Q := ⟨⟨Q, R.prime_fld⟩, rfl⟩
  subst hQp
  have : Fact (aux_sym_5514 : ℕ).Prime := ⟨aux_sym_5514.2⟩
  have h_step_52168 : aux_sym_8606 L aux_sym_5514 := R.number_field_fld_3
  have hfin : Finite (𝓞 L →+* aux_sym_7243 aux_sym_5514) := by
    apply Nat.finite_of_card_ne_zero
    rw [finrank_ring_hom_eq_lem_6 (L := L) (aux_sym_5514 : ℕ) R.number_field_fld_3]
    exact Module.finrank_pos.ne'
  let _ : Fintype (𝓞 L →+* aux_sym_7243 aux_sym_5514) := Fintype.ofFinite _
  have hD : (Fintype.card AuxStruct101.w.D : ℝ) ≠ 0 := by
    rw [← Module.finrank_eq_card_basis AuxStruct101.w.b]
    exact_mod_cast Module.finrank_pos.ne'
  have hcard : R.finsetDef_428.card = Fintype.card AuxStruct101.w.D := by
    rw [← Module.finrank_eq_card_basis AuxStruct101.w.b, ← finrank_ring_hom_eq_lem_6 (L := L) (aux_sym_5514 : ℕ) R.number_field_fld_3,
      Nat.card_eq_fintype_card, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun ι _ => (⟨⟨aux_sym_5514, ι⟩, h_step_52168⟩ : aux_sym_360 L)) ?_ ?_ ?_
    · intro ι _
      exact Finset.mem_filter.2 ⟨(R.mem_supp _).2 (Or.inr rfl), rfl⟩
    · intro ι _ ι' _ h
      exact eq_of_heq (Pair.mk.inj (Subtype.mk.inj h)).2
    · intro p hp
      obtain ⟨⟨P, ι⟩, g⟩ := p
      have hP : P = aux_sym_5514 := Subtype.ext (Finset.mem_filter.1 hp).2
      subst hP
      exact ⟨ι, Finset.mem_univ _, rfl⟩
  have h_step_12338 : ∀ p ∈ R.finsetDef_428, AuxStruct101.w.logCardDef_9 p = Real.log (aux_sym_5514 : ℕ) / Fintype.card AuxStruct101.w.D := by
    intro p hp
    simp only [Ext.logCardDef_9, (Finset.mem_filter.1 hp).2]
  rw [Finset.sum_congr rfl h_step_12338, Finset.sum_const, hcard, nsmul_eq_mul]
  field_simp

theorem AuxNs3715.log_sum_eq_lem_26 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B}
    {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ} (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105) :
    ∑ ν : Fin AuxStruct101.N, integralSumDef_3 (Real.log AuxStruct101.x) (R.S (.inl ν)) = ∑ b, integralSumDef_3 (Real.log AuxStruct101.x) (AuxStruct101.aux_sym_7528 b) := by
  have hI : ∀ ν τ, IntervalIntegrable
      (fun u => aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u * Real.exp (-u))
      MeasureTheory.volume 0 (Real.log AuxStruct101.x) := fun ν τ =>
    measure_exp_lem AuxStruct101.η (AuxStruct101.ψ ν τ) (AuxStruct101.start ν) (AuxStruct101.num ν) (AuxStruct101.fld_838 ν τ) _ _
  have hb : ∀ b, integralSumDef_3 (Real.log AuxStruct101.x) (AuxStruct101.aux_sym_7528 b) =
      ∑ τ, ∑ ν ∈ Finset.univ.filter (fun ν => AuxStruct101.aux_sym_7739 ν = b),
        ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u * Real.exp (-u) := by
    intro b
    unfold integralSumDef_3
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← intervalIntegral.integral_finsetSum fun ν _ => hI ν τ]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [aux_sym_2318.aux_sym_7528, aux_sym_8317, Finset.sum_mul]
  calc ∑ ν : Fin AuxStruct101.N, integralSumDef_3 (Real.log AuxStruct101.x) (R.S (.inl ν))
      = ∑ τ, ∑ ν : Fin AuxStruct101.N,
          ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u * Real.exp (-u) := by
        simp only [integralSumDef_3, AuxNs3715.S]
        exact Finset.sum_comm
    _ = ∑ τ, ∑ b, ∑ ν ∈ Finset.univ.filter (fun ν => AuxStruct101.aux_sym_7739 ν = b),
          ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u * Real.exp (-u) :=
        Finset.sum_congr rfl fun τ _ => (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ b, integralSumDef_3 (Real.log AuxStruct101.x) (AuxStruct101.aux_sym_7528 b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => (hb b).symm

theorem AuxNs3715.aux_exists_lem_23 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}
    (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105) :
    ∃ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 := by
  have := AuxStruct101.fld_337
  obtain ⟨E, J, -, hE, -⟩ := aux_lem_31689 ((R.AuxStruct203 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) × (Fin AuxStruct101.I → aux_sym_8728 AuxStruct101.w.D R.q')) ∅
  exact ⟨fun k o => (E o).1 k, fun b o => (E o).2 b, hE⟩

end aux_sym_10207
