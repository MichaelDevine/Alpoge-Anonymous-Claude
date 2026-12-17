module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldPlaceEq29

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs3715.prime_log_lt_of_alg_hom_lem {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B}
    {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ} (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105) (g : ℕ → (L ≃ₐ[ℚ] L) → ℝ) :
    ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * g (p.1.1.P : ℕ) (R.L' p).aux_sym_2504 =
      ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P * ∑ c, idealAlgHomPrimeDef L c P * g P c := by
  classical
  open aux_sym_10207.GaloisNumberFieldNs123 in
  have hA : ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * g (p.1.1.P : ℕ) (R.L' p).aux_sym_2504 =
      ∑ q ∈ R.supp with K₀ < (q.1.P : ℕ), AuxStruct101.w.logCardDef_9 q * g (q.1.P : ℕ) (algHomPrimeDef_6 q) := by
    rw [AuxNs3715.aux_sym_4293, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_attach R.supp (fun q => if K₀ < (q.1.P : ℕ) then
        AuxStruct101.w.logCardDef_9 q * g (q.1.P : ℕ) (algHomPrimeDef_6 q) else 0)]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [eq_of_alg_hom_lem_109 p.1 (R.L' p).aux_sym_2504 (R.L' p).frob]
    · rfl
  have hmaps : ∀ q ∈ R.supp.filter (fun q => K₀ < (q.1.P : ℕ)),
      (q.1.P : ℕ) ∈ (Finset.Iic (R.q₀ ^ 2)).filter (fun P => P.Prime ∧ K₀ < P) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rcases (R.mem_supp q).1 hq.1 with h | h
    · exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 h.2, q.1.P.2, hq.2⟩
    · exact absurd hq.2 (by rw [h]; exact not_lt.2 R.fld_1327)
  rw [hA, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun P hP => ?_
  obtain ⟨h_step_39703, hPprime, hKP⟩ : P ≤ R.q₀ ^ 2 ∧ P.Prime ∧ K₀ < P := by
    rw [Finset.mem_filter, Finset.mem_Iic] at hP; exact ⟨hP.1, hP.2⟩
  have : Fact P.Prime := ⟨hPprime⟩
  have h_step_52168 : ¬ (P : ℤ) ∣ NumberField.discr L := by
    intro hdvd
    have aux_sym_8036 : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : (P : ℤ) ≤ |NumberField.discr L| :=
      Int.le_of_dvd (abs_pos.2 aux_sym_8036) ((dvd_abs _ _).2 hdvd)
    have h2 := R.aux_sym_2048
    omega
  have : Finite (𝓞 L →+* AlgebraicClosure (ZMod P)) := Nat.finite_of_card_ne_zero (by
    rw [finrank_ring_hom_eq_lem_6 (L := L) P h_step_52168]; exact Module.finrank_pos.ne')
  have : Fintype (𝓞 L →+* AlgebraicClosure (ZMod P)) := Fintype.ofFinite _
  have hB : ∑ q ∈ (R.supp.filter fun q => K₀ < (q.1.P : ℕ)) with (q.1.P : ℕ) = P,
      AuxStruct101.w.logCardDef_9 q * g (q.1.P : ℕ) (algHomPrimeDef_6 q) =
      ∑ ι : 𝓞 L →+* AlgebraicClosure (ZMod P),
        Real.log P / Fintype.card AuxStruct101.w.D * g P (numberFieldRingHomAlgHomDef_23 h_step_52168 ι) := by
    symm
    refine Finset.sum_bij (fun ι _ => (⟨⟨⟨P, hPprime⟩, ι⟩, h_step_52168⟩ : aux_sym_360 L)) ?_ ?_ ?_ ?_
    · intro ι _
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(R.mem_supp _).2 (Or.inl ⟨hKP, h_step_39703⟩), hKP⟩, rfl⟩
    · intro a _ b _ h
      injection h with h1
      injection h1
    · intro q hq
      obtain ⟨⟨P', ι'⟩, hg'⟩ := q
      have hP' : P' = ⟨P, hPprime⟩ := Subtype.ext (Finset.mem_filter.1 hq).2
      subst hP'
      exact ⟨ι', Finset.mem_univ _, rfl⟩
    · intro ι _
      rfl
  rw [hB, ← Finset.mul_sum, finrank_ring_hom_of_number_field_lem h_step_52168 (g P), Module.finrank_eq_card_basis AuxStruct101.w.b]
  have aux_sym_6653 : (Fintype.card AuxStruct101.w.D : ℝ) ≠ 0 := by
    have : 0 < Fintype.card AuxStruct101.w.D := by
      rw [← Module.finrank_eq_card_basis AuxStruct101.w.b]; exact Module.finrank_pos
    exact_mod_cast this.ne'
  field_simp

end aux_sym_10207
