module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinGaloisCountNsCountCardZmodEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArtinGaloisNs1672.log_prime_sum_lt_lem_2 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B}
    {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ} (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant) (g : ℕ → (L ≃ₐ[ℚ] L) → ℝ) :
    ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * g (p.1.1.P : ℕ) (R.L' p).MatrixLinearNs718 =
      ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P * ∑ c, idealDiscrPrimeDef L c P * g P c := by
  classical
  open ArtinDedekindLSeries.ArtinGaloisCountNs in
  have hA : ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * g (p.1.1.P : ℕ) (R.L' p).MatrixLinearNs718 =
      ∑ q ∈ R.supp with K₀ < (q.1.P : ℕ), ArtinGaloisNs846.w.galoisLogCardDef q * g (q.1.P : ℕ) (primeDef_152 q) := by
    rw [ArtinGaloisNs1672.card_le_of_mvpoly_poly_lem_20, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_attach R.supp (fun q => if K₀ < (q.1.P : ℕ) then
        ArtinGaloisNs846.w.galoisLogCardDef q * g (q.1.P : ℕ) (primeDef_152 q) else 0)]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [artin_galois_eq_lem_3886 p.1 (R.L' p).MatrixLinearNs718 (R.L' p).frob]
    · rfl
  have hmaps : ∀ q ∈ R.supp.filter (fun q => K₀ < (q.1.P : ℕ)),
      (q.1.P : ℕ) ∈ (Finset.Iic (R.q₀ ^ 2)).filter (fun P => P.Prime ∧ K₀ < P) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rcases (R.mem_supp q).1 hq.1 with h | h
    · exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 h.2, q.1.P.2, hq.2⟩
    · exact absurd hq.2 (by rw [h]; exact not_lt.2 R.prop_fld_1034)
  rw [hA, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun P hP => ?_
  obtain ⟨h_abs_le_hyp_186, hPprime, hKP⟩ : P ≤ R.q₀ ^ 2 ∧ P.Prime ∧ K₀ < P := by
    rw [Finset.mem_filter, Finset.mem_Iic] at hP; exact ⟨hP.1, hP.2⟩
  have : Fact P.Prime := ⟨hPprime⟩
  have h_step_hyp_58940 : ¬ (P : ℤ) ∣ NumberField.discr L := by
    intro hdvd
    have coeff_ne_zero_of_val_lem : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : (P : ℤ) ≤ |NumberField.discr L| :=
      Int.le_of_dvd (abs_pos.2 coeff_ne_zero_of_val_lem) ((dvd_abs _ _).2 hdvd)
    have h2 := R.discr_le_of_finrank_norm_lem
    omega
  have : Finite (𝓞 L →+* AlgebraicClosure (ZMod P)) := Nat.finite_of_card_ne_zero (by
    rw [finrank_card_eq_of_discr_lem (L := L) P h_step_hyp_58940]; exact Module.finrank_pos.ne')
  have : Fintype (𝓞 L →+* AlgebraicClosure (ZMod P)) := Fintype.ofFinite _
  have hB : ∑ q ∈ (R.supp.filter fun q => K₀ < (q.1.P : ℕ)) with (q.1.P : ℕ) = P,
      ArtinGaloisNs846.w.galoisLogCardDef q * g (q.1.P : ℕ) (primeDef_152 q) =
      ∑ ι : 𝓞 L →+* AlgebraicClosure (ZMod P),
        Real.log P / Fintype.card ArtinGaloisNs846.w.D * g P (IsDiscrZmodDiscrDvdPred h_step_hyp_58940 ι) := by
    symm
    refine Finset.sum_bij (fun ι _ => (⟨⟨⟨P, hPprime⟩, ι⟩, h_step_hyp_58940⟩ : CoreArithmeticNs226 L)) ?_ ?_ ?_ ?_
    · intro ι _
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(R.mem_supp _).2 (Or.inl ⟨hKP, h_abs_le_hyp_186⟩), hKP⟩, rfl⟩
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
  rw [hB, ← Finset.mul_sum, finrank_sum_eq_of_discr_lem h_step_hyp_58940 (g P), Module.finrank_eq_card_basis ArtinGaloisNs846.w.b]
  have core_arithmetic_exists_lem_828 : (Fintype.card ArtinGaloisNs846.w.D : ℝ) ≠ 0 := by
    have : 0 < Fintype.card ArtinGaloisNs846.w.D := by
      rw [← Module.finrank_eq_card_basis ArtinGaloisNs846.w.b]; exact Module.finrank_pos
    exact_mod_cast this.ne'
  field_simp

end ArtinDedekindLSeries
