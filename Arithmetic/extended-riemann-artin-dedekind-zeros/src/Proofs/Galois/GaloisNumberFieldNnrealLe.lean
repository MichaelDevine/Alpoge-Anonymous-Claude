module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldAlgHomLe10
public import Proofs.Galois.GaloisNumberFieldAlgHom23
public import Proofs.Galois.GaloisNumberFieldAlgHomLe2
public import Proofs.Galois.GaloisNumberFieldNnrealLe7

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs3715.sum_le_lem_77 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∃ v : R.supp → Fin AuxStruct101.I → AuxNs3964.AuxNs4072 L, (∀ p b, (R.L' p).auxDef_13387 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_2818 p.1) (v p b)) ∧
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
      ∀ p ∈ R.aux_sym_4293,
        ∑ b, (((R.L' p).A : ℝ) * sumDef_210 AuxStruct101.aux_sym_3042 ((R.L' p).aux_sym_8338 (v p b)) + (R.L' p).AuxStruct7 (R.finsetSumDef_23 p.1 p.2 b)) -
            (AuxStruct101.I + 1) * AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) ≤
          (R.fld_382 p.1).b (R.auxDef_9476 X) ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨k', aux_sym_6792, hP⟩ := AuxNs3964.aux_le_lem_794 hH 3 2
  obtain ⟨c₁, h₁⟩ := AuxNs4097.aux_le_lem_875 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := AuxNs4097.aux_sym_153 hH k' β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := AuxNs4097.aux_sym_288 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ c₂) (max c₃ aux_sym_6792), fun h_step_22687 hc aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_step_22687 (le_trans (by omega) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₂, hx₂⟩ := h₂ h_step_22687 (le_trans (by omega) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₃, hx₃⟩ := h₃ h_step_22687 (le_trans (by omega) hc) aux_sym_10075 aux_sym_1105 c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun AuxStruct101 R hx => ?_⟩
  have hx1 : x₁ ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h_step_28230 : (1 : ℝ) ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hT := hx₂ AuxStruct101 R hx2
  have hT' : ∀ (p : R.supp) (b : Fin AuxStruct101.I), _ := fun p b => (hT p).2 b
  choose v aux_sym_6589 using hT'
  refine ⟨v, fun p b => (aux_sym_6589 p b).1, fun X aux_sym_7894 h_step_4137 p hp => ?_⟩
  haveI := AuxStruct101.fld_337
  obtain ⟨h_step_34781, hS, hS', hr, hsA, hβ, h_step_41736, h_step_27993⟩ := hx₃ AuxStruct101 R hx3 p
  have hB := hx₁ AuxStruct101 R hx1 p hp (v p) (fun b => (aux_sym_6589 p b).1) X aux_sym_7894 h_step_4137
  have h_step_1921 : (R.L' p).AuxNs149 aux_sym_6792 := AuxNs3964.AuxNs149.mono (le_trans (by omega) hc) (R.fld_1504 p.1 p.2)
  have hPc : ∀ k : R.AuxStruct203,
      (R.fld_382 p.1).b (R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k))
          ((R.fld_382 p.1).aux_sym_344 ((R.L' p).A • R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_8338 (v p (R.auxDef_8728 k))) AuxStruct101.q (X k))) -
          (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ ≤
        (R.fld_382 p.1).b (R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k))
          ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)) := fun k =>
    hP (R.L' p) h_step_1921 R.auxDef_8728 AuxStruct101.aux_sym_3042 AuxStruct101.q R.q' X aux_sym_7894 (h_step_34781 X aux_sym_7894 h_step_4137) (AuxStruct101.aux_sym_3042 / 2)
      (fun b => (R.L' p).aux_sym_8338 (v p b)) (AuxStruct101.aux_sym_2818 p.1) (fun b => (aux_sym_6589 p b).1.2.2.2.1) (fun b => (aux_sym_6589 p b).2.1)
      hS hS' hr (fun b => (aux_sym_6589 p b).2.2.1) hsA hβ _ k ((hT p).1 k)
  have h_step_12468 : ∀ b, _ := fun b => (aux_sym_6589 p b).2.2.2 X aux_sym_7894 h_step_4137
  have e1 := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => h_step_12468 b)
  have e2 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hPc k)
  have aux_sym_7858 : ∀ T : Fin AuxStruct101.I → R.AuxStruct203 → ℝ,
      (∑ b, ∑ k ∈ Finset.univ.filter (fun k => R.auxDef_8728 k = b), T b k) = ∑ k, T (R.auxDef_8728 k) k := by
    intro T
    rw [← Finset.sum_fiberwise Finset.univ R.auxDef_8728 (fun k => T (R.auxDef_8728 k) k)]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun k hk => ?_))
    rw [(Finset.mem_filter.1 hk).2]
  replace e1 := le_trans e1 (le_of_eq (aux_sym_7858 _))
  beta_reduce at e1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e1 e2
  have h_step_23563 : 0 ≤ AuxStruct101.x ^ (-8 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hI : (0 : ℝ) ≤ AuxStruct101.I := Nat.cast_nonneg _
  have hP0 : 0 ≤ AuxStruct101.I * (AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ)) := mul_nonneg hI (mul_nonneg h_step_27993 h_step_23563)
  nlinarith [hB, e1, e2, h_step_41736, hP0, mul_nonneg h_step_27993 h_step_23563]

end aux_sym_10207
