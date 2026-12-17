module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldAlgHomLe21
public import Proofs.Galois.GaloisNumberFieldAlgHom17
public import Proofs.Galois.GaloisNumberFieldAlgHomLe2
public import Proofs.Galois.GaloisNumberFieldAlgHom23
public import Proofs.Measure.MeasureGaloisNumberField91
public import Proofs.Galois.GaloisNumberFieldDistLe24
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Galois.GaloisNumberFieldNnreal14
public import Proofs.Galois.GaloisNumberFieldAlgHomLe13
public import Proofs.Galois.GaloisNumberFieldAlgHomLe17

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs1123

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_1061 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ p ∈ R.finsetDef_14, ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 → ∀ ν : Fin AuxStruct101.N,
      haveI := AuxStruct101.fld_337
      ∑ τ, ∑ j ∈ Finset.range (R.L' p).aux_sym_7328, (R.L' p).auxDef_5233 * (R.L' p).expDef_32 j *
          ((R.r' : ℝ) * ((R.L' p).flat AuxStruct101.a₀ (R.S (.inl ν)) τ j : ℝ) - ((R.L' p).flat AuxStruct101.a₀ (R.S (.inl ν)) τ j : ℝ) * (((R.L' p).flat AuxStruct101.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) - AuxStruct101.I * AuxStruct101.a₀ * AuxStruct101.x ^ (-8 : ℝ) / (4 * (Fintype.card R.AuxStruct203 : ℝ)) ≤
        (R.fld_382 p.1).b (R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S (.inl ν)))) AuxStruct101.q (X (.inl ν)))
          ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, h_step_7463⟩ := AuxNs3964.alg_hom_exp_ne_zero_lem_9 hH 2
  obtain ⟨cG, h_step_11323⟩ := AuxNs3964.aux_le_lem_7714 hH 3 2
  obtain ⟨aux_sym_10311, hA⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  obtain ⟨aux_sym_519, hB⟩ := AuxNs4097.aux_sym_288 (L := L) β₀ A a K₀ Q cH
  obtain ⟨aux_sym_6769, hC⟩ := AuxNs4097.aux_sym_153 hH 2 β₀ A a K₀ Q cH
  obtain ⟨cS, hS⟩ := GaloisNumberFieldNs3.aux_sym_5205 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max (max cF cG) (max aux_sym_10311 aux_sym_519)) (max aux_sym_6769 cS), fun h_step_22687 hc aux_sym_10075 aux_sym_1105 c B => ?_⟩
  have hcF : cF ≤ h_step_22687 := le_trans (by simp) hc
  have aux_sym_4071 : cG ≤ h_step_22687 := le_trans (by simp) hc
  obtain ⟨x₁, g₁⟩ := hA h_step_22687 (le_trans (by simp) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₂, g₂⟩ := hB h_step_22687 (le_trans (by simp) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₃, g₃⟩ := hC h_step_22687 (le_trans (by simp) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₄, g₄⟩ := hS h_step_22687 (le_trans (by simp) hc) aux_sym_10075 aux_sym_1105 c B
  refine ⟨max (max x₁ x₂) (max x₃ x₄), fun AuxStruct101 R hx p hp X aux_sym_7894 h_step_4137 ν => ?_⟩
  haveI := AuxStruct101.fld_337
  obtain ⟨h_step_18674, -, -, -, -, -, h_step_52301, h_step_30387, -, -, -, -⟩ := g₁ AuxStruct101 R (le_trans (by simp) hx)
  obtain ⟨h_step_34781, -, -, -, -, -, -, -⟩ := g₂ AuxStruct101 R (le_trans (by simp) hx) p
  obtain ⟨h_step_20527, -⟩ := g₃ AuxStruct101 R (le_trans (by simp) hx) p
  obtain ⟨hnr, h_step_25315, h_step_13948, h_step_12497, h_step_28461, h_step_53964, hra, h_step_1806⟩ := g₄ AuxStruct101 R (le_trans (by simp) hx)
  have h_step_11403 : (R.L' p).P = Q := (Finset.mem_filter.1 hp).2
  have h_step_51776 : (R.L' p).AuxNs149 cF := AuxNs3964.AuxNs149.mono hcF (R.fld_1504 p.1 p.2)
  have h_step_30442 : (R.L' p).AuxNs149 cG := AuxNs3964.AuxNs149.mono aux_sym_4071 (R.fld_1504 p.1 p.2)
  have hβ : (R.L' p).g.β = R.β := R.fld_551 p.1 p.2
  have aux_sym_1266 : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.aux_sym_5516
  have h_step_48416 : ∀ τ j, (R.L' p).flat AuxStruct101.a₀ (R.S (.inl ν)) τ j ≤ AuxStruct101.sc.n := fun τ j =>
    AuxNs3964.aux_lem_8200 (h_step_18674 p (R.auxDef_8728 (.inl ν))) ⟨.inl ν, rfl⟩ τ j
  have h_step_41141 : ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < (R.L' p).aux_sym_7328 → y.2 < (R.L' p).aux_sym_7328 →
      (R.L' p).flat AuxStruct101.a₀ (R.S (.inl ν)) x.1 x.2 ≠ 0 → (R.L' p).flat AuxStruct101.a₀ (R.S (.inl ν)) y.1 y.2 ≠ 0 →
      (R.L' p).auxDef_12773 x = (R.L' p).auxDef_12773 y → x = y := fun x y _ _ hx hy ht =>
    AuxNs3964.eq_of_alg_hom_lem_83 (h_step_18674 p (R.auxDef_8728 (.inl ν))) ⟨.inl ν, rfl⟩ hx hy ht
  have aux_sym_8976 : ∀ τ j, j < (R.L' p).aux_sym_7328 → (R.L' p).flat AuxStruct101.a₀ (R.S (.inl ν)) τ j ≠ 0 →
      (R.r' : ℝ) * (R.L' p).expDef_32 j ≤ AuxStruct101.aux_sym_2363 := fun τ j _ hf =>
    (mul_le_mul_of_nonneg_left
      (GaloisNumberFieldNs63.le_of_alg_hom_lem_33 R p (h_step_18674 p (R.auxDef_8728 (.inl ν))) ⟨.inl ν, rfl⟩ τ j hf)
      (Nat.cast_nonneg _)).trans hra
  have h_step_10511 : AuxStruct101.aux_sym_2363 ≤ (R.L' p).g.β * (R.L' p).Z := by rw [hβ]; exact h_step_53964
  have hnn : AuxStruct101.sc.n ≤ (R.L' p).sc.n := by
    show AuxStruct101.sc.n ≤ R.sc'.n
    rw [R.n'_eq]; exact_mod_cast h_step_13948.trans (Nat.le_ceil _)
  have h_step_32506 : (R.L' p).AuxNs2627 AuxStruct101.sc.n ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S (.inl ν)))) AuxStruct101.q :=
    ⟨AuxStruct101.sc.aux_sym_1418, hnn, h_step_13948, AuxNs3964.AuxNs3630.aux_sym_7704 (R.L' p) h_step_48416, h_step_12497⟩
  have h_step_4337 : (AuxStruct101.q : ℝ) * (R.L' p).Υ ≤ Real.exp ((R.L' p).Z ^ 2) := (h_step_52301 p).2.2.2
  have hX : AuxNs2909 (X (.inl ν)) := R.aux_lem_7411 h_step_4137 _
  have hF := h_step_7463 (R.L' p) h_step_51776 AuxStruct101.sc.n R.r' AuxStruct101.q ((R.L' p).flat AuxStruct101.a₀ (R.S (.inl ν))) AuxStruct101.aux_sym_2363 (X (.inl ν))
    AuxStruct101.sc.aux_sym_1418 hnr h_step_25315 h_step_48416 h_step_41141 aux_sym_8976 h_step_10511 h_step_32506 (h_step_30387 p hp) h_step_4337 hX
  have htA : AuxStruct101.aux_sym_2363 ≤ ((R.L' p).A : ℝ) := h_step_10511.trans (Real.le_coe_toNNReal _)
  have hdvd : (R.L' p).P ^ R.r' ∣ R.q' := by rw [h_step_11403]; exact dvd_mul_right _ _
  have h_step_43660 : (R.r' : ℝ) ≤ (R.L' p).Z ^ 3 := h_step_25315.trans (le_self_pow₀ aux_sym_1266 (by norm_num))
  have hG := (h_step_11323 (R.L' p) h_step_30442 R.auxDef_8728 AuxStruct101.aux_sym_3042 AuxStruct101.q R.q' X aux_sym_7894 (h_step_34781 X aux_sym_7894 h_step_4137) R.r' AuxStruct101.aux_sym_2363 h_step_28461 htA hdvd h_step_43660
    ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S (.inl ν)))) (.inl ν) (h_step_20527 (.inl ν))).1
  have h_step_45346 : (R.L' p).auxDef_5154 R.auxDef_8728 ((R.L' p).P ^ R.r') X aux_sym_7894 = R.aux_sym_4354 X aux_sym_7894 := by rw [h_step_11403]; rfl
  have key : (R.fld_382 p.1).b (R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S (.inl ν)))) AuxStruct101.q (X (.inl ν)))
        ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) =
      (R.L' p).S.b ((R.L' p).ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S (.inl ν)))) AuxStruct101.q (X (.inl ν)))
        ((R.L' p).S.aux_sym_344 (AuxStruct101.aux_sym_2363.toNNReal • (R.L' p).auxDef_5154 R.auxDef_8728 ((R.L' p).P ^ R.r') X aux_sym_7894)) := by
    rw [h_step_45346]; rfl
  have h_step_26848 : (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ + (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ ≤
      AuxStruct101.I * AuxStruct101.a₀ * AuxStruct101.x ^ (-8 : ℝ) / (4 * (Fintype.card R.AuxStruct203 : ℝ)) := by
    rw [hβ]; show R.β * (R.Z ^ 2)⁻¹ + R.β * (R.Z ^ 2)⁻¹ ≤ _; linarith
  rw [key]
  linarith

end aux_sym_10207.AuxNs1123

end
