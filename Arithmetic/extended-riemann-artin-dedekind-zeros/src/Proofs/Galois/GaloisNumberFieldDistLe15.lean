module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Galois.GaloisNumberFieldAlgHomLe33
public import Proofs.Measure.MeasureGaloisNumberFieldLe193
public import Proofs.Galois.GaloisNumberFieldDistLe12

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs2216.GaloisNumberFieldNs114

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_sqrt_lem_4 {I s x d D : ℝ} (hI : 0 ≤ I) (hx : 1 ≤ x) (aux_sym_6653 : 0 ≤ d) (hD0 : 0 ≤ D)
    (hd : d ^ 2 ≤ I * x ^ (-25 : ℝ)) (hD : D ≤ s * Real.sqrt I * x ^ 2) :
    d * D ≤ I * s * x ^ (-8 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hsq : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI
  have h_step_42554 : (x ^ (-10 : ℝ)) ^ 2 = x ^ (-20 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h_step_24191 : x ^ (-25 : ℝ) ≤ x ^ (-20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have he : 0 ≤ Real.sqrt I * x ^ (-10 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hx0.le _)
  have h_step_27260 : d ≤ Real.sqrt I * x ^ (-10 : ℝ) := by
    have h2 : d ^ 2 ≤ (Real.sqrt I * x ^ (-10 : ℝ)) ^ 2 := by
      rw [mul_pow, hsq, h_step_42554]; exact hd.trans (mul_le_mul_of_nonneg_left h_step_24191 hI)
    nlinarith
  have h_step_21241 : x ^ (-10 : ℝ) * x ^ 2 = x ^ (-8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
  calc d * D ≤ (Real.sqrt I * x ^ (-10 : ℝ)) * (s * Real.sqrt I * x ^ 2) := mul_le_mul h_step_27260 hD hD0 he
    _ = Real.sqrt I ^ 2 * s * (x ^ (-10 : ℝ) * x ^ 2) := by ring
    _ = I * s * x ^ (-8 : ℝ) := by rw [hsq, h_step_21241]

theorem aux_decl_191 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ v : R.supp → Fin AuxStruct101.I → AuxNs3964.AuxNs4072 L, (∀ p b, (R.L' p).auxDef_13387 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_2818 p.1) (v p b)) →
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
      ∀ p ∈ R.aux_sym_4293,
        (R.fld_382 p.1).b (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894) ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)) ≤
          (R.fld_382 p.1).b
              ((haveI := AuxStruct101.fld_337
                aux_sym_4518 Finset.univ fun k => R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k)) ⊞₂
                R.aux_sym_4146 X aux_sym_7894)
              ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)) +
            AuxStruct101.I * AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := aux_sym_10207.GaloisNumberFieldNs85.aux_le_lem_7161 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := aux_sym_10207.MeasureGaloisNs114.sqrt_le_lem_53 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ h_step_22687 (le_of_max_le_left h_step_21470) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₂, hx₂⟩ := hc₂ h_step_22687 (le_of_max_le_right h_step_21470) aux_sym_10075 aux_sym_1105 c B
  refine ⟨max 1 (max x₁ x₂), fun AuxStruct101 R hx v aux_sym_6589 X aux_sym_7894 h_step_4137 p hp => ?_⟩
  have hx1 : 1 ≤ AuxStruct101.x := (le_max_left _ _).trans hx
  have hd := hx₁ AuxStruct101 R ((le_max_left _ _).trans ((le_max_right _ _).trans hx)) p X aux_sym_7894 h_step_4137
  have hN := hx₂ AuxStruct101 R ((le_max_right _ _).trans ((le_max_right _ _).trans hx)) p hp (v p) (fun b => aux_sym_6589 p b)
    X aux_sym_7894 h_step_4137
  have h_step_42243 : aux_sym_4249.aux_sym_127 (AuxStruct101.w.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact AuxStruct101.w.W.mass
  have hvol := ((R.fld_382 p.1).aux_sym_195.dist_nnreal_eq_zero_lem (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894) (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)).2.1
  have hdn : dist ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)) AuxNs423.o ≤ aux_sym_2804 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894) := by
    have h0 := (R.fld_382 p.1).aux_sym_195.dist_eq_lem_21 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)
    have h2 := aux_sym_6440.aux_eq_lem_10909 h_step_42243 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)
    have h3 := aux_sym_6881 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894).aux_sym_2728
    have h4 := aux_sym_6881 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)
    have h5 : aux_sym_2804 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894).aux_sym_2728 ≤ aux_sym_2804 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894) := by
      nlinarith [sq_nonneg (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894).aux_sym_181]
    exact h0.le.trans h5
  haveI := AuxStruct101.fld_337
  have hl := aux_sym_10207.GaloisNumberFieldNs115.aux_sym_2541 (R.fld_382 p.1) (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894)
    ((aux_sym_4518 Finset.univ fun k => R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k)) ⊞₂ R.aux_sym_4146 X aux_sym_7894)
    hvol
  have aux_sym_903 : dist (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894)
      ((aux_sym_4518 Finset.univ fun k => R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k)) ⊞₂
        R.aux_sym_4146 X aux_sym_7894) ≤
      dist (R.auxDef_9476 X) (aux_sym_4518 Finset.univ fun k => R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k)) := by
    simpa using dist_lem_19 (R.auxDef_9476 X) (R.aux_sym_4146 X aux_sym_7894)
      (aux_sym_4518 Finset.univ fun k => R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k)) (R.aux_sym_4146 X aux_sym_7894)
  have hI : (0 : ℝ) ≤ AuxStruct101.I := Nat.cast_nonneg _
  have key := le_of_sqrt_lem_4 hI hx1 dist_nonneg dist_nonneg hd (hdn.trans hN)
  have hm := mul_le_mul_of_nonneg_right aux_sym_903 (dist_nonneg (x := (R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894))
    (y := AuxNs423.o))
  rw [abs_le] at hl
  linarith [hl.2, hm, key]

end aux_sym_10207.AuxNs2216.GaloisNumberFieldNs114

end
