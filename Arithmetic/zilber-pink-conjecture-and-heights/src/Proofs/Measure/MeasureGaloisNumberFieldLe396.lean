module
public import Proofs.Measure.MeasureGaloisNumberField286
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Measure.MeasureGaloisNumberField298
public import Proofs.Measure.MeasureGaloisNumberField343
public import Proofs.Measure.MeasureGaloisNumberFieldEq132
public import Proofs.Measure.MeasureGaloisNumberFieldEq134
public import Proofs.Measure.MeasureGaloisNumberField259
public import Proofs.Measure.MeasureGaloisNumberFieldLe410
public import Proofs.General.ExpLe9
public import Proofs.Galois.GaloisNumberFieldPolyLe4
public import Proofs.Galois.GaloisNumberFieldFinrankEq11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs72

theorem le_of_alg_hom_lem_49 {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) (hc : 1 ≤ c) :
    100 ≤ aux_sym_5427 ∧ 2 ≤ g.β ∧ 1 ≤ aux_sym_11017 p ∧ aux_sym_11017 p ≤ aux_sym_5427 ∧ aux_sym_5427⁻¹ ≤ g.η ∧ 0 < g.η ∧ g.η ≤ 1 := by
  have hT := K.fld_1559
  have aux_sym_9572 : (1 : ℝ) ≤ aux_sym_5427 := by linarith
  have aux_sym_9897 : aux_sym_5427 ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_45983 : (1 : ℝ) ≤ sc.T := aux_sym_9572.trans aux_sym_9897
  have hβ : sc.T ^ c ≤ g.β := K.aux_sym_7415.1.2.2.2.1
  have h_step_13241 : sc.T ≤ sc.T ^ c := le_self_pow₀ h_step_45983 (by omega)
  have hP1 : (1 : ℝ) ≤ (aux_sym_1974 p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hf : ringHomDef_152 p ≤ Fintype.card w.D := by
    have h1 := (finrank_ideal_le_lem_7 p).2.2
    have h3 : Fintype.card w.D = Module.finrank ℚ L := by exact_mod_cast w.toAuxStruct6.finrank_card_eq_lem_3
    rw [h3]
    exact h1
  refine ⟨hT, by linarith, one_le_pow₀ hP1, ?_, K.eta, g.fld_2681, g.fld_1681.trans (by norm_num)⟩
  calc aux_sym_11017 p = (aux_sym_1974 p : ℝ) ^ (ringHomDef_152 p - 1) := rfl
    _ ≤ (aux_sym_1974 p : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 (by omega)
    _ ≤ aux_sym_5427 := K.aux_sym_6155

end MeasureGaloisNs72

theorem alg_hom_exp_ne_zero_lem_6 (hH : expNnrealDef_4 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172), aux_sym_3172 ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_step_22432 : K.algHomNnrealDef_10 aux_sym_4014 a, (Fintype.card ν : ℝ) ≤ aux_sym_5427 ^ 4 →
    ∀ X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ), AuxNs2909 (fun o γ => X γ o) → aux_sym_2804 (Λ.aux_sym_283 X) ^ 2 ≤ aux_sym_5427 ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * aux_sym_5427 ^ 2 →
      K.AuxNs421 (aux_sym_4014 x) → K.AuxNs421 (aux_sym_4014 y) → (aux_sym_4014 y : ℝ) * K.Γ ≤ aux_sym_4014 x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.AuxNs421 (aux_sym_4014 (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (nnrealDef_131 g (K.iA α₀) (aux_sym_11017 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      auxDef_6478 (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * aux_sym_11017 p →
      hi * aux_sym_11017 p ≤ (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p * lo / 2 →
      aux_sym_6129 (w.auxDef_6224 p (Λ.aux_sym_283 X))
               (w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) (K.aux_lem_28808 fun α => h_step_22432.2 (pos α))
                 fun α => X (pos α))) ≤
        aux_sym_6129 (w.auxDef_6224 p (Λ.aux_sym_283 X))
          (w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (Function.update pos α₀ y α)) (K.aux_lem_28808 fun α => h_step_22432.2 _)
            fun α => X (Function.update pos α₀ y α))) + aux_sym_5427 ^ (-30 : ℤ) := by
  obtain ⟨c₀, hc₀, hB⟩ := alg_hom_exp_ne_zero_lem_5 hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ h_step_33009 h_step_22432 hcard X hX aux_sym_2202 x y lo hi hxy hσ h_step_38957
    h_step_26770 hhi h_step_15048 h_step_2653 h_step_45974 pos hpos h_step_51285 α₀ hα₀ hy lo' hi' h_step_5932 h_step_17529 h_step_37922 h_step_9441 hq
  obtain ⟨σ₀, _, _, h_step_41925, _, _, h_step_39495, _, _, N, _, h_step_41724, _, C, _, _, S, hT, hC, hΦ, hu, hu', h_step_28888, h_step_24262, h_step_44928, h_step_5325,
    h_step_712, h_step_47149, h_step_40074⟩ := hB c hc cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ h_step_33009 h_step_22432 hcard X hX aux_sym_2202 x y lo hi hxy hσ
    h_step_38957 h_step_26770 hhi h_step_15048 h_step_2653 h_step_45974 pos hpos h_step_51285 α₀ hα₀ hy lo' hi' h_step_5932 h_step_17529 h_step_37922 h_step_9441 hq
  obtain ⟨h_step_49552, h_step_6493, h_step_8187, h_step_49029, h_step_39700, h_step_25833, h_step_21851⟩ := MeasureGaloisNs72.le_of_alg_hom_lem_49 K (by omega)
  have h_step_54627 : 0 ≤ lo := by linarith
  have h_step_32623 : 2 ≤ hi := by linarith
  have aux_sym_4786 : 0 < aux_sym_5427 := by linarith
  have h_step_17208 : 0 ≤ aux_sym_11017 p := by linarith
  have hτ : S.E.aux_sym_7877.τ = S.D.aux_sym_7877.τ := h_step_24262.trans h_step_28888.symm
  have aux_sym_4200 : 1 ≤ Real.exp g.η := Real.one_le_exp h_step_25833.le
  have h_step_6984 : Real.exp g.η ≤ aux_sym_5427 :=
    (Real.exp_le_exp.mpr h_step_21851).trans (by linarith [Real.exp_one_lt_d9])
  have h_step_25079 : aux_sym_5427 ^ 3 ≤ sc.T ^ 2 := by
    rw [K.T_eq, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_45916 : 0 ≤ g.β := by linarith
  have h_step_42179 : aux_sym_11017 p * hi ≤ g.β * aux_sym_5427 ^ 3 := by
    calc aux_sym_11017 p * hi ≤ aux_sym_5427 * (g.β * aux_sym_5427 ^ 2) := mul_le_mul h_step_49029 hhi (by linarith) aux_sym_4786.le
      _ = g.β * aux_sym_5427 ^ 3 := by ring
  set aux_sym_2277 : ℝ≥0 := lo.toNNReal with h_step_51903
  set HI : ℝ≥0 := (aux_sym_11017 p * hi).toNNReal with h_step_18194
  have h_step_46242 : (aux_sym_2277 : ℝ) = lo := Real.coe_toNNReal _ h_step_54627
  have h_step_29385 : (HI : ℝ) = aux_sym_11017 p * hi := Real.coe_toNNReal _ (mul_nonneg h_step_17208 (by linarith))
  have h_step_17712 : 1 ≤ HI := by
    rw [← NNReal.coe_le_coe, h_step_29385, NNReal.coe_one]; nlinarith
  have h_step_36193 : (aux_sym_2277 : ℝ) ≤ g.β * S.aux_sym_5427 ^ 2 := by rw [h_step_46242, hT]; linarith
  have aux_sym_5952 := S.of_nnreal_lem_66 hτ aux_sym_2277 HI (by rw [h_step_46242, h_step_44928]) h_step_36193 h_step_17712
    (by rw [h_step_29385, h_step_5325]; exact le_mul_of_one_le_left (by linarith) h_step_8187)
    (by rw [h_step_29385]; exact h_step_42179.trans (mul_le_mul_of_nonneg_left h_step_25079 h_step_45916))
  have h_step_40805 := S.aux_sym_1727 S.D.auxDef_261 aux_sym_2277 HI S.D.aux_sym_1718 S.D.aux_sym_1612 aux_sym_5952 (by rw [h_step_46242]; exact h_step_38957) h_step_36193 (by rw [h_step_46242, h_step_712])
    (by rw [h_step_46242, h_step_47149]; exact h_step_26770.trans (le_mul_of_one_le_left (by linarith) aux_sym_4200)) h_step_17712
    (by rw [h_step_29385, h_step_40074, mul_comm]; exact h_step_9441)
    (by rw [h_step_29385]; exact h_step_42179.trans (mul_le_mul_of_nonneg_left h_step_25079 h_step_45916)) (by rw [h_step_29385, hT]; exact h_step_42179)
    (by rw [h_step_29385, h_step_46242, hC, mul_comm (aux_sym_11017 p) hi]; exact_mod_cast hq)
  have hswap := S.le_of_exp_lem_50 hτ (by rw [hT]; exact h_step_39700) h_step_21851
    (by rw [h_step_5325, h_step_47149, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] <;> exact le_rfl)
    (by rw [h_step_47149, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; linarith)
    (by
      rw [h_step_47149, hT]
      calc Real.exp g.η * hi ≤ aux_sym_5427 * (g.β * aux_sym_5427 ^ 2) := mul_le_mul h_step_6984 hhi (by linarith) aux_sym_4786.le
        _ = g.β * aux_sym_5427 ^ 3 := by ring)
  have hcomm : aux_sym_6129 S.D.auxDef_261 S.E.auxDef_261 = aux_sym_6129 S.E.auxDef_261 S.D.auxDef_261 := by unfold aux_sym_10020.aux_sym_6129; rw [dist_comm]; ring
  have h2 := aux_le_lem_6927 (aux_sym_5427 := aux_sym_5427) (by linarith)
  have key : aux_sym_6129 (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ aux_sym_6129 (S.Φ S.D.c₀) (w.auxDef_6224 p S.u') + aux_sym_5427 ^ (-30 : ℤ) := by
    rw [hT] at h_step_40805 hswap; linarith
  rw [hΦ, hu, hu'] at key
  exact key

theorem alg_hom_exp_ne_zero_lem_8 (hH : expNnrealDef_4 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172), aux_sym_3172 ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_step_22432 : K.algHomNnrealDef_10 aux_sym_4014 a, (Fintype.card ν : ℝ) ≤ aux_sym_5427 ^ 4 →
    ∀ X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ), AuxNs2909 (fun o γ => X γ o) → aux_sym_2804 (Λ.aux_sym_283 X) ^ 2 ≤ aux_sym_5427 ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * aux_sym_5427 ^ 2 →
      K.AuxNs421 (aux_sym_4014 x) → K.AuxNs421 (aux_sym_4014 y) → (aux_sym_4014 y : ℝ) * K.Γ ≤ aux_sym_4014 x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.AuxNs421 (aux_sym_4014 (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (nnrealDef_131 g (K.iA α₀) (aux_sym_11017 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      auxDef_6478 (g := g) a x y 1 lo hi → lo ≤ lo' → aux_sym_11017 p * hi ≤ (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * aux_sym_11017 p →
      aux_sym_6129 (w.auxDef_6224 p (Λ.aux_sym_283 X))
               (w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) (K.aux_lem_28808 fun α => h_step_22432.2 (pos α))
                 fun α => X (pos α))) ≤
        aux_sym_6129 (w.auxDef_6224 p (Λ.aux_sym_283 X))
          (w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (Function.update pos α₀ y α)) (K.aux_lem_28808 fun α => h_step_22432.2 _)
            fun α => X (Function.update pos α₀ y α))) + aux_sym_5427 ^ (-30 : ℤ) := by
  obtain ⟨c₀, hc₀, hB⟩ := alg_hom_exp_ne_zero_lem_3 hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ h_step_33009 h_step_22432 hcard X hX aux_sym_2202 x y lo hi hxy hσ h_step_38957
    h_step_26770 hhi h_step_15048 h_step_2653 h_step_45974 pos hpos h_step_51285 α₀ hα₀ hy lo' hi' h_step_5932 h_step_17529 h_step_27227 hq h_step_9441
  obtain ⟨σ₀, _, _, h_step_41925, _, _, h_step_39495, _, _, N, _, h_step_41724, _, C, _, _, S, hT, hC, hΦ, hu, hu', h_step_28888, h_step_24262, h_step_44928, h_step_5325,
    h_step_712, h_step_47149, h_step_40074, hQ⟩ := hB c hc cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ h_step_33009 h_step_22432 hcard X hX aux_sym_2202 x y lo hi hxy hσ
    h_step_38957 h_step_26770 hhi h_step_15048 h_step_2653 h_step_45974 pos hpos h_step_51285 α₀ hα₀ hy lo' hi' h_step_5932 h_step_17529 h_step_27227 hq h_step_9441
  obtain ⟨h_step_49552, h_step_6493, h_step_8187, h_step_49029, h_step_39700, h_step_25833, h_step_21851⟩ := MeasureGaloisNs72.le_of_alg_hom_lem_49 K (by omega)
  have h_step_54627 : 0 ≤ lo := by linarith
  have h_step_21650 : 2 ≤ lo := by linarith
  have aux_sym_4786 : 0 < aux_sym_5427 := by linarith
  have h_step_17208 : 0 ≤ aux_sym_11017 p := by linarith
  have hem : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h_step_25833.le)
  have h_step_15944 : 49 / 50 ≤ Real.exp (-g.η) := by
    have := Real.add_one_le_exp (-g.η); linarith [g.fld_1681]
  have h_step_25079 : aux_sym_5427 ^ 3 ≤ sc.T ^ 2 := by
    rw [K.T_eq, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_45916 : 0 ≤ g.β := by linarith
  have h_step_42179 : aux_sym_11017 p * hi ≤ g.β * aux_sym_5427 ^ 3 := by
    calc aux_sym_11017 p * hi ≤ aux_sym_5427 * (g.β * aux_sym_5427 ^ 2) := mul_le_mul h_step_49029 hhi (by linarith) aux_sym_4786.le
      _ = g.β * aux_sym_5427 ^ 3 := by ring
  set aux_sym_2277 : ℝ≥0 := lo.toNNReal with h_step_51903
  have h_step_46242 : (aux_sym_2277 : ℝ) = lo := Real.coe_toNNReal _ h_step_54627
  have h_step_36193 : (aux_sym_2277 : ℝ) ≤ g.β * S.aux_sym_5427 ^ 2 := by rw [h_step_46242, hT]; linarith
  have aux_sym_5952 := S.of_nnreal_lem_417 h_step_28888 hQ aux_sym_2277 (by rw [h_step_46242, h_step_44928]) h_step_36193 (by rw [h_step_5325]; linarith)
  rw [h_step_5325] at aux_sym_5952
  set HI : ℝ≥0 := (aux_sym_11017 p * hi).toNNReal with h_step_18194
  have h_step_29385 : (HI : ℝ) = aux_sym_11017 p * hi := Real.coe_toNNReal _ (mul_nonneg h_step_17208 (by linarith))
  have h_step_17712 : 1 ≤ HI := by
    rw [← NNReal.coe_le_coe, h_step_29385, NNReal.coe_one]; nlinarith
  have h_step_23956 : Real.exp (-g.η) * lo * aux_sym_11017 p ≤ aux_sym_11017 p * hi := by
    calc Real.exp (-g.η) * lo * aux_sym_11017 p ≤ 1 * hi * aux_sym_11017 p :=
          mul_le_mul_of_nonneg_right (mul_le_mul hem h_step_26770 h_step_54627 zero_le_one) h_step_17208
      _ = aux_sym_11017 p * hi := by ring
  have h_step_40805 := S.aux_sym_1727 S.auxDef_1458 aux_sym_2277 HI S.D.aux_sym_1718 S.D.aux_sym_1612 aux_sym_5952 (by rw [h_step_46242]; exact h_step_38957) h_step_36193 (by rw [h_step_46242, h_step_712])
    (by rw [h_step_46242, h_step_47149]; exact h_step_27227) h_step_17712
    (by rw [h_step_29385, h_step_40074]; exact h_step_9441.trans h_step_23956)
    (by rw [h_step_29385]; exact h_step_42179.trans (mul_le_mul_of_nonneg_left h_step_25079 h_step_45916)) (by rw [h_step_29385, hT]; exact h_step_42179)
    (by rw [h_step_29385, h_step_46242, hC]; exact_mod_cast hq)
  have hswap := S.le_of_exp_lem_19 h_step_28888 hQ (by rw [hT]; exact h_step_39700) h_step_21851 (by rw [h_step_40074, h_step_44928]; exact h_step_9441)
    (by
      rw [h_step_44928]
      have h1 : 1 ≤ Real.exp (-g.η) * lo := by nlinarith
      exact one_le_mul_of_one_le_of_one_le h1 h_step_8187)
    (by
      rw [h_step_44928, hT]
      calc Real.exp (-g.η) * lo * aux_sym_11017 p ≤ 1 * (g.β * aux_sym_5427 ^ 2) * aux_sym_5427 :=
            mul_le_mul (mul_le_mul hem (h_step_26770.trans hhi) h_step_54627 zero_le_one) h_step_49029 h_step_17208 (by positivity)
        _ = g.β * aux_sym_5427 ^ 3 := by ring)
  have hcomm : aux_sym_6129 (w.auxDef_6224 p S.u') (S.Φ S.D.c₀) = aux_sym_6129 (S.Φ S.D.c₀) (w.auxDef_6224 p S.u') := by
    unfold aux_sym_10020.aux_sym_6129; rw [dist_comm]; ring
  have h2 := aux_le_lem_6927 (aux_sym_5427 := aux_sym_5427) (by linarith)
  have key : aux_sym_6129 (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ aux_sym_6129 (S.Φ S.D.c₀) (w.auxDef_6224 p S.u') + aux_sym_5427 ^ (-30 : ℤ) := by
    rw [hT] at h_step_40805 hswap; linarith
  rw [hΦ, hu, hu'] at key
  exact key

end aux_sym_9833.Field.AuxNs305.AuxNs6869
