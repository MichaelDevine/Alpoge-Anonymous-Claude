module

public import Proofs.Measure.MeasureGaloisNumberField163
public import Proofs.Measure.MeasureGaloisNumberFieldLe145
public import Proofs.Measure.MeasureGaloisNumberField66
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero5
public import Proofs.Metric.ZmodDistLog2
public import Proofs.Measure.MeasureZmodDist35

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_22013 {w : AuxNs1686 L} {ω : AuxNs26} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e e' δ δ' : ℝ} (h : AuxNs5183 w ω y x e δ) (he : e ≤ e') (hδ : δ ≤ δ') : AuxNs5183 w ω y x e' δ' := by
  obtain ⟨g, hg0, aux_sym_1561, hm⟩ := h
  exact ⟨g, hg0, aux_sym_1561.trans he, AuxNs26.AuxNs6603.mono ω hm hδ fun P _ hP => hP.trans (by linarith)⟩

open Classical in
theorem enter {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n N k M r : ℕ}
    (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_step_20149 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (h_step_29253 : ∀ P ∈ ω.S, r < (P : ℕ)) {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] (h_step_19041 : q₃ = q₂ * m) (h_step_34892 : aux_sym_6058 ω S n q₂)
    (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m) (hq₂ : w.AuxNs2627 ω S n fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂)
    (h_step_12836 : AuxNs2627 ω S n fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D => q₃)
    (hK : AuxNs2219 ω S n fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • aux_sym_3673 (n := k) f h η r ν.1 ν.2.1)
    {B₁ e₁ : ℝ} (hB : B₁ ≤ G) (he : e₁ ≤ 1)
    (hQ : w.aux_sym_345.AuxNs346 ω S n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • aux_sym_3673 (n := k) f h η r ν.1 ν.2.1) (fun _ => q₃) B₁ e₁)
    (v : ℤ) (aux_sym_6589 : 1 ≤ v ∧ v ≤ 3) :
    aux_sym_7087 w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • aux_sym_3673 (n := k) f h η r β i) (fun P _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n)))
      (S ^ 5) (B₁ + S ^ 31) (e₁ + 1 / S) (S⁻¹ ^ 11) := by
  intro Z aux_sym_5944
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  haveI : NeZero m := ⟨fun h0 => by
    have h4 : (0 : ℝ) < 4 ^ r * S ^ 30 := by positivity
    rw [h0] at hm
    push_cast at hm
    linarith⟩
  obtain ⟨U₀, hU₀, hI⟩ := aux_lem_9289 ((Fin N × Fin k × Fin M) × Fin (r + 1) → aux_sym_8728 w.D m) aux_sym_5944.1
  have hZU : AuxNs2909 (aux_sym_352 (fun o ν => Z ν o) fun o (ν : (Fin N × Fin k × Fin M) × Fin (r + 1)) => U₀ o ν) := by
    have hZ' : AuxNs2909 (fun o (ν : (Fin N × Fin k × Fin M) × Fin (r + 1)) => Z ν o) :=
      ⟨aux_sym_5944.1, fun c => (aux_sym_5944.2 c).trans (by congr!)⟩
    have h2 := aux_sym_1069.aux_lem_17925 (AuxNs1721.aux_lem_10183 hU₀ hZ' hI) (Equiv.prodComm _ _)
    exact ⟨h2.1, fun c => (h2.2 c).trans (by congr!)⟩
  obtain ⟨aux_sym_8534, h_step_23733, hoff⟩ := hU₀.aux_lem_17258 hI
  have h_step_1873 : ((S.toNNReal : ℝ≥0) : ℝ) ≤ S := by rw [Real.coe_toNNReal _ hS0]
  have h_step_2350 : ∀ P ∈ ω.S, ∀ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) μ,
      (c₀ • aux_sym_3673 (n := k) f h η r ν.1 ν.2.1) 0 μ ≤ S.toNNReal := fun P hP ν μ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0]
    exact (hK.1 P hP).2 ν 0 μ
  have hX := AuxNs5805.aux_lem_20681 w h_step_19041 v Z (fun ν o => U₀ o ν) hZU
  obtain ⟨y, hy, h_step_18966⟩ := zmod_mem_of_nnreal_lem hreg.2.1 (hQ _ hX)
  have hat : ∀ P, P ∈ ω.S → ∃ E' : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      aux_sym_9833.AuxNs1163 (aux_sym_358 S) E' (fun ν => aux_sym_4249.aux_sym_1256.aux_sym_1850 (AuxNs5805.aux_sym_3168 w q₂ m q₃ v Z (fun ν o => U₀ o ν) ν)) ∧
      ∀ E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
        w.algHomZmodDef_5 P n (aux_sym_358 S) E (fun ν => w.algHomDef_175 1 (Z ν)) →
        dist (aux_sym_10207.AuxNs214.aux_sym_314 (w.A.res P) aux_sym_8534 S.toNNReal
            (w.aux_sym_345.aux_decl_413 P n (fun ν => c₀ • aux_sym_3673 (n := k) f h η r ν.1 ν.2.1) E'))
          (algHomZmodNnrealDef w P n (fun β i => c₀ • aux_sym_3673 (n := k) f h η r β i)
            (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ 1 / (2 * S) := fun P hP =>
    AuxNs5805.alg_hom_zmod_le_of_nnreal_lem hreg (fun β i => c₀ • aux_sym_3673 (n := k) f h η r β i) hK hcard h_step_19041 h_step_34892 hm h_step_12836 v aux_sym_6589 Z
      (fun ν o => U₀ o ν) hZU aux_sym_8534 h_step_23733 hoff S.toNNReal h_step_1873 h_step_2350 hP
  choose! E' h_step_4168 h_step_7065 using hat
  have hc := h_step_18966 E' h_step_4168
  have h_step_12852 : aux_sym_2804 (aux_sym_8534.top w.W) ^ 2 ≤ S ^ 2 := by
    rw [h_step_23733.top, aux_eq_lem_12804 h_step_23733.aux_decl_367]
    refine (aux_sym_9833.log_card_le_lem_38 h_step_23733.aux_decl_367).trans ?_
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hd : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D ≤ S := by
      rw [← aux_sym_9833.Field.AuxNs6046.alg_hom_card_eq_lem w]
      simpa [Fintype.card_prod, Nat.cast_mul] using hcard
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    have h_step_46413 : 0 ≤ Real.log m := Real.log_nonneg hm1
    rcases isEmpty_or_nonempty ((Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) with hE | hN
    · have hc0 := Fintype.card_eq_zero (α := (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D)
      have h0 : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D = 0 := by
        simp only [Fintype.card_prod] at hc0 ⊢
        have h_step_39290 : ((Fintype.card (Fin N) * (Fintype.card (Fin k) * Fintype.card (Fin M)) *
            (Fintype.card (Fin (r + 1)) * Fintype.card w.D) : ℕ) : ℝ) = 0 := by exact_mod_cast hc0
        push_cast at h_step_39290 ⊢
        linarith [h_step_39290, show ((Fintype.card (Fin N) : ℝ) * (Fintype.card (Fin k) * Fintype.card (Fin M)) *
            (Fintype.card (Fin (r + 1)) * Fintype.card w.D)) = (Fintype.card (Fin N) : ℝ) *
            (Fintype.card (Fin k) * Fintype.card (Fin M) * Fintype.card (Fin (r + 1))) * Fintype.card w.D by ring]
      calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * (Fintype.card w.D * Real.log m)
          = ((Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D) * Real.log m := by
            ring
        _ ≤ S ^ 2 := by rw [h0, zero_mul]; positivity
    · obtain ⟨α⟩ := hN
      have hq := (h_step_12836 α).1
      have aux_sym_1714 : (m : ℝ) ≤ q₃ := by
        rw [h_step_19041]
        push_cast
        have : (1 : ℝ) ≤ q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)
        nlinarith
      have aux_sym_5417 : Real.log m ≤ S := (Real.log_le_log (by linarith) aux_sym_1714).trans hq
      calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * (Fintype.card w.D * Real.log m)
          = ((Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D) * Real.log m := by
            ring
        _ ≤ S * S := mul_le_mul hd aux_sym_5417 h_step_46413 hS0
        _ = S ^ 2 := by ring
  have h_step_7205 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨y', hy', hc'⟩ := AuxNs5183.aux_sym_314 hreg hy h_step_7205 hB hc aux_sym_8534 h_step_12852 h_step_1873
  refine ⟨y', ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht.trans ?_⟩, fun E hE => ?_⟩
  · have aux_sym_4030 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h_step_13364 : 2 * S ^ 4 ≤ S ^ 5 := by
      rw [pow_succ]
      nlinarith [pow_pos (by linarith : (0 : ℝ) < S) 4]
    linarith
  · have h_step_16240 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  · have h_step_27897 := AuxNs5183.move hc' (η := 1 / (2 * S)) (by positivity) fun P hP => h_step_7065 P hP (E P) (hE P hP)
    refine aux_lem_22013 h_step_27897 ?_ ?_
    · have : 1 / (2 * S) ≤ 1 / S := by gcongr; linarith
      linarith
    · have aux_sym_8999 : (0 : ℝ) ≤ S⁻¹ := inv_nonneg.mpr hS0
      have hi1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have := pow_le_pow_of_le_one aux_sym_8999 hi1 (show 11 ≤ 12 by norm_num)
      linarith

end aux_sym_10207.AuxNs214
