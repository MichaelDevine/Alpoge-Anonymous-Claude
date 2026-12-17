module
public import Proofs.Measure.MeasureGaloisNumberField307
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasurableMeasureGalois19
public import Proofs.Measure.MeasurableMeasureIntegral109
public import Proofs.Measure.MeasureGaloisNumberField310
public import Proofs.Measure.MeasureGaloisNumberField302
public import Proofs.Measure.MeasureIntegralGalois15
public import Proofs.Measure.MeasureGaloisNumberField327
public import Proofs.Finset.FinsetSum30
public import Proofs.General.LogLe50
public import Proofs.Measure.MeasurableMeasureIntegrableMem8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.AuxNs38

private theorem of_galois_number_field_lem_22 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L) (ω : AuxNs26)
    {S : ℝ} (hS : 0 ≤ S) (h : ℕ) (β : L ≃ₐ[ℚ] L) {q : ℕ} [NeZero q] (ℓ h₀ l : ℝ) (j : ℤ) {B e : ℝ}
    (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun μ =>
      (aux_decl_55 (2 ^ h) α (logDef_107 (fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ)) (1 / 20)
        h₀ l j j μ)).toNNReal) β (fun _ => q) B e := by
  have h_step_55675 : (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun μ =>
      (aux_decl_55 (2 ^ h) α (logDef_107 (fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ)) (1 / 20)
        h₀ l j j μ)).toNNReal) = 0 := by
    funext P α n μ
    simp only [AuxNs6876.aux_eq_zero_lem_1828, aux_decl_55, aux_sym_8013, mul_zero, zero_sub]
    split_ifs <;> simp
  rw [h_step_55675]
  intro X _
  exact (w.aux_lem_6942 ω hS 1 _).mono hB he

set_option maxHeartbeats 800000 in
theorem integral_exp_le_lem_8 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : logDef_142 L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : AuxNs1686 L) (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (g : aux_sym_6503) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd : ℝ)
      (j₁ j₂ : ℤ),
      w.AuxNs6346 κ ω g Lp m h k Y ℓ S G wd → AuxNs5372 κ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.auxDef_4211 Lp / 2 * Real.exp (((j₂ : ℝ) + auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun μ =>
          (aux_decl_55 (2 ^ h) α (logDef_107 ((fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ))) (1 / 20)
            ((m : ℝ) ^ 40)⁻¹ (g.auxDef_4211 Lp / 2) j₁ j₂ μ)).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * (Real.log q * (∫ μ, logDef_107 ((fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ)))
            (1 / 20) ((m : ℝ) ^ 40)⁻¹ (g.auxDef_4211 Lp / 2) j₁ j₂ μ) +
          g.auxDef_4211 Lp / 2 * Real.exp (((j₂ : ℝ) + auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ))
        ((m : ℝ) ^ 30)⁻¹ := by
  obtain ⟨c, hc⟩ := integral_exp_le_lem_9 L hP
  refine ⟨c + 50, by omega, ?_⟩
  intro w ω β g Lp m h k Y q _ ℓ S G wd j₁ j₂ h_step_18731 aux_sym_9862 hj₁ hj₁₂ htop
  have hR := h_step_18731.1
  have hreg : w.AuxNs6363 ω S G := h_step_18731.aux_sym_2732
  rcases hj₁₂.lt_or_eq with hlt | heq
  swap
  · subst heq
    have hj0 : 0 ≤ g.auxDef_4211 Lp := by
      unfold aux_sym_6503.auxDef_4211 aux_sym_6503.expDef_36
      have := g.fld_2271
      positivity
    have h_step_6812 : (0 : ℝ) ≤ 200 * ℓ := by linarith [hR.fld_1188]
    have aux_sym_2439 : (0 : ℝ) ≤ Real.log q := Real.log_natCast_nonneg q
    refine of_galois_number_field_lem_22 w ω (by linarith [hR.aux_sym_2732.1]) h β _ _ _ j₁ ?_ (by positivity)
    simp only [AuxNs6876.aux_eq_zero_lem_1828, integral_zero, mul_zero, zero_add]
    positivity
  set h₀ : ℝ := ((m : ℝ) ^ 40)⁻¹ with hh₀
  set ρ : ℕ := auxDef_1837 (1 / 20) h₀ with hρ
  set j₀ : ℝ := g.auxDef_4211 Lp with aux_sym_1391
  set T : ℝ := 4 * ((m : ℝ) ^ 2 * wd) with hT
  set t : ℝ := j₀ / 2 * Real.exp (((j₂ : ℝ) + ρ) * h₀) with ht
  set φ : ℝ → ℝ := logDef_107 (fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ)) (1 / 20) h₀
    (j₀ / 2) j₁ j₂ with hφ
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h_step_37308 : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have h_step_25898 : (m : ℝ) ^ 400 ≤ S := (pow_le_pow_right₀ hm1 (by omega)).trans hR.fld_1307
  have hS : (100 : ℝ) ≤ S := hR.aux_sym_2732.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_step_19773 : (m : ℝ) ≤ S := (le_self_pow₀ hm1 (by norm_num)).trans h_step_25898
  have hℓ : (200 : ℝ) ≤ ℓ := hR.fld_1188
  have aux_sym_9303 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have h_step_9496 : (200 * ℓ) ^ c ≤ (m : ℝ) := (pow_le_pow_right₀ aux_sym_9303 (by omega)).trans hR.fld_581
  have h_step_20545 : ℓ ≤ (m : ℝ) := by
    have := (le_self_pow₀ aux_sym_9303 (by omega : c + 50 ≠ 0)).trans hR.fld_581
    linarith
  have h_step_39578 := hR.log_fld_50
  have h_step_27957 : Real.log m ≤ ℓ := (Real.log_le_log hm0 h_step_19773).trans h_step_39578
  have h_step_45765 : (h : ℝ) ≤ 10 * ℓ := AuxNs6876.le_of_log_lem_49 hm0 (by linarith) hR.aux_sym_4136 h_step_27957
  have hpr : 1 ≤ g.expDef_36 Lp := by
    unfold aux_sym_6503.expDef_36
    exact Real.one_le_exp (by have := g.fld_2681; positivity)
  have h_step_39414 : (1 : ℝ) ≤ S ^ (c + 50) := one_le_pow₀ hS1
  have h_step_46779 : S ^ (c + 50) ≤ j₀ := by
    have h1 : S ^ (c + 50) ≤ (S * g.expDef_36 Lp) ^ (c + 50) :=
      pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hpr) _
    have h2 := hR.fld_2737
    have h3 : g.β ≤ j₀ := by
      rw [aux_sym_1391]; unfold aux_sym_6503.auxDef_4211; exact le_mul_of_one_le_right g.fld_2271.le hpr
    linarith
  have h_step_36411 : S ^ 50 ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
  have h_step_45453 : (100 : ℝ) ^ 50 ≤ S ^ 50 := pow_le_pow_left₀ (by norm_num) hS 50
  have h_step_38152 : 1 ≤ j₀ / 2 := by norm_num at h_step_45453; linarith
  have h_step_12709 : 0 < j₀ / 2 := by linarith
  have h_step_45963 : (0 : ℝ) ≤ j₂ := by exact_mod_cast hj₁.trans hj₁₂
  have h_step_34010 : 1 ≤ Real.exp (((j₂ : ℝ) + ρ) * h₀) :=
    Real.one_le_exp (by positivity)
  have aux_sym_3332 : j₀ / 2 ≤ t := le_mul_of_one_le_right h_step_12709.le h_step_34010
  have aux_sym_9449 : 0 ≤ t := by linarith
  have htS : S ^ 50 / 2 ≤ t := by linarith
  have htT : t ≤ T := htop
  have aux_sym_10464 : 2 ≤ T := by norm_num at h_step_45453; linarith
  have h_step_41943 : T ^ 4 ≤ G := hR.fld_46
  have h_step_8625 : Real.log T ≤ ℓ := by
    have h1 : Real.log (T ^ 4) ≤ Real.log G := Real.log_le_log (by positivity) h_step_41943
    rw [Real.log_pow] at h1
    have h2 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have := hR.log_fld_64
    push_cast at h1
    linarith
  have h_step_19963 : ((j₂ : ℝ) + ρ) * h₀ ≤ ℓ := by
    have h1 : Real.exp (((j₂ : ℝ) + ρ) * h₀) ≤ T :=
      calc Real.exp (((j₂ : ℝ) + ρ) * h₀) ≤ j₀ / 2 * Real.exp (((j₂ : ℝ) + ρ) * h₀) :=
            le_mul_of_one_le_left (Real.exp_pos _).le h_step_38152
        _ ≤ T := htT
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    linarith
  have hD0 : (0 : ℝ) ≤ (((j₂ - j₁ : ℤ) : ℝ)) := by exact_mod_cast sub_nonneg.mpr hj₁₂
  have h_step_19628 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ ℓ * (m : ℝ) ^ 40 := by
    have h1 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ (j₂ : ℝ) + ρ := by
      push_cast
      have : (0 : ℝ) ≤ j₁ := by exact_mod_cast hj₁
      have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
      linarith
    calc (((j₂ - j₁ : ℤ) : ℝ)) ≤ (j₂ : ℝ) + ρ := h1
      _ = ((j₂ : ℝ) + ρ) * h₀ * (m : ℝ) ^ 40 := by rw [hh₀, inv_mul_cancel_right₀ h_step_37308.ne']
      _ ≤ ℓ * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right h_step_19963 h_step_37308.le
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra aux_sym_8036
    rw [Finset.not_nonempty_iff_eq_empty] at aux_sym_8036
    have := ω.aux_sym_7409
    rw [aux_sym_8036, Finset.sum_empty] at this
    norm_num at this
  have h_step_12496 := hR.thin
  have hTS : 1 ≤ T * S := one_le_mul_of_one_le_of_one_le (by linarith) hS1
  have h_step_7097 : S ^ (c + 50) ≤ (T * S) ^ (c + 50) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith)) _
  have h_step_23529 : (T * S) ^ (c + 50) ≤ (Y : ℝ) := hR.fld_68
  have h_step_40752 : (1 : ℝ) ≤ Y := by linarith
  have h_step_43370 : ∀ P ∈ ω.S, (Y : ℝ) < P ∧ (P : ℝ) ≤ 2 * Y := by
    intro P hP
    obtain ⟨h1, h2⟩ := h_step_12496 P hP
    refine ⟨by exact_mod_cast h1, h2.trans ?_⟩
    have : (S ^ (c + 50))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_step_39414
    calc (Y : ℝ) * (1 + (S ^ (c + 50))⁻¹) ≤ Y * (1 + 1) := by gcongr
      _ = 2 * Y := by ring
  have h_step_8188 : Real.log Y ≤ ℓ :=
    (Real.log_le_log (by linarith) (h_step_43370 P₀ hP₀).1.le).trans (hR.log_fld_18 P₀ hP₀)
  obtain ⟨h_step_22959, h_step_7959⟩ := aux_sym_9862
  have h_step_40341 : (Y : ℝ) * (T * S) ^ (c + 50) ≤ q := by
    have := h_step_22959 P₀ hP₀
    rw [pow_one] at this
    exact (mul_le_mul_of_nonneg_right (h_step_43370 P₀ hP₀).1.le (by positivity)).trans this
  have aux_sym_1386 : (1 : ℝ) ≤ q := (one_le_mul_of_one_le_of_one_le h_step_40752 (one_le_pow₀ hTS)).trans h_step_40341
  have h_step_31768 : 0 ≤ Real.log q := Real.log_nonneg aux_sym_1386
  have aux_sym_2784 : 4 * S ^ 20 ≤ (T * S) ^ (c + 50) :=
    calc 4 * S ^ 20 ≤ S * S ^ 20 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = S ^ 21 := by ring
      _ ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
      _ ≤ (T * S) ^ (c + 50) := h_step_7097
  have h_step_8840 : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ 1 * S ^ 20 ≤ q := by
    intro P hP
    have h1 := h_step_22959 P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    rw [pow_one] at h1 ⊢
    calc 4 * (P : ℝ) * S ^ 20 = P * (4 * S ^ 20) := by ring
      _ ≤ P * (T * S) ^ (c + 50) := mul_le_mul_of_nonneg_left aux_sym_2784 hP0
      _ ≤ q := h1
  obtain ⟨h_step_6754, D₁, h_step_46862, h_step_41229, h_step_50983⟩ := AuxNs6876.log_le_lem_730 (q := q) (h := h) aux_sym_1386 hS1 (by linarith) h_step_39578 h_step_45765
  set q₁ : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * h) with hq₁
  have : NeZero q₁ := ⟨by
    intro h0
    have : (q₁ : ℝ) = 0 := by exact_mod_cast h0
    linarith⟩
  set z : ℝ := Real.log q₁ with hz
  have h_step_18726 : 0 ≤ z := by rw [h_step_50983]; linarith
  have h_step_35697 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h_step_20545 2
    calc (m : ℝ) * ℓ ^ 2 ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left this hm0.le
      _ = (m : ℝ) ^ 3 := by ring
  have hz2 : z ≤ 2 * (m : ℝ) ^ 3 := by
    rw [h_step_50983]
    have : 420 * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h_step_20545 2
      calc 420 * ℓ ^ 2 ≤ 420 * (m : ℝ) ^ 2 := by linarith
        _ ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (m : ℝ) ^ 3 := by ring
    linarith
  have h_step_35002 : 2 * (m : ℝ) ^ 3 ≤ S := by
    calc 2 * (m : ℝ) ^ 3 ≤ m * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (m : ℝ) ^ 4 := by ring
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := h_step_25898
  have hd : (Fintype.card w.D : ℝ) ≤ m := (w.card_le_lem_138).trans (h_step_18731.2.2.trans h_step_20545)
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_step_24935 : (Fintype.card w.D : ℝ) * z ≤ S := by
    have h1 : (Fintype.card w.D : ℝ) * z ≤ m * (2 * (m : ℝ) ^ 3) :=
      mul_le_mul hd hz2 h_step_18726 hm0.le
    have h2 : (m : ℝ) * (2 * (m : ℝ) ^ 3) ≤ (m : ℝ) ^ 400 := by
      have h5 : (m : ℝ) * (2 * (m : ℝ) ^ 3) ≤ (m : ℝ) ^ 5 := by
        have : (2 : ℝ) * (m : ℝ) ^ 4 ≤ m * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        nlinarith [this]
      exact h5.trans (pow_le_pow_right₀ hm1 (by norm_num))
    linarith
  have h_step_49406 : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    (mul_le_mul_of_nonneg_left h_step_7959 aux_sym_6653).trans h_step_18731.aux_le_lem_85
  have h_step_40412 : w.AuxNs2627 ω S 1 (fun _ : Unit => q₁) := fun _ =>
    ⟨h_step_24935, fun P hP => (h_step_8840 P hP).trans h_step_6754⟩
  have h_step_34073 : w.AuxNs2627 ω S 1 (fun _ : Fin (2 ^ h) => q) := fun _ =>
    ⟨h_step_49406, h_step_8840⟩
  obtain ⟨b, h_step_41952, h_step_54997, h_step_24545, h_step_37051⟩ := AuxNs6876.log_le_lem_861 h_step_40752 hS hℓ h_step_8188 h_step_39578
  have : NeZero b := ⟨h_step_41952.ne'⟩
  have h_step_2926 : ∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b := by
    intro P hP
    have h1 := (h_step_43370 P hP).2
    calc 8 * (P : ℝ) * S ^ 21 ≤ 8 * (2 * Y) * S ^ 21 := by gcongr
      _ = 16 * Y * S ^ 21 := by ring
      _ ≤ b := h_step_54997
  have h_step_6282 : b ≤ q₁ := by
    have h1 : (2 : ℝ) ^ 25 * S ^ 21 ≤ (T * S) ^ (c + 50) := by
      have h4 : (100 : ℝ) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS 4
      calc (2 : ℝ) ^ 25 * S ^ 21 ≤ S ^ 4 * S ^ 21 :=
            mul_le_mul_of_nonneg_right (by norm_num at h4 ⊢; linarith) (by positivity)
        _ = S ^ 25 := by ring
        _ ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
        _ ≤ (T * S) ^ (c + 50) := h_step_7097
    have h2 : (b : ℝ) ≤ q₁ :=
      calc (b : ℝ) ≤ 2 ^ 25 * Y * S ^ 21 := h_step_24545
        _ = Y * (2 ^ 25 * S ^ 21) := by ring
        _ ≤ Y * (T * S) ^ (c + 50) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ q := h_step_40341
        _ ≤ q₁ := h_step_6754
    exact_mod_cast h2
  have h_step_19633 : 0 < h₀ := by positivity
  have h_step_26829 : h₀ ≤ (1 / 20) ^ 2 / 100 := by
    calc h₀ ≤ ((10 : ℝ) ^ 6)⁻¹ := inv_anti₀ (by norm_num) (hm.trans (le_self_pow₀ hm1 (by norm_num)))
      _ ≤ (1 / 20) ^ 2 / 100 := by norm_num
  have h_step_8232 : (200 * ℓ) ^ c ≤ S ^ ((1 : ℝ) / 4) := by
    apply AuxNs6876.aux_le_lem_3303 (by positivity)
    calc ((200 * ℓ) ^ c) ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h_step_9496 4
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := h_step_25898
  have h_step_48966 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ √S := by
    rw [Real.le_sqrt hD0 (by linarith)]
    have : ℓ * (m : ℝ) ^ 40 ≤ (m : ℝ) ^ 41 :=
      calc ℓ * (m : ℝ) ^ 40 ≤ m * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right h_step_20545 h_step_37308.le
        _ = (m : ℝ) ^ 41 := by ring
    calc (((j₂ - j₁ : ℤ) : ℝ)) ^ 2 ≤ ((m : ℝ) ^ 41) ^ 2 := pow_le_pow_left₀ hD0 (h_step_19628.trans this) 2
      _ = (m : ℝ) ^ 82 := by ring
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := h_step_25898
  have hSc : S ^ c ≤ j₀ / 2 * Real.exp (j₁ * h₀) := by
    have h1 : 1 ≤ Real.exp (j₁ * h₀) := Real.one_le_exp (by
      have : (0 : ℝ) ≤ j₁ := by exact_mod_cast hj₁
      positivity)
    have h2 : S ^ c * 2 ≤ S ^ (c + 50) := by
      rw [pow_add]
      have : (2 : ℝ) ≤ S ^ 50 := by norm_num at h_step_45453; linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    calc S ^ c ≤ j₀ / 2 := by linarith
      _ ≤ j₀ / 2 * Real.exp (j₁ * h₀) := le_mul_of_one_le_right h_step_12709.le h1
  have htY : t ^ c ≤ (Y : ℝ) :=
    (pow_le_pow_left₀ aux_sym_9449 (htT.trans (le_mul_of_one_le_right (by linarith) hS1)) c).trans
      ((pow_le_pow_right₀ hTS (by omega)).trans h_step_23529)
  have h_step_25335 : t ^ 4 ≤ G := (pow_le_pow_left₀ aux_sym_9449 htT 4).trans h_step_41943
  have h_step_28351 : ω.AuxNs381 (t ^ c) (Real.exp (200 * ℓ)) := by
    intro P hP
    refine ⟨htY.trans (h_step_43370 P hP).1.le, ?_⟩
    have h_step_5230 : (0 : ℝ) < P := by have := (h_step_43370 P hP).1; linarith
    rw [← Real.log_le_iff_le_exp h_step_5230]
    have := hR.log_fld_18 P hP
    linarith
  have h_step_21171 : w.AuxNs1736 ω Y (S ^ c)⁻¹ :=
    AuxNs1686.AuxNs1736.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) h_step_18731.2.1
  have h_step_3067 : z ≤ S ^ ((1 : ℝ) / 4) := by
    apply AuxNs6876.aux_le_lem_3303 h_step_18726
    calc z ^ 4 ≤ (2 * (m : ℝ) ^ 3) ^ 4 := pow_le_pow_left₀ h_step_18726 hz2 4
      _ = 16 * (m : ℝ) ^ 12 := by ring
      _ ≤ (m : ℝ) ^ 400 := by
          have : (m : ℝ) ^ 16 ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
          have h_step_17156 : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (by norm_num) hm 4
            norm_num at this ⊢; linarith
          have : (16 : ℝ) * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 16 :=
            calc (16 : ℝ) * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 4 * (m : ℝ) ^ 12 :=
                  mul_le_mul_of_nonneg_right h_step_17156 (by positivity)
              _ = (m : ℝ) ^ 16 := by ring
          linarith
      _ ≤ S := h_step_25898
  have h_step_51446 : w.aux_sym_9065 ≤ 200 * ℓ := by linarith [h_step_18731.2.2]
  have h_step_12342 := hc w ω β S G (200 * ℓ) (1 / 20) h₀ (j₀ / 2) z Y b q₁ j₁ j₂ hreg h_step_51446 (by linarith)
    (h_step_39578.trans (by linarith)) (hR.log_fld_64.trans (by linarith)) h_step_8232 (by norm_num) (by norm_num)
    (by rw [one_div_one_div]; linarith) h_step_19633 h_step_26829 hlt h_step_48966 h_step_12709 hSc htY h_step_25335 h_step_28351 h_step_21171 h_step_2926 h_step_37051 h_step_40412 h_step_6282 le_rfl h_step_3067
  have hmem := AuxNs6876.aux_lem_25085 (β := j₀ / 2) aux_sym_9303 h_step_19633 h_step_26829 j₁ j₂
  have hIS := AuxNs6876.integral_exp_le_lem_4 aux_sym_9303 h_step_19633 h_step_26829 h_step_12709 j₁ j₂
  obtain ⟨hst, h_step_28653⟩ := AuxNs6876.nnreal_le_lem_11 (β := j₀ / 2) aux_sym_9303 h_step_19633 h_step_26829 j₁ j₂
  have h_step_30031 : ∀ P ∈ ω.S, AuxNs5949 1 ((fun (_ : Nat.Primes) => aux_sym_8013 fun μ => (φ μ).toNNReal) P) :=
    fun _ _ => hst
  have hΘ : ∀ P ∈ ω.S, ∀ n μ, (((fun (_ : Nat.Primes) => aux_sym_8013 fun μ => (φ μ).toNNReal) P n μ : ℝ≥0) : ℝ) ≤ 1 :=
    fun _ _ => h_step_28653
  have hA : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4) := by
    apply AuxNs6876.aux_le_lem_3303 (by positivity)
    calc ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hR.aux_sym_4136 4
      _ = 16 * (m : ℝ) ^ 24 := by ring
      _ ≤ (m : ℝ) ^ 400 := by
          have : (m : ℝ) ^ 28 ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
          have h_step_17156 : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (by norm_num) hm 4
            norm_num at this ⊢; linarith
          have : (16 : ℝ) * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 28 :=
            calc (16 : ℝ) * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 4 * (m : ℝ) ^ 24 :=
                  mul_le_mul_of_nonneg_right h_step_17156 (by positivity)
              _ = (m : ℝ) ^ 28 := by ring
          linarith
      _ ≤ S := h_step_25898
  have h_step_24673 : (0 : ℝ) ≤ (200 * ℓ) ^ c := by positivity
  have h_step_1806 := AuxNs6876.aux_le_lem_3634 (h := h) hm h_step_25898 h_step_20545 h_step_24673 h_step_9496 hD0 h_step_19628 hR.aux_sym_4136 h_step_45765
  have h_step_18102 : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm1)
  have h_step_41095 : 0 ≤ 1 / S := by positivity
  have h_step_51441 := AuxNs6876.aux_le_lem_1853 (h := h) (Λ := (200 * ℓ) ^ c) hm h_step_19773 hS hR.aux_sym_2732.2.1 aux_sym_10464 h_step_41943 hIS.1 hIS.2 htT h_step_18726 hz2 h_step_24673 h_step_9496
    h_step_20545 h_step_45765
  have h_step_11466 := of_nnreal_lem_55 w hreg hA le_rfl hS1 rfl h_step_34073 h_step_40412 h_step_30031 hΘ h_step_51441
    (by rw [div_one] at h_step_1806; linarith) h_step_12342
  rw [← AuxNs6876.nnreal_lem_16 (φ := φ) (fun μ => (hmem μ).1)]
  refine h_step_11466.aux_lem_196 ?_ ?_
  · rw [div_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_add]
    exact AuxNs6876.aux_le_lem_2008 hm h_step_19773 hS hℓ h_step_20545 htS hIS.1 hIS.2 h_step_50983 h_step_41229 hz2
      (one_le_pow₀ aux_sym_9303) (pow_le_pow_right₀ aux_sym_9303 (by norm_num)) h_step_45765
  · exact h_step_1806

end aux_sym_9833.Field.AuxNs305
