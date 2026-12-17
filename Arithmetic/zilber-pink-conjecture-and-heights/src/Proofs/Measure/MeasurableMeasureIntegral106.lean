module
public import Proofs.Measure.MeasureGaloisNumberField307
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureGaloisNumberFieldLe373
public import Proofs.Measure.MeasureGaloisNumberField262
public import Proofs.Measure.MeasurableMeasureGalois16
public import Proofs.Measure.MeasureGaloisNumberFieldNe11
public import Proofs.Measure.MeasurableMeasureIntegrable170

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.AuxNs38 aux_sym_9833.AuxNs4016

namespace AuxNs4016

section complexDistDef_7
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}
  {iA aux_sym_6470 : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L}

theorem of_integral_exp_lem (h_step_51115 : w.AuxNs6346 κ ω g Lp m h k Y ℓ S G wd) (hE : integralExpFinsetDef g Lp m h ℓ wd iA aux_sym_6470)
    (h_step_5853 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q] (hq : AuxNs5372 κ ω m ℓ S wd (2 * m) q)
    {κ₃ : ℕ} (h_step_27518 : 10 ≤ κ₃) (h_step_51350 : κ₃ ≤ κ)
    (H : ∀ j₁ j₂ : ℤ, w.AuxNs6346 κ₃ ω g Lp m h k Y ℓ S G wd → AuxNs5372 κ₃ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.auxDef_4211 Lp / 2 * Real.exp (((j₂ : ℝ) + auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun μ =>
          (aux_decl_55 (2 ^ h) α (logDef_107 ((fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.auxDef_4211 Lp / 2) j₁ j₂ μ)).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * (Real.log q * (∫ μ, logDef_107 ((fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.auxDef_4211 Lp / 2) j₁ j₂ μ) +
          g.auxDef_4211 Lp / 2 * Real.exp (((j₂ : ℝ) + auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ₃))
        ((m : ℝ) ^ 30)⁻¹) :
    w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) => aux_sym_8013 fun ν =>
              (aux_decl_55 (2 ^ h) (2 ^ h - 1 - ((h_step_5853 x).1 : ℕ)) (auxDef_11423 g Lp m ℓ wd ν)).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  classical
  have hR1 := h_step_51115.1
  have h_step_23491 := h_step_51115.aux_sym_2732
  have hreg := hR1.aux_sym_2732
  have h_step_26471 := hR1.fld_1405
  have h_step_46769 : (10 : ℝ) ^ 6 ≤ m := hR1.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_step_46769
  have h_step_53307 : (2 : ℝ) ≤ m := le_trans (by norm_num) h_step_46769
  have aux_sym_3668 : 2 ≤ m := by exact_mod_cast h_step_53307
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have h_step_47870 : (1 : ℝ) ≤ ℓ := by linarith [hR1.fld_1188]
  have h_step_18002 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have h_step_20545 : 200 * ℓ ≤ m := le_trans (le_self_pow₀ h_step_18002 (by omega)) hR1.fld_581
  have h_step_50624 : (m : ℝ) ^ 13 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) hR1.fld_1307
  have h_step_55672 : S ^ 10 ≤ wd := aux_le_lem_10002 hR1
  have h_step_45511 : 0 < wd := lt_of_lt_of_le (by positivity) h_step_55672
  have hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hR1.aux_sym_4136
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_step_41257 : (2 : ℝ) ^ h * (2 : ℝ) ^ h ≤ 4 * (m : ℝ) ^ 12 := by
    have := mul_le_mul hA hA (by positivity) (by positivity)
    nlinarith
  have h_step_26068 : 4 * (m : ℝ) ^ 12 ≤ S := by
    have : 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      rw [pow_succ]
      nlinarith [pow_pos (show (0 : ℝ) < m by linarith) 12]
    linarith
  have h_step_16873 : (Fintype.card (Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_fin]
    push_cast
    nlinarith
  have h_step_51847 : (Fintype.card (Fin (2 ^ h) × Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith
  have hA2 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by
    push_cast
    nlinarith
  have h_step_43576 : ∀ n : ℕ, n ≤ 2 * m → ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro n hn P hP
    have hl := hR1.log_fld_18 P hP
    have h_step_17229 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hn' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hn
    have h_step_11754 : ℓ ≤ m := by linarith
    calc (n : ℝ) * Real.log P ≤ (2 * m) * m := mul_le_mul hn' (hl.trans h_step_11754) h_step_17229 (by positivity)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
      _ ≤ (m : ℝ) ^ 13 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := h_step_50624
  have hj : 0 < g.auxDef_4211 Lp := by
    unfold aux_sym_6503.auxDef_4211 aux_sym_6503.expDef_36
    exact mul_pos g.fld_2271 (Real.exp_pos _)
  have h_step_27819 : g.auxDef_4211 Lp ≤ (m : ℝ) * wd := by
    calc g.auxDef_4211 Lp ≤ g.auxDef_4211 Lp * (m : ℝ) ^ (40 * κ + 2) :=
          le_mul_of_one_le_right hj.le (one_le_pow₀ hm1)
      _ ≤ wd := hR1.fld_1878
      _ ≤ (m : ℝ) * wd := le_mul_of_one_le_left h_step_45511.le hm1
  obtain ⟨hj₂, aux_sym_4200⟩ := exp_le_lem_50 h_step_53307 hj h_step_27819
  have h_step_29088 : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    rw [sq, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hm1
  have h_step_7935 := aux_sym_4200.trans (show 3 * ((m : ℝ) * wd) ≤ 4 * ((m : ℝ) ^ 2 * wd) by linarith)
  have H1 := H 0 (logDef_138 g Lp m ((m : ℝ) * wd)) (h_step_51115.mono h_step_27518 h_step_51350)
    (aux_lem_11320 hR1 h_step_51350 (aux_lem_30259 hR1 hq)) le_rfl hj₂ h_step_7935
  have hint := integral_le_lem_35 aux_sym_3668 h_step_47870 h_step_45511 hj hE
  have h_step_45232 : 0 ≤ ∫ μ, auxDef_11423 g Lp m ℓ wd μ :=
    integral_nonneg fun μ => (aux_le_lem_5203 aux_sym_3668 h_step_47870 μ).1
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_step_49658 : 0 ≤ Real.log q := Real.log_nonneg aux_sym_1386
  have hlq : Real.log q ≤ m * ℓ ^ 2 := hq.2
  have aux_sym_5406 : (200 * ℓ) ^ κ₃ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ h_step_18002 h_step_51350
  have hP0 : 0 ≤ (200 * ℓ) ^ κ := by positivity
  have hpow2 : 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ κ := by
    calc 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ 2 := by nlinarith
      _ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ h_step_18002 (by omega)
  have aux_sym_7333 : 0 ≤ (m : ℝ) * wd := by positivity
  have h_step_4308 : 0 ≤ g.auxDef_4211 Lp / 2 * Real.exp (((logDef_138 g Lp m ((m : ℝ) * wd) : ℝ) +
      auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := by positivity
  have h_step_7688 : Real.log q * (∫ μ, auxDef_11423 g Lp m ℓ wd μ) +
      g.auxDef_4211 Lp / 2 * Real.exp (((logDef_138 g Lp m ((m : ℝ) * wd) : ℝ) +
        auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) * (200 * ℓ) ^ κ₃ ≤
      5 * (m * (m * wd)) * (200 * ℓ) ^ κ := by
    have h1 : Real.log q * (∫ μ, auxDef_11423 g Lp m ℓ wd μ) ≤ (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) :=
      mul_le_mul hlq hint h_step_45232 (by positivity)
    have h2 := mul_le_mul aux_sym_4200 aux_sym_5406 (by positivity) (by positivity)
    have h3 : (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      calc (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) = (m * ((m : ℝ) * wd)) * (2 * ℓ ^ 2) := by ring
        _ ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := mul_le_mul_of_nonneg_left hpow2 (by positivity)
    have h4 : 3 * ((m : ℝ) * wd) * (200 * ℓ) ^ κ ≤ 4 * (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      have : 3 * ((m : ℝ) * wd) ≤ 4 * (m * ((m : ℝ) * wd)) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hP0
    have h5 : 0 ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by positivity
    linarith
  have aux_sym_8842 := mul_le_mul_of_nonneg_left h_step_7688 (show (0 : ℝ) ≤ 2 ^ h by positivity)
  have h_step_2670 : (m : ℝ) ^ 7 ≤ wd :=
    le_trans (le_trans (pow_le_pow_right₀ hm1 (by norm_num : 7 ≤ 13)) h_step_50624)
      (le_trans (le_self_pow₀ hS1 (by norm_num)) h_step_55672)
  have h_step_36967 : 1 ≤ wd := le_trans (one_le_pow₀ hm1) h_step_2670
  have h_step_1237 : (200 * ℓ) ^ κ ≤ m := hR1.fld_581
  have h_step_51013 : (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ≤ G := by
    have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 := h_step_2670.trans (le_self_pow₀ h_step_36967 (by norm_num))
    have h_step_21241 : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
    calc (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
        = ((2 : ℝ) ^ h * (2 : ℝ) ^ h) * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) := by ring
      _ ≤ (4 * (m : ℝ) ^ 12) * (5 * (m * (m * wd)) * m) :=
          mul_le_mul h_step_41257 (mul_le_mul_of_nonneg_left h_step_1237 (by positivity)) (by positivity) (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd) * (m : ℝ) ^ 7 := by ring
      _ ≤ 20 * ((m : ℝ) ^ 8 * wd) * wd ^ 3 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd ^ 4) := by ring
      _ ≤ 256 * ((m : ℝ) ^ 8 * wd ^ 4) := by nlinarith
      _ = (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by ring
      _ ≤ G := hR1.fld_46
  have h_step_13824 : (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) ≤ G :=
    le_trans (le_mul_of_one_le_left (by positivity) hA1) h_step_51013
  have hmeas : ∀ α : ℕ, Measurable fun ν => (aux_decl_55 (2 ^ h) α (auxDef_11423 g Lp m ℓ wd ν)).toNNReal :=
    fun α => measurable_lem_82 g Lp m (2 ^ h) α ℓ wd
  have h_step_22516 : ∀ (α : ℕ) μ, (aux_decl_55 (2 ^ h) α (auxDef_11423 g Lp m ℓ wd μ)).toNNReal ≤ 1 :=
    fun α μ => aux_le_lem_2188 _ _ _
  have H2 : w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun ν =>
      (aux_decl_55 (2 ^ h) α (auxDef_11423 g Lp m ℓ wd ν)).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    AuxNs1686.AuxNs346.mono' H1 aux_sym_8842 le_rfl
  have h_step_28653 : AuxNs2219 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun ν =>
      (aux_decl_55 (2 ^ h) α (auxDef_11423 g Lp m ℓ wd ν)).toNNReal) :=
    of_measurable_log_lem_2 le_rfl (fun α => hmeas α) (fun α => h_step_22516 α) hS1 h_step_16873 (h_step_43576 1 (by omega))
  have aux_sym_5587 : w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun ν =>
      (aux_decl_55 (2 ^ h) α (auxDef_11423 g Lp m ℓ wd ν)).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    fun X hX => AuxNs1686.AuxNs3528.aux_decl_132 (by omega) h_step_28653 (H2 X hX)
  have h_step_12117 : AuxNs2219 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun ν =>
      (aux_decl_55 (2 ^ h) α (auxDef_11423 g Lp m ℓ wd ν)).toNNReal) :=
    of_measurable_log_lem_2 (by omega) (fun α => hmeas α) (fun α => h_step_22516 α) hS1 h_step_16873 (h_step_43576 (2 * m) le_rfl)
  have aux_sym_9345 : w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun ν =>
      (aux_decl_55 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (auxDef_11423 g Lp m ℓ wd ν)).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ := by
    refine AuxNs2014.of_nnreal_lem_448 Fin.revPerm (fun _ => rfl) h_step_12117 (fun P _ α => ?_) aux_sym_5587
    have hα := α.isLt
    have h_step_28251 : 2 ^ h - 1 - ((Fin.revPerm α : Fin (2 ^ h)) : ℕ) = (α : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    simp only [h_step_28251]
  have aux_sym_7683 := AuxNs1686.AuxNs346.aux_decl_100 (w := w) h_step_23491 (A := 2 ^ h) hA2
    (s := fun (_ : Fin (2 ^ h)) (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun ν =>
      (aux_decl_55 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (auxDef_11423 g Lp m ℓ wd ν)).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => h_step_13824)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact h_step_51013)
    (fun _ => inv_le_one_of_one_le₀ (one_le_pow₀ hm1))
    (fun _ P _ α => of_measurable_nnreal_lem_27 (by omega) (hmeas _) (h_step_22516 _))
    (fun _ P α d μ => le_of_nnreal_lem_122 (h_step_22516 _) d μ)
    (h_step_51115.aux_le_lem_10203 hq h_step_51115.aux_le_lem_85 (Fin (2 ^ h) × Fin (2 ^ h))).1 (fun _ => aux_sym_9345)
  have h_step_47097 : AuxNs2219 ω S (2 * m) (fun (_ : Nat.Primes) (y : Fin (2 ^ h) × Fin (2 ^ h)) => aux_sym_8013 fun ν =>
      (aux_decl_55 (2 ^ h) (2 ^ h - 1 - (y.1 : ℕ)) (auxDef_11423 g Lp m ℓ wd ν)).toNNReal) :=
    of_measurable_log_lem_2 (by omega) (fun y => hmeas _) (fun y => h_step_22516 _) hS1 h_step_51847 (h_step_43576 (2 * m) le_rfl)
  have aux_sym_515 := AuxNs2014.of_nnreal_lem_448 h_step_5853.symm (q := fun _ => q) (fun _ => rfl) h_step_47097
    (a' := fun (_ : Nat.Primes) (x : σ) => aux_sym_8013 fun ν =>
      (aux_decl_55 (2 ^ h) (2 ^ h - 1 - ((h_step_5853 x).1 : ℕ)) (auxDef_11423 g Lp m ℓ wd ν)).toNNReal)
    (fun P _ y => by simp only [Equiv.apply_symm_apply]) aux_sym_7683
  refine AuxNs1686.AuxNs346.mono' aux_sym_515 (le_of_eq ?_) (le_of_eq ?_)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end complexDistDef_7

end AuxNs4016

end aux_sym_9833.Field.AuxNs305
