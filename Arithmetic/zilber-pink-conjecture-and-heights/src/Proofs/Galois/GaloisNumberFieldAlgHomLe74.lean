module
public import Proofs.Integration.IntegralGaloisNumberField4
import Proofs.Galois.GaloisNumberFieldAlgHomLe63
import Proofs.Galois.GaloisNumberFieldMatrixLe14
import Proofs.Measure.MeasureGaloisNumberFieldLe336
import Proofs.Galois.GaloisNumberFieldMatrix46
import Proofs.Galois.GaloisNumberFieldLogLe12
import Proofs.Galois.GaloisNumberFieldDistLe39
import Proofs.Matrix.MatrixDetDistLe3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : AuxNs1686 L} {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 h_step_47293 τ h_step_25573 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {aux_sym_5829 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → 𝓞 L}
  {cN : Fin k → ℤ} {D : aux_sym_10033.AuxStruct29 w.W.M k}

open Classical in
theorem alg_hom_dist_le_of_number_field_lem (hI : AlgHomZmodDistStruct w ω n T aux_sym_1872 h_step_47293 τ h_step_25573 ε e₁ R B j aux_sym_5829 b k V cN D)
    (h3 : 3 * τ ≤ h_step_25573) (u : 𝓞 L)
    (hu : ∀ v, aux_sym_5829 • u ≠ ((cN v : ℤ) : 𝓞 L)) (h_step_3958 : Real.log (1 + NumberField.house (u : L)) ≤ T ^ 2)
    {t : ℝ} (aux_sym_799 : 1 ≤ t) (ht : t ≤ aux_sym_1872) {Θ : Type} [Fintype Θ] (Z : aux_sym_1797 → Θ) (aux_sym_5944 : AuxNs2909 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : aux_sym_297 (fun o => κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ h_step_25573 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_step_14430 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, auxDef_10189 (V (some γ)) Z) :
    ∃ y : w.W.M.F, AuxNs2652 y (auxDef_4286 aux_sym_1872 T) ∧ dist y (t.toNNReal • aux_sym_9505 w.W Z) ≤ 3 ∧
      k * integralAlgHomNnrealDef n b j aux_sym_5829 A₀ t - 2 * aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.aux_sym_228.matrixDef_241 (toF (auxDef_653 (aux_sym_5829 • u))) y (auxDef_4286 aux_sym_1872 T) := by
  have hT := hI.hT
  have hk := hI.hk
  have aux_sym_4053 := hI.aux_sym_4053
  have aux_sym_6142 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_4786 : (0 : ℝ) < T := by linarith only [hT]
  have hR1 : 1 ≤ R := by nlinarith only [hI.aux_sym_1093, sq_nonneg (aux_sym_1872 * T)]
  have hB0 : 0 ≤ B := le_trans (w.aux_sym_5700 (hI.hfin ⟨0, by omega⟩)) (hI.hD _)
  have h_step_29086 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have h_step_12026 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_step_36264 : (Fintype.card w.D : ℝ) ≤ T := by
    have := hI.hcard
    nlinarith only [this, h_step_29086, h_step_12026]
  have h_step_29535 : aux_sym_4249.aux_sym_1256.H Z ≤ 2 * T := by
    rw [aux_sym_5944.H]
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hT]
    · have h1 : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast h0
      calc Real.log (Fintype.card Θ) ≤ Real.log (Real.exp (2 * T)) := Real.log_le_log h1 hΘ
        _ = 2 * T := Real.log_exp _
  have aux_sym_4074 : √(2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by linarith only [hT])
  have hs0 : 0 ≤ √(2 * T) := Real.sqrt_nonneg _
  have hσ : (1 : ℝ) ≤ √(2 * T) := by nlinarith only [aux_sym_4074, hs0, hT]
  have h_step_53037 : √(2 * T) ≤ T := by nlinarith only [aux_sym_4074, hs0, hT]
  have h_step_47210 : aux_sym_4249.aux_sym_1256.H Z ≤ √(2 * T) ^ 2 := by rw [aux_sym_4074]; exact h_step_29535
  have h_step_26673 : 0 < √(2 * T) * t := by positivity
  have aux_sym_5417 : Real.log (√(2 * T) * t) ≤ √(2 * T) * t - 1 := Real.log_le_sub_one_of_pos h_step_26673
  have hceil : aux_sym_1872 ^ 2 * T ^ 2 ≤ (auxDef_4286 aux_sym_1872 T : ℝ) := Nat.le_ceil _
  have h_step_19691 : (auxDef_4286 aux_sym_1872 T : ℝ) ≤ R := by
    have := Nat.ceil_lt_add_one (show 0 ≤ aux_sym_1872 ^ 2 * T ^ 2 by positivity)
    unfold auxDef_4286
    linarith only [this, hI.aux_sym_1093]
  have hR₀ : t * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * t)) + 3 ≤ (auxDef_4286 aux_sym_1872 T : ℝ) := by
    have h1 : t * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * t)) ≤ t * 20 * √(2 * T) * (√(2 * T) * t) := by
      apply mul_le_mul_of_nonneg_left (by linarith only [aux_sym_5417])
      positivity
    have h2 : t * 20 * √(2 * T) * (√(2 * T) * t) = 40 * t ^ 2 * T := by nlinarith only [aux_sym_4074]
    have h3 : t ^ 2 ≤ aux_sym_1872 ^ 2 := by nlinarith only [ht, aux_sym_799]
    have h4 : 40 * aux_sym_1872 ^ 2 * T + 3 ≤ aux_sym_1872 ^ 2 * T ^ 2 := by
      have h_step_23329 : 40 * T + 1 ≤ T ^ 2 := by nlinarith only [hT]
      have aux_sym_4104 : 3 ≤ aux_sym_1872 ^ 2 := by nlinarith only [aux_sym_4053]
      have := mul_le_mul_of_nonneg_left h_step_23329 (sq_nonneg aux_sym_1872)
      nlinarith only [this, aux_sym_4104]
    nlinarith only [h1, h2, h3, h4, hceil, hT]
  obtain ⟨y, hyf, hyI, hyh, h_step_33282, -, h_step_49800⟩ := dist_le_of_log_lem_2 w aux_sym_5944.1 hσ h_step_47210 aux_sym_799 hR₀
  have h_step_15614 : w.aux_decl_136 y ≤ R := by
    have h_step_54353 : 0 ≤ t * √(2 * T) + t + 1 := by positivity
    have h1 : w.aux_sym_9065 * (t * √(2 * T) + t + 1) ≤ T * (t * √(2 * T) + t + 1) :=
      mul_le_mul_of_nonneg_right hI.aux_sym_10160 h_step_54353
    have h2 : t * √(2 * T) ≤ aux_sym_1872 * T := mul_le_mul ht h_step_53037 hs0 (by linarith only [aux_sym_4053])
    have h3 : T * (t * √(2 * T) + t + 1) ≤ T * (aux_sym_1872 * T + aux_sym_1872 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, ht]) aux_sym_4786.le
    have h4 : T * (aux_sym_1872 * T + aux_sym_1872 + 1) ≤ aux_sym_1872 ^ 2 * T ^ 2 := by
      have h_step_19646 : 0 ≤ aux_sym_1872 * T := by nlinarith only [hT, aux_sym_4053]
      have ha := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ aux_sym_1872 by linarith only [aux_sym_4053]) h_step_19646
      have hb : aux_sym_1872 ≤ aux_sym_1872 * T := by nlinarith only [hT, aux_sym_4053]
      have hc : 1 ≤ aux_sym_1872 * T := by nlinarith only [hT, aux_sym_4053]
      have h_step_45048 : aux_sym_1872 * T + aux_sym_1872 + 1 ≤ aux_sym_1872 ^ 2 * T := by nlinarith only [ha, hb, hc]
      have := mul_le_mul_of_nonneg_left h_step_45048 aux_sym_4786.le
      nlinarith only [this]
    linarith only [hyh, h1, h3, h4, hI.aux_sym_1093]
  have h_step_6378 := AuxNs615.number_field_eq_of_alg_hom_lem_4 aux_sym_5829 u
  obtain ⟨E₁, h_step_5611, hlast, hz, h_step_37551, h_step_8231, h_step_24145, h_step_36500⟩ := AuxNs615.card_le_of_number_field_log_lem w cN D hI.hg hI.hfin hT hk hR1 hB0
    hI.hR hI.hD hI.aux_sym_5417 hI.aux_sym_10160 h_step_36264 hI.hΛ (aux_sym_5829 • u) hu (by rw [h_step_6378]; exact h_step_3958) y hyf hyI h_step_19691 h_step_15614
  have h_step_22356 : ∀ v, Real.log (1 + NumberField.house (((aux_sym_5829 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤ 2 * T ^ 2 := by
    intro v
    have aux_sym_8602 := NumberField.house_nonneg ((u : L))
    have hc0 : 0 ≤ |(cN v : ℝ)| := abs_nonneg _
    have hle : NumberField.house (((aux_sym_5829 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) ≤
        NumberField.house (u : L) + |(cN v : ℝ)| := by
      have e : (((aux_sym_5829 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) = ((aux_sym_5829 • u : 𝓞 L) : L) + (((-cN v : ℤ)) : L) := by
        simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub, map_intCast, Int.cast_neg]
        ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans (le_of_eq ?_)
      rw [h_step_6378, NumberField.house_intCast]
      push_cast
      rw [abs_neg]
    have hpos : 0 < 1 + NumberField.house (((aux_sym_5829 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) := by
      have := NumberField.house_nonneg (((aux_sym_5829 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)
      linarith only [this]
    have h1 : 1 + NumberField.house (((aux_sym_5829 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) ≤
        (1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|) := by nlinarith only [hle, aux_sym_8602, hc0]
    calc Real.log (1 + NumberField.house (((aux_sym_5829 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L))
        ≤ Real.log ((1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|)) := Real.log_le_log hpos h1
      _ = Real.log (1 + NumberField.house (u : L)) + Real.log (1 + |(cN v : ℝ)|) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ 2 * T ^ 2 := by linarith only [h_step_3958, hI.aux_sym_5417 v]
  have hcol := ω.mem_of_finset_lem_74 (Finset.univ : Finset (Fin k))
    (fun _ => 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ) _ fun v _ =>
      card_ne_zero_of_number_field_log_lem w hI.hω (sub_ne_zero.2 (hu v)) (by positivity) (h_step_22356 v)
  have h_step_52763 := ω.mem_of_finset_lem_74 (Finset.univ : Finset (Fin k)) (fun _ => ε) _ fun v _ => hI.aux_sym_9320 v
  have h_step_19938 : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ ≤ 1 / 8 := by
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
    have hΛ := hI.hΛ
    rw [← hX] at hΛ
    have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
    have h_step_6140 : 500 ≤ X := by rw [hX]; nlinarith only [aux_sym_6142, hS]
    have h_step_1003 : T ≤ X := by rw [hX]; nlinarith only [aux_sym_6142, hS, hR1, hB0, hT]
    have h_step_723 : (k : ℝ) ≤ X := by rw [hX]; nlinarith only [aux_sym_6142, hS]
    have hs : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ =
        (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) / ω.Λ := by
      simp [mul_div_assoc]
    rw [hs, div_le_iff₀ ω.fld_258]
    have h1 : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) ≤ X * (2 * X * (3 * X ^ 2)) := by
      have aux_sym_10464 : 2 * T ^ 2 + 1 ≤ 3 * X ^ 2 := by nlinarith only [h_step_1003, hT]
      have hA : 2 * (Fintype.card w.D : ℝ) ≤ 2 * X := by linarith only [h_step_36264, h_step_1003]
      have hB : 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) ≤ 2 * X * (3 * X ^ 2) :=
        mul_le_mul hA aux_sym_10464 (by positivity) (by positivity)
      exact mul_le_mul h_step_723 hB (by positivity) (by positivity)
    have h2 : 8 * (X * (2 * X * (3 * X ^ 2))) ≤ X ^ 90 := by
      have e : 8 * (X * (2 * X * (3 * X ^ 2))) = 48 * X ^ 4 := by ring
      have h5 : X ^ 5 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [h_step_6140]) (by norm_num)
      have h4 : 0 ≤ X ^ 4 := by positivity
      have aux_sym_6595 : X ^ 5 = X * X ^ 4 := by ring
      rw [e]
      nlinarith only [h5, h4, aux_sym_6595, h_step_6140]
    linarith only [h1, h2, hΛ]
  have h_step_29987 : ε + ∑ _v : Fin k, ε + ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ +
      2 * (Fintype.card w.D : ℝ) * logSumDef_7 w E₁ / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    have hε := hI.hε
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · nlinarith only [hε, h_step_36500, h0, h_step_19938]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, h_step_36500, h0, h_step_19938]
  obtain ⟨P, h_step_32314, ⟨⟨hinj, h_step_32744⟩, h_step_4009⟩, h_step_3973⟩ :=
    AuxNs26.AuxNs6603.exists ω (AuxNs26.AuxNs6603.aux_decl_400 ω (AuxNs26.AuxNs6603.aux_decl_400 ω (AuxNs26.AuxNs6603.aux_decl_400 ω hI.aux_sym_10702 h_step_52763) hcol)
      (aux_sym_9833.Field.AuxNs305.finset_ne_zero_lem_10 w ω hI.hω E₁).2) h_step_29987
  obtain ⟨h_step_41180, h_step_29080⟩ := hI.aux_sym_1020 P h_step_32314
  have h_step_25182 : 0 ≤ e₁ := le_trans dist_nonneg (h_step_32744 ⟨0, by omega⟩ (Finset.mem_univ _) h_step_41180 h_step_29080)
  have h_step_9445 := AuxNs615.card_option_le_of_zmod_lem_3 hI h3 h_step_32314 h_step_41180 h_step_29080 hinj (fun v => h_step_32744 v (Finset.mem_univ _) h_step_41180 h_step_29080) u
    (fun v => h_step_4009 v (Finset.mem_univ _)) aux_sym_799 ht Z aux_sym_5944 hΘ κ hκ A₀ h_step_14430 hA E₁ h_step_5611 hlast hz
    (by rw [h_step_8231]; exact h_step_49800 P (hI.hω h_step_32314)) h_step_3973
  have h_step_5022 : ∀ v : Fin k, E₁.g v.castSucc = D.g v := fun v => by rw [E₁.cast, h_step_5611, hI.hg]
  have hnc := aux_sym_9833.aux_le_lem_9559 D E₁.toAuxStruct29 h_step_5022 hz h_step_37551 (p := ((0 : L), (1 : L))) (by simp)
  have hgl : E₁.g (Fin.last k) = toF (auxDef_653 (aux_sym_5829 • u)) := by rw [E₁.cast, hlast]
  rw [hgl, h_step_8231, h_step_24145] at hnc
  have hny : aux_sym_2804 y ≤ 3 + aux_sym_1872 * √(2 * T) := by
    have hF0 : 0 ≤ aux_sym_2804 (aux_sym_9505 w.W Z) := aux_sym_10020.aux_sym_6881 _
    have hF : aux_sym_2804 (aux_sym_9505 w.W Z) ^ 2 = aux_sym_4249.aux_sym_1256.H Z := aux_eq_lem_12804 aux_sym_5944.1
    have hFs : aux_sym_2804 (aux_sym_9505 w.W Z) ≤ √(2 * T) := by
      rw [← Real.sqrt_sq hF0]
      exact Real.sqrt_le_sqrt (by rw [hF]; exact h_step_29535)
    have aux_sym_9449 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (by linarith only [aux_sym_799])
    have hn : aux_sym_2804 (t.toNNReal • aux_sym_9505 w.W Z) ≤ aux_sym_1872 * √(2 * T) := by
      rw [aux_sym_10020.aux_eq_lem_14871, aux_sym_9449]
      exact mul_le_mul ht hFs hF0 (by linarith only [aux_sym_4053])
    have h_step_35581 := dist_triangle y (t.toNNReal • aux_sym_9505 w.W Z) 0
    simp only [aux_sym_2804] at h_step_35581 hn ⊢
    linarith only [h_step_35581, hn, h_step_33282]
  have h_step_4695 : 0 ≤ aux_sym_2804 y := aux_sym_10020.aux_sym_6881 _
  have h_step_55645 : aux_sym_2804 y ^ 2 ≤ 18 + 4 * aux_sym_1872 ^ 2 * T := by
    have h1 : aux_sym_2804 y ^ 2 ≤ (3 + aux_sym_1872 * √(2 * T)) ^ 2 := pow_le_pow_left₀ h_step_4695 hny 2
    have h2 : (3 + aux_sym_1872 * √(2 * T)) ^ 2 ≤ 2 * 9 + 2 * (aux_sym_1872 ^ 2 * √(2 * T) ^ 2) := by
      nlinarith only [sq_nonneg (3 - aux_sym_1872 * √(2 * T))]
    rw [aux_sym_4074] at h2
    linarith only [h1, h2]
  have h_step_22805 : 0 ≤ cardDef_67 aux_sym_1872 T h_step_25573 (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold cardDef_67 aux_sym_2300
    positivity
  have h_step_52888 : 10 * aux_sym_1872 ^ 2 * T + 1 ≤ aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold aux_sym_6032
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * aux_sym_1872 * T := by
      have : 0 ≤ e₁ + 3 := by linarith only [h_step_25182]
      have : 0 ≤ aux_sym_1872 := by linarith only [aux_sym_4053]
      positivity
    linarith only [h_step_22805, this]
  have h_step_34827 : 10 ^ 6 ≤ aux_sym_1872 ^ 2 * T := by nlinarith only [aux_sym_4053, hT]
  have hD : aux_sym_2804 ((E₁.h w.W.mass).aux_sym_347 ((0 : L), (1 : L))) ^ 2 = aux_sym_2804 (E₁.toAuxStruct29.aux_sym_228.aux_sym_347 ((0 : L), (1 : L))) ^ 2 := rfl
  rw [← hD] at hnc
  have hA : (aux_sym_2804 ((E₁.h w.W.mass).aux_sym_347 ((0 : L), (1 : L))) ^ 2 - aux_sym_2804 (D.aux_sym_228.aux_sym_347 ((0 : L), (1 : L))) ^ 2) / 2 -
      aux_sym_2804 y ^ 2 ≤ D.aux_sym_228.matrixDef_241 (toF (auxDef_653 (aux_sym_5829 • u))) y (auxDef_4286 aux_sym_1872 T) := hnc
  have hG : 2 * k * integralAlgHomNnrealDef n b j aux_sym_5829 A₀ t - aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      aux_sym_2804 ((E₁.h w.W.mass).aux_sym_347 ((0 : L), (1 : L))) ^ 2 - aux_sym_2804 (D.aux_sym_228.aux_sym_347 ((0 : L), (1 : L))) ^ 2 := h_step_9445
  refine ⟨y, hyI, h_step_33282, ?_⟩
  linarith only [hG, hA, h_step_55645, h_step_52888, h_step_34827]

end aux_sym_9833.Field.AuxNs305
