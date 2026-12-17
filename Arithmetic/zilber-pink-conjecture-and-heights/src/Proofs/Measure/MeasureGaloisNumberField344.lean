module
public import Proofs.Measure.MeasureGaloisNumberField348
public import Proofs.Measure.MeasureGaloisNumberField313
public import Proofs.Measure.MeasureGaloisNumberField327

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private lemma of_nnreal_lem_116 {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hb : AuxNs5949 n b)
    (hc : AuxNs5949 n c) : AuxNs5949 n (a + b + c) := by
  obtain ⟨aux_sym_9440, ⟨aux_sym_7615, h_step_37978⟩, aux_sym_572, aux_sym_3384⟩ := ha
  obtain ⟨aux_sym_9404, ⟨aux_sym_9057, h_step_16121⟩, aux_sym_3338, aux_sym_10669⟩ := hb
  obtain ⟨aux_sym_9701, ⟨aux_sym_7990, hBc⟩, aux_sym_7769, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨aux_sym_7615 + aux_sym_9057 + aux_sym_7990, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.add_apply]
    exact ((aux_sym_9440 m).add (aux_sym_9404 m)).add (aux_sym_9701 m)
  · simp only [Pi.add_apply]
    exact add_le_add (add_le_add (h_step_37978 m μ) (h_step_16121 m μ)) (hBc m μ)
  · simp only [Pi.add_apply]
    exact add_le_add (add_le_add (aux_sym_572 m μ) (aux_sym_3338 m μ)) (aux_sym_7769 m μ)
  · simp [aux_sym_3384 m hm, aux_sym_10669 m hm, zc m hm]

theorem AuxNs1686.AuxNs346.of_nnreal_card_lem_2 {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a₁ a₂ a₃ : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {B₁ B₂ B₃ e₁ e₂ e₃ : ℝ}
    (h_step_34073 : w.AuxNs2627 ω S n q) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    (hq : ∀ P ∈ ω.S, ∀ α, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α)
    (hst : ∀ i ∈ [a₁, a₂, a₃], ∀ P ∈ ω.S, ∀ α, AuxNs5949 n (i P α))
    (hle : ∀ P α m μ, ((a₁ + a₂ + a₃) P α m μ : ℝ) ≤ S)
    (hB : B₁ + B₂ + B₃ + 3 * S ^ 30 ≤ G) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (h_step_1611 : 0 ≤ B₃)
    (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) (h_step_32022 : e₃ ≤ 1)
    (he : e₁ + e₂ + e₃ + 3 / S ≤ 1)
    (h₁ : w.AuxNs346 ω S n a₁ β q B₁ e₁) (h₂ : w.AuxNs346 ω S n a₂ β q B₂ e₂) (h₃ : w.AuxNs346 ω S n a₃ β q B₃ e₃) :
    w.AuxNs346 ω S n (fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ)) β q
      (B₁ + B₂ + B₃ + S ^ 31) (e₁ + e₂ + e₃ + 4 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  by_cases aux_sym_8036 : Nonempty σ
  · obtain ⟨α₀⟩ := aux_sym_8036
    have aux_sym_1538 : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.mpr w.b.index_nonempty
    have hd : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast aux_sym_1538
    have aux_sym_5417 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
      intro P hP
      obtain ⟨hlq, h_step_8840⟩ := h_step_34073 α₀
      have aux_sym_1386 : (1 : ℝ) ≤ (q α₀ : ℝ) := by
        have := NeZero.ne (q α₀)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
      have h_step_17229 : 0 ≤ Real.log (q α₀ : ℝ) := Real.log_nonneg aux_sym_1386
      have h_step_12648 : Real.log (q α₀ : ℝ) ≤ S := by nlinarith
      have h_step_7542 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast ω.aux_sym_9979 P hP
      have h_step_5230 : (0 : ℝ) < ((P : ℕ) : ℝ) := by linarith
      have h1 : (1 : ℝ) ≤ 4 * S ^ 20 := by
        have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
        linarith
      have h_step_43576 : ((P : ℕ) : ℝ) ^ n ≤ (q α₀ : ℝ) := by
        have h2 := h_step_8840 P hP
        have hp0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
        nlinarith
      calc (n : ℝ) * Real.log ((P : ℕ) : ℝ) = Real.log (((P : ℕ) : ℝ) ^ n) := by rw [Real.log_pow]
        _ ≤ Real.log (q α₀ : ℝ) := Real.log_le_log (by positivity) h_step_43576
        _ ≤ S := h_step_12648
    have hcard : (Fintype.card σ : ℝ) ≤ S := by
      have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
      linarith
    have h_step_52510 := hst a₁ (by simp)
    have h_step_9770 := hst a₂ (by simp)
    have h_step_14452 := hst a₃ (by simp)
    have hle' : ∀ P α m μ, (a₁ P α m μ : ℝ) + a₂ P α m μ + a₃ P α m μ ≤ S := by
      intro P α m μ
      simpa [Pi.add_apply] using hle P α m μ
    have hS₁ : AuxNs2219 ω S n a₁ := ⟨fun P hP => ⟨h_step_52510 P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₂ P α m μ)
      have := NNReal.coe_nonneg (a₃ P α m μ); linarith⟩, hcard, aux_sym_5417⟩
    have hS₂ : AuxNs2219 ω S n a₂ := ⟨fun P hP => ⟨h_step_9770 P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₁ P α m μ)
      have := NNReal.coe_nonneg (a₃ P α m μ); linarith⟩, hcard, aux_sym_5417⟩
    have h_step_40384 : AuxNs2219 ω S n a₃ := ⟨fun P hP => ⟨h_step_14452 P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₁ P α m μ)
      have := NNReal.coe_nonneg (a₂ P α m μ); linarith⟩, hcard, aux_sym_5417⟩
    have h_step_54115 : AuxNs2219 ω S n (a₁ + a₂ + a₃) :=
      ⟨fun P hP => ⟨fun α => of_nnreal_lem_116 (h_step_52510 P hP α) (h_step_9770 P hP α) (h_step_14452 P hP α), hle P⟩, hcard, aux_sym_5417⟩
    have h_step_37578 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![a₁, a₂, a₃] i = a₁ + a₂ + a₃ := by
      simp [Fin.sum_univ_three]
    have h_step_41395 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![B₁, B₂, B₃] i = B₁ + B₂ + B₃ := by
      simp [Fin.sum_univ_three]
    have h_step_12028 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![e₁, e₂, e₃] i = e₁ + e₂ + e₃ := by
      simp [Fin.sum_univ_three]
    have h_step_52864 : (0 : ℝ) ≤ S ^ 30 := by positivity
    have hsum := AuxNs1686.AuxNs346.aux_sym_39 (w := w) (β := β) hreg (Finset.univ : Finset (Fin 3)) (by simp; linarith)
      (a := ![a₁, a₂, a₃]) (fun i _ => by fin_cases i <;> simpa)
      (by rw [h_step_37578]; exact h_step_54115) h_step_34073 (B := ![B₁, B₂, B₃]) (e := ![e₁, e₂, e₃])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by rw [h_step_41395]; linarith) (fun i _ => by fin_cases i <;> simpa)
      (fun i _ => by fin_cases i <;> simpa)
    rw [h_step_37578, h_step_41395, h_step_12028] at hsum
    have hinv : 1 / S ≤ 3 / S := div_le_div_of_nonneg_right (by norm_num) hS0.le
    have h_step_31735 := AuxNs1686.AuxNs346.aux_decl_243 hreg h_step_54115 hσ h_step_34073 (fun α P hP => hq P hP α) (θ := 1) (by simp; linarith)
      (by linarith) (by linarith) hsum
    have h_step_55675 : (fun P α i μ => min ((a₁ + a₂ + a₃) P α i μ) (1 : ℝ≥0)) =
        fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ) := by
      funext P α m μ
      simp [Pi.add_apply, min_comm]
    rw [h_step_55675] at h_step_31735
    have h31 : 3 * S ^ 30 ≤ S ^ 31 := by
      rw [pow_succ]
      nlinarith
    have h4 : 1 / S + 2 / S ≤ 4 / S := by
      rw [show 1 / S + 2 / S = 3 / S by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hS0.le
    intro X hX
    exact (h_step_31735 X hX).mono (by linarith) (by linarith)
  · rw [not_nonempty_iff] at aux_sym_8036
    intro X hX
    have aux_sym_10365 : ∀ {b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {B e : ℝ},
        w.AuxNs3528 ω S n b (fun α o => aux_sym_1850 (w.aux_decl_33 β) (X α o)) B e → 0 ≤ e := by
      intro b B e hb
      obtain ⟨y, f, -, aux_sym_706, hfe, -⟩ := hb
      exact le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (aux_sym_706 P)) hfe
    have h2 := aux_sym_10365 (h₂ X hX)
    have h3 := aux_sym_10365 (h₃ X hX)
    have h_step_55675 : (fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ)) = a₁ := by
      funext P α
      exact isEmptyElim α
    rw [h_step_55675]
    have h31 : (0 : ℝ) ≤ S ^ 31 := by positivity
    have h4 : (0 : ℝ) ≤ 4 / S := by positivity
    exact (h₁ X hX).mono (by linarith) (by linarith)

end aux_sym_9833.Field.AuxNs305
