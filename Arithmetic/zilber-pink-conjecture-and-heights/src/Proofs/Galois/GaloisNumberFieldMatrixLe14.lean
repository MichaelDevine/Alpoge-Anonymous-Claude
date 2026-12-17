module
public import Proofs.Integration.IntegralGaloisNumberField4
public import Proofs.Galois.GaloisNumberFieldMatrix46

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs615
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisNumberFieldNs103

private theorem aux_le_lem_4090 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, auxDef_653 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [auxDef_653], by omega⟩
  · exact ⟨-c, by simp [auxDef_653], by simp⟩
  · exact ⟨0, by simp [auxDef_653], by omega⟩
  · exact ⟨1, by simp [auxDef_653], by omega⟩

private theorem number_field_eq_lem (x : ℤ) :
    NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private theorem number_field_le_lem_13 (a : 𝓞 L) (i l : Fin 2) :
    NumberField.house ((auxDef_653 a i l : 𝓞 L) : L) ≤ NumberField.house (a : L) + 1 := by
  have h0 := NumberField.house_nonneg (a : L)
  have h1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
  have hz : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by
    simp [NumberField.house]
  fin_cases i <;> fin_cases l <;> simp [auxDef_653, h1, hz, hneg] <;> linarith

private theorem number_field_exp_le_of_log_lem {k : ℕ} (cN : Fin k → ℤ) (a : 𝓞 L) {T : ℝ}
    (aux_sym_5417 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2)
    (h_step_22780 : Real.log (1 + NumberField.house (a : L)) ≤ T ^ 2) :
    ((∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 : ℕ) : ℝ) ≤
      ((k : ℝ) + 2) * Real.exp (T ^ 2) := by
  have he1 : 1 ≤ Real.exp (T ^ 2) := Real.one_le_exp (by positivity)
  have hc : ∀ v, ((cN v).natAbs : ℝ) + 1 ≤ Real.exp (T ^ 2) := fun v => by
    have h := (Real.log_le_iff_le_exp (by positivity)).1 (aux_sym_5417 v)
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith only [h]
  have ha0 := NumberField.house_nonneg (a : L)
  have ha := (Real.log_le_iff_le_exp (by positivity)).1 h_step_22780
  have hceil := Nat.ceil_lt_add_one ha0
  push_cast
  have hs : ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ (k : ℝ) * Real.exp (T ^ 2) := by
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => hc v
      _ = k * Real.exp (T ^ 2) := by simp
  nlinarith only [hs, ha, hceil, he1]

private theorem card_le_of_log_sum_lem (w : AuxNs1686 L) {ω : AuxNs26} {m : ℕ} (E : w.AuxNs4061 m) {X : ℝ} (h_step_6140 : 500 ≤ X)
    (h_step_10213 : (E.aux_sym_5734 : ℝ) ≤ X) (h_step_49945 : ∑ v, w.aux_decl_136 (E.z v) ≤ X) (aux_sym_10160 : w.aux_sym_9065 ≤ X)
    (h_step_36264 : (Fintype.card w.D : ℝ) ≤ X) (h_step_39491 : Real.log (E.H : ℝ) ≤ X + X ^ 2) (hΛ : X ^ 8 ≤ ω.Λ) :
    2 * (Fintype.card w.D : ℝ) * logSumDef_7 w E / ω.Λ ≤ 1 / 4 := by
  have h_step_47087 : (0 : ℝ) ≤ (E.aux_sym_5734 : ℝ) := Nat.cast_nonneg _
  have h_step_6656 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have h_step_425 : 0 ≤ Real.log (2 * (E.H : ℝ) * (E.aux_sym_5734 : ℝ)) := by
    rcases eq_or_lt_of_le h_step_47087 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
    · have h1 : (1 : ℝ) ≤ (E.aux_sym_5734 : ℝ) := by
        have : 0 < E.aux_sym_5734 := by exact_mod_cast h0
        exact_mod_cast this
      exact Real.log_nonneg (by nlinarith only [h1, h_step_6656])
  have h_step_48459 : Real.log (2 * (E.H : ℝ) * (E.aux_sym_5734 : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le h_step_47087 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [h_step_6656])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, h_step_39491, h_step_10213, h_step_6140]
  have h_step_54353 : 0 ≤ X := by linarith only [h_step_6140]
  have h_step_37854 : 0 ≤ (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.aux_sym_5734 : ℝ)) := mul_nonneg (by positivity) h_step_425
  have hA : (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.aux_sym_5734 : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left h_step_48459 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_step_47087 h_step_10213 2) (by positivity))
  have h_step_54585 : w.aux_sym_9065 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.aux_sym_5734 : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    exact mul_le_mul aux_sym_10160 (by nlinarith only [hA]) h_step_37854 h_step_54353
  have hI : ∑ v, w.aux_decl_136 (E.z v) + w.aux_sym_9065 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.aux_sym_5734 : ℝ)) ≤
      X + 2 * X ^ 5 := by nlinarith only [h_step_54585, h_step_49945]
  have hE : logSumDef_7 w E = 2 * (E.aux_sym_5734 : ℝ) * (∑ v, w.aux_decl_136 (E.z v) +
      w.aux_sym_9065 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.aux_sym_5734 : ℝ))) := rfl
  have hB1 : logSumDef_7 w E ≤ 2 * X * (X + 2 * X ^ 5) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (E.aux_sym_5734 : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (E.aux_sym_5734 : ℝ) ≤ 2 * X by linarith only [h_step_10213])
      (show 0 ≤ X + 2 * X ^ 5 by positivity)
    linarith only [h1, h2]
  have h_step_12026 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have aux_sym_4104 : (Fintype.card w.D : ℝ) * logSumDef_7 w E ≤ X * (2 * X * (X + 2 * X ^ 5)) :=
    (mul_le_mul_of_nonneg_left hB1 h_step_12026).trans (mul_le_mul_of_nonneg_right h_step_36264 (by positivity))
  have h_step_6671 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have h_step_7205 : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [h_step_6140]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, h_step_7205, h_step_6140]
  rw [div_le_iff₀ ω.fld_258]
  linarith only [aux_sym_4104, h_step_6671, hΛ]

end GaloisNumberFieldNs103

open GaloisNumberFieldNs103 in
theorem card_le_of_number_field_log_lem (w : AuxNs1686 L) {ω : AuxNs26} {k : ℕ} (cN : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.W.M k)
    (hg : ∀ v, D.g v = toF (auxDef_653 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.AuxNs1526 (D.z v)) {T R B : ℝ}
    (hT : 100 ≤ T) (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hD : ∀ v, w.aux_decl_136 (D.z v) ≤ B) (aux_sym_5417 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2) (aux_sym_10160 : w.aux_sym_9065 ≤ T)
    (h_step_36264 : (Fintype.card w.D : ℝ) ≤ T) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ)
    (a : 𝓞 L) (ha : ∀ v, a ≠ ((cN v : ℤ) : 𝓞 L)) (h_step_22780 : Real.log (1 + NumberField.house (a : L)) ≤ T ^ 2)
    (y : w.W.M.F) (hyf : w.AuxNs1526 y) {R₁ : ℕ} (hyI : AuxNs2652 y R₁) (hR₁ : (R₁ : ℝ) ≤ R) (hyh : w.aux_decl_136 y ≤ R) :
    ∃ E : w.AuxNs4061 (k + 1), (∀ v : Fin k, E.aux_sym_9587 v.castSucc = auxDef_653 ((cN v : ℤ) : 𝓞 L)) ∧
      E.aux_sym_9587 (Fin.last k) = auxDef_653 a ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      2 * (Fintype.card w.D : ℝ) * logSumDef_7 w E / ω.Λ ≤ 1 / 4 := by
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 L) L
  obtain ⟨E, h1, h2, h3, h4, h5, aux_sym_10106, hH⟩ : ∃ E : w.AuxNs4061 (k + 1),
      (∀ v : Fin k, E.aux_sym_9587 v.castSucc = auxDef_653 ((cN v : ℤ) : 𝓞 L)) ∧
      E.aux_sym_9587 (Fin.last k) = auxDef_653 a ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      E.H = ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 := by
    refine ⟨{
      toAuxStruct29 :=
        { g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (toF (auxDef_653 a))
          det := fun v => by
            induction v using Fin.lastCases with
            | last => simp [toF, auxDef_653, Matrix.det_fin_two]
            | cast v => simpa using D.det v
          aux_sym_6434 := fun v u hvu => by
            induction v using Fin.lastCases with
            | last =>
              induction u using Fin.lastCases with
              | last => exact absurd rfl hvu
              | cast u =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc, hg u, toF, auxDef_653]
                intro h
                apply ha u
                apply hinj
                simp at h
                simpa using h.symm
            | cast v =>
              induction u using Fin.lastCases with
              | last =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc, hg v, toF, auxDef_653]
                intro h
                apply ha v
                apply hinj
                simp at h
                simpa using h
              | cast u =>
                simpa using D.aux_sym_6434 (fun h => hvu (by rw [h]))
          z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
          R := Fin.snoc (α := fun _ => ℕ) D.R R₁
          int := fun v => by
            induction v using Fin.lastCases with
            | last => simpa using hyI
            | cast v => simpa using D.int v }
      aux_sym_9587 := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) (𝓞 L)) (fun v => auxDef_653 ((cN v : ℤ) : 𝓞 L))
        (auxDef_653 a)
      cast := fun v => by
        induction v using Fin.lastCases with
        | last => simp
        | cast v => simpa using hg v
      one := fun v => by
        induction v using Fin.lastCases with
        | last => simp [auxDef_653, Matrix.det_fin_two]
        | cast v => simp [auxDef_653, Matrix.det_fin_two]
      fin := fun v => by
        induction v using Fin.lastCases with
        | last => simpa using hyf
        | cast v => simpa using hfin v
      H := ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1
      one_le := Nat.le_add_left 1 _
      bound := fun v i l => by
        induction v using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          have h := number_field_le_lem_13 a i l
          have hc := Nat.le_ceil (NumberField.house (a : L))
          push_cast
          have : (0 : ℝ) ≤ ∑ v, (((cN v).natAbs : ℝ) + 1) := by positivity
          linarith only [h, hc, this]
        | cast v =>
          simp only [Fin.snoc_castSucc]
          obtain ⟨x, hx, hxc⟩ := aux_le_lem_4090 (L := L) (cN v) i l
          rw [hx, number_field_eq_lem]
          have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
            (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ v))
          have h2 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 := by omega
          exact_mod_cast h2 }, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> intros <;> simp
  refine ⟨E, h1, h2, h3, h4, h5, aux_sym_10106, ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have aux_sym_6142 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have h_step_6140 : 500 ≤ X := by rw [hX]; nlinarith only [aux_sym_6142, hS]
  have h_step_1948 : ∀ z : ℝ, 0 ≤ z → z ≤ R + B + T + 100 → (k : ℝ) * z ≤ X := fun z h_step_18726 hz => by
    rw [hX]
    exact mul_le_mul (by linarith only) hz h_step_18726 (by linarith only [hS])
  have h_step_20630 : R ≤ X := by
    have := h_step_1948 R (by linarith only [hR1]) (by linarith only [hB0, hT]); nlinarith only [this, aux_sym_6142, hR1]
  have h_step_1003 : T ≤ X := by
    have := h_step_1948 T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, aux_sym_6142, hT]
  have h_step_723 : (k : ℝ) + 1 ≤ X := by
    have := h_step_1948 2 (by norm_num) (by linarith only [hS]); linarith only [this, aux_sym_6142]
  have h_step_10213 : (E.aux_sym_5734 : ℝ) ≤ 2 * X := by
    unfold aux_sym_10033.AuxStruct29.aux_sym_5734
    push_cast
    rw [Fin.sum_univ_castSucc]
    simp only [h4, aux_sym_10106]
    have h1 : ∑ v : Fin k, (D.R v : ℝ) ≤ k * R := by
      calc ∑ v : Fin k, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    have h2 := h_step_1948 R (by linarith only [hR1]) (by linarith only [hB0, hT])
    linarith only [h1, h2, hR₁, h_step_20630]
  have h_step_49945 : ∑ v, w.aux_decl_136 (E.z v) ≤ 2 * X := by
    rw [Fin.sum_univ_castSucc]
    simp only [h3, h5]
    have h1 : ∑ v : Fin k, w.aux_decl_136 (D.z v) ≤ k * B := by
      calc ∑ v : Fin k, w.aux_decl_136 (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    have h2 := h_step_1948 B hB0 (by linarith only [hR1, hT])
    linarith only [h1, h2, hyh, h_step_20630]
  have h_step_39491 : Real.log (E.H : ℝ) ≤ 2 * X + (2 * X) ^ 2 := by
    have h_step_789 := number_field_exp_le_of_log_lem (L := L) cN a aux_sym_5417 h_step_22780
    have h_step_6656 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
    rw [← hH] at h_step_789
    have h1 := Real.log_le_log (by linarith only [h_step_6656]) h_step_789
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 2 by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) h_step_1003 2
    nlinarith only [h1, h2, h3, h_step_723, h_step_6140]
  have h_step_54787 : (2 * X) ^ 8 ≤ ω.Λ := by
    have h_step_21241 : (2 * X) ^ 8 = 256 * X ^ 8 := by ring
    have hp : 0 ≤ X ^ 8 := by positivity
    have h_step_256 : X ^ 9 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [h_step_6140]) (by norm_num)
    have aux_sym_1340 : X ^ 9 = X * X ^ 8 := by ring
    rw [h_step_21241]
    nlinarith only [hp, h_step_256, aux_sym_1340, h_step_6140, hΛ]
  exact card_le_of_log_sum_lem w E (by linarith only [h_step_6140]) h_step_10213 h_step_49945 (by linarith only [aux_sym_10160, h_step_1003, h_step_6140])
    (by linarith only [h_step_36264, h_step_1003, h_step_6140]) h_step_39491 h_step_54787

end aux_sym_9833.Field.AuxNs305.AuxNs615
