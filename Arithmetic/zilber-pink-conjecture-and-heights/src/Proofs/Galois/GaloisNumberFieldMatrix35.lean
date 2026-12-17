module
public import Proofs.Integration.IntegralGaloisNumberField4
public import Proofs.Galois.GaloisNumberFieldMatrix46

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs4686
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def matrixDef_60 : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]

theorem matrix_eq_lem_97 : (toF (matrixDef_60 (L := L)) : Matrix (Fin 2) (Fin 2) L) = aux_sym_10033.aux_sym_439 (OnePoint.infty : OnePoint L) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toF, matrixDef_60, aux_sym_10033.aux_sym_439]

private theorem aux_le_lem_8150 (i l : Fin 2) : ∃ x : ℤ, matrixDef_60 (L := L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨0, by simp [matrixDef_60], by omega⟩
  · exact ⟨1, by simp [matrixDef_60], by omega⟩
  · exact ⟨-1, by simp [matrixDef_60], by omega⟩
  · exact ⟨0, by simp [matrixDef_60], by omega⟩

private theorem aux_le_lem_8025 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, auxDef_653 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [auxDef_653], by omega⟩
  · exact ⟨-c, by simp [auxDef_653], by simp⟩
  · exact ⟨0, by simp [auxDef_653], by omega⟩
  · exact ⟨1, by simp [auxDef_653], by omega⟩

private theorem number_field_eq_lem_5 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private def matrixDetDef_22 (w : AuxNs1686 L) {k : ℕ} (cN : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.W.M k)
    (hg : ∀ v, D.g v = toF (auxDef_653 ((cN v : ℤ) : 𝓞 L))) (y : w.W.M.F) {R₁ : ℕ} (hyI : AuxNs2652 y R₁) :
    aux_sym_10033.AuxStruct29 w.W.M (k + 1) where
  g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (toF (matrixDef_60 (L := L)))
  det v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [matrix_eq_lem_97, aux_sym_10033.aux_sym_439, Matrix.det_fin_two]
    · simpa using D.det v
  aux_sym_6434 := by
    intro v v'
    refine Fin.lastCases ?_ (fun u => ?_) v <;> refine Fin.lastCases ?_ (fun u' => ?_) v' <;> intro h
    · exact absurd rfl h
    · simp [hg, matrix_eq_lem_97, aux_sym_10033.aux_sym_439, auxDef_653]
    · simp [hg, matrix_eq_lem_97, aux_sym_10033.aux_sym_439, auxDef_653]
    · simpa using D.aux_sym_6434 (fun e => h (by rw [e]))
  z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
  R := Fin.snoc (α := fun _ => ℕ) D.R R₁
  int v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa using hyI
    · simpa using D.int v

private def matrixFinsetSumDef_4 (w : AuxNs1686 L) {k : ℕ} (cN : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.W.M k)
    (hg : ∀ v, D.g v = toF (auxDef_653 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.AuxNs1526 (D.z v)) (hk : 1 ≤ k)
    (y : w.W.M.F) (hyf : w.AuxNs1526 y) {R₁ : ℕ} (hyI : AuxNs2652 y R₁) : w.AuxNs4061 (k + 1) where
  toAuxStruct29 := matrixDetDef_22 w cN D hg y hyI
  aux_sym_9587 := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) (𝓞 L)) (fun v => auxDef_653 ((cN v : ℤ) : 𝓞 L)) matrixDef_60
  cast v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [matrixDetDef_22]
    · simp [matrixDetDef_22, hg]
  one v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [matrixDef_60, Matrix.det_fin_two]
    · simp [auxDef_653, Matrix.det_fin_two]
  fin v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa [matrixDetDef_22] using hyf
    · simpa [matrixDetDef_22] using hfin v
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    have h_step_6656 : 1 ≤ ∑ v, ((cN v).natAbs + 1) := le_trans (by omega) (Finset.single_le_sum
      (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
    refine Fin.lastCases ?_ (fun v => ?_) v
    · obtain ⟨x, hx, hx1⟩ := aux_le_lem_8150 (L := L) i l
      simp only [Fin.snoc_last]
      rw [hx, number_field_eq_lem_5]
      exact_mod_cast hx1.trans h_step_6656
    · obtain ⟨x, hx, hxc⟩ := aux_le_lem_8025 (L := L) (cN v) i l
      simp only [Fin.snoc_castSucc]
      rw [hx, number_field_eq_lem_5]
      have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
        (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
      exact_mod_cast h1

private theorem card_le_of_log_sum_lem_2 (w : AuxNs1686 L) {ω : AuxNs26} {m : ℕ} (E : w.AuxNs4061 m) {T X : ℝ} (hT : 100 ≤ T)
    (h_step_6140 : 500 ≤ X) (h_step_1003 : T ≤ X) (h_step_10213 : (E.aux_sym_5734 : ℝ) ≤ X) (h_step_49945 : ∑ v, w.aux_decl_136 (E.z v) ≤ X)
    (h_step_39491 : Real.log (E.H : ℝ) ≤ X + X ^ 2) (aux_sym_10160 : w.aux_sym_9065 ≤ T) (h_step_36264 : (Fintype.card w.D : ℝ) ≤ T)
    (hΛ : X ^ 90 ≤ ω.Λ) : 2 * (Fintype.card w.D : ℝ) * logSumDef_7 w E / ω.Λ ≤ 1 / 4 := by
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
  have h_step_37854 : 0 ≤ (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.aux_sym_5734 : ℝ)) := by positivity
  have hA : (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.aux_sym_5734 : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left h_step_48459 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_step_47087 h_step_10213 2) (by positivity))
  have h_step_54585 : w.aux_sym_9065 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.aux_sym_5734 : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    have h1 := mul_le_mul_of_nonneg_right aux_sym_10160 h_step_37854
    have h2 := mul_le_mul h_step_1003 (show (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.aux_sym_5734 : ℝ)) ≤ 2 * X ^ 4 by
      nlinarith only [hA]) h_step_37854 h_step_54353
    linarith only [h1, h2]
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
    (mul_le_mul_of_nonneg_left hB1 h_step_12026).trans
      (mul_le_mul_of_nonneg_right (h_step_36264.trans h_step_1003) (by positivity))
  have h_step_6671 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have h_step_7205 : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [h_step_6140]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, h_step_7205, h_step_6140]
  have h_step_31452 : X ^ 8 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [h_step_6140]) (by norm_num)
  rw [div_le_iff₀ ω.fld_258]
  linarith only [aux_sym_4104, h_step_6671, h_step_31452, hΛ]

theorem card_le_of_log_lem (w : AuxNs1686 L) {ω : AuxNs26} {k : ℕ} (cN : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.W.M k)
    (hg : ∀ v, D.g v = toF (auxDef_653 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.AuxNs1526 (D.z v)) {T R B : ℝ}
    (hT : 100 ≤ T) (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hD : ∀ v, w.aux_decl_136 (D.z v) ≤ B) (aux_sym_5417 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2) (aux_sym_10160 : w.aux_sym_9065 ≤ T)
    (h_step_36264 : (Fintype.card w.D : ℝ) ≤ T) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ)
    (y : w.W.M.F) (hyf : w.AuxNs1526 y) {R₁ : ℕ} (hyI : AuxNs2652 y R₁) (hR₁ : (R₁ : ℝ) ≤ R) (hyh : w.aux_decl_136 y ≤ R) :
    ∃ E : w.AuxNs4061 (k + 1), (∀ v : Fin k, E.aux_sym_9587 v.castSucc = auxDef_653 ((cN v : ℤ) : 𝓞 L)) ∧
      E.aux_sym_9587 (Fin.last k) = matrixDef_60 ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      2 * (Fintype.card w.D : ℝ) * logSumDef_7 w E / ω.Λ ≤ 1 / 4 := by
  set E := matrixFinsetSumDef_4 w cN D hg hfin (by omega) y hyf hyI with h_step_41183
  refine ⟨E, fun v => by simp [h_step_41183, matrixFinsetSumDef_4], by simp [h_step_41183, matrixFinsetSumDef_4],
    fun v => by simp [h_step_41183, matrixFinsetSumDef_4, matrixDetDef_22], fun v => by simp [h_step_41183, matrixFinsetSumDef_4, matrixDetDef_22],
    by simp [h_step_41183, matrixFinsetSumDef_4, matrixDetDef_22], by simp [h_step_41183, matrixFinsetSumDef_4, matrixDetDef_22], ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have aux_sym_6142 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have h_step_6140 : 500 ≤ X := by rw [hX]; nlinarith only [aux_sym_6142, hS]
  have h_step_1948 : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → ((k : ℝ) + 1) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have h_step_1003 : T ≤ X := by
    have := h_step_1948 T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, aux_sym_6142, hT]
  have h_step_723 : (k : ℝ) ≤ X := by
    have := h_step_1948 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have h_step_43948 : (E.aux_sym_5734 : ℝ) = ∑ v, (D.R v : ℝ) + R₁ := by
    simp [aux_sym_10033.AuxStruct29.aux_sym_5734, h_step_41183, matrixFinsetSumDef_4, matrixDetDef_22, Fin.sum_univ_castSucc]
  have h_step_10213 : (E.aux_sym_5734 : ℝ) ≤ X := by
    have h1 : ∑ v, (D.R v : ℝ) ≤ k * R := by
      calc ∑ v, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    have h2 := h_step_1948 R (by linarith only [hR1]) (by linarith only [hB0, hT])
    rw [h_step_43948]
    linarith only [h1, h2, hR₁]
  have h_step_41929 : ∑ v, w.aux_decl_136 (E.z v) = ∑ v, w.aux_decl_136 (D.z v) + w.aux_decl_136 y := by
    simp [h_step_41183, matrixFinsetSumDef_4, matrixDetDef_22, Fin.sum_univ_castSucc]
  have h_step_49945 : ∑ v, w.aux_decl_136 (E.z v) ≤ X := by
    have h1 : ∑ v, w.aux_decl_136 (D.z v) ≤ k * B := by
      calc ∑ v, w.aux_decl_136 (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    have h2 := h_step_1948 (R + B) (by linarith only [hR1, hB0]) (by linarith only [hT])
    rw [h_step_41929]
    nlinarith only [h1, h2, hyh, aux_sym_6142, hB0, hR1]
  have h_step_789 : (E.H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((cN v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(cN v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (aux_sym_5417 v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have h_step_6656 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have h_step_39491 : Real.log (E.H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [h_step_6656]) h_step_789
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) h_step_1003 2
    linarith only [h1, h2, h3, h_step_723]
  exact card_le_of_log_sum_lem_2 w E hT h_step_6140 h_step_1003 h_step_10213 h_step_49945 h_step_39491 aux_sym_10160 h_step_36264 hΛ

end aux_sym_9833.Field.AuxNs305.AuxNs4686
