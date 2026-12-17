import Proofs.NumberField.NumberFieldMvpolyPoly57
import Proofs.General.LogSqrtDefs
import Proofs.General.AuxLemmas633
import Proofs.General.AuxLemmas17
import Proofs.General.AuxLemmas1001
import Proofs.MvPolynomial.MvpolyEval4
import Proofs.NumberField.NumberFieldPolyMatrixLe3
import Proofs.NumberField.NumberFieldPolyNorm3
import Proofs.General.AuxLeLemmas61
import Proofs.General.AuxLeLemmas66
import Proofs.MvPolynomial.MvpolyPolyLogNeZero
import Proofs.NumberField.NumberFieldMvpolyLogLe2
import Proofs.General.AuxLemmas416
import Proofs.NumberField.NumberFieldMvpolyPoly45
import Proofs.WittVector.WittMvpolyPoly22
import Proofs.Computability.Computable44

noncomputable section
namespace aux_sym_5167.AuxNs4205
open NumberField Polynomial D E AuxNs403

def auxDef_26 (a N d : ℕ) : ℕ := AuxNs6095.aux_sym_3224 (AuxNs6095.auxDef_10039 AuxNs6095.auxDef_3990) (10 * d) 1 2
  (AuxNs5223.aux_sym_1369 (auxDef_3316 a N d))

theorem aux_sym_2185 (a N d : ℕ) (hd : 1 ≤ d) : wittNumberFieldMvpolyDef_16 d (Fin 5) (Fin 2) 2 1 (aux_sym_825 a N d)
    (max (auxDef_26 a N d) ((10 ^ 4 * auxDef_3316 a N d ^ 8 * (auxDef_26 a N d + 1)) ^ 2))
    ((auxDef_26 a N d + 1 + 1) * auxDef_3316 a N d) := by
  have aux_sym_3035 := AuxNs6095.aux_lem_8603 aux_sym_9444.aux_lem_18834 _ (AuxNs6095.aux_lem_25762 @AuxNs6095.aux_sym_5357 _
    (AuxNs6095.aux_lem_6336 AuxNs6095.aux_lem_24531 (AuxNs6095.aux_lem_7558 @E.AuxNs6720.aux_lem_11345)))
  have h5 := aux_le_lem_3487 a N d
  have h_step_21370 := aux_le_lem_4412 a N d
  have h_step_54400 : aux_sym_825 a N d ≤ auxDef_3316 a N d := le_trans (Nat.le_self_pow (by norm_num) _) (aux_lem_2367.1 _)
  have h_step_42659 : auxDef_3316 a N d ≤ auxDef_3316 a N d ^ 8 := Nat.le_self_pow (by norm_num) _
  have h_step_6777 : 1000 * auxDef_3316 a N d ≤ AuxNs5223.aux_sym_1369 (auxDef_3316 a N d) := by unfold AuxNs5223.aux_sym_1369; omega
  have hι : Fintype.card (AuxNs5223.auxDef_1121 (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (AuxNs5223.auxDef_12142 (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := aux_sym_3035 (AuxNs5223.auxDef_1121 (Fin 5 × Fin d) Unit 1) (AuxNs5223.auxDef_12142 (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (AuxNs5223.aux_sym_1369 (auxDef_3316 a N d)) (by omega) (by omega) (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := aux_lem_17250 (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (auxDef_3316 a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact aux_lem_2367.2 d (Fin 5) (Fin 2) 2 1 (aux_sym_825 a N d) _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega) hC

section
variable {F : Type} [Field F] [NumberField F]

theorem aux_sym_6339 (x : F) : 0 ≤ aux_sym_4157.ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

variable (F) in
theorem log_le_lem_509 : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem aux_le_lem_8438 (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F) : 1 ≤ numberFieldLogDef_18 G α β lam := by
  have h₁ : 0 ≤ coeffSumDef G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aux_sym_6339 _
  have h₂ : 0 ≤ mvpolyCoeffSumDef lam := Finset.sum_nonneg fun _ _ => aux_sym_6339 _
  unfold numberFieldLogDef_18
  linarith [aux_sym_6339 α, aux_sym_6339 β, log_le_lem_509 F]
end

theorem aux_lem_14588 : wittNumberFieldMvpolyDef_13 fun a N d => auxDef_2903 a N d + 1 := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hlt
  have h1 := aux_le_lem_8438 G α β lam
  change (((auxDef_2903 a N d + 1) * (J₀ + Q + 1) : ℕ) : ℝ) * numberFieldLogDef_18 G α β lam < _ at hlt
  refine aux_lem_6957 aux_lem_6182 aux_lem_11426 a N d J₀ Q F hd G α β lam hD s t hst
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.mul_le_mul (by omega) (by omega))) (by linarith)) hlt)
    (le_trans ?_ hlt.le)
  refine le_trans (Nat.cast_le.2 ?_) (le_mul_of_one_le_right (Nat.cast_nonneg _) h1)
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem aux_decl_587 : AuxNs166 := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  refine (aux_lem_4173 aux_lem_14588 aux_lem_1169 aux_lem_19366 (aux_sym_2185 a N d aux_sym_1538) F hd G α β lam hD s t hst).trans
    (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (aux_le_lem_8438 G α β lam)))
  obtain ⟨hK, -, hk⟩ := aux_decl_644 a N d ha hN aux_sym_1538
  have hc := aux_lem_10612 a N d ha hN aux_sym_1538
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have cast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  rw [cast, ← Nat.cast_pow, Nat.cast_le]
  have hT : AuxNs1162 _ _ (auxDef_26 a N d) := aux_lem_12255 aux_sym_1538 hX ⟨hk⟩
  generalize 15 * a * N * d = X at hK hc hX hT ⊢
  generalize auxDef_26 a N d = T at hT ⊢
  generalize auxDef_3316 a N d = K at hK ⊢
  have h2 : 2 ≤ X := by omega
  have hK' : AuxNs1162 X 36 K := ⟨hK⟩
  have aux_sym_5952 := (((AuxNs1162.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul (hK'.pow 8)).mul (hT.aux_decl_289 h2)).pow 2
  have hmax : AuxNs1162 X (6300000000000000 * d) (max T ((10 ^ 4 * K ^ 8 * (T + 1)) ^ 2)) :=
    ⟨max_le (hT.mono h2 (by omega)).le (aux_sym_5952.mono h2 (by omega)).le⟩
  have hQ : AuxNs1162 X (6300000000000000 * d) ((T + 1 + 1) * K) := (((hT.aux_decl_289 h2).aux_decl_289 h2).mul hK').mono h2 (by omega)
  exact ((((AuxNs1162.mk hc).aux_decl_289 h2).mul ((hmax.add h2 hQ).aux_decl_289 h2)).mono h2 (by omega)).le

theorem transfer {X Y H L S T h : ℝ} {e e' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L) (h_step_50514 : 0 ≤ Y) (hY : Y ≤ X ^ e)
    (he : e + 2 * k + 2 ≤ e') (hS : S ≤ X ^ k * (1 + H)) (hT : T ≤ Y * (1 + S + L)) (hh : h ≤ X ^ k * (1 + H + T)) :
    h ≤ X ^ e' * (1 + H + L) := by
  have hX1 : 1 ≤ X := by linarith
  have hk : 1 ≤ X ^ k := one_le_pow₀ hX1
  have hE : 1 ≤ X ^ e := one_le_pow₀ hX1
  have hA : 0 ≤ 1 + H + L := by linarith
  have h₁ : 1 + S + L ≤ 2 * (X ^ k * (1 + H + L)) := by nlinarith
  have h₂ : T ≤ X ^ e * (2 * (X ^ k * (1 + H + L))) :=
    hT.trans ((mul_le_mul_of_nonneg_left h₁ h_step_50514).trans (mul_le_mul_of_nonneg_right hY (by positivity)))
  have h₃ : 1 + H ≤ X ^ e * (X ^ k * (1 + H + L)) :=
    le_trans (by linarith) ((le_mul_of_one_le_left hA hk).trans (le_mul_of_one_le_left (by positivity) hE))
  have h₄ : 1 + H + T ≤ X ^ 2 * (X ^ e * (X ^ k * (1 + H + L))) := by
    have h4 : (3 : ℝ) ≤ X ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ X ^ e * (X ^ k * (1 + H + L)) by positivity)
    linarith
  calc h ≤ X ^ k * (X ^ 2 * (X ^ e * (X ^ k * (1 + H + L)))) := hh.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    _ = X ^ (e + 2 * k + 2) * (1 + H + L) := by ring
    _ ≤ X ^ e' * (1 + H + L) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 he) hA

theorem aux_lem_20620 : AuxNs3378 := by
  rintro N m d ⟨hN, a, ha, hm⟩ F _ _ hd f hf aux_sym_8921 s t hst
  obtain ⟨G, α, β, lam, hD, hS, aux_sym_2202⟩ := aux_lem_6240 N m a F hN ha hm f hf aux_sym_8921
  have hT := aux_decl_587 a N d F hd G α β lam hD s t (aux_sym_2202 s t hst)
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  have haN : a * N ≤ m + 1 := by rcases hm with h | h <;> omega
  have hbase : (15 * a * N * d : ℝ) ≤ 15 * (m + 1) * d := by
    have : 15 * a * N * d ≤ 15 * (m + 1) * d := Nat.mul_le_mul_right d (by rw [mul_assoc]; omega)
    exact_mod_cast this
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
  have h_step_53201 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : 0 ≤ auxDef_24 f := Finset.sum_nonneg fun _ _ => aux_sym_6339 _
  have hc : ((m + 2 : ℕ) : ℝ) ≤ (15 * (m + 1) * d : ℝ) ^ 1 := by push_cast; nlinarith
  have hX : (2 : ℝ) ≤ 15 * (m + 1) * d := by nlinarith
  have he : 7 * 10 ^ 15 * d + 2 * 1 + 2 ≤ 10 ^ 16 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 16 * d = e' at he ⊢
  refine transfer hX hH (log_le_lem_509 F) (by positivity) (pow_le_pow_left₀ (by positivity) hbase e) he
    (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith))) (hT.trans_eq (by ring)) ?_
  exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith [aux_sym_6339 t]) (one_le_pow₀ (by linarith)))

theorem aux_lem_7320 : numberFieldMvpolyFinrankDef_114 := by
  intro N d hN F _ _ hd G hG P hP0 i j hi
  obtain ⟨G', α, β, lam, hD, hS, aux_sym_2202⟩ := aux_lem_28138 N F hN G hG
  have hT := aux_decl_587 1 N d F hd G' α β lam hD
  simp only [Nat.cast_one, mul_one] at hT
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hH : 0 ≤ mvpolyCoeffSumDef G := Finset.sum_nonneg fun _ _ => aux_sym_6339 _
  have hL := log_le_lem_509 F
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_54204 : (15 : ℝ) * N ≤ 15 * N * d := le_mul_of_one_le_right (by positivity) (by exact_mod_cast aux_sym_1538)
  have he : 7 * 10 ^ 15 * d + 2 * 6 + 2 ≤ 10 ^ 16 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 16 * d = e' at he ⊢
  generalize (15 : ℝ) * N * d = X at hT h_step_54204 ⊢
  have hX : (2 : ℝ) ≤ X := by linarith
  have hc : ((100 * (N + 1) ^ 6 : ℕ) : ℝ) ≤ X ^ 6 := by
    have h2 : ((N : ℝ) + 1) ^ 6 ≤ (X / 10) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h_step_40211 : 0 ≤ X ^ 6 := by positivity
    rw [div_pow] at h2
    push_cast
    linarith
  rcases aux_sym_2202 P (fun h => hi (by simp [h])) hP0 i j hi with h | ⟨s, t, hst, h⟩
  · exact h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith) (by linarith)
      (by positivity))
  · exact transfer hX hH hL (by positivity) le_rfl he (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring)) (h.trans (mul_le_mul_of_nonneg_right hc (by linarith [aux_sym_6339 t])))

end aux_sym_5167.AuxNs4205
