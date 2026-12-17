import Proofs.NumberField.NumberFieldEnnrealNnreal3
import Proofs.NumberField.NumberFieldMatrixEnnrealEq
import Proofs.NumberField.NumberFieldMatrixEnnreal3
import Proofs.NumberField.NumberFieldMatrixEnnrealEq3
import Proofs.NumberField.NumberFieldMatrixEnnrealEq2
import Proofs.Matrix.MatrixFinsetEq5
import Proofs.Prime.PrimeLogFinsupp2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs4378
open aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116

theorem aux_le_lem_6318 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)

theorem aux_le_lem_1809 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (aux_sym_10033.matrixDef_155 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold aux_sym_10033.matrixDef_155
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := aux_le_lem_6318 hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

theorem aux_le_lem_751 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (aux_sym_10033.matrixDef_174 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold aux_sym_10033.matrixDef_174
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := aux_le_lem_6318 hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

variable (A : AuxStruct6) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem aux_sym_1172 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : aux_sym_9362 A.F (s * t) = aux_sym_9362 A.F s * aux_sym_9362 A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

omit [Fintype ι] [Fintype κ] in
theorem matrix_lem_40 [DecidableEq ι] (q : ℤ) : aux_sym_9362 A.F (q • (1 : Matrix ι ι ℤ)) = (q : A.F) • 1 := by
  ext i j
  simp only [aux_sym_9362, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem eq_of_matrix_lem_201 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (aux_sym_9362 A.F l)).map (aux_sym_9362 A.F t) = S := by
  rw [AuxStruct26.Sub.aux_eq_lem_195, ← aux_sym_1172, h, matrix_lem_40,
    AuxStruct26.Sub.eq_of_matrix_lem_555 (Int.cast_ne_zero.2 hq).isUnit, AuxStruct26.Sub.aux_lem_78]

theorem aux_eq_lem_10012 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (aux_sym_9362 A.F l) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← AuxStruct26.Sub.eq_of_matrix_lem_378, AuxStruct26.Sub.aux_eq_lem_255, ← aux_sym_1172, h, matrix_lem_40,
    AuxStruct26.Sub.eq_of_matrix_lem_911 (Int.cast_ne_zero.2 hq).isUnit, AuxStruct26.Sub.aux_lem_27450, inf_bot_eq, AuxStruct26.Sub.eq_of_matrix_lem_14]

theorem le_of_matrix_lem_183 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (aux_sym_9362 A.F l) ≤ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t - aux_sym_9362 A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [AuxStruct26.Sub.iff_of_matrix_lem_2, AuxStruct26.Sub.aux_eq_lem_255, ← AuxNs4526.eq_of_matrix_lem_694, ← aux_sym_1172, Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show aux_sym_9362 A.F (0 : Matrix ι ι ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
    AuxStruct26.Sub.matrix_eq_lem]
  exact le_top

theorem le_of_matrix_lem_96 [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.toAuxStruct53.AuxNs457 (S.map (aux_sym_9362 A.F l))) :
    padicValInt ℓ q * aux_sym_3844.aux_sym_6360 S ≤ (A.B.matrixEnnrealNnrealDef_2 ℓ t (S.map (aux_sym_9362 A.F l))).toReal := by
  have aux_sym_8036 : A.B.matrixEnnrealNnrealDef_2 ℓ t (S.map (aux_sym_9362 A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have aux_sym_8119 : (S.map (aux_sym_9362 A.F l)).map (aux_sym_9362 A.F s) = S := by
    simpa using eq_of_matrix_lem_201 A one_ne_zero (by rw [hs, one_smul]) S
  have e := aux_lem_15444 aux_lem_10123 A ℓ t (q • s) (S.map (aux_sym_9362 A.F l)) (le_of_matrix_lem_183 A h hs S)
  rw [e, aux_lem_23124 aux_lem_10123 A ℓ q s _ hq, aux_sym_8119] at aux_sym_8036 ⊢
  rw [ENNReal.toReal_add (fun h' => aux_sym_8036 (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (aux_sym_3844.aux_le_lem_9167 _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem log_le_of_matrix_lem [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0) (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.toAuxStruct53.AuxNs457 (S.map (aux_sym_9362 A.F l))) :
    aux_sym_3844.aux_sym_6360 S * Real.log |(q : ℝ)| ≤ A.B.aux_sym_358 t (S.map (aux_sym_9362 A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.matrixEnnrealNnrealDef_2 ℓ t (S.map (aux_sym_9362 A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((log_lem q).mul_left (aux_sym_3844.aux_sym_6360 S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (le_of_matrix_lem_96 A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith

theorem aux_le_lem_4132 (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith

theorem aux_le_lem_4379 (h_step_48409 : aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.AuxNs3938) {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1) (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)} (hS : A.B.toAuxStruct53.AuxNs457 S) :
    A.dg.deg (S.map (aux_sym_9362 A.F l)) ≤ A.dg.deg S - aux_sym_3844.aux_sym_6360 S * Real.log (c.natAbs : ℝ) + 2 * aux_sym_9945 (2 * e + 1) := by
  have hX : A.B.toAuxStruct53.AuxNs457 (S.map (aux_sym_9362 A.F l)) := AuxStruct26.AuxNs457.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := h_step_48409 A t (S.map (aux_sym_9362 A.F l)) (c.natAbs ^ (e - 1)) hX (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [aux_eq_lem_10012 A hq h, eq_of_matrix_lem_201 A hq h, (aux_lem_17505 A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := log_le_of_matrix_lem A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at T
  have hm := aux_le_lem_4132 e (L := aux_sym_3844.aux_sym_6360 S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [AuxStruct26.Sub.aux_eq_lem_13290 S ⊥, aux_sym_3844.aux_eq_zero_lem_1398]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith

end AuxNs4378

open AuxNs4378 in
theorem aux_lem_33113 : ∀ (_ : aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.AuxNs3938), auxDef_446 := by
  intro h_step_48409 A p e S hcop hS
  obtain ⟨s, hs⟩ := aux_sym_10033.matrix_eq_lem_318 hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := aux_le_lem_4379 A h_step_48409 hc hs (aux_sym_10033.aux_eq_lem_16648 _ _ e)
      (aux_le_lem_1809 le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := aux_le_lem_4379 A h_step_48409 hc hs (aux_sym_10033.aux_eq_lem_429 _ _ e)
      (aux_le_lem_751 (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
