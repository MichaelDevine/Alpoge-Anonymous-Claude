import Proofs.NumberField.NumberFieldMatrixFinrank3
import Proofs.NumberField.NumberFieldMatrixPrimeEq
import Proofs.NumberField.NumberFieldMatrixEnnreal3
import Proofs.NumberField.NumberFieldMatrixEnnrealEq
import Proofs.NumberField.NumberFieldMatrixEnnrealEq2
import Proofs.Prime.PrimeLogFinsupp2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs1336
open AuxStruct26 AuxStruct26.Sub aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116

variable (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem le_of_matrix_lem_63 (t : Matrix κ ι A.AuxStruct4) {X Y : (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub ι} (h : X ≤ Y) :
    A.B.op ℓ t X ≤ A.B.op ℓ t Y := by
  have e := A.B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

omit [Fintype ι] [Fintype μ] in
theorem aux_lem_13661 (s : Matrix μ κ A.AuxStruct4) (t : Matrix κ ι A.AuxStruct4) : aux_sym_137 (s * t) = aux_sym_137 s * aux_sym_137 t :=
  Matrix.map_mul (f := algebraMap A.AuxStruct4 A.F)

omit [Fintype ι] in
theorem matrix_eq_lem_306 [DecidableEq ι] : aux_sym_137 (1 : Matrix ι ι A.AuxStruct4) = 1 := by
  ext i j
  simp only [aux_sym_137, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [Fintype ι] in
theorem matrix_eq_lem_30 [DecidableEq ι] (c : A.AuxStruct4) :
    aux_sym_137 (c • (1 : Matrix ι ι A.AuxStruct4)) = (c : A.F) • (1 : Matrix ι ι A.F) := by
  ext i j
  simp only [aux_sym_137, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem eq_of_matrix_lem_939 (t : Matrix κ ι ℤ) : aux_sym_137 (aux_sym_9362 (𝓞 A.F) t) = aux_sym_9362 A.F t := by
  ext i j
  simp [aux_sym_137, aux_sym_9362]

theorem matrix_eq_lem_4 [DecidableEq ι] (X : (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub ι) : A.B.op ℓ (1 : Matrix ι ι A.AuxStruct4) X = X := by
  have e := A.B.matrix_fld_17 ℓ (1 : Matrix ι ι ℤ) X
  rwa [show aux_sym_9362 (𝓞 A.F) (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    AuxStruct26.Sub.aux_lem_78] at e

theorem eq_of_matrix_lem_638 [DecidableEq ι] {t t' : Matrix ι ι A.AuxStruct4} (h : t' * t = 1) (S : A.M.Sub ι) :
    A.B.aux_sym_2528 ℓ (S.map (aux_sym_137 t)) = A.B.op ℓ t (A.B.aux_sym_2528 ℓ S) := by
  refine le_antisymm ?_ (A.B.matrix_fld_13 ℓ t S)
  have h' : t * t' = 1 := mul_eq_one_comm.1 h
  calc A.B.aux_sym_2528 ℓ (S.map (aux_sym_137 t)) = A.B.op ℓ t (A.B.op ℓ t' (A.B.aux_sym_2528 ℓ (S.map (aux_sym_137 t)))) := by
        rw [← A.B.op_mul, h', matrix_eq_lem_4]
    _ ≤ A.B.op ℓ t (A.B.aux_sym_2528 ℓ ((S.map (aux_sym_137 t)).map (aux_sym_137 t'))) := le_of_matrix_lem_63 A ℓ t (A.B.matrix_fld_13 ℓ t' _)
    _ = A.B.op ℓ t (A.B.aux_sym_2528 ℓ S) := by
        rw [AuxStruct26.Sub.aux_eq_lem_195, ← aux_lem_13661, h, matrix_eq_lem_306, AuxStruct26.Sub.aux_lem_78]

theorem aux_lem_3505 (e : ℕ) : aux_sym_10033.auxDef_4167 (1 : A.AuxStruct4) 0 e = aux_sym_9362 (𝓞 A.F) (aux_sym_10033.auxDef_4167 (1 : ℤ) 0 e) := by
  ext i j
  simp only [aux_sym_10033.auxDef_4167, aux_sym_9362, Matrix.map_apply]
  split_ifs <;> simp

theorem matrix_eq_lem_32 (e : ℕ) : ∃ r : Matrix (Fin e) (Fin (e + 1)) ℤ, r * aux_sym_10033.auxDef_4167 (1 : ℤ) 0 e = 1 :=
  aux_sym_10033.matrix_eq_lem_318 isCoprime_one_left e

theorem aux_lem_7733 (e : ℕ) (Y : A.M.Sub (Fin e)) :
    A.B.aux_sym_2528 ℓ (Y.map (aux_sym_137 (aux_sym_10033.auxDef_4167 (1 : A.AuxStruct4) 0 e))) = (A.B.aux_sym_2528 ℓ Y).map (aux_sym_10033.auxDef_4167 (1 : ℤ) 0 e) := by
  obtain ⟨r, hr⟩ := matrix_eq_lem_32 e
  rw [aux_lem_3505, eq_of_matrix_lem_939]
  exact aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064.AuxNs1596.eq_of_matrix_lem_133 A ℓ hr Y

theorem aux_lem_6728 (hM : matrixDef_96) {s Q : A.AuxStruct4} (hc : IsCoprime s Q) (e : ℕ) :
    ∃ (u u' : Matrix (Fin (e + 1)) (Fin (e + 1)) A.AuxStruct4) (w w' : Matrix (Fin e) (Fin e) A.AuxStruct4),
      u' * u = 1 ∧ w' * w = 1 ∧ aux_sym_10033.auxDef_4167 Q (-s) e = u' * (aux_sym_10033.auxDef_4167 (1 : A.AuxStruct4) 0 e * w) := by
  obtain ⟨t, t', h⟩ := hM A.AuxStruct4 s Q hc
  refine ⟨t (e + 1), t' (e + 1), t e, t' e, (h (e + 1)).1, (h e).1, ?_⟩
  rw [← (h e).2.2, ← Matrix.mul_assoc, (h (e + 1)).1, Matrix.one_mul]

theorem aux_lem_2851 (hM : matrixDef_96) {s Q : A.AuxStruct4} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.aux_sym_2528 ℓ (S.map (aux_sym_137 (aux_sym_10033.auxDef_4167 Q (-s) e))) = A.B.op ℓ (aux_sym_10033.auxDef_4167 Q (-s) e) (A.B.aux_sym_2528 ℓ S) := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := aux_lem_6728 A hM hc e
  rw [hl, aux_lem_13661, aux_lem_13661, ← AuxStruct26.Sub.aux_eq_lem_195, ← AuxStruct26.Sub.aux_eq_lem_195,
    eq_of_matrix_lem_638 A ℓ (mul_eq_one_comm.1 hu), aux_lem_7733, eq_of_matrix_lem_638 A ℓ hw,
    ← A.B.matrix_fld_17, ← aux_lem_3505, ← A.B.op_mul, ← A.B.op_mul, Matrix.mul_assoc]

theorem aux_eq_lem_6219 (hM : matrixDef_96) (hL : MatrixStruct3 A.B) {q : Nat.Primes} {n : A.X q}
    (hn : A.B.aux_decl_355 q n) {s Q : A.AuxStruct4} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.aux_sym_7820 q (S.map (aux_sym_137 (aux_sym_10033.auxDef_4167 Q (-s) e))) n = A.B.aux_sym_7820 q S n := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := aux_lem_6728 A hM hc e
  obtain ⟨r, hr⟩ := matrix_eq_lem_32 e
  rw [hl, aux_lem_13661, aux_lem_13661, ← AuxStruct26.Sub.aux_eq_lem_195, ← AuxStruct26.Sub.aux_eq_lem_195,
    hL.fld_1968 q u' u _ n (mul_eq_one_comm.1 hu) hn, AuxNs4244.aux_sym_7820, aux_lem_7733,
    aux_sym_223.eq_of_matrix_lem_79 hr (A.B.fld_288 q _).1 n.pt.2, ← AuxNs4244.aux_sym_7820, hL.fld_1968 q w w' S n hw hn]


omit [Fintype ι] in
theorem matrix_lem_40 [DecidableEq ι] (c : ℤ) :
    aux_sym_9362 (𝓞 A.F) (c • (1 : Matrix ι ι ℤ)) = (c : A.AuxStruct4) • (1 : Matrix ι ι A.AuxStruct4) := by
  ext i j
  simp only [aux_sym_9362, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem eq_of_matrix_lem_201 {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.AuxStruct4} {r : Matrix (Fin e) (Fin (e + 1)) A.AuxStruct4} {Q : ℕ}
    (hQ : 0 < Q) (hr : r * l = (Q : A.AuxStruct4) ^ e • 1) (S : A.M.Sub (Fin e)) :
    (S.map (aux_sym_137 l)).map (aux_sym_137 r) = S := by
  have hu : IsUnit ((((Q : A.AuxStruct4) ^ e : A.AuxStruct4) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [AuxStruct26.Sub.aux_eq_lem_195, ← aux_lem_13661, hr, matrix_eq_lem_30, AuxStruct26.Sub.eq_of_matrix_lem_555 hu, AuxStruct26.Sub.aux_lem_78]

theorem aux_eq_lem_10012 {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.AuxStruct4} {r : Matrix (Fin e) (Fin (e + 1)) A.AuxStruct4}
    {Q : ℕ} (hQ : 0 < Q) (hr : r * l = (Q : A.AuxStruct4) ^ e • 1) (S : A.M.Sub (Fin e)) :
    S.map (aux_sym_137 l) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_137 r) (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  have hu : IsUnit ((((Q : A.AuxStruct4) ^ e : A.AuxStruct4) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [← AuxStruct26.Sub.eq_of_matrix_lem_378, AuxStruct26.Sub.aux_eq_lem_255, ← aux_lem_13661, hr, matrix_eq_lem_30,
    AuxStruct26.Sub.eq_of_matrix_lem_911 hu, AuxStruct26.Sub.aux_lem_27450, inf_bot_eq, AuxStruct26.Sub.eq_of_matrix_lem_14]

theorem ennreal_of_matrix_lem_2 (hM : matrixDef_96) {s : A.AuxStruct4} {Q : ℕ} (hQ : 0 < Q) (hc : IsCoprime s (Q : A.AuxStruct4)) {e : ℕ}
    {r : Matrix (Fin e) (Fin (e + 1)) A.AuxStruct4} (hr : r * aux_sym_10033.auxDef_4167 (Q : A.AuxStruct4) (-s) e = (Q : A.AuxStruct4) ^ e • 1)
    (S : A.M.Sub (Fin e)) :
    A.B.matrixEnnrealNnrealDef_3 ℓ r (S.map (aux_sym_137 (aux_sym_10033.auxDef_4167 (Q : A.AuxStruct4) (-s) e))) =
      ENNReal.ofReal (padicValInt ℓ ((Q : ℤ) ^ e) * aux_sym_3844.aux_sym_6360 S) := by
  have hq : ((Q : ℤ) ^ e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  have hk := AuxNs1585.ennreal_of_matrix_lem_3 A ℓ (1 : Matrix (Fin e) (Fin e) ℤ) S (aux_lem_10123 A ℓ 1 S).2.2.1
    (Nat.cast_nonneg (padicValInt ℓ ((Q : ℤ) ^ e)))
  rw [AuxStruct26.Sub.aux_lem_78, show aux_sym_9362 A.F (1 : Matrix (Fin e) (Fin e) ℤ) = 1 from
    Matrix.map_one _ Int.cast_zero Int.cast_one, AuxStruct26.Sub.aux_lem_78] at hk
  rw [AuxNs4244.matrixEnnrealNnrealDef_3, eq_of_matrix_lem_201 A hQ hr, aux_lem_2851 A ℓ hM hc, ← A.B.op_mul, hr,
    show ((Q : A.AuxStruct4) ^ e) = (((Q : ℤ) ^ e : ℤ) : A.AuxStruct4) by push_cast; rfl, ← matrix_lem_40, A.B.matrix_fld_17,
    A.B.aux_sym_3447 ℓ _ (A.B.fld_288 ℓ S).1.1 _ hq]
  exact hk

def primeFinsetDef_19 (Q : ℕ) : Finset Nat.Primes := (Finset.range (Q + 1)).subtype Nat.Prime

theorem log_sum_eq_lem_14 {Q : ℕ} (hQ : 0 < Q) (e : ℕ) :
    ∑ ℓ ∈ primeFinsetDef_19 Q, Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) = e * Real.log Q := by
  rw [← (log_lem ((Q : ℤ) ^ e)).unique (hasSum_sum_of_ne_finset_zero ?_)]
  · push_cast
    rw [abs_of_nonneg (by positivity), Real.log_pow]
  · intro ℓ hℓ
    have hlt : Q < (ℓ : ℕ) := by
      have h : ¬ (ℓ : ℕ) < Q + 1 := fun h => hℓ (Finset.mem_subtype.2 (Finset.mem_range.2 h))
      omega
    have hnd : ¬ ((ℓ : ℕ) : ℤ) ∣ (Q : ℤ) ^ e := by
      intro hd
      rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
      exact absurd (Nat.le_of_dvd hQ (ℓ.2.dvd_of_dvd_pow hd)) (by omega)
    rw [padicValInt.eq_zero_of_not_dvd hnd]
    simp

theorem aux_le_lem_238 {s : A.AuxStruct4} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) {e : ℕ} {x : A.AuxStruct4}
    (hx : x = 0 ∨ ∃ a < e, x = s ^ a * (Q : A.AuxStruct4) ^ (e - 1 - a)) : aux_sym_2211 x ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q := by
  have h_step_8187 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : max 1 (house (x : A.F)) ≤ (Q : ℝ) ^ (e - 1) := by
    refine max_le (one_le_pow₀ h_step_8187) ?_
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · simp [NumberField.house]
    · have e' : ((s ^ a * (Q : A.AuxStruct4) ^ (e - 1 - a) : A.AuxStruct4) : A.F) = ((Q ^ (e - 1 - a) : ℕ) : A.F) * (s : A.F) ^ a := by
        push_cast
        ring
      rw [e', house_nat_mul]
      calc ((Q ^ (e - 1 - a) : ℕ) : ℝ) * house ((s : A.F) ^ a) ≤ (Q : ℝ) ^ (e - 1 - a) * (Q : ℝ) ^ a := by
            push_cast
            exact mul_le_mul_of_nonneg_left ((house_pow _ a).le.trans
              (pow_le_pow_left₀ (house_nonneg _) hs a)) (by positivity)
        _ = (Q : ℝ) ^ (e - 1) := by rw [← pow_add]; congr 1; omega
  calc aux_sym_2211 x = Real.log (max 1 (house (x : A.F))) := rfl
    _ ≤ Real.log ((Q : ℝ) ^ (e - 1)) := Real.log_le_log (by positivity) key
    _ = ((e - 1 : ℕ) : ℝ) * Real.log Q := Real.log_pow _ _

theorem card_le_lem_320 (S : A.M.Sub ι) : aux_sym_3844.aux_sym_6360 S ≤ Fintype.card ι := by
  have h := aux_sym_3844.aux_sym_4351.monotone (le_top : S ≤ ⊤)
  rwa [aux_sym_3844.aux_eq_lem_930, A.aux_sym_127, mul_one] at h

end AuxNs1336

open AuxNs1336 in
theorem aux_lem_24905 : AuxNs1336 := by
  intro hM hD A q n s Q e S h_step_43446 hn hQ hc hs hS
  obtain ⟨r, hr, h_step_1308⟩ := hD A.AuxStruct4 s (Q : A.AuxStruct4) e
  have h_step_8187 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hc0 : (0 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_step_8187)
  obtain ⟨-, K⟩ := h_step_43446.2 r (S.map (aux_sym_137 (aux_sym_10033.auxDef_4167 (Q : A.AuxStruct4) (-s) e))) _ (primeFinsetDef_19 Q)
    (AuxStruct26.AuxNs457.map _ hS) hc0 fun k i => aux_le_lem_238 A hQ hs (h_step_1308 k i)
  have hsum : ∑ ℓ ∈ primeFinsetDef_19 Q, Real.log ℓ *
      (A.B.matrixEnnrealNnrealDef_3 ℓ r (S.map (aux_sym_137 (aux_sym_10033.auxDef_4167 (Q : A.AuxStruct4) (-s) e)))).toReal = e * Real.log Q * aux_sym_3844.aux_sym_6360 S := by
    have ht : ∀ ℓ : Nat.Primes, Real.log ℓ *
        (A.B.matrixEnnrealNnrealDef_3 ℓ r (S.map (aux_sym_137 (aux_sym_10033.auxDef_4167 (Q : A.AuxStruct4) (-s) e)))).toReal =
          Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) * aux_sym_3844.aux_sym_6360 S := fun ℓ => by
      rw [ennreal_of_matrix_lem_2 A ℓ hM hQ hc hr, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (aux_sym_3844.aux_le_lem_9167 _)),
        mul_assoc]
    rw [Finset.sum_congr rfl fun ℓ _ => ht ℓ, ← Finset.sum_mul, log_sum_eq_lem_14 hQ]
  rw [aux_eq_lem_10012 A hQ hr, eq_of_matrix_lem_201 A hQ hr, (aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116.aux_lem_17505 A).1, Fintype.card_fin, Fintype.card_fin, hsum,
    show e + 1 + e = 2 * e + 1 by omega] at K
  unfold auxDef_9464 numberFieldFinrankLogDef_81
  rw [aux_eq_lem_6219 A hM h_step_43446.1 hn hc]
  have hlg := card_le_lem_320 A S
  rw [Fintype.card_fin] at hlg
  have h_step_18960 := aux_sym_3844.aux_le_lem_9167 S
  have hσ : 0 ≤ numberFieldFinrankLogDef_17 A.F := by unfold numberFieldFinrankLogDef_17; positivity
  have aux_sym_5417 := Real.log_nonneg h_step_8187
  have hmid : aux_sym_3844.aux_sym_6360 S * Real.log Q ≤ e * Real.log Q * aux_sym_3844.aux_sym_6360 S - aux_sym_3844.aux_sym_6360 S * (((e - 1 : ℕ) : ℝ) * Real.log Q) := by
    rcases e with _ | e
    · have : aux_sym_3844.aux_sym_6360 S = 0 := le_antisymm (by simpa using hlg) h_step_18960
      simp [this]
    · rw [Nat.add_sub_cancel]
      push_cast
      linarith
  have hσ' : aux_sym_3844.aux_sym_6360 S * numberFieldFinrankLogDef_17 A.F ≤ e * numberFieldFinrankLogDef_17 A.F := mul_le_mul_of_nonneg_right hlg hσ
  push_cast at K ⊢
  nlinarith
end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
