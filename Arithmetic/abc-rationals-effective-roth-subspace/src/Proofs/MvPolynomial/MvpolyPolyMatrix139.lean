import Proofs.NumberField.NumberFieldMvpolyPoly112
import Proofs.Derivation.DerivationMvpolyAlgHom14

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs4048
open MvPolynomial AuxNs1882

private abbrev aevalDef_26 {d N : ℕ} (a : Fin d → ℚ) (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  {i // aeval a (ξ i) ≠ 0}

private abbrev auxDef_230 {d N : ℕ} (r : ℕ) (a : Fin d → ℚ)
    (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  Fin r ⊕ (Unit ⊕ aevalDef_26 a ξ)

section System
variable {Y b s r d N : ℕ} {a : Fin d → ℚ} (S : aux_sym_8528.AuxNs343 Y b s r a)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

private def shift (i : Fin r) : ℤ := if aux_sym_530 S i = 0 then 1 else 0

private def aux_sym_4232 (i : Fin r) : MvPolynomial (Fin s ⊕ auxDef_230 r a ξ) ℤ :=
  X (.inr (.inl i)) - C (shift S i)

private def mvpolySumDef_37 (i : Fin r) : MvPolynomial (Fin s ⊕ auxDef_230 r a ξ) ℤ :=
  (S.eqn i).sum fun k P => rename Sum.inl P * aux_sym_4232 S ξ i ^ k

private def mvpolySumDef_36 (l : Fin d) : MvPolynomial (Fin s ⊕ auxDef_230 r a ξ) ℤ :=
  ∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) + ∑ i, C (S.right l (.inr i)) * aux_sym_4232 S ξ i

private def aux_sym_2690 (c : ℕ) : auxDef_230 r a ξ → MvPolynomial (Fin s ⊕ auxDef_230 r a ξ) ℤ
  | .inl i => mvpolySumDef_37 S ξ i
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) - C 2
  | .inr (.inr k) => C (S.scale ^ c) * X (.inr (.inr (.inr k))) - aeval (mvpolySumDef_36 S ξ)
                       (AuxNs1882.aux_sym_5556 S.scale c (ξ k.1))

private def aux_sym_296 : Fin s ⊕ auxDef_230 r a ξ → ℚ
  | .inl j => S.aux_sym_313 j
  | .inr (.inl i) => aux_sym_530 S i + shift S i
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr k)) => aeval a (ξ k.1)

private def aux_decl_207 (w : Fin s → Fin r → ℚ) (j : Fin s) : Fin s ⊕ auxDef_230 r a ξ → ℚ
  | .inl l => if j = l then 1 else 0
  | .inr (.inl i) => w j i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr k)) => ∑ l, aeval a (pderiv l (ξ k.1)) * sumDef_202 S w j l

private def AuxNs336 (i : Fin r) : ℚ := (S.eqn i).sum fun k P =>
    aeval S.aux_sym_313 P * (k * aux_sym_530 S i ^ (k - 1))

private theorem aux_eq_lem_14296 (i : Fin r) :
    AuxNs336 S i = (S.eqn i).derivative.eval₂ (aeval S.aux_sym_313).toRingHom (aux_sym_530 S i) := by
  rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum, AuxNs336,
      Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_natCast]
  simp
  ring

private theorem sum_eq_lem_18 (l : Fin d) :
    ∑ m, (S.right l m : ℚ) * ∑ l', (S.left m l' : ℚ) * a l' = a l := by
  have h1 : ∀ l', ∑ m, (S.right l m : ℚ) * S.left m l' = if l = l' then 1 else 0 := by
    intro l'
    have h := congrFun (congrFun S.inv.2.1 l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h1]
  simp

private theorem aeval_eq_lem_46 (i : Fin r) : aeval (aux_sym_296 S ξ) (aux_sym_4232 S ξ i) = aux_sym_530 S i := by
  simp [aux_sym_4232, aux_sym_296]

private theorem aeval_eq_of_mvpoly_lem_58 (P : MvPolynomial (Fin s) ℤ) :
    aeval (aux_sym_296 S ξ) (rename Sum.inl P) = aeval S.aux_sym_313 P := by
  rw [aeval_rename]
  rfl

private theorem aeval_eq_lem_72 (l : Fin d) : aeval (aux_sym_296 S ξ) (mvpolySumDef_36 S ξ l) = S.scale * a l := by
  rw [← sum_eq_lem_18 S l, Fintype.sum_sum_type]
  simp only [mvpolySumDef_36, map_add, map_sum, map_mul, map_intCast, aeval_X, aeval_eq_lem_46,
    eq_intCast, aux_sym_296, aux_sym_8528.AuxNs343.aux_sym_313, aux_sym_530, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> ring

private theorem aeval_eq_zero_lem_14 (i : Fin r) : aeval (aux_sym_296 S ξ) (mvpolySumDef_37 S ξ i) = 0 := by
  have h := (S.poly_fld_5 i).2.2
  rw [Polynomial.eval₂_eq_sum] at h
  simp only [mvpolySumDef_37, Polynomial.sum_def, map_sum, map_mul, map_pow, aeval_eq_of_mvpoly_lem_58,
      aeval_eq_lem_46]
  exact h

private theorem mvpoly_aeval_lem_6 (v : Fin s ⊕ auxDef_230 r a ξ → ℚ) (i : Fin r) :
    mvpolyDef_88 (aux_sym_296 S ξ) v (mvpolySumDef_37 S ξ i) =
      (S.eqn i).sum (fun k P => (∑ l, aeval S.aux_sym_313 (pderiv l P) * v (.inl l)) * aux_sym_530 S
        i ^ k) + AuxNs336 S i * v (.inr (.inl i)) := by
  have hr : ∀ P : MvPolynomial (Fin s) ℤ,
      mvpolyDef_88 (aux_sym_296 S ξ) v (rename Sum.inl P) = ∑ l,
          aeval S.aux_sym_313 (pderiv l P) * v (.inl l) := by
    intro P
    have he : rename Sum.inl P = aeval (fun m =>
        (X (Sum.inl m) : MvPolynomial (Fin s ⊕ auxDef_230 r a ξ) ℤ)) P := by
      induction P using MvPolynomial.induction_on with
      | C z => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p m h => simp only [map_mul, rename_X, aeval_X, h]
    rw [he]
    have hp : (fun m => aux_sym_296 S ξ (Sum.inl m)) = S.aux_sym_313 := funext fun _ => rfl
    rw [mvpoly_aeval_eq_lem_110]
    simp only [aeval_X, aux_eq_lem_11061, hp]
  have hs : mvpolyDef_88 (aux_sym_296 S ξ) v (aux_sym_4232 S ξ i) = v (.inr (.inl i)) := by
    rw [aux_sym_4232, eq_of_mvpoly_lem_114, aux_eq_lem_11061, aux_eq_zero_lem_126, sub_zero]
  simp only [mvpolySumDef_37, AuxNs336, Polynomial.sum_def, sum_eq_of_mvpoly_finset_lem_7, aeval_eq_of_mvpoly_lem_243, aeval_eq_of_mvpoly_lem_5, hr, hs,
    map_pow, aeval_eq_of_mvpoly_lem_58, aeval_eq_lem_46, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  ring

private theorem sum_lem_69 (v : Fin s ⊕ auxDef_230 r a ξ → ℚ) (l : Fin d) :
    mvpolyDef_88 (aux_sym_296 S ξ) v (mvpolySumDef_36 S ξ l) =
      ∑ k, (S.scale : ℚ) * S.right l (.inl k) * v (.inl k) + ∑ i,
          (S.right l (.inr i) : ℚ) * v (.inr (.inl i)) := by
  simp only [mvpolySumDef_36, aux_sym_4232, eq_of_mvpoly_lem_246, sum_eq_of_mvpoly_finset_lem_7, of_mvpoly_lem_152, eq_of_mvpoly_lem_114, aux_eq_lem_11061,
    aux_eq_zero_lem_126, sub_zero]
  push_cast
  rfl

private theorem aeval_eq_zero_of_mvpoly_lem_2 {c : ℕ} (hξ : ∀ i, (ξ i).totalDegree ≤ c) (i : auxDef_230 r a ξ) :
    aeval (aux_sym_296 S ξ) (aux_sym_2690 S ξ c i) = 0 := by
  rcases i with i | _ | k
  · exact aeval_eq_zero_lem_14 S ξ i
  · simp [aux_sym_2690, aux_sym_296]
  · simp only [aux_sym_2690, map_sub, map_mul, aeval_C, aeval_X, aux_sym_2151, aeval_eq_lem_72, aux_sym_296]
    rw [show (fun l => (S.scale : ℚ) * a l) = fun l => algebraMap ℤ ℚ S.scale * a l from rfl,
      aeval_eq_lem_34 _ (hξ k.1)]
    simp

private theorem mvpoly_aeval_lem_13 (c : ℕ) (v : Fin s ⊕ auxDef_230 r a ξ → ℚ) (k : aevalDef_26 a ξ) :
    mvpolyDef_88 (aux_sym_296 S ξ) v (aux_sym_2690 S ξ c (.inr (.inr k))) =
      (S.scale : ℚ) ^ c * v (.inr (.inr (.inr k))) - ∑ l, aeval (fun m => (S.scale : ℚ) * a m)
        (pderiv l (AuxNs1882.aux_sym_5556 S.scale c (ξ k.1))) * mvpolyDef_88 (aux_sym_296 S ξ) v (mvpolySumDef_36 S
            ξ l) := by
  simp only [aux_sym_2690, eq_of_mvpoly_lem_114, of_mvpoly_lem_152, aux_eq_lem_11061, mvpoly_aeval_eq_lem_110, aeval_eq_lem_72]
  push_cast
  rfl

private theorem aux_eq_lem_15178 (w : Fin s → Fin r → ℚ) (hq : S.scale ≠ 0) (j : Fin s)
    (l : Fin d) :
    mvpolyDef_88 (aux_sym_296 S ξ) (aux_decl_207 S ξ w j) (mvpolySumDef_36 S ξ l) = S.scale * sumDef_202 S w j l := by
  rw [sum_lem_69]
  simp only [aux_decl_207, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    sumDef_202, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  field_simp

private theorem eq_zero_of_mvpoly_lem_45 {c : ℕ} (w : Fin s → Fin r → ℚ) (hS : AuxNs3913 S w)
    (hq : S.scale ≠ 0)
    (hξ : ∀ i, (ξ i).totalDegree ≤ c) (j : Fin s) (i : auxDef_230 r a ξ) :
    mvpolyDef_88 (aux_sym_296 S ξ) (aux_decl_207 S ξ w j) (aux_sym_2690 S ξ c i) = 0 := by
  rcases i with i | _ | k
  · rw [aux_sym_2690, mvpoly_aeval_lem_6, aux_eq_lem_14296]
    simp only [aux_decl_207, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [add_comm]
    exact (hS i).2 j
  · rw [aux_sym_2690, eq_of_mvpoly_lem_114, aux_eq_lem_11061, aux_eq_zero_lem_126]
    simp [aux_decl_207]
  · rw [mvpoly_aeval_lem_13]
    simp only [aux_eq_lem_15178 S ξ w hq]
    rw [mvpoly_aeval_lem_9 _ (hξ k.1)]
    simp [aux_decl_207]

private theorem mvpoly_aeval_eq_lem_16 (c : ℕ) (i j : auxDef_230 r a ξ) :
    aeval (aux_sym_296 S ξ) (pderiv (.inr j) (aux_sym_2690 S ξ c i)) =
      mvpolyDef_88 (aux_sym_296 S ξ) (fun l => if l = .inr j then 1 else 0) (aux_sym_2690 S ξ c i) :=
  (mvpoly_aeval_eq_lem_122 _ _ _).symm

private theorem aeval_ne_zero_lem_2 (c : ℕ) (w : Fin s → Fin r → ℚ) (hS : AuxNs3913 S w)
    (hq : S.scale ≠ 0) :
    aeval (aux_sym_296 S ξ) (aux_sym_9190.AuxNs896.aux_sym_343 (aux_sym_2690 S ξ c)) ≠ 0 := by
  rw [aux_sym_9190.AuxNs896.aux_sym_343, AlgHom.map_det]
  set M := (aeval (aux_sym_296 S ξ)).mapMatrix
      (Matrix.of fun i j => pderiv (.inr j) (aux_sym_2690 S ξ c i)) with h_step_20107
  have hM : ∀ i j, M i j = mvpolyDef_88 (aux_sym_296 S ξ) (fun l => if l = .inr j then 1 else 0)
      (aux_sym_2690 S ξ c i) := by
    intro i j
    rw [h_step_20107, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, mvpoly_aeval_eq_lem_16]
  have h12 : M.toBlocks₁₂ = 0 := by
    ext i j
    simp [Matrix.toBlocks₁₂, hM, aux_sym_2690, mvpoly_aeval_lem_6, Polynomial.sum_def]
  have h_step_11541 : M.toBlocks₁₁ = Matrix.diagonal (AuxNs336 S) := by
    ext i j
    simp [Matrix.toBlocks₁₁, hM, aux_sym_2690, mvpoly_aeval_lem_6, Polynomial.sum_def,
        Matrix.diagonal_apply]
  have h_step_44273 : M.toBlocks₂₂.toBlocks₁₂ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.of_apply, hM, aux_sym_2690, eq_of_mvpoly_lem_114,
      aux_eq_lem_11061, aux_eq_zero_lem_126]
    simp
  have h_step_5146 : M.toBlocks₂₂.toBlocks₁₁ = 1 := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply, hM, aux_sym_2690, eq_of_mvpoly_lem_114,
      aux_eq_lem_11061, aux_eq_zero_lem_126]
    simp
  have h_step_48845 : M.toBlocks₂₂.toBlocks₂₂ = Matrix.diagonal fun _ => (S.scale : ℚ) ^ c := by
    ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, hM, mvpoly_aeval_lem_13, sum_lem_69]
    simp [Matrix.diagonal_apply]
  rw [← Matrix.fromBlocks_toBlocks M, h12, Matrix.det_fromBlocks_zero₁₂, h_step_11541, Matrix.det_diagonal,
    ← Matrix.fromBlocks_toBlocks M.toBlocks₂₂, h_step_44273, Matrix.det_fromBlocks_zero₁₂, h_step_5146, h_step_48845,
    Matrix.det_one, Matrix.det_diagonal, one_mul]
  have hq' : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ hq')
  rw [aux_eq_lem_14296]
  exact (hS i).1

private theorem aux_le_lem_10350 (i : Fin r) : (shift S i).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

private theorem mvpoly_le_lem_250 (i : Fin r) : (aux_sym_4232 S ξ i).totalDegree ≤ 1 ∧
    aux_sym_4781.mvpolyCoeffSumDef_18 (aux_sym_4232 S ξ i) ≤ 2 := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (by rw [totalDegree_C]; omega)),
    (le_of_mvpoly_lem_46 _ _).trans ?_⟩
  rw [mvpoly_eq_lem_16, mvpoly_eq_lem_26]
  have := aux_le_lem_10350 S i
  omega

private theorem mvpoly_le_lem_313 (hY : 2 ≤ Y) (i : Fin r) :
    (mvpolySumDef_37 S ξ i).totalDegree ≤ 2 * b ∧ aux_sym_4781.mvpolyCoeffSumDef_18 (mvpolySumDef_37 S ξ i) ≤ Y ^ (3 * b) := by
  have aux_sym_2720 := (S.poly_fld_5 i).2.1
  have hk : ∀ k ∈ (S.eqn i).support, k ≤ b :=
      fun k hk => (Polynomial.le_natDegree_of_mem_supp k hk).trans aux_sym_2720.1
  have h_step_45126 := mvpoly_le_lem_250 S ξ i
  rw [mvpolySumDef_37, Polynomial.sum_def]
  constructor
  · refine mvpoly_sum_le_of_finset_lem_5 _ _ fun k hk' => (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_rename_le (Sum.inl : Fin s → Fin s ⊕ auxDef_230 r a ξ)
        ((S.eqn i).coeff k)).trans (aux_sym_2720.2 k).1
    have h2 := (totalDegree_pow (aux_sym_4232 S ξ i) k).trans (Nat.mul_le_mul_left k h_step_45126.1)
    have := hk k hk'
    omega
  · have hcard : (S.eqn i).support.card ≤ b + 1 :=
      (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans (by simp [aux_sym_2720.1])
    refine (card_sum_le_of_mvpoly_lem_3 _ _ (B := Y ^ b * Y ^ b) fun k hk' => ?_).trans ?_
    · refine (aux_sym_4781.le_of_mvpoly_lem_131 _ _).trans (Nat.mul_le_mul ?_ ?_)
      · rw [eq_of_mvpoly_lem_278 Sum.inl_injective]
        exact (aux_sym_2720.2 k).2
      · exact (aux_sym_4781.le_of_mvpoly_lem_84 _ _).trans ((Nat.pow_le_pow_left (h_step_45126.2.trans hY) k).trans
          (Nat.pow_le_pow_right (by omega) (hk k hk')))
    · have hb : b + 1 ≤ Y ^ b := Nat.succ_le_of_lt
          (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hY b))
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ (hcard.trans hb)
        _ = Y ^ (3 * b) := by ring

private theorem mvpoly_le_lem_315 (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) (l : Fin d) :
    (mvpolySumDef_36 S ξ l).totalDegree ≤ 1 ∧ aux_sym_4781.mvpolyCoeffSumDef_18 (mvpolySumDef_36 S ξ l) ≤ Y ^ (3 * b + 1) := by
  have hq := S.fld_286.2
  have hR := S.inv.2.2.2
  have h_step_5484 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  constructor
  · refine (totalDegree_add _ _).trans (max_le
      (mvpoly_sum_le_of_finset_lem_5 _ _ fun k _ => mvpoly_le_lem_182 _ _)
      (mvpoly_sum_le_of_finset_lem_5 _ _ fun i _ => (totalDegree_mul _ _).trans ?_))
    rw [totalDegree_C, zero_add]
    exact (mvpoly_le_lem_250 S ξ i).1
  · have h1 : aux_sym_4781.mvpolyCoeffSumDef_18 (∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) :
        MvPolynomial (Fin s ⊕ auxDef_230 r a ξ) ℤ) ≤ s * (2 * (Y ^ b * Y ^ b)) := by
      refine (card_sum_le_of_mvpoly_lem_3 _ _ (B := 2 * (Y ^ b * Y ^ b)) fun k _ => ?_).trans (by simp)
      rw [mvpoly_lem_81, Int.natAbs_mul]
      have := hR l (.inl k)
      nlinarith [Nat.mul_le_mul hq this]
    have h2 : aux_sym_4781.mvpolyCoeffSumDef_18 (∑ i, C (S.right l (.inr i)) * aux_sym_4232 S ξ i) ≤ r * (2 * (Y ^ b * Y ^
        b)) := by
      refine (card_sum_le_of_mvpoly_lem_3 _ _ (B := 2 * (Y ^ b * Y ^ b)) fun i _ => ?_).trans (by simp)
      refine (aux_sym_4781.le_of_mvpoly_lem_131 _ _).trans ?_
      rw [mvpoly_eq_lem_16]
      have h3 := (mvpoly_le_lem_250 S ξ i).2
      have h4 := hR l (.inr i)
      nlinarith [Nat.mul_le_mul h4 h3]
    refine (aux_sym_4781.le_of_mvpoly_lem_32 _ _).trans ?_
    have h_step_49554 : d ≤ Y ^ b := hb.trans (aux_sym_4781.aux_le_lem_5716 hY b)
    calc _ ≤ s * (2 * (Y ^ b * Y ^ b)) + r * (2 * (Y ^ b * Y ^ b)) := add_le_add h1 h2
      _ = d * (2 * (Y ^ b * Y ^ b)) := by rw [← hd]; ring
      _ ≤ Y ^ b * (Y * (Y ^ b * Y ^ b)) := Nat.mul_le_mul h_step_49554 (Nat.mul_le_mul_right _ hY)
      _ = Y ^ (3 * b + 1) := by ring

private theorem mvpoly_aeval_le_lem_11 (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ}
    (P : MvPolynomial (Fin d) ℤ)
    (hP : aux_sym_8528.aux_sym_270 2 c P) :
    (aeval (mvpolySumDef_36 S ξ) (AuxNs1882.aux_sym_5556 S.scale c P)).totalDegree ≤ c ∧
      aux_sym_4781.mvpolyCoeffSumDef_18 (aeval (mvpolySumDef_36 S ξ) (AuxNs1882.aux_sym_5556 S.scale c P)) ≤ Y ^ (c + b * c + (3
          * b + 1) * c) := by
  have hq := S.fld_286.2
  have h_step_5484 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hL : ∀ l, aux_sym_8528.aux_sym_270 (Y ^ (3 * b + 1)) 1 (mvpolySumDef_36 S ξ l) := fun l => by
    have := mvpoly_le_lem_315 S ξ hY hd hb l
    exact ⟨this.1, by rw [pow_one]; exact this.2⟩
  have hm : ∀ m ∈ P.support, (m.sum fun _ e => e) ≤ c := fun m hm => (le_totalDegree hm).trans hP.1
  simp only [AuxNs1882.aux_sym_5556, map_sum]
  constructor
  · exact mvpoly_sum_le_of_finset_lem_5 _ _ fun m hm' =>
        (aux_sym_8528.mvpoly_aeval_le_lem_19 _ hL m _).1.trans ((one_mul _).le.trans (hm m hm'))
  · refine (aux_sym_4781.sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
    calc _ ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Finset.sum_le_sum fun m hm' => by
            refine (aux_sym_8528.mvpoly_aeval_le_lem_19 _ hL m _).2.trans ?_
            rw [Int.natAbs_mul, Int.natAbs_pow, mul_assoc]
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
            · calc S.scale.natAbs ^ (c - m.sum fun _ e => e) ≤ (Y ^ b) ^ (c - m.sum fun _ e => e) :=
                    Nat.pow_le_pow_left hq _
                _ ≤ (Y ^ b) ^ c := Nat.pow_le_pow_right h_step_5484 (Nat.sub_le _ _)
                _ = Y ^ (b * c) := (pow_mul _ _ _).symm
            · rw [one_mul, ← pow_mul]
              exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (hm m hm'))
      _ = aux_sym_4781.mvpolyCoeffSumDef_18 P * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) := by rw [aux_sym_4781.mvpolyCoeffSumDef_18, Finset.sum_mul]
      _ ≤ Y ^ c * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Nat.mul_le_mul_right _ (hP.2.trans (Nat.pow_le_pow_left hY c))
      _ = Y ^ (c + b * c + (3 * b + 1) * c) := by ring

private theorem aux_lem_26623 (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ}
    (hξ : ∀ i, aux_sym_8528.aux_sym_270 2 c (ξ i))
    (i : auxDef_230 r a ξ) : aux_sym_8528.aux_sym_270 Y (4 * (c + 1) * (b + 1)) (aux_sym_2690 S ξ c i) := by
  have hT : ∀ {e : ℕ}, e ≤ 4 * (c + 1) * (b + 1) → Y ^ e ≤ Y ^ (4 * (c + 1) * (b + 1)) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases i with i | _ | k
  · have h := mvpoly_le_lem_313 S ξ hY i
    exact ⟨h.1.trans (by nlinarith), h.2.trans (hT (by nlinarith))⟩
  · refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by nlinarith))
      (by rw [totalDegree_C]; omega)), (le_of_mvpoly_lem_46 _ _).trans ?_⟩
    rw [mvpoly_eq_lem_16, mvpoly_eq_lem_26]
    refine le_trans ?_ (hT (e := 2) (by nlinarith))
    have : (2 : ℤ).natAbs = 2 := rfl
    rw [this]
    nlinarith
  · have h := mvpoly_aeval_le_lem_11 S ξ hY hd hb _ (hξ k.1)
    have hq := S.fld_286.2
    refine ⟨(totalDegree_sub _ _).trans (max_le ((mvpoly_le_lem_182 _ _).trans (by nlinarith))
      (h.1.trans (by nlinarith))), (le_of_mvpoly_lem_46 _ _).trans ?_⟩
    rw [mvpoly_lem_81, Int.natAbs_pow]
    set E := c + b * c + (3 * b + 1) * c
    have h1 : S.scale.natAbs ^ c ≤ Y ^ E := (Nat.pow_le_pow_left hq c).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by simp only [E]; nlinarith))
    calc _ ≤ Y ^ E + Y ^ E := add_le_add h1 h.2
      _ ≤ Y ^ (E + 1) := by rw [pow_succ]; nlinarith
      _ ≤ _ := hT (by simp only [E]; nlinarith)

private theorem aux_ne_zero_lem_1156 (hc : ∀ i, S.aux_sym_313 i ≠ 0) (l : Fin s ⊕ auxDef_230 r a ξ) :
    aux_sym_296 S ξ l ≠ 0 := by
  rcases l with j | i | _ | k
  · exact hc j
  · simp only [aux_sym_296, shift]
    split_ifs with h <;> simp [h]
  · simp [aux_sym_296]
  · exact k.2

private theorem mvpoly_aeval_le_lem_8 (hY : 2 ≤ Y) (hb : d ≤ b) {c : ℕ} (hξ : ∀ i, aux_sym_8528.aux_sym_270 2 c (ξ i))
    (l : Fin s ⊕ auxDef_230 r a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ aux_sym_4781.mvpolyCoeffSumDef_18 P ≤ Y ^ (c + 3 * b + 1) ∧
      aux_sym_296 S ξ l = aeval a P := by
  have hL := S.inv.2.2.1
  have hq := S.fld_286.2
  have h_step_49554 : d ≤ Y ^ b := hb.trans (aux_sym_4781.aux_le_lem_5716 hY b)
  have h_step_5484 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hmono : ∀ {e : ℕ}, e ≤ c + 3 * b + 1 → Y ^ e ≤ Y ^ (c + 3 * b + 1) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases l with j | i | _ | k
  · refine ⟨∑ l, C (S.left (.inl j) l) * X l,
      mvpoly_sum_le_of_finset_lem_5 _ _ fun l _ => (mvpoly_le_lem_182 _ _).trans (by omega), ?_, ?_⟩
    · refine (card_sum_le_of_mvpoly_lem_3 _ _ (B := Y ^ b)
          fun l _ => by rw [mvpoly_lem_81]; exact hL _ _).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      calc d * Y ^ b ≤ Y ^ b * Y ^ b := Nat.mul_le_mul_right _ h_step_49554
        _ = Y ^ (2 * b) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [aux_sym_296, aux_sym_8528.AuxNs343.aux_sym_313]
  · refine ⟨∑ l, C (S.scale * S.left (.inr i) l) * X l + C (shift S i), ?_, ?_, ?_⟩
    · exact (totalDegree_add _ _).trans (max_le (mvpoly_sum_le_of_finset_lem_5 _ _ fun l _ =>
        (mvpoly_le_lem_182 _ _).trans (by omega)) (by rw [totalDegree_C]; omega))
    · refine (aux_sym_4781.le_of_mvpoly_lem_32 _ _).trans ?_
      rw [mvpoly_eq_lem_16]
      have h1 : aux_sym_4781.mvpolyCoeffSumDef_18 (∑ l, C (S.scale * S.left (.inr i) l) * X l : MvPolynomial (Fin d) ℤ) ≤
          d * (Y ^ b * Y ^ b) := by
        refine (card_sum_le_of_mvpoly_lem_3 _ _ (B := Y ^ b * Y ^ b) fun l _ => ?_).trans (by simp)
        rw [mvpoly_lem_81, Int.natAbs_mul]
        exact Nat.mul_le_mul hq (hL _ _)
      have h2 := aux_le_lem_10350 S i
      have h3 : d * (Y ^ b * Y ^ b) ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ h_step_49554
      have h4 : 1 ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) + Y ^ b * (Y ^ b * Y ^ b) := by omega
        _ ≤ Y * (Y ^ b * (Y ^ b * Y ^ b)) := by nlinarith
        _ = Y ^ (3 * b + 1) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [aux_sym_296, aux_sym_530, Finset.mul_sum, mul_assoc]
  · refine ⟨C 2, by rw [totalDegree_C]; omega, ?_, by simp [aux_sym_296]⟩
    rw [mvpoly_eq_lem_16]
    calc (2 : ℤ).natAbs = 2 := rfl
      _ ≤ Y := hY
      _ = Y ^ 1 := (pow_one Y).symm
      _ ≤ _ := hmono (by omega)
  · exact ⟨ξ k.1, (hξ k.1).1.trans (by omega),
      (hξ k.1).2.trans ((Nat.pow_le_pow_left hY c).trans (hmono (by omega))), rfl⟩

end System

theorem aux_lem_25718 : mvpolyMatrixAevalDef_5 := by
  intro Y b c s r d N a S w ξ hY hd hb hS hξ hc
  have hq := S.fld_286.1
  have aux_sym_8921 : ∀ i, (ξ i).totalDegree ≤ c := fun i => (hξ i).1
  let e : auxDef_230 r a ξ ≃ Fin (Fintype.card (auxDef_230 r a ξ)) := Fintype.equivFin _
  let σ : Fin s ⊕ auxDef_230 r a ξ ≃ Fin s ⊕ Fin (Fintype.card (auxDef_230 r a ξ)) :=
      Equiv.sumCongr (Equiv.refl _) e
  have hσ : (aux_sym_296 S ξ ∘ σ.symm) ∘ σ = aux_sym_296 S ξ := funext fun u => by simp
  refine ⟨Fintype.card (auxDef_230 r a ξ), fun i => rename σ (aux_sym_2690 S ξ c (e.symm i)),
    aux_sym_296 S ξ ∘ σ.symm, Matrix.of fun j u => aux_decl_207 S ξ w j (σ.symm u), fun k =>
    σ (.inr (.inr (.inr k))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, ?_, fun i => ⟨?_, ?_⟩, ?_,
    fun l => aux_ne_zero_lem_1156 S ξ hc _,
    ⟨fun j u => by simp [σ, aux_decl_207], fun j i => ?_⟩, fun i => by simp [σ, aux_sym_296],
    fun k => ⟨by simp [σ, aux_sym_296], fun j => by simp [σ, aux_decl_207]⟩, fun l =>
        mvpoly_aeval_le_lem_8 S ξ hY hb hξ (σ.symm l)⟩
  · have := Fintype.card_subtype_le (fun i : Fin N => aeval a (ξ i) ≠ 0)
    simp only [auxDef_230, aevalDef_26, Fintype.card_sum, Fintype.card_unit,
        Fintype.card_fin] at this ⊢
    omega
  · have h := aux_lem_26623 S ξ hY hd hb hξ (e.symm i)
    exact ⟨(totalDegree_rename_le _ _).trans h.1, (eq_of_mvpoly_lem_278 σ.injective _).le.trans h.2⟩
  · rw [aeval_rename, hσ]
    exact aeval_eq_zero_of_mvpoly_lem_2 S ξ aux_sym_8921 (e.symm i)
  · have key : aeval (aux_sym_296 S ξ ∘ σ.symm)
        (aux_sym_9190.AuxNs896.aux_sym_343 fun i => rename σ (aux_sym_2690 S ξ c (e.symm i))) =
            aeval (aux_sym_296 S ξ) (aux_sym_9190.AuxNs896.aux_sym_343 (aux_sym_2690 S ξ c)) := by
      rw [aux_sym_9190.AuxNs896.aux_sym_343, aux_sym_9190.AuxNs896.aux_sym_343, AlgHom.map_det,
        AlgHom.map_det, ← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply]
      have : (Sum.inr j : Fin s ⊕ Fin (Fintype.card (auxDef_230 r a ξ))) = σ (.inr (e.symm j)) := by
        simp [σ]
      rw [this, pderiv_rename σ.injective, aeval_rename, hσ]
    rw [key]
    exact aeval_ne_zero_lem_2 S ξ c w hS hq
  · rw [← Equiv.sum_comp σ]
    simp only [pderiv_rename σ.injective, aeval_rename, hσ, Matrix.of_apply, Equiv.symm_apply_apply]
    exact eq_zero_of_mvpoly_lem_45 S ξ w hS hq aux_sym_8921 j (e.symm i)

end aux_sym_4781.aux_sym_9190.AuxNs4048
