module
public import Proofs.NumberField.NumberFieldPlaceMvpoly28
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037
open MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18 sum_le_of_mvpoly_finset_lem_16 prod_le_of_mvpoly_finset_lem_3 aux_lem_10125 mvpoly_eq_lem_190
  aux_lem_28497)

private theorem aux_lem_30828 {τ : Type} {a b : ℕ} {P : MvPolynomial τ ℤ} (hP : aux_sym_270 2 a P)
    (hab : a ≤ b) : aux_sym_270 2 b P :=
  (aux_lem_28497 τ 2 a b P P le_rfl).1 hP hab

private theorem of_mvpoly_lem_326 {τ : Type} {b : ℕ} {P : MvPolynomial τ ℤ} (hP : aux_sym_270 2 b P) :
    aux_sym_270 2 b (-P) :=
  (aux_lem_28497 τ 2 b b P P le_rfl).2.1 hP

private theorem mvpoly_lem_308 {τ : Type} (b : ℕ) :
    aux_sym_270 2 b (0 : MvPolynomial τ ℤ) ∧ aux_sym_270 2 b (1 : MvPolynomial τ ℤ) :=
  ⟨⟨by simp, by simp [mvpolyCoeffSumDef_18]⟩, ⟨by simp, by rw [mvpoly_eq_lem_190]; exact Nat.one_le_two_pow⟩⟩

private theorem det_card_of_mvpoly_lem {τ n : Type} [Fintype n] [DecidableEq n] {b : ℕ}
    (M : Matrix n n (MvPolynomial τ ℤ)) (hM : ∀ i j, aux_sym_270 2 b (M i j)) :
    aux_sym_270 2 (Fintype.card n * b + Fintype.card n * Fintype.card n) M.det := by
  have h_step_12338 (π : Equiv.Perm n) :
      aux_sym_270 2 (Fintype.card n * b) (Equiv.Perm.sign π • ∏ i, M (π i) i) := by
    have hp : aux_sym_270 2 (Fintype.card n * b) (∏ i, M (π i) i) := by
      refine ⟨(totalDegree_finsetProd _ _).trans ?_, (prod_le_of_mvpoly_finset_lem_3 _ _).trans ?_⟩
      · have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => (hM (π i) i).1
        rwa [Finset.card_univ, smul_eq_mul] at h
      · rw [mul_comm, pow_mul]
        have h := Finset.prod_le_pow_card Finset.univ _ _ fun i _ => (hM (π i) i).2
        rwa [Finset.card_univ] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
    · simpa using hp
    · simpa using of_mvpoly_lem_326 hp
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun π _ => (h_step_12338 π).1.trans (Nat.le_add_right _ _)),
    (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_⟩
  calc ∑ π, mvpolyCoeffSumDef_18 (Equiv.Perm.sign π • ∏ i, M (π i) i)
      ≤ Fintype.card (Equiv.Perm n) * 2 ^ (Fintype.card n * b) := by
        have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun π _ => (h_step_12338 π).2
        rwa [Finset.card_univ, smul_eq_mul] at h
    _ ≤ 2 ^ (Fintype.card n * Fintype.card n) * 2 ^ (Fintype.card n * b) := by
        rw [Fintype.card_perm]
        gcongr
        calc (Fintype.card n).factorial ≤ Fintype.card n ^ Fintype.card n := Nat.factorial_le_pow _
          _ ≤ (2 ^ Fintype.card n) ^ Fintype.card n :=
            Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
          _ = _ := by rw [← pow_mul]
    _ = 2 ^ (Fintype.card n * b + Fintype.card n * Fintype.card n) := by rw [← pow_add, add_comm]

private theorem aux_le_lem_2412 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g * (3 * g * g + 1) + g * g ≤ G' g := by
  have aux_sym_8526 : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.1.2 b))
  calc g * (3 * g * g + 1) + g * g ≤ (g + 2) ^ (g + 2) := by
        rcases lt_or_ge g 2 with hg | hg
        · interval_cases g <;> norm_num
        · calc g * (3 * g * g + 1) + g * g ≤ (g + 2) ^ 4 := by
                ring_nf
                linarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
            _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[99] g := by
        rw [Function.iterate_succ_apply]
        exact Function.id_le_iterate_of_id_le aux_sym_8526 98 (G g)
    _ ≤ G' g := hG.2 g

private theorem det_aeval_eq_lem_2 {τ n F : Type} [Fintype n] [DecidableEq n] [Field F] (x : τ → F)
    (M : Matrix n n (MvPolynomial τ ℤ)) : aeval x M.det = (M.map (aeval x)).det := by
  simpa using AlgHom.map_det (aeval x) M

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

private def mvpolyMatrixDef_27 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) :
    Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ) :=
  Matrix.of fun i j => pderiv (.inr j) (ρ i)

private def mvpolyDetDef_6 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) ℤ
  | .inl t => if s = t then (mvpolyMatrixDef_27 ρ).det else 0
  | .inr j => ((mvpolyMatrixDef_27 ρ).updateCol j fun i => -pderiv (.inl s) (ρ i)).det

private theorem det_aeval_eq_of_mvpoly_lem_5 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F}
    {v : σ → σ ⊕ ν → F} (aux_sym_6589 : AuxNs332 ρ x v) (s : σ) (l : σ ⊕ ν) :
    aeval x (mvpolyMatrixDef_27 ρ).det * v s l = aeval x (mvpolyDetDef_6 ρ s l) := by
  obtain ⟨-, -, h_step_31574, hsum⟩ := aux_sym_6589
  cases l with
  | inl t => simp only [mvpolyDetDef_6, h_step_31574]; split_ifs <;> simp
  | inr j =>
    set J := (mvpolyMatrixDef_27 ρ).map (aeval x)
    have hw : J.mulVec (fun j => v s (.inr j)) = fun i => -aeval x (pderiv (.inl s) (ρ i)) := by
      funext i
      have h := hsum s i
      simp only [Fintype.sum_sum_type, h_step_31574, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at h
      simp only [J, Matrix.mulVec, dotProduct, Matrix.map_apply, mvpolyMatrixDef_27,
        Matrix.of_apply]
      simp_rw [mul_comm (aeval x _) (v s _)]
      linear_combination h
    have aux_sym_5060 : ((mvpolyMatrixDef_27 ρ).updateCol j fun i => -pderiv (.inl s) (ρ i)).map (aeval x) =
        J.updateCol j (J.mulVec fun j => v s (.inr j)) := by
      rw [hw]
      ext i k
      simp only [Matrix.map_apply, Matrix.updateCol_apply, J]
      split_ifs <;> simp
    rw [mvpolyDetDef_6, det_aeval_eq_lem_2, det_aeval_eq_lem_2, aux_sym_5060, ← Matrix.cramer_apply,
      Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl

private theorem matrix_det_of_mvpoly_lem_4 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F}
    {v : σ → σ ⊕ ν → F} (aux_sym_6589 : AuxNs332 ρ x v) (I : σ → σ ⊕ ν) (hx : ∀ t, x (I t) ≠ 0) :
    aeval x (Matrix.diagonal fun t => (mvpolyMatrixDef_27 ρ).det * X (I t)).det * matrixDetDef_2 x v I =
      aeval x (Matrix.of fun s t => mvpolyDetDef_6 ρ s (I t)).det := by
  rw [det_aeval_eq_lem_2, det_aeval_eq_lem_2, matrixDetDef_2, mul_comm, ← Matrix.det_mul,
    Matrix.diagonal_map (map_zero _)]
  congr 1
  ext s t
  simp only [Matrix.mul_diagonal, Matrix.map_apply, Matrix.of_apply, map_mul, aeval_X,
    ← det_aeval_eq_of_mvpoly_lem_5 aux_sym_6589]
  field_simp [hx t]

theorem aux_lem_30135 : AuxNs3416 := by
  intro G G' hG g σ ν F _ _ _ _ _ ρ x v hcard hρ aux_sym_6589
  have hsize := aux_le_lem_2412 hG g
  rw [Fintype.card_sum] at hcard
  have aux_sym_2511 (l : σ ⊕ ν) (i : ν) : aux_sym_270 2 (2 * g) (pderiv l (ρ i)) :=
    (aux_lem_28497 _ 2 g g (ρ i) (ρ i) le_rfl).2.2.2.2.1 l (hρ i)
  have aux_sym_6395 (M : Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ)) (hM : ∀ i j, aux_sym_270 2 (2 * g) (M i j)) :
      aux_sym_270 2 (3 * g * g) M.det :=
    aux_lem_30828 (det_card_of_mvpoly_lem M hM) (by nlinarith)
  have hD : aux_sym_270 2 (3 * g * g) (mvpolyMatrixDef_27 ρ).det := aux_sym_6395 _ fun i j => aux_sym_2511 _ _
  have hnum (s : σ) (l : σ ⊕ ν) : aux_sym_270 2 (3 * g * g) (mvpolyDetDef_6 ρ s l) := by
    cases l with
    | inl t => simp only [mvpolyDetDef_6]; split_ifs; exacts [hD, (mvpoly_lem_308 _).1]
    | inr j =>
      refine aux_sym_6395 _ fun i k => ?_
      rw [Matrix.updateCol_apply]
      split_ifs
      exacts [of_mvpoly_lem_326 (aux_sym_2511 _ i), aux_sym_2511 _ _]
  have hD0 : aeval x (mvpolyMatrixDef_27 ρ).det ≠ 0 := by
    rw [det_aeval_eq_lem_2]
    convert aux_sym_6589.2.1 using 2
    ext i j
    simp [mvpolyMatrixDef_27]
  have h_step_34892 (P : MvPolynomial (σ ⊕ ν) ℤ) (b : ℕ) (hP : aux_sym_270 2 b P)
      (hb : b ≤ g * (3 * g * g + 1) + g * g) : aux_sym_388 (G' g) P :=
    aux_lem_30828 hP (hb.trans hsize)
  have h_step_18168 : 3 * g * g ≤ g * (3 * g * g + 1) + g * g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ hg).trans (Nat.le_add_right _ _))
  refine ⟨fun v' hv' => ?_, fun s l => ?_, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD0 ((det_aeval_eq_of_mvpoly_lem_5 hv' s l).trans (det_aeval_eq_of_mvpoly_lem_5 aux_sym_6589 s l).symm)
  · exact ⟨_, _, h_step_34892 _ _ (hnum s l) h_step_18168, h_step_34892 _ _ hD h_step_18168, hD0, det_aeval_eq_of_mvpoly_lem_5 aux_sym_6589 s l⟩
  by_cases hx : ∀ t, x (I t) ≠ 0
  · refine ⟨_, _, h_step_34892 _ _ (det_card_of_mvpoly_lem _ fun s t => aux_lem_30828 (hnum s (I t)) (Nat.le_succ _)) ?_,
      h_step_34892 _ _ (det_card_of_mvpoly_lem (b := 3 * g * g + 1) _ fun s t => ?_) ?_, ?_,
      matrix_det_of_mvpoly_lem_4 aux_sym_6589 I hx⟩
    · nlinarith
    · rw [Matrix.diagonal_apply]
      split_ifs
      · exact (aux_lem_28497 _ 2 _ _ _ _ le_rfl).2.2.2.1 hD
          ⟨by simp, by rw [X, aux_lem_10125]; simp⟩
      · exact aux_lem_30828 (mvpoly_lem_308 _).1 (Nat.zero_le _)
    · nlinarith
    · rw [det_aeval_eq_lem_2, Matrix.diagonal_map (by simp), Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun t _ => by simpa using mul_ne_zero hD0 (hx t)
  · simp only [not_forall, not_not] at hx
    obtain ⟨t, ht⟩ := hx
    refine ⟨0, 1, (mvpoly_lem_308 _).1, (mvpoly_lem_308 _).2, by simp, ?_⟩
    rw [matrixDetDef_2, Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]]
    simp

end aux_sym_5167.V.aux_sym_7037
