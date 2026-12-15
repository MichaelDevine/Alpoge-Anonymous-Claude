import Proofs.MatrixLinear.CoreArithmeticNs2522ExpNormLe
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart11
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522SumEqCard
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs334MonoPart2

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights CombinatoricsGraphNs334

variable {g M : ℕ}

private noncomputable def IsDegLePred2 (k : ℤ) (v : Fin g → ℤ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (combinatoricsGraphDef_18 v) fun i => (v i + k).natAbs ^ 2)

private theorem deg_le_lem_72 (k : ℤ) (v : Fin g → ℤ) (i : Fin g) :
    (v i).natAbs ≤ (IsDegLePred2 k v).degree := by
  refine le_trans ?_ (Finsupp.le_degree (.inl s(i, i)) _)
  change _ ≤ (v i + v i).natAbs ^ 2
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

private theorem core_arithmetic_eq_lem_7554 (e : Bool) (b : MatrixLinearNs1568 (Fin g) M) {l v : Fin g → ℤ}
    (h : ∀ i, M * IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l i = v i) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) :
    (if e then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) *
      (ex (2 * (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ if e then (coreArithmeticDef_1602 M ξ).2 else 0)) * term (coreArithmeticDef_1602 M ξ).1 (IsConvexMeasureExistsPred2 b) l) =
      ex ((fun i => 2 * (l i : ℂ) + (IsConvexMeasureExistsPred2 b).1 i) ⬝ᵥ artinGaloisDef_132 (IsConvexMeasureExistsPred2 b).2) *
        sumDef_510 (IsDegLePred2 (if e then M else 0) v) ξ := by
  have h1 : ∀ k : ℤ, ∑ s, IsDegLePred2 k v s * ξ s =
      IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ matrixSumDef M (ξ ∘ .inl) *ᵥ IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l + ∑ i, (v i + k) ^ 2 * ξ (.inr i) := fun k => by
    rw [Fintype.sum_sum_type, sum_eq_lem_772 h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    change (((v i + k).natAbs ^ 2 : ℕ) : ℂ) * _ = _
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
    push_cast
    rfl
  have h2 : IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ (coreArithmeticDef_1602 M ξ).1 *ᵥ IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l =
      IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ matrixSumDef M (ξ ∘ .inl) *ᵥ IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l + ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) := by
    simp only [coreArithmeticDef_1602, add_mulVec, dotProduct_add, ← h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [mulVec_diagonal]
    ring
  rw [term, h2, sumDef_510, sumDef_510, h1]
  cases e with
  | false =>
    simp only [ex, Bool.false_eq_true, ite_false, dotProduct_zero, ← exp_add, Int.cast_zero, one_mul]
    congr 1
    simp only [add_zero]
    ring
  | true =>
    have h3 : ∑ i, (v i + M : ℂ) ^ 2 * ξ (.inr i) = ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) +
        2 * (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ (coreArithmeticDef_1602 M ξ).2) + ∑ s, coreArithmeticDef_618 g M s * ξ s := by
      simp only [Fintype.sum_sum_type, coreArithmeticDef_618, coreArithmeticDef_1602, dotProduct, ← h, Finset.mul_sum,
        Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero, zero_mul,
        Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib, Nat.cast_pow]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [ex, ite_true, ← exp_add, Int.cast_natCast, h3]
    congr 1
    ring

private theorem abs_eq_lem_1550 (e : Bool) (b : MatrixLinearNs1568 (Fin g) M) (t : PolynomialRingsStruct196 g) {c : ℂ} {A : ℕ}
    {p : (Fin g → ℤ) → ℤ} (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * matrixAbsDef_4 e x t = p v) :
    CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1} (A + 2 * g) fun ξ =>
      (if e then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) *
        (c * matrixDef_430 e (coreArithmeticDef_1602 M ξ).1 (if e then (coreArithmeticDef_1602 M ξ).2 else 0) (IsConvexMeasureExistsPred2 b) t) := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have core_arithmetic_eq_lem_15176 : ∀ l i, (M : ℂ) * IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [IsIdealCardAbsExistsPred, IsConvexMeasureExistsPred2, v]
    push_cast
    field_simp
  have h_abs_hyp_36 : ∀ ξ l, p (v l) * ex ((fun i => 2 * (l i : ℂ) + (IsConvexMeasureExistsPred2 b).1 i) ⬝ᵥ artinGaloisDef_132 (IsConvexMeasureExistsPred2 b).2) *
      sumDef_510 (IsDegLePred2 (if e then M else 0) (v l)) ξ =
      (if e then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) * (c * (matrixAbsDef_4 e (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l) t *
        (ex (2 * (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ if e then (coreArithmeticDef_1602 M ξ).2 else 0)) *
          term (coreArithmeticDef_1602 M ξ).1 (IsConvexMeasureExistsPred2 b) l))) := fun ξ l => by
    rw [mul_assoc, ← core_arithmetic_eq_lem_7554 e b (core_arithmetic_eq_lem_15176 l), ← hw _ _ (core_arithmetic_eq_lem_15176 l)]
    ring
  simp only [matrixDef_430, ← tsum_mul_left, ← h_abs_hyp_36]
  refine sum_eq_of_card_deg_lem (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((CombinatoricsGraphNs712.combinatorics_graph_eq_lem_22 (p (v l))).mul (.combinatorics_graph_eq_lem_1572 (combinatorics_graph_eq_lem_3796 b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (deg_le_lem_72 _ (v l)))
  · obtain ⟨s, hs, hl⟩ := card_le_lem_1106 b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ deg_le_lem_72 _ (v l) i⟩
  · simp only [h_abs_hyp_36]
    exact ((norm_eq_lem_302 hξ.2 e _ (IsConvexMeasureExistsPred2 b) t).of_norm.mul_left _).mul_left _

private theorem CoreArithmeticNs1942.abs_eq_lem_800 (hM : M ≠ 0) (s : CoreArithmeticNs1942 g M) (r : PolynomialRingsStruct48 g M)
    (t : PolynomialRingsStruct196 g) {c : ℂ} {A : ℕ} {p : (Fin g → ℤ) → ℤ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * matrixAbsDef_4 r.isRight x t = p v) :
    CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1} (A + 2 * g) fun ξ =>
      (if r.isRight then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) * (c * s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) r t) := by
  have h1 : IsOfFinOrder (s.phase r) := isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.combinatorics_graph_eq_lem_258 r⟩
  have h2 (b : MatrixLinearNs1568 (Fin g) M) : IsOfFinOrder (coreArithmeticDef_2526 b) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, abs_ne_zero_lem_282 b⟩
  cases r with
  | inl b =>
    refine (((abs_eq_lem_1550 false (s.left b) t hp hw).combinatorics_graph_eq_lem_8 (h2 (s.left b))).combinatorics_graph_eq_lem_8 h1).congr
      fun ξ hξ => ?_
    simp only [polynomial_rings_eq_lem_4394, Sum.map_inl, matrix_linear_eq_lem_1226 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl, Bool.false_eq_true,
      ite_false]
    ring
  | inr b =>
    refine (((abs_eq_lem_1550 true (s.right b) t hp hw).combinatorics_graph_eq_lem_8 (h2 (s.right b))).combinatorics_graph_eq_lem_8 h1).congr
      fun ξ hξ => ?_
    simp only [polynomial_rings_eq_lem_4394, Sum.map_inr, matrix_linear_eq_lem_2634 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr, ite_true]
    ring

theorem CoreArithmeticNs1942.abs_eq_lem_94 (hM : M ≠ 0) (s : CoreArithmeticNs1942 g M) (r : PolynomialRingsStruct48 g M) (e : Bool) :
    CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1} (2 * g) fun ξ =>
      (if r.isRight then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) * s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) r (.inl (.inl e)) := by
  have key := s.abs_eq_lem_800 hM r (.inl (.inl e)) (c := 1) (A := 0) (p := fun _ => if e = r.isRight then 1 else 0)
    (fun _ _ _ => by split_ifs <;> simp) fun _ _ _ => by simp [matrixAbsDef_4]
  simpa only [one_mul, zero_add] using key

private theorem CoreArithmeticNs1942.abs_eq_lem_1562 (hM : M ≠ 0) (s : CoreArithmeticNs1942 g M) (r : PolynomialRingsStruct48 g M)
    (t : PolynomialRingsStruct196 g) : CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1} (M ^ 2 + M + 2 + 2 * g) fun ξ =>
      (if r.isRight then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) * (M ^ 2 * s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) r t) := by
  rcases t with (e | j) | q
  · refine (s.abs_eq_lem_800 hM r _ (A := M ^ 2) (p := fun _ => if e = r.isRight then M ^ 2 else 0)
      (fun _ n _ => ?_) fun _ _ _ => by simp [matrixAbsDef_4]).mono (by omega)
    split_ifs
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.lt_pow_self (by omega)).le
    · exact Nat.zero_le _
  · refine (s.abs_eq_lem_800 hM r _ (A := M + 1) (p := fun v => if r.isRight then M * v j else 0)
      (fun v n h => ?_) fun v x h => ?_).mono (by omega)
    · split_ifs
      · rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
        exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le ((h j).trans (Nat.le_add_right _ _))
      · exact Nat.zero_le _
    · simp only [matrixAbsDef_4]
      split_ifs
      · rw [Int.cast_mul, ← h, Int.cast_natCast]
        ring
      · simp
  · refine (s.abs_eq_lem_800 hM r _ (A := 2) (p := fun v => v q.1.1 * v q.1.2) (fun v n h => ?_)
      fun v x h => ?_).mono (by omega)
    · rw [Int.natAbs_mul, sq]
      exact Nat.mul_le_mul ((h _).trans (Nat.le_add_right _ _)) ((h _).trans (Nat.le_add_right _ _))
    · simp only [matrixAbsDef_4, Int.cast_mul, ← h]
      ring

theorem CoreArithmeticNs1942.card_abs_eq_lem_20 (hM : M ≠ 0) (s : CoreArithmeticNs1942 g M) {ι : Type} [Fintype ι]
    [DecidableEq ι] (f : ι → PolynomialRingsStruct48 g M) (u : ι → PolynomialRingsStruct196 g) :
    CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1} (4 * (Fintype.card ι * (M ^ 2 + M + 2 + 2 * g +
      Fintype.card (Sym2 (Fin g) ⊕ Fin g)) + (Fintype.card ι).factorial + Fintype.card (Sym2 (Fin g) ⊕ Fin g))) fun ξ =>
      sumDef_510 (coreArithmeticDef_618 g M) ξ ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) *
        ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j => s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (f i) (u j)).det ^ 4) := by
  have diff_det_eq_of_matrix_lem_6 := CombinatoricsGraphNs868.det (F := fun ξ => of fun i j => (if (f i).isRight then sumDef_510 (coreArithmeticDef_618 g M) ξ
    else 1) * (M ^ 2 * s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (f i) (u j))) fun i j => s.abs_eq_lem_1562 hM (f i) (u j)
  refine (diff_det_eq_of_matrix_lem_6.pow 4).congr fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j => (M : ℂ) ^ 2 * s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end CoreArithmeticNs2522
