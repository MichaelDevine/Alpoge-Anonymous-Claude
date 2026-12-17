import Proofs.Matrix.MatrixComplexDerivLe2
import Proofs.Convex.ConvexMatrixLinearMapEq
import Proofs.Matrix.MatrixComplexFinset3
import Proofs.Matrix.MatrixDetComplex18

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953 AuxNs2315

variable {g M : ℕ}

private noncomputable def finsuppDef_41 (k : ℤ) (v : Fin g → ℤ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (aux_sym_203 v) fun i => (v i + k).natAbs ^ 2)

private theorem aux_le_lem_9545 (k : ℤ) (v : Fin g → ℤ) (i : Fin g) :
    (v i).natAbs ≤ (finsuppDef_41 k v).degree := by
  refine le_trans ?_ (Finsupp.le_degree (.inl s(i, i)) _)
  change _ ≤ (v i + v i).natAbs ^ 2
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

private theorem complex_lem_120 (e : Bool) (b : aux_sym_6119 (Fin g) M) {l v : Fin g → ℤ}
    (h : ∀ i, M * aux_sym_4232 (aux_sym_283 b) l i = v i) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) :
    (if e then auxDef_10911 (finsuppDef_9 g M) ξ else 1) *
      (ex (2 * (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ if e then (complexDef_338 M ξ).2 else 0)) * term (complexDef_338 M ξ).1 (aux_sym_283 b) l) =
      ex ((fun i => 2 * (l i : ℂ) + (aux_sym_283 b).1 i) ⬝ᵥ aux_sym_822 (aux_sym_283 b).2) *
        auxDef_10911 (finsuppDef_41 (if e then M else 0) v) ξ := by
  have h1 : ∀ k : ℤ, ∑ s, finsuppDef_41 k v s * ξ s =
      aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ aux_decl_145 M (ξ ∘ .inl) *ᵥ aux_sym_4232 (aux_sym_283 b) l + ∑ i, (v i + k) ^ 2 * ξ (.inr i) := fun k => by
    rw [Fintype.sum_sum_type, sum_eq_of_complex_lem_27 h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    change (((v i + k).natAbs ^ 2 : ℕ) : ℂ) * _ = _
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
    push_cast
    rfl
  have h2 : aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ (complexDef_338 M ξ).1 *ᵥ aux_sym_4232 (aux_sym_283 b) l =
      aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ aux_decl_145 M (ξ ∘ .inl) *ᵥ aux_sym_4232 (aux_sym_283 b) l + ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) := by
    simp only [complexDef_338, add_mulVec, dotProduct_add, ← h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [mulVec_diagonal]
    ring
  rw [term, h2, auxDef_10911, auxDef_10911, h1]
  cases e with
  | false =>
    simp only [ex, Bool.false_eq_true, ite_false, dotProduct_zero, ← exp_add, Int.cast_zero, one_mul]
    congr 1
    simp only [add_zero]
    ring
  | true =>
    have h3 : ∑ i, (v i + M : ℂ) ^ 2 * ξ (.inr i) = ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) +
        2 * (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ (complexDef_338 M ξ).2) + ∑ s, finsuppDef_9 g M s * ξ s := by
      simp only [Fintype.sum_sum_type, finsuppDef_9, complexDef_338, dotProduct, ← h, Finset.mul_sum,
        Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero, zero_mul,
        Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib, Nat.cast_pow]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [ex, ite_true, ← exp_add, Int.cast_natCast, h3]
    congr 1
    ring

private theorem of_complex_lem_966 (e : Bool) (b : aux_sym_6119 (Fin g) M) (t : auxDef_6132 g) {c : ℂ} {A : ℕ}
    {p : (Fin g → ℤ) → ℤ} (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * aux_sym_5662 e x t = p v) :
    AuxNs5558 {ξ | aux_sym_4990 (complexDef_338 M ξ).1} (A + 2 * g) fun ξ =>
      (if e then auxDef_10911 (finsuppDef_9 g M) ξ else 1) *
        (c * matrixComplexSumDef_10 e (complexDef_338 M ξ).1 (if e then (complexDef_338 M ξ).2 else 0) (aux_sym_283 b) t) := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have aux_sym_6589 : ∀ l i, (M : ℂ) * aux_sym_4232 (aux_sym_283 b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [aux_sym_4232, aux_sym_283, v]
    push_cast
    field_simp
  have h_step_12338 : ∀ ξ l, p (v l) * ex ((fun i => 2 * (l i : ℂ) + (aux_sym_283 b).1 i) ⬝ᵥ aux_sym_822 (aux_sym_283 b).2) *
      auxDef_10911 (finsuppDef_41 (if e then M else 0) (v l)) ξ =
      (if e then auxDef_10911 (finsuppDef_9 g M) ξ else 1) * (c * (aux_sym_5662 e (aux_sym_4232 (aux_sym_283 b) l) t *
        (ex (2 * (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ if e then (complexDef_338 M ξ).2 else 0)) *
          term (complexDef_338 M ξ).1 (aux_sym_283 b) l))) := fun ξ l => by
    rw [mul_assoc, ← complex_lem_120 e b (aux_sym_6589 l), ← hw _ _ (aux_sym_6589 l)]
    ring
  simp only [matrixComplexSumDef_10, ← tsum_mul_left, ← h_step_12338]
  refine sum_of_complex_finset_lem (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((AuxNs4501.aux_lem_279 (p (v l))).mul (.aux_lem_8850 (aux_lem_20321 b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (aux_le_lem_9545 _ (v l)))
  · obtain ⟨s, hs, hl⟩ := finset_card_le_lem_83 b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ aux_le_lem_9545 _ (v l) i⟩
  · simp only [h_step_12338]
    exact ((norm_of_complex_lem_15 hξ.2 e _ (aux_sym_283 b) t).of_norm.mul_left _).mul_left _

private theorem AuxNs3304.of_complex_lem_465 (hM : M ≠ 0) (s : AuxNs3304 g M) (r : auxDef_1138 g M)
    (t : auxDef_6132 g) {c : ℂ} {A : ℕ} {p : (Fin g → ℤ) → ℤ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * aux_sym_5662 r.isRight x t = p v) :
    AuxNs5558 {ξ | aux_sym_4990 (complexDef_338 M ξ).1} (A + 2 * g) fun ξ =>
      (if r.isRight then auxDef_10911 (finsuppDef_9 g M) ξ else 1) * (c * s.aux_sym_6674 (complexDef_338 M ξ) r t) := by
  have h1 : IsOfFinOrder (s.phase r) := isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.aux_sym_757 r⟩
  have h2 (b : aux_sym_6119 (Fin g) M) : IsOfFinOrder (complexDef_561 b) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, aux_eq_lem_14490 b⟩
  cases r with
  | inl b =>
    refine (((of_complex_lem_966 false (s.left b) t hp hw).aux_lem_195 (h2 (s.left b))).aux_lem_195 h1).congr
      fun ξ hξ => ?_
    simp only [aux_sym_6674, Sum.map_inl, aux_eq_lem_1515 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl, Bool.false_eq_true,
      ite_false]
    ring
  | inr b =>
    refine (((of_complex_lem_966 true (s.right b) t hp hw).aux_lem_195 (h2 (s.right b))).aux_lem_195 h1).congr
      fun ξ hξ => ?_
    simp only [aux_sym_6674, Sum.map_inr, aux_eq_lem_3299 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr, ite_true]
    ring

theorem AuxNs3304.aux_lem_1776 (hM : M ≠ 0) (s : AuxNs3304 g M) (r : auxDef_1138 g M) (e : Bool) :
    AuxNs5558 {ξ | aux_sym_4990 (complexDef_338 M ξ).1} (2 * g) fun ξ =>
      (if r.isRight then auxDef_10911 (finsuppDef_9 g M) ξ else 1) * s.aux_sym_6674 (complexDef_338 M ξ) r (.inl (.inl e)) := by
  have key := s.of_complex_lem_465 hM r (.inl (.inl e)) (c := 1) (A := 0) (p := fun _ => if e = r.isRight then 1 else 0)
    (fun _ _ _ => by split_ifs <;> simp) fun _ _ _ => by simp [aux_sym_5662]
  simpa only [one_mul, zero_add] using key

private theorem AuxNs3304.aux_lem_33408 (hM : M ≠ 0) (s : AuxNs3304 g M) (r : auxDef_1138 g M)
    (t : auxDef_6132 g) : AuxNs5558 {ξ | aux_sym_4990 (complexDef_338 M ξ).1} (M ^ 2 + M + 2 + 2 * g) fun ξ =>
      (if r.isRight then auxDef_10911 (finsuppDef_9 g M) ξ else 1) * (M ^ 2 * s.aux_sym_6674 (complexDef_338 M ξ) r t) := by
  rcases t with (e | j) | q
  · refine (s.of_complex_lem_465 hM r _ (A := M ^ 2) (p := fun _ => if e = r.isRight then M ^ 2 else 0)
      (fun _ n _ => ?_) fun _ _ _ => by simp [aux_sym_5662]).mono (by omega)
    split_ifs
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.lt_pow_self (by omega)).le
    · exact Nat.zero_le _
  · refine (s.of_complex_lem_465 hM r _ (A := M + 1) (p := fun v => if r.isRight then M * v j else 0)
      (fun v n h => ?_) fun v x h => ?_).mono (by omega)
    · split_ifs
      · rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
        exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le ((h j).trans (Nat.le_add_right _ _))
      · exact Nat.zero_le _
    · simp only [aux_sym_5662]
      split_ifs
      · rw [Int.cast_mul, ← h, Int.cast_natCast]
        ring
      · simp
  · refine (s.of_complex_lem_465 hM r _ (A := 2) (p := fun v => v q.1.1 * v q.1.2) (fun v n h => ?_)
      fun v x h => ?_).mono (by omega)
    · rw [Int.natAbs_mul, sq]
      exact Nat.mul_le_mul ((h _).trans (Nat.le_add_right _ _)) ((h _).trans (Nat.le_add_right _ _))
    · simp only [aux_sym_5662, Int.cast_mul, ← h]
      ring

theorem AuxNs3304.det_finset_lem (hM : M ≠ 0) (s : AuxNs3304 g M) {ι : Type} [Fintype ι]
    [DecidableEq ι] (f : ι → auxDef_1138 g M) (u : ι → auxDef_6132 g) :
    AuxNs5558 {ξ | aux_sym_4990 (complexDef_338 M ξ).1} (4 * (Fintype.card ι * (M ^ 2 + M + 2 + 2 * g +
      Fintype.card (Sym2 (Fin g) ⊕ Fin g)) + (Fintype.card ι).factorial + Fintype.card (Sym2 (Fin g) ⊕ Fin g))) fun ξ =>
      auxDef_10911 (finsuppDef_9 g M) ξ ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) *
        ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j => s.aux_sym_6674 (complexDef_338 M ξ) (f i) (u j)).det ^ 4) := by
  have aux_sym_6395 := AuxNs5558.det (F := fun ξ => of fun i j => (if (f i).isRight then auxDef_10911 (finsuppDef_9 g M) ξ
    else 1) * (M ^ 2 * s.aux_sym_6674 (complexDef_338 M ξ) (f i) (u j))) fun i j => s.aux_lem_33408 hM (f i) (u j)
  refine (aux_sym_6395.pow 4).congr fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.aux_sym_6674 (complexDef_338 M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.aux_sym_6674 (complexDef_338 M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j => (M : ℂ) ^ 2 * s.aux_sym_6674 (complexDef_338 M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end AuxNs4304
