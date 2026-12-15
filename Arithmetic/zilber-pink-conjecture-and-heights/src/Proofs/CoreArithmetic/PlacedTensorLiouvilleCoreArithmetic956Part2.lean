module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2748
public import Proofs.TensorLiouville.PlacedTensorLiouvilleExtPart2

@[expose] public section

open Finset

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552.WittSubspaceNs1056
variable {g k : ℕ} {Q : Type}

def coreArithmeticDef_956 (i : Fin 2) (a n : Fin g) : ConvexMeasureIncNs g := fun t => if t = i then a else n

theorem core_arithmetic_eq_lem_21414 (i : Fin 2) (a n : Fin g) (b : Bool) :
    coreArithmeticDef_1676 (coreArithmeticDef_956 i a n) (i, b) = (i, if b then a.succ else a.castSucc, n) := by
  have : i.rev ≠ i := by fin_cases i <;> decide
  simp [coreArithmeticDef_1676, coreArithmeticDef_956, this]

theorem core_arithmetic_exists_lem_124 (v : ConvexMeasureIndexNs2 g) : ∃ s l, coreArithmeticDef_1676 s l = v := by
  obtain ⟨i, p, n⟩ := v
  induction p using Fin.lastCases with
  | last =>
    obtain _ | g := g
    · exact n.elim0
    exact ⟨coreArithmeticDef_956 i (Fin.last g) n, (i, true), by simp [core_arithmetic_eq_lem_21414]⟩
  | cast a => exact ⟨coreArithmeticDef_956 i a n, (i, false), by simp [core_arithmetic_eq_lem_21414]⟩

theorem core_arithmetic_iff_lem_302 (e : ConvexMeasureIndexNs2 g → Q) :
    (∀ s i, e (coreArithmeticDef_1676 s (i, true)) = e (coreArithmeticDef_1676 s (i, false))) ↔
      ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  refine ⟨fun h i a n => ?_, fun h s i => (h i _ _).trans (h i _ _).symm⟩
  induction a using Fin.induction with
  | zero => rfl
  | succ b ih =>
    exact (by simpa [core_arithmetic_eq_lem_21414] using h (coreArithmeticDef_956 i b n) i :
      e (i, b.succ, n) = e (i, b.castSucc, n)).trans ih

variable [Fintype Q] [DecidableEq Q]

theorem prod_eq_lem_362 : sum_prod_eq_of_mvpoly_poly_lem (fun _ : ConvexMeasureIncNs g => coreArithmeticDef_1280 Q) = polynomial_rings_exists_of_prime_lem g Q := by
  funext x
  have key : ∀ e : ConvexMeasureIndexNs2 g → Q, ((∀ p, e (coreArithmeticDef_58 p) = x p) ∧
      ∀ s i, e (coreArithmeticDef_1676 s (i, true)) = e (coreArithmeticDef_1676 s (i, false))) ↔
      e = (fun v => x (v.1, false, v.2.2)) ∧ ∀ i j, x (i, true, j) = x (i, false, j) := by
    intro e
    rw [core_arithmetic_iff_lem_302]
    constructor
    · rintro ⟨hp, ha⟩
      have h0 : ∀ i n, e (i, 0, n) = x (i, false, n) := fun i n => hp (i, false, n)
      refine ⟨funext fun ⟨i, a, n⟩ => (ha i a n).trans (h0 i n), fun i j => ?_⟩
      rw [← hp (i, true, j), ← h0]
      exact ha i _ j
    · rintro ⟨rfl, hx⟩
      refine ⟨fun ⟨i, b, n⟩ => ?_, fun _ _ _ => rfl⟩
      cases b
      · rfl
      · exact (hx i n).symm
  simp only [sum_prod_eq_of_mvpoly_poly_lem, coreArithmeticDef_1280, Fintype.prod_boole, ← ite_and]
  rw [Finset.sum_congr rfl fun e _ => if_congr (key e) rfl rfl]
  simp [ite_and, polynomial_rings_exists_of_prime_lem]

theorem core_arithmetic_eq_of_sum_lem_38 {ι : Type} [Fintype ι] [DecidableEq ι] (B : ConvexMeasureIncNs g → ι → (CoreArithmeticNs2748 → Q) → ℚ) :
    sum_prod_eq_of_mvpoly_poly_lem (fun s => ∑ i, B s i) = ∑ i : ConvexMeasureIncNs g → ι, sum_prod_eq_of_mvpoly_poly_lem fun s => B s (i s) := by
  funext x
  simp only [sum_prod_eq_of_mvpoly_poly_lem, Finset.sum_apply, Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem core_arithmetic_eq_zero_lem_912 {B : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ} {s : ConvexMeasureIncNs g} (h : B s = 0) : sum_prod_eq_of_mvpoly_poly_lem B = 0 := by
  funext x
  refine Finset.sum_eq_zero fun e _ => ite_eq_right_iff.2 fun _ => ?_
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [h])

theorem core_arithmetic_eq_lem_1710 (c : ConvexMeasureIncNs g → Prop) [DecidablePred c] (B : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ) :
    sum_prod_eq_of_mvpoly_poly_lem (fun s => if c s then B s else 0) = if ∀ s, c s then sum_prod_eq_of_mvpoly_poly_lem B else 0 := by
  split_ifs with h
  · exact congrArg sum_prod_eq_of_mvpoly_poly_lem (funext fun s => if_pos (h s))
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact core_arithmetic_eq_zero_lem_912 (s := s) (if_neg hs)

theorem abs_sum_prod_le_lem_8 (B : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ) (x) :
    |(sum_prod_eq_of_mvpoly_poly_lem B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| := by
  let φ : (ConvexMeasureIndexNs2 g → Q) → ConvexMeasureIncNs g → CoreArithmeticNs2748 → Q := fun e s l => e (coreArithmeticDef_1676 s l)
  have hφ : Function.Injective φ := fun e e' h => funext fun v => by
    obtain ⟨s, l, rfl⟩ := core_arithmetic_exists_lem_124 v
    exact congrFun (congrFun h s) l
  have h1 : |(sum_prod_eq_of_mvpoly_poly_lem B x : ℝ)| ≤ ∑ e : ConvexMeasureIndexNs2 g → Q, ∏ s, |(B s (φ e s) : ℝ)| := by
    simp only [sum_prod_eq_of_mvpoly_poly_lem, Rat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    split_ifs
    · exact le_of_eq (by rw [Rat.cast_prod, abs_prod])
    · rw [Rat.cast_zero, abs_zero]
      exact Finset.prod_nonneg fun _ _ => abs_nonneg _
  have h2 := Finset.sum_image (f := fun w : ConvexMeasureIncNs g → CoreArithmeticNs2748 → Q => ∏ s, |(B s (w s) : ℝ)|)
    (s := Finset.univ) fun e _ e' _ h => hφ h
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w : ConvexMeasureIncNs g → CoreArithmeticNs2748 → Q =>
    ∏ s, |(B s (w s) : ℝ)|) (Finset.subset_univ (Finset.univ.image φ))
    fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
  rw [Fintype.prod_sum]
  exact h1.trans (h2.symm.trans_le h3)

theorem core_arithmetic_eq_lem_17126 (B : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ) :
    CoreArithmeticNs1646 (push coreArithmeticDef_58 (sum_prod_eq_of_mvpoly_poly_lem B)) (sum_eq_lem_390 fun s => push (coreArithmeticDef_1676 s) (B s)) := by
  refine ⟨fun v a b => ∑ q : Q, if b = (fun _ _ => q) ∧ ∀ p, coreArithmeticDef_58 p = v → a p = q then 1 else 0,
    fun x => ?_⟩
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_and]
  rw [core_arithmetic_eq_of_sum_lem_74]
  simp only [Finset.sum_apply, prod_eq_lem_392, push, sum_eq_lem_390, sum_prod_eq_of_mvpoly_poly_lem]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => by subst hp; exact (h p).symm, fun h p => (h _ p rfl).symm⟩
    rfl rfl

theorem sum_le_lem_1516 {P : Type} (F : LogPlacedTensorCost P) (B : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ) (Φ : ConvexMeasureIndexNs2 g → P) :
    F.val (core_arithmetic_eq_lem_4396 (sum_prod_eq_of_mvpoly_poly_lem B) (Φ ∘ coreArithmeticDef_58)) ≤ ∑ s, F.val (core_arithmetic_eq_lem_4396 (B s) (Φ ∘ coreArithmeticDef_1676 s)) := by
  by_cases hB : ∀ s, B s ≠ 0
  · rw [← F.push' coreArithmeticDef_58 (sum_prod_eq_of_mvpoly_poly_lem B) Φ]
    refine (F.tensor_liouville_le_lem_2 (core_arithmetic_eq_lem_17126 B).tensor_liouville_le_lem_2 Φ).trans_eq ?_
    rw [F.sum_eq_lem_390 _ (fun s => core_arithmetic_ne_zero_lem_100 (hB s) _) Φ]
    exact Finset.sum_congr rfl fun s _ => F.push' _ _ _
  · obtain ⟨s, hs⟩ := not_forall_not.1 hB
    rw [core_arithmetic_eq_zero_lem_912 hs, F.zero]
    exact Finset.sum_nonneg fun _ _ => F.tensor_liouville_le_lem_6 _

omit [Fintype Q] in
theorem core_arithmetic_eq_lem_7334 (n : ℕ) (x : TensorLiouvilleTellNs g → Fin n → Q) :
    tensorPower n (polynomial_rings_exists_of_prime_lem g Q) x = if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0 := by
  simp only [tensorPower, polynomial_rings_exists_of_prime_lem, Fintype.prod_boole]
  congr 1

omit [Fintype Q] in
theorem core_arithmetic_eq_lem_11200 [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ _ : TensorLiouvilleTellNs (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : TensorLiouvilleTellNs a → Fin n → Q,
      tensorPower n (polynomial_rings_exists_of_prime_lem a Q) x = tensorPower j (polynomial_rings_exists_of_prime_lem (a * h) (Fin k → Q)) fun e => r e (x (matrix_linear_exists_lem_612 e)) := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := Fin h × Fin j × Fin k)
    (by simp only [Fintype.card_prod, Fintype.card_fin]
        linarith [show h * k * j = h * (j * k) by ring])
  refine ⟨fun e u j' k' =>
    Function.extend ι u (fun _ => Classical.arbitrary Q) (e.2.2.modNat, j', k'),
    fun x => ?_⟩
  rw [core_arithmetic_eq_lem_7334, core_arithmetic_eq_lem_7334]
  refine if_congr ⟨fun hx j' d L => funext fun k' => ?_, fun hx i d l => ?_⟩ rfl rfl
  · simp only [matrix_linear_exists_lem_612]
    rw [show x (d, true, L.divNat) = x (d, false, L.divNat) from funext fun i => hx i d _]
  · have H := congrFun (hx (ι i).2.1 d (finProdFinEquiv (l, (ι i).1))) (ι i).2.2
    have e := finProdFinEquiv.symm_apply_apply (l, (ι i).1)
    rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at e
    simp only [matrix_linear_exists_lem_612, e.1, e.2, Prod.mk.eta, ι.injective.extend_apply] at H
    exact H

end CoreArithmeticNs552.WittSubspaceNs1056

end PlacedTensorLiouville
