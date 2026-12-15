module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2748
public import Proofs.TensorLiouville.PlacedTensorLiouvilleExt

@[expose] public section

open Finset

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552.WittSubspaceNs1056
variable {g k : ℕ} {Q : Type}

def coreArithmeticDef_956 (i : Fin 2) (a n : Fin g) : ConvexMeasureIncNs g := fun t => if t = i then a else n

theorem core_arithmetic_eq_lem_21414 (i : Fin 2) (a n : Fin g) (b : Bool) :
    coreArithmeticDef_1676 (coreArithmeticDef_956 i a n) (i, b) = (i, if b then a.succ else a.castSucc, n) := by
  have hi : i.rev ≠ i := by revert i; decide
  simp [coreArithmeticDef_1676, coreArithmeticDef_956, hi]

theorem core_arithmetic_exists_lem_124 (v : ConvexMeasureIndexNs2 g) : ∃ s l, coreArithmeticDef_1676 s l = v := by
  obtain ⟨i, a, n⟩ := v
  induction a using Fin.lastCases with
  | cast a => exact ⟨coreArithmeticDef_956 i a n, (i, false), by simp [core_arithmetic_eq_lem_21414]⟩
  | last =>
    obtain _ | g := g
    · exact n.elim0
    · exact ⟨coreArithmeticDef_956 i (Fin.last g) n, (i, true), by simp [core_arithmetic_eq_lem_21414]⟩

theorem core_arithmetic_iff_lem_302 (e : ConvexMeasureIndexNs2 g → Q) :
    (∀ s i, e (coreArithmeticDef_1676 s (i, true)) = e (coreArithmeticDef_1676 s (i, false))) ↔ ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  constructor
  · intro h i a n
    induction a using Fin.induction with
    | zero => rfl
    | succ a ih =>
      have := h (coreArithmeticDef_956 i a n) i
      simp only [core_arithmetic_eq_lem_21414, ite_true, Bool.false_eq_true, ite_false] at this
      exact this.trans ih
  · intro h s i
    exact (h _ _ _).trans (h _ _ _).symm

variable [Fintype Q] [DecidableEq Q]

theorem prod_eq_lem_362 : sum_prod_eq_of_mvpoly_poly_lem (fun _ : ConvexMeasureIncNs g => coreArithmeticDef_1280 Q) = polynomial_rings_exists_of_prime_lem g Q := by
  funext x
  have h_abs_hyp_36 : ∀ e : ConvexMeasureIndexNs2 g → Q,
      (if ∀ p, e (coreArithmeticDef_58 p) = x p then ∏ s : ConvexMeasureIncNs g, coreArithmeticDef_1280 Q (fun l => e (coreArithmeticDef_1676 s l)) else 0) =
        if e = fun v => x (v.1, false, v.2.2) then polynomial_rings_exists_of_prime_lem g Q x else 0 := by
    intro e
    simp only [coreArithmeticDef_1280, Fintype.prod_boole, core_arithmetic_iff_lem_302, polynomial_rings_exists_of_prime_lem, ← ite_and]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨hp, hc⟩
      have h0 : ∀ i n, e (i, 0, n) = x (i, false, n) := fun i n => hp (i, false, n)
      refine ⟨funext fun v => (hc v.1 v.2.1 v.2.2).trans (h0 _ _), fun i n => ?_⟩
      exact (hp (i, true, n)).symm.trans ((hc _ _ _).trans (h0 _ _))
    · rintro ⟨rfl, hx⟩
      refine ⟨?_, fun _ _ _ => rfl⟩
      rintro ⟨i, _ | _, n⟩
      · rfl
      · exact (hx i n).symm
  simp only [sum_prod_eq_of_mvpoly_poly_lem, h_abs_hyp_36, sum_ite_eq', mem_univ, ite_true]

theorem core_arithmetic_eq_of_sum_lem_38 {ι : Type} [Fintype ι] [DecidableEq ι] (B : ConvexMeasureIncNs g → ι → (CoreArithmeticNs2748 → Q) → ℚ) :
    sum_prod_eq_of_mvpoly_poly_lem (fun s => ∑ i, B s i) = ∑ i : ConvexMeasureIncNs g → ι, sum_prod_eq_of_mvpoly_poly_lem fun s => B s (i s) := by
  funext x
  simp only [sum_prod_eq_of_mvpoly_poly_lem, Finset.sum_apply, Fintype.prod_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem core_arithmetic_eq_zero_lem_912 {B : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ} {s : ConvexMeasureIncNs g} (h : B s = 0) : sum_prod_eq_of_mvpoly_poly_lem B = 0 := by
  funext x
  refine sum_eq_zero fun e _ => ?_
  rw [prod_eq_zero (mem_univ s) (by rw [h]; rfl), ite_self]

theorem core_arithmetic_eq_lem_1710 (c : ConvexMeasureIncNs g → Prop) [DecidablePred c] (B : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ) :
    sum_prod_eq_of_mvpoly_poly_lem (fun s => if c s then B s else 0) = if ∀ s, c s then sum_prod_eq_of_mvpoly_poly_lem B else 0 := by
  split_ifs with h
  · simp only [h, ite_true]
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact core_arithmetic_eq_zero_lem_912 (s := s) (by simp [hs])

theorem abs_sum_prod_le_lem_8 (B : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ) (x) : |(sum_prod_eq_of_mvpoly_poly_lem B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| := by
  have hinj : Function.Injective fun (e : ConvexMeasureIndexNs2 g → Q) (s : ConvexMeasureIncNs g) (l : CoreArithmeticNs2748) => e (coreArithmeticDef_1676 s l) := by
    intro e e' h
    funext v
    obtain ⟨s, l, rfl⟩ := core_arithmetic_exists_lem_124 v
    exact congrFun (congrFun h s) l
  calc |(sum_prod_eq_of_mvpoly_poly_lem B x : ℝ)| ≤ ∑ e : ConvexMeasureIndexNs2 g → Q, ∏ s, |(B s (fun l => e (coreArithmeticDef_1676 s l)) : ℝ)| := by
        rw [sum_prod_eq_of_mvpoly_poly_lem, Rat.cast_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
        split_ifs
        · rw [Rat.cast_prod, abs_prod]
        · rw [Rat.cast_zero, abs_zero]; positivity
    _ ≤ ∑ z : ConvexMeasureIncNs g → CoreArithmeticNs2748 → Q, ∏ s, |(B s (z s) : ℝ)| := by
        rw [← sum_image (f := fun z : ConvexMeasureIncNs g → CoreArithmeticNs2748 → Q => ∏ s, |(B s (z s) : ℝ)|) hinj.injOn]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = ∏ s, ∑ z, |(B s z : ℝ)| := (Fintype.prod_sum fun s z => |(B s z : ℝ)|).symm

theorem core_arithmetic_eq_lem_17126 (B : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ) :
    CoreArithmeticNs1646 (push coreArithmeticDef_58 (sum_prod_eq_of_mvpoly_poly_lem B)) (sum_eq_lem_390 fun s => push (coreArithmeticDef_1676 s) (B s)) := by
  refine ⟨fun v x y => ∑ q : Q, if y = fun _ _ => q then (if ∀ p, coreArithmeticDef_58 p = v → q = x p then 1 else 0) else 0,
    fun x => ?_⟩
  push_cast
  rw [core_arithmetic_eq_of_sum_lem_74 fun (v : ConvexMeasureIndexNs2 g) (q : Q) (x : TensorLiouvilleTellNs g → Q) (y : ConvexMeasureIncNs g → CoreArithmeticNs2748 → Q) =>
    if y = fun _ _ => q then (if ∀ p, coreArithmeticDef_58 p = v → q = x p then (1 : ℚ) else 0) else 0]
  simp only [push, sum_prod_eq_of_mvpoly_poly_lem, Finset.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  refine Eq.trans ?_ (prod_eq_lem_392 (Y := fun _ => ConvexMeasureIncNs g → CoreArithmeticNs2748 → Q)
    (fun (v : ConvexMeasureIndexNs2 g) (x : TensorLiouvilleTellNs g → Q) => if ∀ p, coreArithmeticDef_58 p = v → e v = x p then (1 : ℚ) else 0)
    (fun v _ _ _ => e v) _ x).symm
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => hp ▸ h p, fun h p => h _ p rfl⟩ rfl rfl

theorem sum_le_lem_1516 {P : Type} (F : LogPlacedTensorCost P) (B : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ) (Φ : ConvexMeasureIndexNs2 g → P) :
    F.val (core_arithmetic_eq_lem_4396 (sum_prod_eq_of_mvpoly_poly_lem B) (Φ ∘ coreArithmeticDef_58)) ≤ ∑ s, F.val (core_arithmetic_eq_lem_4396 (B s) (Φ ∘ coreArithmeticDef_1676 s)) := by
  by_cases h : ∀ s, B s ≠ 0
  · rw [← F.push']
    refine (F.tensor_liouville_le_lem_2 (core_arithmetic_eq_lem_17126 B).tensor_liouville_le_lem_2 Φ).trans_eq ?_
    rw [F.sum_eq_lem_390 _ fun s => core_arithmetic_ne_zero_lem_100 (h s) _]
    exact sum_congr rfl fun s _ => F.push' _ _ _
  · obtain ⟨s, hs⟩ := not_forall.1 h
    rw [core_arithmetic_eq_zero_lem_912 (not_not.1 hs), F.zero]
    exact sum_nonneg fun s _ => F.tensor_liouville_le_lem_6 _

omit [Fintype Q] in
theorem core_arithmetic_eq_lem_7334 (n : ℕ) (x : TensorLiouvilleTellNs g → Fin n → Q) :
    tensorPower n (polynomial_rings_exists_of_prime_lem g Q) x = if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0 := by
  simp only [tensorPower, polynomial_rings_exists_of_prime_lem, Fintype.prod_boole]
  congr

omit [Fintype Q] in
theorem core_arithmetic_eq_lem_11200 [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ _ : TensorLiouvilleTellNs (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : TensorLiouvilleTellNs a → Fin n → Q,
      tensorPower n (polynomial_rings_exists_of_prime_lem a Q) x = tensorPower j (polynomial_rings_exists_of_prime_lem (a * h) (Fin k → Q)) fun e => r e (x (matrix_linear_exists_lem_612 e)) := by
  obtain ⟨ι⟩ : Nonempty (Fin n ↪ Fin h × Fin j × Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_right_comm, mul_assoc, mul_comm j k] using hn)
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  refine ⟨fun e u j' k' => Function.extend ι u (fun _ => q₀) (e.2.2.modNat, j', k'), fun x => ?_⟩
  rw [core_arithmetic_eq_lem_7334, core_arithmetic_eq_lem_7334]
  refine if_congr ⟨fun H j' d l => ?_, fun H i d l => ?_⟩ rfl rfl
  · simp only [matrix_linear_exists_lem_612]
    rw [show x (d, true, l.divNat) = x (d, false, l.divNat) from funext fun i => H i d _]
  · have := congrFun (H (ι i).2.1 d (finProdFinEquiv (l, (ι i).1))) (ι i).2.2
    have hd : (finProdFinEquiv (l, (ι i).1)).divNat = l :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    have hm : (finProdFinEquiv (l, (ι i).1)).modNat = (ι i).1 :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    simpa only [matrix_linear_exists_lem_612, hd, hm, Prod.mk.eta, ι.injective.extend_apply] using this

end CoreArithmeticNs552.WittSubspaceNs1056

end PlacedTensorLiouville
