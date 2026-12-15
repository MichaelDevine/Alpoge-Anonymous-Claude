module

public import Proofs.CoreArithmetic.CoreArithmeticNs3614IndIndicatorPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
variable {P H M B : Type} {X : P → Type} [Fintype P] [DecidableEq P]
  [∀ p, Fintype (X p)] [Fintype M]

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
def WittSubspaceMainNs (S : Finset P) (c : ∀ p, X p → M) (x : ∀ p, X p) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

theorem log_card_le_lem_92 (F : Flat) (y : P → EuclideanPlaneR2) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P}
    (hS : S.Nonempty)    (hT : ∀ x, T x ≠ 0 → WittSubspaceMainNs S c x) (q : P) :
    F.val (core_arithmetic_eq_lem_4396 (fun x => propIndicator (WittSubspaceMainNs (insert q S) c x) * T x) y) ≤
      F.val (core_arithmetic_eq_lem_4396 T y) +
        (integralDef_36 (y '' (insert q S : Finset P)) - integralDef_36 (y '' S)) * Real.log (Fintype.card M) := by
  classical
  rw [← abs_eq_zero_lem_252 F y, ← abs_eq_zero_lem_252 F y]
  refine (F.tensor_liouville_le_lem_2 (TensorRestricts.sub' (fun v a => (a, c v a)) fun x => ?_) y).trans
    (F.log_card_le_lem_140 T y S hS c hT q)
  dsimp only
  rw [propIndicator, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h u hu => h u (mem_insert_of_mem hu) q (mem_insert_self q S),
    fun h u hu v core_arithmetic_eq_lem_15176 => ?_⟩ rfl rfl
  have e : ∀ w ∈ insert q S, c w (x w) = c q (x q) := fun w hw =>
    (mem_insert.1 hw).elim (fun h => h ▸ rfl) (h w)
  exact (e u hu).trans (e v core_arithmetic_eq_lem_15176).symm

theorem log_card_le_lem_194 (F : Flat) (y : P → EuclideanPlaneR2) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M)
    {S : Finset P}
    (hS : S.Nonempty) (hT : ∀ x, T x ≠ 0 → WittSubspaceMainNs S c x) (R : Finset P) :
    F.val (core_arithmetic_eq_lem_4396 (fun x => propIndicator (WittSubspaceMainNs (R ∪ S) c x) * T x) y) ≤
      F.val (core_arithmetic_eq_lem_4396 T y) +
        (integralDef_36 (y '' (R ∪ S : Finset P)) - integralDef_36 (y '' S)) * Real.log (Fintype.card M) := by
  induction R using Finset.induction_on with
  | empty =>
    have h1 : (fun x => propIndicator (WittSubspaceMainNs (∅ ∪ S) c x) * T x) = T := funext fun x => by
      by_cases h0 : T x = 0
      · simp [h0]
      · rw [empty_union, core_arithmetic_eq_zero_lem_194 (hT x h0), one_mul]
    rw [h1, empty_union, sub_self, zero_mul, add_zero]
  | @insert a R ha ih =>
    have h1 := log_card_le_lem_92 F y (fun x => propIndicator (WittSubspaceMainNs (R ∪ S) c x) * T x) c
      (hS.mono subset_union_right)
      (fun x hx => core_arithmetic_eq_lem_4918 (left_ne_zero_of_mul hx)) a
    have h2 : (fun x => propIndicator (WittSubspaceMainNs (insert a (R ∪ S)) c x) * (propIndicator (WittSubspaceMainNs (R ∪ S) c x) * T x)) =
        fun x => propIndicator (WittSubspaceMainNs (insert a R ∪ S) c x) * T x := funext fun x => by
      rw [← mul_assoc, ← prod_eq_lem_524, insert_union, core_arithmetic_eq_lem_7614 (and_iff_left_of_imp fun h u hu v core_arithmetic_eq_lem_15176 =>
        h u (mem_insert_of_mem hu) v (mem_insert_of_mem core_arithmetic_eq_lem_15176))]
    rw [h2, ← insert_union] at h1
    linarith

theorem log_card_sum_le_lem_78 (F : Flat) (y : P → EuclideanPlaneR2) (T : (∀ p, X p) → ℚ) (c : B → ∀ p, X p → M)
    {S S' : B → Finset P} (hS : ∀ b, (S b).Nonempty) (val_fld_6544 : ∀ b, S b ⊆ S' b)
    (hT : ∀ x, T x ≠ 0 → ∀ b, WittSubspaceMainNs (S b) (c b) x)
    (β : Finset B) :
    F.val (core_arithmetic_eq_lem_4396 (fun x => propIndicator (∀ b ∈ β, WittSubspaceMainNs (S' b) (c b) x) * T x) y) ≤
      F.val (core_arithmetic_eq_lem_4396 T y) +
        (∑ b ∈ β, (integralDef_36 (y '' S' b) - integralDef_36 (y '' S b))) * Real.log (Fintype.card M) := by
  classical
  induction β using Finset.induction_on with
  | empty => simp
  | @insert a β ha ih =>
    have h1 := log_card_le_lem_194 F y (fun x => propIndicator (∀ b ∈ β, WittSubspaceMainNs (S' b) (c b) x) * T x) (c a) (hS a)
      (fun x hx => hT x (right_ne_zero_of_mul hx) a) (S' a)
    have h2 : (fun x => propIndicator (WittSubspaceMainNs (S' a) (c a) x) *
        (propIndicator (∀ b ∈ β, WittSubspaceMainNs (S' b) (c b) x) * T x)) =
        fun x => propIndicator (∀ b ∈ insert a β, WittSubspaceMainNs (S' b) (c b) x) * T x := funext fun x => by
      rw [core_arithmetic_eq_lem_7614 (forall_mem_insert _ _ _), prod_eq_lem_524, mul_assoc]
    rw [union_eq_left.2 (val_fld_6544 a), h2] at h1
    rw [sum_insert ha]
    linarith

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem core_arithmetic_mem_lem_78 [Fintype H] (w : H → ℚ) {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M}
    {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (val_fld_6544 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) (x : ∀ p, X p) :
    mvpoly_poly_lin_indep_le_lem w (fun p h x => f p h x * propIndicator (∀ b, p ∈ S' b → c b p x = ζ b h)) x =
      propIndicator (∀ b, WittSubspaceMainNs (S' b) (c b) x) * mvpoly_poly_lin_indep_le_lem w f x := by
  unfold mvpoly_poly_lin_indep_le_lem
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [prod_mul_distrib, prod_eq_lem_438]
  by_cases h0 : ∏ p, f p h (x p) = 0
  · simp [h0]
  have key : (∀ p b, p ∈ S' b → c b p (x p) = ζ b h) ↔ ∀ b, WittSubspaceMainNs (S' b) (c b) x :=
    ⟨fun H b u hu v core_arithmetic_eq_lem_15176 => (H u b hu).trans (H v b core_arithmetic_eq_lem_15176).symm, fun H p b hp => by
      obtain ⟨u, hu⟩ := hS b
      exact (H b p hp u (val_fld_6544 b hu)).trans
        (hf b u hu h (x u) (prod_ne_zero_iff.1 h0 u (mem_univ u)))⟩
  rw [core_arithmetic_eq_lem_7614 key]
  ring

theorem log_card_sum_le_lem_74 [Fintype H] [Fintype B] (F : Flat) (y : P → EuclideanPlaneR2) (w : H → ℚ)
    {f : ∀ p, H → X p → ℚ} (c : B → ∀ p, X p → M) {S S' : B → Finset P} (ζ : B → H → M)
    (hS : ∀ b, (S b).Nonempty) (val_fld_6544 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) :
    F.val (core_arithmetic_eq_lem_4396 (mvpoly_poly_lin_indep_le_lem w fun p h x => f p h x * propIndicator (∀ b, p ∈ S' b → c b p x = ζ b h)) y) ≤
      F.val (core_arithmetic_eq_lem_4396 (mvpoly_poly_lin_indep_le_lem w f) y) +
        (∑ b, (integralDef_36 (y '' S' b) - integralDef_36 (y '' S b))) * Real.log (Fintype.card M) := by
  have h1 := log_card_sum_le_lem_78 F y (mvpoly_poly_lin_indep_le_lem w f) c hS val_fld_6544 (fun x hx b u hu v core_arithmetic_eq_lem_15176 => by
    obtain ⟨h, -, hh⟩ := exists_ne_zero_of_sum_ne_zero hx
    have hp := prod_ne_zero_iff.1 (right_ne_zero_of_mul hh)
    exact (hf b u hu h _ (hp u (mem_univ u))).trans (hf b v core_arithmetic_eq_lem_15176 h _ (hp v (mem_univ v))).symm) univ
  have h2 : (mvpoly_poly_lin_indep_le_lem w fun p h x => f p h x * propIndicator (∀ b, p ∈ S' b → c b p x = ζ b h)) =
      fun x => propIndicator (∀ b ∈ univ, WittSubspaceMainNs (S' b) (c b) x) * mvpoly_poly_lin_indep_le_lem w f x := funext fun x => by
    simp only [mem_univ, true_implies]
    exact core_arithmetic_mem_lem_78 w hS val_fld_6544 hf x
  rwa [h2]

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem core_arithmetic_ne_zero_lem_698 [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ}
    {c : B → ∀ p, X p → M} {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty)
    (val_fld_6544 : ∀ b, S b ⊆ S' b) (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h)
    (h0 : (mvpoly_poly_lin_indep_le_lem w fun p h x => f p h x * propIndicator (∀ b, p ∈ S' b → c b p x = ζ b h)) ≠ 0) :
    mvpoly_poly_lin_indep_le_lem w f ≠ 0 := by
  intro h
  refine h0 (funext fun x => ?_)
  rw [core_arithmetic_mem_lem_78 w hS val_fld_6544 hf x, h]
  simp

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
