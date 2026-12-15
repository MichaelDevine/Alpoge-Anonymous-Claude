module

public import Proofs.CoreArithmetic.CoreArithmeticNs762CoreArithmeticEq
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiNormLe1004

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
variable {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ]

open Classical in
@[reducible] def coreArithmeticDef_408 (a : ι → TensorLiouvilleTellNs A) : CoreArithmeticNs2198 where
  L := Σ i, (a i).L
  X p := Option ((a p.1).X p.2)
  d p := (a p.1).d p.2
  wt p o := o.elim 0 ((a p.1).wt p.2)
  blank _ := none
  prop_fld_292 _ := rfl

@[reducible] def poly_deriv_ne_zero_lem (a : ι → TensorLiouvilleTellNs A) (v : Matrix ρ ι ℚ) : CoreArithmeticNs3798 (coreArithmeticDef_408 a) (ρ × A) where
  O := ι
  Z := Unit
  T i _ k x := v k.1 i * CoreArithmeticNs3752.coreArithmeticDef_350 (X := fun i => (a i).X) i ((a i).T k.2) x
  w i := (a i).polynomial_rings_lt_lem_158

def matrixDef_912 (ρ A : Type) [Fintype A] (c : ℝ) : ρ → TensorLiouvilleTellNs A := fun _ => (TensorLiouvilleTellNs.polynomialRingsDef_20 A).up c

open Classical in
def IsInjEqPred2 (c : ℝ) (k : ρ × A) : ∀ l, (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 (matrixDef_912 ρ A c)).X l :=
  Option.rec k.1 fun p => if p.1 = k.1 then some k.2 else none

theorem inj_eq_lem_32 (c : ℝ) : Function.Injective (IsInjEqPred2 (ρ := ρ) (A := A) c) := by
  classical
  rintro ⟨r, ω⟩ ⟨r', ω'⟩ e
  obtain rfl : r = r' := congrFun e none
  have key : ∀ ω : A, IsInjEqPred2 c (r, ω) (some ⟨r, ()⟩) = some ω := fun _ => ite_eq_left rfl
  rw [Option.some_injective _ ((key ω).symm.trans ((congrFun e _).trans (key ω')))]

theorem core_arithmetic_eq_lem_10616 (c : ℝ) (k : ρ × A) : (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 (matrixDef_912 ρ A c)).T k (IsInjEqPred2 c k) = 1 := by
  refine (ite_eq_left rfl).trans ((core_arithmetic_eq_lem_21938 (X := fun r => (matrixDef_912 ρ A c r).X) (x := fun _ => k.2)
    (fun j _ hj => ite_eq_right hj) fun _ => ite_eq_left rfl).trans (ite_eq_left rfl))

theorem core_arithmetic_eq_lem_13464 {c : ℝ} {k : ρ × A} {z} (h : (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 (matrixDef_912 ρ A c)).T k z ≠ 0) : z = IsInjEqPred2 c k := by
  classical
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  obtain ⟨h3, x, hx, h4⟩ := tensor_liouville_exists_lem_68 h2
  have h5 : x () = k.2 := (ite_ne_right_iff.1 h4).1
  funext l
  rcases l with _ | ⟨r, l⟩
  · exact h1
  · by_cases hr : r = k.1
    · subst hr
      exact (hx l).trans ((congrArg some h5).trans (ite_eq_left rfl).symm)
    · exact (h3 r l hr).trans (ite_eq_right hr).symm

variable (s c : ℝ) (a : ι → TensorLiouvilleTellNs A) (v : Matrix ρ ι ℚ)

def IsCoreArithmeticEqPred1756 (i : ι) (k : ρ × A) (x : ∀ l, (coreArithmeticDef_408 a).X l) : ∀ l, (poly_exists_lem_16 s (matrixDef_912 ρ A c) a v).X l :=
  Sum.rec (IsInjEqPred2 c k) (Option.rec i x)

theorem tensor_liouville_eq_of_matrix_lem_40 (i k x) : (poly_exists_lem_16 s (matrixDef_912 ρ A c) a v).T (IsCoreArithmeticEqPred1756 s c a v i k x) = (poly_deriv_ne_zero_lem a v).T i () k x := by
  classical
  refine (sum_eq_single k (fun β _ hβ => sum_eq_zero fun α _ => ?_) (by simp)).trans ?_
  · refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (not_not.1 fun h => hβ ?_)) _
    exact (inj_eq_lem_32 c (core_arithmetic_eq_lem_13464 h)).symm
  · refine (sum_eq_single (i, k.2) (fun α _ hα => ?_) (by simp)).trans ?_
    · by_cases h1 : k.2 = α.2
      · exact mul_eq_zero_of_right _ (ite_eq_right fun h2 : i = α.1 => hα (Prod.ext h2.symm h1.symm))
      · exact mul_eq_zero_of_left (mul_eq_zero_of_left (ite_eq_right h1) _) _
    · exact congrArg₂ (· * ·) ((congrArg₂ (· * ·) (ite_eq_left rfl) (core_arithmetic_eq_lem_10616 c k)).trans (mul_one _))
        (ite_eq_left rfl)

theorem core_arithmetic_exists_lem_550 (z) (h : (poly_exists_lem_16 s (matrixDef_912 ρ A c) a v).T z ≠ 0) : ∃ i k x, z = IsCoreArithmeticEqPred1756 s c a v i k x := by
  obtain ⟨β, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  have h3 := core_arithmetic_eq_lem_13464 (right_ne_zero_of_mul (left_ne_zero_of_mul h2))
  refine ⟨z (.inr none), β, fun p => z (.inr (some p)), funext ?_⟩
  rintro (l | _ | p)
  exacts [congrFun h3 l, rfl, rfl]

theorem log_card_sum_eq_lem (i k x) : (poly_exists_lem_16 s (matrixDef_912 ρ A c) a v).witt_subspace_eq_lem_40 (IsCoreArithmeticEqPred1756 s c a v i k x) =
    c + ((a i).polynomial_rings_lt_lem_158 + ∑ l, (coreArithmeticDef_408 a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  have h1 : ∑ l, (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 (matrixDef_912 ρ A c)).wt l (IsInjEqPred2 c k l) = c := by
    refine (Fintype.sum_option _).trans
      ((congrArg₂ (· + ·) (zero_add c) (sum_eq_zero fun p _ => ?_)).trans (add_zero c))
    change Option.elim (IsInjEqPred2 c k (some p)) 0 (fun _ => (0 : ℝ)) = 0
    cases IsInjEqPred2 c k (some p) <;> rfl
  have h2 : ∑ l, (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).wt l (Option.rec (motive := (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).X) i x l) =
      (a i).polynomial_rings_lt_lem_158 + ∑ l, (coreArithmeticDef_408 a).wt l (x l) := Fintype.sum_option _
  refine (congrArg₂ (· + ·) ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) h1 h2)) rfl).trans ?_
  change _ + (0 + 0 + -(s * Real.log (Fintype.card A))) = _
  ring

theorem log_exp_card_eq_lem_4 (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) : (poly_exists_lem_16 s (matrixDef_912 ρ A c) a v).ex F G =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * (poly_deriv_ne_zero_lem a v).ex F s s G := by
  let b := ((poly_deriv_ne_zero_lem a v).coreArithmeticDef_2640 s s).up (-(s * Real.log (Fintype.card A)))
  have key : b.TensorLiouvilleNs146 (poly_exists_lem_16 s (matrixDef_912 ρ A c) a v) ∧ (poly_exists_lem_16 s (matrixDef_912 ρ A c) a v).TensorLiouvilleNs146 b := by
    refine tensor_liouville_prop_of_inj_lem (fun x => IsCoreArithmeticEqPred1756 s c a v (x .o) (x .t) fun l => x (.coreArithmeticDef_2274 l)) ?_ (fun x x' e => ?_)
      (fun x => (tensor_liouville_eq_of_matrix_lem_40 s c a v _ _ _).symm) (fun z hz => ?_) fun x _ => ?_
    · rintro (l | _ | p) x₁ x₂ e
      · have : x₁ .t = x₂ .t := e .t (by rcases l with _ | p <;> exact (zero_add _).symm)
        exact congrFun (congrArg (IsInjEqPred2 c) this) l
      exacts [e .o rfl, e (.coreArithmeticDef_2274 p) rfl]
    · funext l
      rcases l with _ | _ | _ | p
      exacts [congrFun e (.inr none), rfl, inj_eq_lem_32 c (funext fun l => congrFun e (.inl l)),
        congrFun e (.inr (some p))]
    · obtain ⟨i, k, x, rfl⟩ := core_arithmetic_exists_lem_550 s c a v z hz
      exact ⟨CoreArithmeticNs2748.IsCoreArithmeticEqPred18 i () k x, rfl⟩
    · obtain ⟨i, _, k, x, rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 x
      refine Eq.trans ?_ (log_card_sum_eq_lem s c a v i k x).symm
      have := (poly_deriv_ne_zero_lem a v).sum_eq_lem_758 s s i () k x
      simp only [CoreArithmeticNs3752.witt_subspace_eq_lem_40, add_zero] at this
      refine (congrArg₂ (· + ·) this rfl).trans ?_
      change _ + (0 + -(s * Real.log (Fintype.card A))) = _
      rw [hc]
      ring
  exact (le_antisymm (key.2.combinatorics_graph_le_lem_722 F hG) (key.1.combinatorics_graph_le_lem_722 F hG)).trans (CoreArithmeticNs3752.exp_eq_zero_lem F _ _)

@[reducible] def coreArithmeticDef_4 : CoreArithmeticNs3798 (coreArithmeticDef_408 a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (poly_deriv_ne_zero_lem a v).T (CoreArithmeticNs3798.coreArithmeticDef_8 (coreArithmeticDef_408 a) (ρ × A)).T
  w := Sum.elim (poly_deriv_ne_zero_lem a v).w fun _ => 0

theorem core_arithmetic_eq_lem_22064 : (CoreArithmeticNs3798.coreArithmeticDef_8 (coreArithmeticDef_408 a) (ρ × A)).TensorRestricts (coreArithmeticDef_4 a v) :=
  .core_arithmetic_prop_lem_984 .inr id (fun _ _ => rfl) fun _ => le_rfl

theorem core_arithmetic_eq_lem_386 : (coreArithmeticDef_4 a v).core_arithmetic_prop_lem_12 .inl = poly_deriv_ne_zero_lem a v := rfl

def IsAbsEqPred14 (ρ : Type) (a : ι → TensorLiouvilleTellNs A) : ι ⊕ ρ → TensorLiouvilleTellNs A := Sum.elim a (matrixDef_912 ρ A 0)

open Classical in
def absDef_398 (o : ι ⊕ ρ × A) (x : ∀ l, (coreArithmeticDef_408 a).X l) : ∀ l, (coreArithmeticDef_408 (IsAbsEqPred14 ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem core_arithmetic_prop_lem_1678 (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    CoreArithmeticNs3752.coreArithmeticDef_350 (X := fun i => (a i).X) i T x =
      CoreArithmeticNs3752.coreArithmeticDef_350 (X := fun j => (IsAbsEqPred14 ρ a j).X) (.inl i) T (absDef_398 a (.inl i) x) := by
  by_cases h : (∀ j l, j ≠ i → x ⟨j, l⟩ = none) ∧ ∃ y : ∀ l, (a i).X l, ∀ l, x ⟨i, l⟩ = some (y l)
  · obtain ⟨h1, y, hy⟩ := h
    refine (core_arithmetic_eq_lem_21938 h1 hy).trans (core_arithmetic_eq_lem_21938 (X := fun j => (IsAbsEqPred14 ρ a j).X) (i := .inl i) (x := y)
      (z := absDef_398 a (.inl i) x) ?_ hy).symm
    rintro (j | r) l hj
    exacts [h1 j l fun e => hj (congrArg _ e), rfl]
  · refine Eq.trans (b := 0) (not_not.1 fun h' => h ?_) (Eq.symm (not_not.1 fun h' => h ?_))
    · obtain ⟨h1, y, hy, -⟩ := tensor_liouville_exists_lem_68 h'
      exact ⟨h1, y, hy⟩
    · obtain ⟨h1, y, hy, -⟩ := tensor_liouville_exists_lem_68 h'
      exact ⟨fun j l hj => h1 (.inl j) l fun e => hj (Sum.inl_injective e), y, hy⟩

open Classical in
theorem core_arithmetic_prop_lem_1480 (k : ρ × A) (ω : A) (x) :
    CoreArithmeticNs3752.coreArithmeticDef_350 (X := fun j => (IsAbsEqPred14 ρ a j).X) (.inr k.1) ((TensorLiouvilleTellNs.polynomialRingsDef_20 A).T ω) (absDef_398 a (.inr k) x) =
      if k.2 = ω ∧ x = (coreArithmeticDef_408 a).blank then 1 else 0 := by
  by_cases hx : x = (coreArithmeticDef_408 a).blank
  · refine (core_arithmetic_eq_lem_21938 (X := fun j => (IsAbsEqPred14 ρ a j).X) (i := .inr k.1) (x := fun _ => k.2) ?_
      fun _ => ite_eq_left rfl).trans (ite_congr (propext (and_iff_left hx).symm) (fun _ => rfl) fun _ => rfl)
    rintro (j | r) l hj
    exacts [congrFun hx ⟨j, l⟩, ite_eq_right fun e => hj (congrArg _ e)]
  · refine Eq.trans (not_not.1 fun h' => hx (funext fun p => ?_)) (ite_eq_right fun e => hx e.2).symm
    exact (tensor_liouville_exists_lem_68 h').1 (.inl p.1) p.2 Sum.inl_ne_inr

theorem sum_eq_lem_1766 (o : ι ⊕ ρ × A) (x) :
    ∑ l, (coreArithmeticDef_408 (IsAbsEqPred14 ρ a)).wt l (absDef_398 a o x l) = ∑ l, (coreArithmeticDef_408 a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  refine add_eq_left.2 (sum_eq_zero fun r _ => sum_eq_zero fun l _ => ?_)
  change Option.elim (absDef_398 a o x ⟨.inr r, l⟩) 0 (fun _ => (0 : ℝ)) = 0
  cases absDef_398 a o x ⟨.inr r, l⟩ <;> rfl

theorem matrix_prop_lem_70 [DecidableEq ρ] (h : ℝ) :
    ((coreArithmeticDef_4 a v).coreArithmeticDef_2640 h s).TensorLiouvilleNs146 ((poly_deriv_ne_zero_lem (IsAbsEqPred14 ρ a) (Matrix.fromCols v 1)).coreArithmeticDef_2640 h s) := by
  classical
  refine tensor_liouville_prop_lem_224 (fun x => CoreArithmeticNs2748.IsCoreArithmeticEqPred18 (Sum.map id Prod.fst (x .o)) () (x .t) (absDef_398 a (x .o) fun l => x (.coreArithmeticDef_2274 l)))
    ?_ (fun x => ?_) fun x _ => ?_
  · rintro (_ | _ | _ | ⟨i | r, l⟩) x₁ x₂ e
    exacts [congrArg (Sum.map id Prod.fst) (e .o rfl), rfl, e .t rfl, e (.coreArithmeticDef_2274 ⟨i, l⟩) rfl,
      congrArg (fun o => absDef_398 a o (fun l => x₁ (.coreArithmeticDef_2274 l)) ⟨.inr r, l⟩) (e .o rfl)]
  · obtain ⟨o, _, k, x, rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 x
    rcases o with i | k'
    · exact congrArg (v k.1 i * ·) (core_arithmetic_prop_lem_1678 a i _ x)
    · refine Eq.trans ?_ (congrArg ((1 : Matrix ρ ρ ℚ) k.1 k'.1 * ·) (core_arithmetic_prop_lem_1480 a k' k.2 x).symm)
      change (CoreArithmeticNs3798.coreArithmeticDef_8 (coreArithmeticDef_408 a) (ρ × A)).T k' () k x = _
      simp only [Matrix.one_apply, Prod.ext_iff, ite_mul, one_mul, zero_mul, eq_comm (a := k.1), and_assoc, ite_and]
  · obtain ⟨o, _, k, x, rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 x
    refine (CoreArithmeticNs3798.sum_eq_lem_758 _ _ _ _ _ _ _).trans_le (le_of_le_of_eq ?_ (CoreArithmeticNs3798.sum_eq_lem_758 _ _ _ _ _ _ _).symm)
    refine add_le_add ?_ (sum_eq_lem_1766 a o x).ge
    rcases o with i | k'
    exacts [le_rfl, (add_zero (0 : ℝ)).ge]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
