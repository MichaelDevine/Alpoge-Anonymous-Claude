module

public import Proofs.CoreArithmetic.CoreArithmeticNs1648SumEq1424

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1648
open TensorLiouvilleTellNs
variable {A B : Type} (F : Flat) {R : ℝ}

def coreArithmeticDef_84 (Y : CoreArithmeticNs3752) : TensorLiouvilleTellNs Unit := { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, polynomial_rings_lt_lem_158 := Y.polynomial_rings_lt_lem_158 }

def coreArithmeticDef_1396 (e : TensorLiouvilleTellNs A) (Y : CoreArithmeticNs3752) : TensorLiouvilleTellNs A := (e.mul (coreArithmeticDef_84 Y)).tensorLiouvilleDef_10 (·, ())

theorem core_arithmetic_eq_lem_18566 (e : TensorLiouvilleTellNs A) (Y : CoreArithmeticNs3752) (z) :
    (coreArithmeticDef_1396 e Y).witt_subspace_eq_lem_40 z = e.witt_subspace_eq_lem_40 (fun l => z (.inl l)) + Y.witt_subspace_eq_lem_40 fun v => z (.inr v) := core_arithmetic_eq_lem_25208 e (coreArithmeticDef_84 Y) z

theorem core_arithmetic_eq_lem_16680 (e : TensorLiouvilleTellNs A) (Y : CoreArithmeticNs3752) (c : ℝ) : (coreArithmeticDef_1396 e Y).up c = coreArithmeticDef_1396 (e.up c) Y :=
  congrArg (fun w => { coreArithmeticDef_1396 e Y with polynomial_rings_lt_lem_158 := w }) (add_right_comm ..)

variable [Fintype A] [Fintype B]

theorem abs_lt_lem_32 (e : TensorLiouvilleTellNs A) (Y : CoreArithmeticNs3752) (f : TensorLiouvilleTellNs B) : ((coreArithmeticDef_1396 e Y).mul f).TensorLiouvilleNs146 (coreArithmeticDef_1396 (e.mul f) Y) := by
  refine TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro ((l | l) | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inr l, rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩]
  · rw [prod_const_one, one_mul]
    exact mul_right_comm ..
  · refine ((core_arithmetic_eq_lem_25208 ..).trans ((congrArg (· + _) (core_arithmetic_eq_lem_18566 ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((core_arithmetic_eq_lem_18566 ..).trans (congrArg (· + _) (core_arithmetic_eq_lem_25208 ..)))

theorem abs_lt_lem_236 (f : TensorLiouvilleTellNs B) (e : TensorLiouvilleTellNs A) (Y : CoreArithmeticNs3752) : (f.mul (coreArithmeticDef_1396 e Y)).TensorLiouvilleNs146 (coreArithmeticDef_1396 (f.mul e) Y) := by
  refine TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro (l | l | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩, Or.inr ⟨.inr l, rfl⟩]
  · rw [prod_const_one, one_mul]
    exact (mul_assoc ..).symm
  · refine ((core_arithmetic_eq_lem_25208 ..).trans ((congrArg (_ + ·) (core_arithmetic_eq_lem_18566 ..)).trans ((add_assoc ..).symm.trans ?_))).le
    exact Eq.symm ((core_arithmetic_eq_lem_18566 ..).trans (congrArg (· + _) (core_arithmetic_eq_lem_25208 ..)))

theorem core_arithmetic_eq_lem_11366 {e e' : TensorLiouvilleTellNs A} (h : e.TensorLiouvilleNs146 e') (Y : CoreArithmeticNs3752) : (coreArithmeticDef_1396 e Y).TensorLiouvilleNs146 (coreArithmeticDef_1396 e' Y) :=
  (h.mul (TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _)).tensorLiouvilleDef_10 _

theorem core_arithmetic_prop_lem_3856 (s : ℝ) (t : TensorLiouvilleTellNs B) (Y : CoreArithmeticNs3752) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s (coreArithmeticDef_1396 t Y) u k).TensorLiouvilleNs146 ((core_arithmetic_eq_of_matrix_zmod_lem s t u k).mul (Y.shift !₂[0, s])) := by
  refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl fun α _ => ?_)))
    exact (mul_right_comm ..).trans (congrArg (· * _) (mul_assoc ..))
  · refine ((core_arithmetic_eq_lem_524 ..).trans ((congrArg (· + _) (core_arithmetic_eq_lem_18566 ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((CoreArithmeticNs974.core_arithmetic_eq_lem_25208 ..).trans (congrArg (· + _) (core_arithmetic_eq_lem_524 ..)))

theorem core_arithmetic_eq_zero_lem_368 (ω : A) (z) : (polynomialRingsDef_20 A).T ω z = polynomial_rings_prop_of_mvpoly_poly_lem_412 (z () = ω) := (core_arithmetic_lt_lem_154 1).trans (mul_one _)

theorem core_arithmetic_eq_zero_lem_342 (z) : (polynomialRingsDef_20 A).witt_subspace_eq_lem_40 z = 0 := (add_zero _).trans sum_const_zero

theorem core_arithmetic_eq_lem_21180 (s : ℝ) (τ : TensorLiouvilleTellNs A) (z) : (core_arithmetic_eq_of_matrix_zmod_lem s τ (polynomialRingsDef_20 A) fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  refine (sum_congr rfl fun β _ => (sum_congr rfl fun α _ => mul_assoc ..).trans (sum_eq_lem_2386 β _)).trans ?_
  exact (sum_congr rfl fun β _ => (congrArg _ (core_arithmetic_eq_zero_lem_368 ..)).trans (mul_comm ..)).trans (sum_eq_lem_2386 ..)

theorem core_arithmetic_eq_lem_9442 (s : ℝ) (τ : TensorLiouvilleTellNs A) :
    (τ.shift !₂[0, s]).Loc (coreArithmeticDef_1396 (polynomialRingsDef_20 A) (core_arithmetic_eq_of_matrix_zmod_lem s τ (polynomialRingsDef_20 A) fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α))) := by
  refine Loc.polynomial_rings_prop_of_matrix_lem (P := fun _ => A × ∀ l, τ.X l)
    (fun ω p => Sum.rec (fun _ => ω) (Sum.rec p.2 fun _ => p.1)) (fun _ p => τ.T p.1 p.2) (fun ω x => ?_)
    (K := fun x x' => polynomial_rings_prop_of_mvpoly_poly_lem_412 ((x' (.inr (.inr ())) : A) = x' (.inl ())) * polynomial_rings_prop_of_mvpoly_poly_lem_412 ((fun l => x' (.inr (.inl l))) = x))
    (core_arithmetic_mem_lem_196 (CoreArithmeticClosureNs2.convex_measure_mem_lem_12 (z := 0) fun _ _ _ _ _ h => by rw [h (.inr (.inr ())) rfl, h (.inl ()) rfl])
      (core_arithmetic_mem_lem_1082 (τ.shift !₂[0, s]).d (fun l x x' => x' (.inr (.inl l)) = x l)
        (fun l _ _ _ _ h h' => by simp only [h l rfl, h' (.inr (.inl l)) rfl]) fun _ _ => funext_iff))
    (fun ω x => ?_) fun ω x p _ h => ?_
  · refine (congrArg₂ (· * ·) (core_arithmetic_eq_zero_lem_368 ω fun l => x (.inl l)) (core_arithmetic_eq_lem_21180 s τ fun l => x (.inr l))).trans ?_
    refine (congrArg _ (sum_eq_lem_94 (J := A × ∀ l, τ.X l) (x (.inr (.inr ())), fun l => x (.inr (.inl l)))
      fun p => τ.T p.1 p.2).symm).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((prod_lt_lem_8 ..).symm.trans (congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext ⟨fun h => funext ?_, ?_⟩)))
    · obtain ⟨rfl, rfl⟩ := h
      rintro (l | l | l) <;> rfl
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · refine (sum_eq_lem_94 (J := A × ∀ l, τ.X l) (ω, x) fun p => τ.T p.1 p.2).symm.trans (sum_congr rfl fun p _ => ?_)
    exact congrArg (· * _) ((congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext Prod.ext_iff)).trans (prod_lt_lem_8 ..))
  · obtain rfl : p.2 = x := core_arithmetic_iff_lem_216.1 (right_ne_zero_of_mul h)
    refine Eq.ge ((core_arithmetic_eq_lem_18566 ..).trans ((congrArg₂ (· + ·) (core_arithmetic_eq_zero_lem_342 _) (core_arithmetic_eq_lem_524 ..)).trans ?_))
    exact (zero_add _).trans ((congrArg _ (core_arithmetic_eq_zero_lem_342 _)).trans (add_zero _))

theorem core_arithmetic_prop_lem_502 (s s' : ℝ) (t u : TensorLiouvilleTellNs A) :
    (mvpoly_poly_eq_lem_28 (s + s') t u).TensorLiouvilleNs146 ((mvpoly_poly_eq_lem_28 s (polynomialRingsDef_20 A) u).mul ((mvpoly_poly_eq_lem_28 s' t (polynomialRingsDef_20 A)).shift !₂[0, s])) := by
  have h₁ (k) : core_arithmetic_eq_of_matrix_zmod_lem (s + s') t u k = core_arithmetic_eq_of_matrix_zmod_lem s (t.shift !₂[0, s']) u k := by
    refine congrArg (fun y => (core_arithmetic_eq_of_matrix_zmod_lem s t u k).core_arithmetic_mem_lem_676 y (core_arithmetic_eq_of_matrix_zmod_lem s t u k).wt (core_arithmetic_eq_of_matrix_zmod_lem s t u k).polynomial_rings_lt_lem_158) (funext ?_)
    rintro (l | l)
    · change t.d l + !₂[0, s + s'] = t.d l + !₂[0, s'] + !₂[0, s]
      ext i
      fin_cases i <;> simp [add_assoc, add_comm]
    · rfl
  have h₂ (a b : CoreArithmeticNs3752) (c c' : ℝ) (p : EuclideanPlaneR2) : (a.up c).mul ((b.up c').shift p) = (a.mul (b.shift p)).up (c + c') :=
    congrArg (fun w => { a.mul (b.shift p) with polynomial_rings_lt_lem_158 := w }) (add_add_add_comm ..)
  rw [convex_measure_eq_of_prime_lem_54, convex_measure_eq_of_prime_lem_54, convex_measure_eq_of_prime_lem_54, h₁, h₂, add_mul, neg_add]
  exact ((core_arithmetic_prop_lem_3928 (core_arithmetic_eq_lem_9442 s' t) (Loc.core_arithmetic_eq_lem_114 u) _).IsAbsExistsPred156.trans (core_arithmetic_prop_lem_3856 ..)).up _

theorem deriv_exists_of_mvpoly_poly_lem_14 (τ : TensorLiouvilleTellNs A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) : ∃ Y : CoreArithmeticNs3752, Y.T ≠ 0 ∧ Y.IsMatrixDetNeZeroPred8 F = τ.wittSubspaceDef_534 F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.TensorLiouvilleNs146 (coreArithmeticDef_1396 (polynomialRingsDef_20 A) Y) := by
  have h0 : (!₂[0, 0] : EuclideanPlaneR2) = 0 := by
    ext i
    fin_cases i <;> rfl
  by_cases h : (core_arithmetic_eq_of_matrix_zmod_lem 0 τ (polynomialRingsDef_20 A) fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α)).T = 0
  ·
    have h_le_hyp_8702 (ω x) : τ.T ω x = 0 := (core_arithmetic_eq_lem_21180 0 τ (Sum.rec x fun _ => ω)).symm.trans (congrFun h _)
    refine ⟨(CoreArithmeticNs3752.tensor_liouville_prop_lem_2 Unit τ.d).up (τ.wittSubspaceDef_534 F), Function.ne_iff.2 ⟨fun _ => (), ?_⟩, ?_, hτ,
      Loc.IsAbsExistsPred156 ⟨_, core_arithmetic_mem_lem_828 0, fun ω x => ?_, fun _ _ _ _ h => absurd rfl h⟩ fun l => Or.inr ⟨.inr l, rfl⟩⟩
    · exact (ite_eq_left fun _ _ => rfl).trans_ne one_ne_zero
    · simp [CoreArithmeticNs3752.exp_eq_lem_26, CoreArithmeticNs3752.log_card_eq_lem_20]
    · simp [h_le_hyp_8702]
  · have e := core_arithmetic_eq_lem_9442 0 τ
    rw [show τ.shift !₂[0, 0] = τ by simp only [TensorLiouvilleTellNs.shift, h0, add_zero]] at e
    refine ⟨_, h, ?_, ?_, e.IsAbsExistsPred156 fun l => Or.inr ⟨.inr (.inl l), ?_⟩⟩
    · rw [TensorLiouvilleTellNs.wittSubspaceDef_534, convex_measure_eq_of_prime_lem_54, CoreArithmeticNs3752.exp_eq_lem_26, zero_mul, neg_zero, add_zero]
    · rintro (l | l)
      · exact (congrArg norm ((congrArg _ h0).trans (add_zero _))).trans_le (hτ l)
      · exact norm_zero.trans_le hR
    · exact (congrArg _ h0).trans (add_zero _)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1648
