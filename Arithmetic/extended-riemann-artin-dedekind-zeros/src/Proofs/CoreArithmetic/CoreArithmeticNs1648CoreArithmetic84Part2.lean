module

public import Proofs.CoreArithmetic.CoreArithmeticNs1648SumEq1424Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1648
open TensorLiouvilleTellNs
variable {A B : Type} (F : Flat) {R : ℝ}

def coreArithmeticDef_84 (Y : CoreArithmeticNs3752) : TensorLiouvilleTellNs Unit :=
  { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, polynomial_rings_lt_lem_158 := Y.polynomial_rings_lt_lem_158 }

def coreArithmeticDef_1396 (e : TensorLiouvilleTellNs A) (Y : CoreArithmeticNs3752) : TensorLiouvilleTellNs A := (e.mul (coreArithmeticDef_84 Y)).tensorLiouvilleDef_10 (·, ())

theorem core_arithmetic_eq_lem_18566 (e : TensorLiouvilleTellNs A) (Y : CoreArithmeticNs3752) (z) :
    (coreArithmeticDef_1396 e Y).witt_subspace_eq_lem_40 z = e.witt_subspace_eq_lem_40 (fun l => z (.inl l)) + Y.witt_subspace_eq_lem_40 fun v => z (.inr v) := by
  simp only [coreArithmeticDef_1396, TensorLiouvilleTellNs.witt_subspace_eq_lem_40, TensorLiouvilleTellNs.mul, TensorLiouvilleTellNs.tensorLiouvilleDef_10, coreArithmeticDef_84, CoreArithmeticNs3752.witt_subspace_eq_lem_40]; erw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _

theorem core_arithmetic_eq_lem_16680 (e : TensorLiouvilleTellNs A) (Y : CoreArithmeticNs3752) (c : ℝ) : (coreArithmeticDef_1396 e Y).up c = coreArithmeticDef_1396 (e.up c) Y := by
  simp only [coreArithmeticDef_1396, TensorLiouvilleTellNs.up, TensorLiouvilleTellNs.mul, TensorLiouvilleTellNs.tensorLiouvilleDef_10]; congr 1; ring

variable [Fintype A] [Fintype B]

theorem abs_lt_lem_32 (e : TensorLiouvilleTellNs A) (Y : CoreArithmeticNs3752) (f : TensorLiouvilleTellNs B) :
    ((coreArithmeticDef_1396 e Y).mul f).TensorLiouvilleNs146 (coreArithmeticDef_1396 (e.mul f) Y) := by
  refine TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro ((l | v) | l)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr v, rfl⟩, .inr ⟨.inl (.inr l), rfl⟩])
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun ω z => ?_)
    (fun ω z _ => le_of_eq ?_) <;>
    simp only [coreArithmeticDef_1396, TensorLiouvilleTellNs.witt_subspace_eq_lem_40, TensorLiouvilleTellNs.mul, TensorLiouvilleTellNs.tensorLiouvilleDef_10, coreArithmeticDef_84, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem abs_lt_lem_236 (f : TensorLiouvilleTellNs B) (e : TensorLiouvilleTellNs A) (Y : CoreArithmeticNs3752) :
    (f.mul (coreArithmeticDef_1396 e Y)).TensorLiouvilleNs146 (coreArithmeticDef_1396 (f.mul e) Y) := by
  refine TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem
    (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro (l | l | v)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩, .inr ⟨.inr v, rfl⟩])
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun ω z => ?_)
    (fun ω z _ => le_of_eq ?_) <;>
    simp only [coreArithmeticDef_1396, TensorLiouvilleTellNs.witt_subspace_eq_lem_40, TensorLiouvilleTellNs.mul, TensorLiouvilleTellNs.tensorLiouvilleDef_10, coreArithmeticDef_84, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem core_arithmetic_eq_lem_11366 {e e' : TensorLiouvilleTellNs A} (h : e.TensorLiouvilleNs146 e') (Y : CoreArithmeticNs3752) : (coreArithmeticDef_1396 e Y).TensorLiouvilleNs146 (coreArithmeticDef_1396 e' Y) :=
  (h.mul (TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _)).tensorLiouvilleDef_10 _

theorem core_arithmetic_prop_lem_3856 (s : ℝ) (t : TensorLiouvilleTellNs B) (Y : CoreArithmeticNs3752) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s (coreArithmeticDef_1396 t Y) u k).TensorLiouvilleNs146 ((core_arithmetic_eq_of_matrix_zmod_lem s t u k).mul (Y.shift !₂[0, s])) := by
  refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun z => ?_)
    (fun z _ => le_of_eq ?_)
  · simp [core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.mul, CoreArithmeticNs3752.shift, CoreArithmeticNs3752.core_arithmetic_mem_lem_676, coreArithmeticDef_1396, TensorLiouvilleTellNs.mul, TensorLiouvilleTellNs.tensorLiouvilleDef_10, coreArithmeticDef_84, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp only [core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.witt_subspace_eq_lem_40, CoreArithmeticNs3752.mul, CoreArithmeticNs3752.shift, CoreArithmeticNs3752.core_arithmetic_mem_lem_676, coreArithmeticDef_1396, TensorLiouvilleTellNs.mul, TensorLiouvilleTellNs.tensorLiouvilleDef_10, coreArithmeticDef_84]
    repeat erw [Fintype.sum_sum_type]
    exact (fun a b c p q r => by ring : ∀ a b c p q r : ℝ,
      a + b + c + (p + q + r) = a + c + b + (p + r + q)) _ _ _ _ _ _

theorem core_arithmetic_eq_zero_lem_368 (ω : A) (z) : (polynomialRingsDef_20 A).T ω z = polynomial_rings_prop_of_mvpoly_poly_lem_412 (z () = ω) := rfl

theorem core_arithmetic_eq_zero_lem_342 (z) : (polynomialRingsDef_20 A).witt_subspace_eq_lem_40 z = 0 := by simp [TensorLiouvilleTellNs.witt_subspace_eq_lem_40, polynomialRingsDef_20]

theorem core_arithmetic_eq_lem_21180 (s : ℝ) (τ : TensorLiouvilleTellNs A) (z) : (core_arithmetic_eq_of_matrix_zmod_lem s τ (polynomialRingsDef_20 A) fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  simp only [core_arithmetic_eq_of_matrix_zmod_lem, core_arithmetic_eq_zero_lem_368, mul_assoc, sum_eq_lem_2386]
  exact (Fintype.sum_eq_single (α := A) (z (.inr ())) fun β h => by
    rw [core_arithmetic_iff_lem_722 fun e => h e.symm, mul_zero]).trans
    ((congrArg (_ * ·) (core_arithmetic_eq_zero_lem_854 rfl)).trans (mul_one _))

theorem core_arithmetic_eq_lem_9442 (s : ℝ) (τ : TensorLiouvilleTellNs A) :
    (τ.shift !₂[0, s]).Loc (coreArithmeticDef_1396 (polynomialRingsDef_20 A) (core_arithmetic_eq_of_matrix_zmod_lem s τ (polynomialRingsDef_20 A) fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α))) := by
  let n : A → (A × ∀ l, τ.X l) → ∀ l,
      (coreArithmeticDef_1396 (polynomialRingsDef_20 A) (core_arithmetic_eq_of_matrix_zmod_lem s τ (polynomialRingsDef_20 A) fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α))).X l :=
    fun ω p l => match l with
      | Sum.inl () => ω | Sum.inr (Sum.inl l) => p.2 l | Sum.inr (Sum.inr ()) => p.1
  refine Loc.polynomial_rings_prop_of_matrix_lem (P := fun _ => A × ∀ l, τ.X l) n (fun _ p => τ.T p.1 p.2) (fun ω x' => ?_)
    (K := fun x x' => polynomial_rings_prop_of_mvpoly_poly_lem_412 (x' (Sum.inl ()) = x' (Sum.inr (Sum.inr ())) ∧
      ∀ l, x' (Sum.inr (Sum.inl l)) = x l)) ?_ (fun ω x => ?_) ?_
  · have hn : ∀ p, x' = n ω p ↔ x' (Sum.inl ()) = ω ∧
        p = (x' (Sum.inr (Sum.inr ())), fun l => x' (Sum.inr (Sum.inl l))) := by
      refine fun p => ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h, hp⟩ => ?_⟩
      subst hp; funext v; rcases v with ⟨⟩ | l | ⟨⟩
      exacts [h, rfl, rfl]
    rw [Fintype.sum_eq_single ((x' (Sum.inr (Sum.inr ())), fun l => x' (Sum.inr (Sum.inl l))) :
      A × ∀ l, τ.X l) fun p hp => by rw [core_arithmetic_iff_lem_722 fun h => hp ((hn p).1 h).2, zero_mul]]
    simp only [hn]
    exact congrArg₂ (· * ·) (congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext (and_iff_left rfl))).symm
      (core_arithmetic_eq_lem_21180 s τ fun v => x' (Sum.inr v))
  · refine core_arithmetic_mem_lem_1082 (J := Option τ.L) (fun | none => 0 | some l => τ.d l + !₂[0, s])
      (X' := (coreArithmeticDef_1396 (polynomialRingsDef_20 A) (core_arithmetic_eq_of_matrix_zmod_lem s τ (polynomialRingsDef_20 A) fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α))).X)
      (fun j x x' => match j with
        | none => x' (Sum.inl ()) = x' (Sum.inr (Sum.inr ()))
        | some l => x' (Sum.inr (Sum.inl l)) = x l)
      (fun j => ?_) (fun x x' => ?_)
    · rcases j with _ | l <;> intro x₁ x₂ x₁' x₂' h h'
      · simp only [h' (Sum.inl ()) rfl, h' (Sum.inr (Sum.inr ())) rfl]
      · simp only [h' (Sum.inr (Sum.inl l)) rfl, h l rfl]
    · simp [Option.forall]
  · erw [Fintype.sum_eq_single (ω, x) fun p hp => ?_]
    · show τ.T ω x = polynomial_rings_prop_of_mvpoly_poly_lem_412 (ω = ω ∧ ∀ l, x l = x l) * τ.T ω x
      rw [core_arithmetic_eq_zero_lem_854 (show ω = ω ∧ ∀ l, x l = x l from ⟨rfl, fun _ => rfl⟩), one_mul]
    · exact mul_eq_zero_of_left (core_arithmetic_iff_lem_722 fun h => hp (Prod.ext h.1.symm (funext h.2))) _
  · rintro ω x ⟨p1, p2⟩ - hK
    obtain ⟨rfl, h⟩ : ω = p1 ∧ ∀ l, p2 l = x l := core_arithmetic_iff_lem_216.1 hK
    obtain rfl := funext h
    refine le_of_eq ?_
    rw [core_arithmetic_eq_lem_18566]
    simp only [CoreArithmeticNs3752.witt_subspace_eq_lem_40, core_arithmetic_eq_of_matrix_zmod_lem, TensorLiouvilleTellNs.witt_subspace_eq_lem_40, TensorLiouvilleTellNs.shift, polynomialRingsDef_20]; erw [Fintype.sum_sum_type]
    simp [n]; rfl

theorem core_arithmetic_prop_lem_502 (s s' : ℝ) (t u : TensorLiouvilleTellNs A) :
    (mvpoly_poly_eq_lem_28 (s + s') t u).TensorLiouvilleNs146 ((mvpoly_poly_eq_lem_28 s (polynomialRingsDef_20 A) u).mul ((mvpoly_poly_eq_lem_28 s' t (polynomialRingsDef_20 A)).shift !₂[0, s])) := by
  have hl : (core_arithmetic_eq_of_matrix_zmod_lem (s + s') t u fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α)) =
      core_arithmetic_eq_of_matrix_zmod_lem s (t.shift !₂[0, s']) u fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α) := by
    have : !₂[0, s + s'] = !₂[0, s'] + !₂[0, s] := by ext i; fin_cases i <;> simp [add_comm]
    simp only [core_arithmetic_eq_of_matrix_zmod_lem, TensorLiouvilleTellNs.shift, this, add_assoc]; rfl
  have h := (((core_arithmetic_prop_lem_3928 (core_arithmetic_eq_lem_9442 s' t) (Loc.core_arithmetic_eq_lem_114 u) fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α)).IsAbsExistsPred156).trans
    (core_arithmetic_prop_lem_3856 s (polynomialRingsDef_20 A) _ u _)).up (-((s + s') * Real.log (Fintype.card A)))
  rw [← hl] at h
  rw [convex_measure_eq_of_prime_lem_54, convex_measure_eq_of_prime_lem_54, convex_measure_eq_of_prime_lem_54]
  convert h using 1
  simp only [CoreArithmeticNs3752.mul, CoreArithmeticNs3752.up, CoreArithmeticNs3752.shift, CoreArithmeticNs3752.core_arithmetic_mem_lem_676]; congr 1; ring

theorem deriv_exists_of_mvpoly_poly_lem_14 (τ : TensorLiouvilleTellNs A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) :
    ∃ Y : CoreArithmeticNs3752, Y.T ≠ 0 ∧ Y.IsMatrixDetNeZeroPred8 F = τ.wittSubspaceDef_534 F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.TensorLiouvilleNs146 (coreArithmeticDef_1396 (polynomialRingsDef_20 A) Y) := by
  have h0 : (!₂[0, 0] : EuclideanPlaneR2) = 0 := by ext i; fin_cases i <;> simp
  by_cases hT : (core_arithmetic_eq_of_matrix_zmod_lem 0 τ (polynomialRingsDef_20 A) fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α)).T = 0
  · have h_step_hyp_60502 : ∀ ω x, τ.T ω x = 0 := fun ω x => by
      simpa [core_arithmetic_eq_lem_21180] using congrFun hT (fun | Sum.inl l => x l | Sum.inr () => ω)
    refine ⟨(CoreArithmeticNs3752.tensor_liouville_prop_lem_2 Unit τ.d).up (τ.wittSubspaceDef_534 F), ?_, ?_, hτ,
      Loc.IsAbsExistsPred156 ?_ fun l => .inr ⟨.inr l, rfl⟩⟩
    · intro h; have := congrFun h fun _ => (); simp [CoreArithmeticNs3752.tensor_liouville_prop_lem_2, CoreArithmeticNs3752.up] at this
      exact one_ne_zero this
    · rw [CoreArithmeticNs3752.exp_eq_lem_26, CoreArithmeticNs3752.log_card_eq_lem_20]; simp
    · exact ⟨_, core_arithmetic_mem_lem_828 0, fun ω x => by simp [h_step_hyp_60502], fun _ _ _ _ h => absurd rfl h⟩
  · refine ⟨_, hT, by simp [TensorLiouvilleTellNs.wittSubspaceDef_534, convex_measure_eq_of_prime_lem_54, CoreArithmeticNs3752.exp_eq_lem_26], ?_, ?_⟩
    · rintro (l | ⟨⟩)
      · simpa [core_arithmetic_eq_of_matrix_zmod_lem, h0] using hτ l
      · show ‖(0 : EuclideanPlaneR2)‖ ≤ R; simpa using hR
    · have hs : τ.shift !₂[0, 0] = τ := by cases τ; simp [TensorLiouvilleTellNs.shift, h0]
      exact (hs ▸ core_arithmetic_eq_lem_9442 0 τ).IsAbsExistsPred156 fun  l =>
        .inr ⟨.inr (.inl l), show τ.d l + !₂[0, 0] = τ.d l by rw [h0, add_zero]⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1648
