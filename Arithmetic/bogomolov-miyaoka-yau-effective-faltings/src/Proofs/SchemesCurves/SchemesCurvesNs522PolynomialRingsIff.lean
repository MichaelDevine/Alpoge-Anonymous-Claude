import Proofs.SchemesCurves.SchemesCurvesNs522CoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12

namespace SchemesCurvesNs528

theorem polynomial_rings_iff_of_mvpoly_poly_lem {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : IsSurjIffPred 𝒰 ℓ) {w w' : ∀ k, L k} : ℓ w = ℓ w' ↔ ∀ᶠ k in 𝒰, w k = w' k := by
  rw [← sub_eq_zero, ← map_sub, h.2]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem matrix_linear_ne_zero_lem_18 {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : IsSurjIffPred 𝒰 ℓ) {n : ℕ} {A : ∀ k, Fin n → L k} (hA : ∀ k, A k ≠ 0) : (fun i => ℓ fun k => A k i) ≠ 0 := by
  intro e
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => (h.2 _).1 (congrFun e i)).exists
  exact hA k (funext hk)

variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (h : Value2 q f a) (h' : Value2 q f b) : a = b := by
  obtain ⟨φ, f1, -⟩ := (core_arithmetic_eq_lem_13762.val_fld_1774 _ _ q).1
  exact ((f1 _ _).1 h).2.symm.trans ((f1 _ _).1 h').2

theorem ex (h : f ∈ localRing (sum_eq_lem_44 q)) : ∃ a, Value2 q f a := by
  obtain ⟨φ, f1, -⟩ := (core_arithmetic_eq_lem_13762.val_fld_1774 _ _ q).1
  exact ⟨_, (f1 _ _).2 ⟨h, rfl⟩⟩

theorem convex_measure_mem_lem_12 (h : Value2 q f a) : f ∈ localRing (sum_eq_lem_44 q) := by
  obtain ⟨φ, f1, -⟩ := (core_arithmetic_eq_lem_13762.val_fld_1774 _ _ q).1
  exact ((f1 _ _).1 h).1

theorem mvpoly_poly_iff_lem (h : Value2 q f a) : a ≠ 0 ↔ IsUnitAt (sum_eq_lem_44 q) f := by
  obtain ⟨φ, f1, f2⟩ := (core_arithmetic_eq_lem_13762.val_fld_1774 _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  exact f2 _

theorem mul (h : Value2 q f a) (h' : Value2 q g b) : Value2 q (f * g) (a * b) := by
  obtain ⟨φ, f1, -⟩ := (core_arithmetic_eq_lem_13762.val_fld_1774 _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  obtain ⟨m', rfl⟩ := (f1 _ _).1 h'
  exact (f1 _ _).2 ⟨mul_mem m m', map_mul φ ⟨f, m⟩ ⟨g, m'⟩⟩

theorem add (h : Value2 q f a) (h' : Value2 q g b) : Value2 q (f + g) (a + b) := by
  obtain ⟨φ, f1, -⟩ := (core_arithmetic_eq_lem_13762.val_fld_1774 _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  obtain ⟨m', rfl⟩ := (f1 _ _).1 h'
  exact (f1 _ _).2 ⟨add_mem m m', map_add φ ⟨f, m⟩ ⟨g, m'⟩⟩

theorem mvpoly_poly_eq_lem : Value2 q 1 1 := by
  obtain ⟨φ, f1, -⟩ := (core_arithmetic_eq_lem_13762.val_fld_1774 _ _ q).1
  exact (f1 _ _).2 ⟨one_mem _, map_one φ⟩

theorem pow (h : Value2 q f a) (n : ℕ) : Value2 q (f ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using mvpoly_poly_eq_lem
  | succ n ih => simpa [pow_succ] using mul ih h

theorem core_arithmetic_eq_lem_90 (h : Value2 q f a) (h0 : a ≠ 0) : Value2 q f⁻¹ a⁻¹ := by
  obtain ⟨linear_recurrence_eq_lem_96, -, m⟩ := (mvpoly_poly_iff_lem h).1 h0
  obtain ⟨b, hb⟩ := ex m
  have := mul h hb
  rw [mul_inv_cancel₀ linear_recurrence_eq_lem_96] at this
  rwa [← eq_inv_of_mul_eq_one_right (matrix_linear_eq_of_mvpoly_poly_lem_8 this mvpoly_poly_eq_lem)]

variable {y z : X}

theorem schemes_curves_eq_lem_1120 (h : IsUnitAt y f) (h' : IsUnitAt y g) : IsUnitAt y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, mul_inv f g ▸ mul_mem h.2.2 h'.2.2⟩

theorem matrix_det_eq_zero_lem_8 (h : IsUnitAt y f) : IsUnitAt y f⁻¹ := ⟨inv_ne_zero h.1, h.2.2, (inv_inv f).symm ▸ h.2.1⟩

theorem schemes_curves_eq_lem_2338 (s : z ⤳ y) (h : IsUnitAt y f) : IsUnitAt z f :=
  ⟨h.1, (core_arithmetic_eq_lem_13762.val_fld_3774 X).2.1 y z s h.2.1, (core_arithmetic_eq_lem_13762.val_fld_3774 X).2.1 y z s h.2.2⟩

end SchemesCurvesNs528

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
