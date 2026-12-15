module
public import Proofs.PolynomialRings.CurveReductionPolynomialRingsNs822
public import Proofs.ArtinGalois.CurveReductionAlgebraArtinGaloisNs2758

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open NumberField AbcStatement Polynomial
open scoped Polynomial.Bivariate

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]

def IsCoreArithmeticEqPred2526 (x y : ∀ o, K o) (o : Ω) : (PolynomialRingsNs822 F H)[X][Y] →+* K o :=
  (aevalAeval (x o) (y o) : (F o)[X][Y] →ₐ[F o] K o).toRingHom.comp
    (mapRingHom (mapRingHom (PolynomialRingsNs822.value_2 o)))

theorem core_arithmetic_eq_lem_15256 (x y : ∀ o, K o) (o : Ω) (P : (PolynomialRingsNs822 F H)[X][Y]) :
    IsCoreArithmeticEqPred2526 x y o P = aevalAeval (x o) (y o) (P.map (mapRingHom (PolynomialRingsNs822.value_2 o))) := rfl

variable (F H) in
def ArtinGaloisNs702 (x y : ∀ o, K o) : Subring (∀ o, K o) where
  carrier := {w | ∃ P Q : (PolynomialRingsNs822 F H)[X][Y], ∀ o,
    IsCoreArithmeticEqPred2526 x y o Q ≠ 0 ∧ w o * IsCoreArithmeticEqPred2526 x y o Q = IsCoreArithmeticEqPred2526 x y o P}
  zero_mem' := ⟨0, 1, fun o => by simp⟩
  one_mem' := ⟨1, 1, fun o => by simp⟩
  neg_mem' := fun ⟨P, Q, h⟩ => ⟨-P, Q, fun o => ⟨(h o).1, by simp [(h o).2]⟩⟩
  mul_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', h'⟩ => ⟨P * P', Q * Q', fun o =>
    ⟨by rw [map_mul]; exact mul_ne_zero (h o).1 (h' o).1, by
      rw [map_mul, map_mul, ← (h o).2, ← (h' o).2, Pi.mul_apply]; ring⟩⟩
  add_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', h'⟩ => ⟨P * Q' + P' * Q, Q * Q', fun o =>
    ⟨by rw [map_mul]; exact mul_ne_zero (h o).1 (h' o).1, by
      rw [map_add, map_mul, map_mul, map_mul, ← (h o).2, ← (h' o).2, Pi.add_apply]; ring⟩⟩

namespace ArtinGaloisNs702

variable {x y : ∀ o, K o}

theorem mvpoly_poly_weighted_homog_iff_lem {w : ∀ o, K o} : w ∈ ArtinGaloisNs702 F H x y ↔ ∃ P Q : (PolynomialRingsNs822 F H)[X][Y], ∀ o,
    IsCoreArithmeticEqPred2526 x y o Q ≠ 0 ∧ w o * IsCoreArithmeticEqPred2526 x y o Q = IsCoreArithmeticEqPred2526 x y o P := Iff.rfl

@[simp] theorem core_arithmetic_eq_lem_22402 (o : Ω) (c : PolynomialRingsNs822 F H) :
    IsCoreArithmeticEqPred2526 x y o (C (C c)) = algebraMap (F o) (K o) (c.1 o) := by
  simp [core_arithmetic_eq_lem_15256]

@[simp] theorem core_arithmetic_eq_lem_7776 (o : Ω) : IsCoreArithmeticEqPred2526 (F := F) (H := H) x y o (C X) = x o := by
  simp [core_arithmetic_eq_lem_15256]

@[simp] theorem core_arithmetic_eq_lem_21096 (o : Ω) : IsCoreArithmeticEqPred2526 (F := F) (H := H) x y o X = y o := by
  simp [core_arithmetic_eq_lem_15256]

private def convex_measure_prop_of_measurable_lem_4 (p : Ω → Prop) [DecidablePred p] : PolynomialRingsNs822 F H :=
  ⟨fun o => if p o then 1 else 0, PolynomialRingsNs822.polynomial_rings_mem_lem_540 (fun _ : Unit => 1) fun o => by
    by_cases h : p o <;> simp [h]⟩

private theorem core_arithmetic_prop_lem_868 (p : Ω → Prop) [DecidablePred p] (o : Ω) :
    IsCoreArithmeticEqPred2526 x y o (C (C (convex_measure_prop_of_measurable_lem_4 (F := F) (H := H) p))) = if p o then 1 else 0 := by
  by_cases h : p o <;> simp [convex_measure_prop_of_measurable_lem_4, h]

private theorem core_arithmetic_mem_lem_850 {R A : Type*} [Ring R] [CommRing A] (S : Subring R) (f : A[X] →+* R)
    (hC : ∀ a, f (C a) ∈ S) (hX : f X ∈ S) (p : A[X]) : f p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul]; exact mul_mem h hX

theorem core_arithmetic_le_lem_10 (P : (PolynomialRingsNs822 F H)[X][Y]) : (fun o => IsCoreArithmeticEqPred2526 x y o P) ∈ ArtinGaloisNs702 F H x y :=
  ⟨P, 1, fun o => by simp⟩

theorem artin_galois_mem_lem_718 (c : PolynomialRingsNs822 F H) :
    (fun o => algebraMap (F o) (K o) (c.1 o)) ∈ ArtinGaloisNs702 F H x y := by
  simpa using core_arithmetic_le_lem_10 (x := x) (y := y) (C (C c))

private theorem core_arithmetic_mem_lem_940 (p : Ω → Prop) [DecidablePred p] :
    (fun o => if p o then (1 : K o) else 0) ∈ ArtinGaloisNs702 F H x y := by
  convert core_arithmetic_le_lem_10 (x := x) (y := y) (C (C (convex_measure_prop_of_measurable_lem_4 (F := F) (H := H) p))) using 1
  exact funext fun o => (core_arithmetic_prop_lem_868 p o).symm

theorem artin_galois_mem_lem_26 (c : PolynomialRingsNs822 F H) {w : ∀ o, K o} (hw : w ∈ ArtinGaloisNs702 F H x y) :
    (fun o => c.1 o • w o) ∈ ArtinGaloisNs702 F H x y := by
  convert mul_mem (artin_galois_mem_lem_718 c) hw using 1
  exact funext fun o => Algebra.smul_def _ _

theorem core_arithmetic_mem_lem_1010 : x ∈ ArtinGaloisNs702 F H x y := by
  simpa using core_arithmetic_le_lem_10 (F := F) (H := H) (x := x) (y := y) (C X)

theorem core_arithmetic_mem_lem_960 : y ∈ ArtinGaloisNs702 F H x y := by
  simpa using core_arithmetic_le_lem_10 (F := F) (H := H) (x := x) (y := y) X

theorem convex_measure_mem_lem_6 {w : ∀ o, K o} (hw : w ∈ ArtinGaloisNs702 F H x y) :
    (fun o => (w o)⁻¹) ∈ ArtinGaloisNs702 F H x y := by
  classical
  obtain ⟨P, Q, h⟩ := hw
  set e := C (C (convex_measure_prop_of_measurable_lem_4 (F := F) (H := H) fun o => w o = 0))
  refine ⟨(1 - e) * Q, P + e, fun o => ?_⟩
  have he : IsCoreArithmeticEqPred2526 x y o e = if w o = 0 then 1 else 0 := core_arithmetic_prop_lem_868 _ o
  have hP := (h o).2
  by_cases hwo : w o = 0
  · have h_step_hyp_27410 : IsCoreArithmeticEqPred2526 x y o P = 0 := by rw [← hP, hwo, zero_mul]
    simp [he, hwo, h_step_hyp_27410]
  · have h_step_hyp_27410 : IsCoreArithmeticEqPred2526 x y o P ≠ 0 := hP ▸ mul_ne_zero hwo (h o).1
    simp only [map_add, map_mul, map_sub, map_one, he, hwo, ↓reduceIte, sub_zero, add_zero, one_mul]
    exact ⟨h_step_hyp_27410, by rw [← hP, ← mul_assoc, inv_mul_cancel₀ hwo, one_mul]⟩

theorem core_arithmetic_mem_lem_34 {w w' : ∀ o, K o} (hw : w ∈ ArtinGaloisNs702 F H x y) (hw' : w' ∈ ArtinGaloisNs702 F H x y) :
    (fun o => w o / w' o) ∈ ArtinGaloisNs702 F H x y := by
  convert mul_mem hw (convex_measure_mem_lem_6 hw') using 1
  exact funext fun o => div_eq_mul_inv _ _

theorem core_arithmetic_mem_lem_552 {u v : ∀ o, K o} (hu : u ∈ ArtinGaloisNs702 F H x y) (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs702 F H x y)
    (P : (PolynomialRingsNs822 F H)[X][Y]) : (fun o => IsCoreArithmeticEqPred2526 u v o P) ∈ ArtinGaloisNs702 F H x y := by
  let f : (PolynomialRingsNs822 F H)[X][Y] →+* ∀ o, K o := RingHom.pi fun o => IsCoreArithmeticEqPred2526 u v o
  refine core_arithmetic_mem_lem_850 _ f (fun p => core_arithmetic_mem_lem_850 _ (f.comp C) (fun c => ?_) ?_ p) ?_ P
  · show (fun o => IsCoreArithmeticEqPred2526 u v o (C (C c))) ∈ _
    simpa using artin_galois_mem_lem_718 (x := x) (y := y) c
  · show (fun o => IsCoreArithmeticEqPred2526 u v o (C X)) ∈ _
    simpa using hu
  · show (fun o => IsCoreArithmeticEqPred2526 u v o X) ∈ _
    simpa using core_arithmetic_eq_lem_15176

theorem core_arithmetic_le_lem_64 {u v : ∀ o, K o} (hu : u ∈ ArtinGaloisNs702 F H x y) (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs702 F H x y) :
    ArtinGaloisNs702 F H u v ≤ ArtinGaloisNs702 F H x y := by
  rintro w ⟨P, Q, h⟩
  have hw : w = fun o => IsCoreArithmeticEqPred2526 u v o P / IsCoreArithmeticEqPred2526 u v o Q :=
    funext fun o => eq_div_of_mul_eq (h o).1 (h o).2
  rw [hw]
  exact core_arithmetic_mem_lem_34 (core_arithmetic_mem_lem_552 hu core_arithmetic_eq_lem_15176 P) (core_arithmetic_mem_lem_552 hu core_arithmetic_eq_lem_15176 Q)

theorem schemes_curves_exists_lem_242 {α : Type*} [Finite α] (w : α → ∀ o, K o) (hw : ∀ a, w a ∈ ArtinGaloisNs702 F H x y)
    (c : Ω → α) : (fun o => w (c o) o) ∈ ArtinGaloisNs702 F H x y := by
  classical
  obtain ⟨_⟩ := nonempty_fintype α
  have h : (fun o => w (c o) o) = ∑ a, (fun o => if c o = a then (1 : K o) else 0) * w a := by
    funext o
    simp [Finset.sum_apply, ite_mul]
  rw [h]
  exact sum_mem fun a _ => mul_mem (core_arithmetic_mem_lem_940 fun o => c o = a) (hw a)

theorem card_exists_of_log_height_lem {α : Type*} [Finite α] (w : α → ∀ o, K o)
    (hw : ∀ a, w a ∈ ArtinGaloisNs702 F H x y) :
    ∃ (P : α → (PolynomialRingsNs822 F H)[X][Y]) (Q : (PolynomialRingsNs822 F H)[X][Y]), ∀ o,
      IsCoreArithmeticEqPred2526 x y o Q ≠ 0 ∧ ∀ a, w a o * IsCoreArithmeticEqPred2526 x y o Q = IsCoreArithmeticEqPred2526 x y o (P a) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype α
  choose P Q h using fun a => mvpoly_poly_weighted_homog_iff_lem.mp (hw a)
  refine ⟨fun a => P a * ∏ b ∈ Finset.univ.erase a, Q b, ∏ b, Q b, fun o =>
    ⟨by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun b _ => (h b o).1, fun a => ?_⟩⟩
  rw [map_mul, map_prod, map_prod, ← (h a o).2,
    ← Finset.mul_prod_erase Finset.univ (fun b => IsCoreArithmeticEqPred2526 x y o (Q b)) (Finset.mem_univ a), mul_assoc]

end ArtinGaloisNs702

end Arithmetic2.CurveReduction
