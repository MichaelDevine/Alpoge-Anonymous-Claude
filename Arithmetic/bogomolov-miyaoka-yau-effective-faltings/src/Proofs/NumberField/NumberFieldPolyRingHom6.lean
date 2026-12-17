module
public import Proofs.NumberField.NumberFieldMvpolyPoly53
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly89

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open NumberField aux_sym_4157 Polynomial
open scoped Polynomial.Bivariate

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]

def ringHomAlgHomDef_58 (x y : ∀ o, K o) (o : Ω) : (AuxNs2579 F H)[X][Y] →+* K o :=
  (aevalAeval (x o) (y o) : (F o)[X][Y] →ₐ[F o] K o).toRingHom.comp
    (mapRingHom (mapRingHom (AuxNs2579.aux_sym_42 o)))

theorem aux_eq_lem_9822 (x y : ∀ o, K o) (o : Ω) (P : (AuxNs2579 F H)[X][Y]) :
    ringHomAlgHomDef_58 x y o P = aevalAeval (x o) (y o) (P.map (mapRingHom (AuxNs2579.aux_sym_42 o))) := rfl

variable (F H) in
def AuxNs1696 (x y : ∀ o, K o) : Subring (∀ o, K o) where
  carrier := {w | ∃ P Q : (AuxNs2579 F H)[X][Y], ∀ o,
    ringHomAlgHomDef_58 x y o Q ≠ 0 ∧ w o * ringHomAlgHomDef_58 x y o Q = ringHomAlgHomDef_58 x y o P}
  zero_mem' := ⟨0, 1, fun o => by simp⟩
  one_mem' := ⟨1, 1, fun o => by simp⟩
  neg_mem' := fun ⟨P, Q, h⟩ => ⟨-P, Q, fun o => ⟨(h o).1, by simp [(h o).2]⟩⟩
  mul_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', h'⟩ => ⟨P * P', Q * Q', fun o =>
    ⟨by rw [map_mul]; exact mul_ne_zero (h o).1 (h' o).1, by
      rw [map_mul, map_mul, ← (h o).2, ← (h' o).2, Pi.mul_apply]; ring⟩⟩
  add_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', h'⟩ => ⟨P * Q' + P' * Q, Q * Q', fun o =>
    ⟨by rw [map_mul]; exact mul_ne_zero (h o).1 (h' o).1, by
      rw [map_add, map_mul, map_mul, map_mul, ← (h o).2, ← (h' o).2, Pi.add_apply]; ring⟩⟩

namespace AuxNs1696

variable {x y : ∀ o, K o}

theorem aux_iff_lem_47 {w : ∀ o, K o} : w ∈ AuxNs1696 F H x y ↔ ∃ P Q : (AuxNs2579 F H)[X][Y], ∀ o,
    ringHomAlgHomDef_58 x y o Q ≠ 0 ∧ w o * ringHomAlgHomDef_58 x y o Q = ringHomAlgHomDef_58 x y o P := Iff.rfl

@[simp] theorem alg_hom_eq_lem_359 (o : Ω) (c : AuxNs2579 F H) :
    ringHomAlgHomDef_58 x y o (C (C c)) = algebraMap (F o) (K o) (c.1 o) := by
  simp [aux_eq_lem_9822]

@[simp] theorem aux_eq_lem_5027 (o : Ω) : ringHomAlgHomDef_58 (F := F) (H := H) x y o (C X) = x o := by
  simp [aux_eq_lem_9822]

@[simp] theorem aux_eq_lem_13576 (o : Ω) : ringHomAlgHomDef_58 (F := F) (H := H) x y o X = y o := by
  simp [aux_eq_lem_9822]

private def aux_decl_155 (p : Ω → Prop) [DecidablePred p] : AuxNs2579 F H :=
  ⟨fun o => if p o then 1 else 0, AuxNs2579.aux_mem_lem_2311 (fun _ : Unit => 1) fun o => by
    by_cases h : p o <;> simp [h]⟩

private theorem aux_eq_lem_3801 (p : Ω → Prop) [DecidablePred p] (o : Ω) :
    ringHomAlgHomDef_58 x y o (C (C (aux_decl_155 (F := F) (H := H) p))) = if p o then 1 else 0 := by
  by_cases h : p o <;> simp [aux_decl_155, h]

private theorem mem_of_poly_ring_hom_lem_3 {R A : Type*} [Ring R] [CommRing A] (S : Subring R) (f : A[X] →+* R)
    (hC : ∀ a, f (C a) ∈ S) (hX : f X ∈ S) (p : A[X]) : f p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul]; exact mul_mem h hX

theorem aux_lem_80 (P : (AuxNs2579 F H)[X][Y]) : (fun o => ringHomAlgHomDef_58 x y o P) ∈ AuxNs1696 F H x y :=
  ⟨P, 1, fun o => by simp⟩

theorem aux_sym_5914 (c : AuxNs2579 F H) :
    (fun o => algebraMap (F o) (K o) (c.1 o)) ∈ AuxNs1696 F H x y := by
  simpa using aux_lem_80 (x := x) (y := y) (C (C c))

private theorem aux_mem_lem_1932 (p : Ω → Prop) [DecidablePred p] :
    (fun o => if p o then (1 : K o) else 0) ∈ AuxNs1696 F H x y := by
  convert aux_lem_80 (x := x) (y := y) (C (C (aux_decl_155 (F := F) (H := H) p))) using 1
  exact funext fun o => (aux_eq_lem_3801 p o).symm

theorem aux_lem_590 (c : AuxNs2579 F H) {w : ∀ o, K o} (hw : w ∈ AuxNs1696 F H x y) :
    (fun o => c.1 o • w o) ∈ AuxNs1696 F H x y := by
  convert mul_mem (aux_sym_5914 c) hw using 1
  exact funext fun o => Algebra.smul_def _ _

theorem aux_mem_lem_2094 : x ∈ AuxNs1696 F H x y := by
  simpa using aux_lem_80 (F := F) (H := H) (x := x) (y := y) (C X)

theorem aux_mem_lem_1963 : y ∈ AuxNs1696 F H x y := by
  simpa using aux_lem_80 (F := F) (H := H) (x := x) (y := y) X

theorem aux_lem_242 {w : ∀ o, K o} (hw : w ∈ AuxNs1696 F H x y) :
    (fun o => (w o)⁻¹) ∈ AuxNs1696 F H x y := by
  classical
  obtain ⟨P, Q, h⟩ := hw
  set e := C (C (aux_decl_155 (F := F) (H := H) fun o => w o = 0))
  refine ⟨(1 - e) * Q, P + e, fun o => ?_⟩
  have he : ringHomAlgHomDef_58 x y o e = if w o = 0 then 1 else 0 := aux_eq_lem_3801 _ o
  have hP := (h o).2
  by_cases hwo : w o = 0
  · have h_step_24241 : ringHomAlgHomDef_58 x y o P = 0 := by rw [← hP, hwo, zero_mul]
    simp [he, hwo, h_step_24241]
  · have h_step_24241 : ringHomAlgHomDef_58 x y o P ≠ 0 := hP ▸ mul_ne_zero hwo (h o).1
    simp only [map_add, map_mul, map_sub, map_one, he, hwo, ↓reduceIte, sub_zero, add_zero, one_mul]
    exact ⟨h_step_24241, by rw [← hP, ← mul_assoc, inv_mul_cancel₀ hwo, one_mul]⟩

theorem aux_lem_535 {w w' : ∀ o, K o} (hw : w ∈ AuxNs1696 F H x y) (hw' : w' ∈ AuxNs1696 F H x y) :
    (fun o => w o / w' o) ∈ AuxNs1696 F H x y := by
  convert mul_mem hw (aux_lem_242 hw') using 1
  exact funext fun o => div_eq_mul_inv _ _

theorem aux_mem_lem_1125 {u v : ∀ o, K o} (hu : u ∈ AuxNs1696 F H x y) (aux_sym_6589 : v ∈ AuxNs1696 F H x y)
    (P : (AuxNs2579 F H)[X][Y]) : (fun o => ringHomAlgHomDef_58 u v o P) ∈ AuxNs1696 F H x y := by
  let f : (AuxNs2579 F H)[X][Y] →+* ∀ o, K o := RingHom.pi fun o => ringHomAlgHomDef_58 u v o
  refine mem_of_poly_ring_hom_lem_3 _ f (fun p => mem_of_poly_ring_hom_lem_3 _ (f.comp C) (fun c => ?_) ?_ p) ?_ P
  · show (fun o => ringHomAlgHomDef_58 u v o (C (C c))) ∈ _
    simpa using aux_sym_5914 (x := x) (y := y) c
  · show (fun o => ringHomAlgHomDef_58 u v o (C X)) ∈ _
    simpa using hu
  · show (fun o => ringHomAlgHomDef_58 u v o X) ∈ _
    simpa using aux_sym_6589

theorem aux_le_lem_59 {u v : ∀ o, K o} (hu : u ∈ AuxNs1696 F H x y) (aux_sym_6589 : v ∈ AuxNs1696 F H x y) :
    AuxNs1696 F H u v ≤ AuxNs1696 F H x y := by
  rintro w ⟨P, Q, h⟩
  have hw : w = fun o => ringHomAlgHomDef_58 u v o P / ringHomAlgHomDef_58 u v o Q :=
    funext fun o => eq_div_of_mul_eq (h o).1 (h o).2
  rw [hw]
  exact aux_lem_535 (aux_mem_lem_1125 hu aux_sym_6589 P) (aux_mem_lem_1125 hu aux_sym_6589 Q)

theorem aux_lem_25495 {α : Type*} [Finite α] (w : α → ∀ o, K o) (hw : ∀ a, w a ∈ AuxNs1696 F H x y)
    (c : Ω → α) : (fun o => w (c o) o) ∈ AuxNs1696 F H x y := by
  classical
  obtain ⟨_⟩ := nonempty_fintype α
  have h : (fun o => w (c o) o) = ∑ a, (fun o => if c o = a then (1 : K o) else 0) * w a := by
    funext o
    simp [Finset.sum_apply, ite_mul]
  rw [h]
  exact sum_mem fun a _ => mul_mem (aux_mem_lem_1932 fun o => c o = a) (hw a)

theorem aux_lem_13370 {α : Type*} [Finite α] (w : α → ∀ o, K o)
    (hw : ∀ a, w a ∈ AuxNs1696 F H x y) :
    ∃ (P : α → (AuxNs2579 F H)[X][Y]) (Q : (AuxNs2579 F H)[X][Y]), ∀ o,
      ringHomAlgHomDef_58 x y o Q ≠ 0 ∧ ∀ a, w a o * ringHomAlgHomDef_58 x y o Q = ringHomAlgHomDef_58 x y o (P a) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype α
  choose P Q h using fun a => aux_iff_lem_47.mp (hw a)
  refine ⟨fun a => P a * ∏ b ∈ Finset.univ.erase a, Q b, ∏ b, Q b, fun o =>
    ⟨by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun b _ => (h b o).1, fun a => ?_⟩⟩
  rw [map_mul, map_prod, map_prod, ← (h a o).2,
    ← Finset.mul_prod_erase Finset.univ (fun b => ringHomAlgHomDef_58 x y o (Q b)) (Finset.mem_univ a), mul_assoc]

end AuxNs1696

end aux_sym_5167.aux_sym_3096
