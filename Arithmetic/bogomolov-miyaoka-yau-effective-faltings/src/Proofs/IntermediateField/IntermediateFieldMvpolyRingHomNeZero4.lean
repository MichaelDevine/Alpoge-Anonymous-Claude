import Proofs.NumberField.NumberFieldMvpolySubfield

noncomputable section
namespace aux_sym_5167.AuxNs5494
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs903

variable {K F ι : Type} [Field K] [CharZero K] [Field F] [CharZero F] (x : ι → K) (y : ι → F)

theorem aeval_ne_zero_lem_27 {x : ι → K} {y : ι → F} (hxy : AuxNs3351 x y) {q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : aeval x q ≠ 0 := fun h => hq (hxy q h)

def subringDef_9 (hxy : AuxNs3351 x y) : Subring K where
  carrier := {f | ∃ p q : MvPolynomial ι ℤ, aeval y q ≠ 0 ∧ f = aeval x p / aeval x q}
  one_mem' := ⟨1, 1, by simp, by simp⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [map_mul, map_mul, mul_div_mul_comm]⟩
  add_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    refine ⟨p * q' + q * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_⟩
    rw [div_add_div _ _ (aeval_ne_zero_lem_27 hxy hq) (aeval_ne_zero_lem_27 hxy hq')]
    simp only [map_add, map_mul]
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩

open Classical in
def aux_sym_42 (f : K) : F :=
  if h : ∃ p q : MvPolynomial ι ℤ, aeval y q ≠ 0 ∧ f = aeval x p / aeval x q then
    aeval y h.choose / aeval y h.choose_spec.choose else 0

theorem aux_eq_lem_15499 {x : ι → K} {y : ι → F} (hxy : AuxNs3351 x y) {p q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : aux_sym_42 x y (aeval x p / aeval x q) = aeval y p / aeval y q := by
  have h : ∃ p' q' : MvPolynomial ι ℤ, aeval y q' ≠ 0 ∧ aeval x p / aeval x q = aeval x p' / aeval x q' :=
    ⟨p, q, hq, rfl⟩
  unfold aux_sym_42
  rw [dif_pos h]
  obtain ⟨hq', he⟩ := h.choose_spec.choose_spec
  set p' := h.choose
  set q' := h.choose_spec.choose
  rw [div_eq_div_iff (aeval_ne_zero_lem_27 hxy hq) (aeval_ne_zero_lem_27 hxy hq')] at he
  have h0 : aeval y (p * q' - p' * q) = 0 := hxy _ (by rw [map_sub, map_mul, map_mul, he, sub_self])
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
  rw [div_eq_div_iff hq' hq]
  exact h0.symm

def ringHomDef_118 (hxy : AuxNs3351 x y) : subringDef_9 x y hxy →+* F where
  toFun f := aux_sym_42 x y f
  map_one' := by
    have h := aux_eq_lem_15499 (p := 1) (q := 1) hxy (by simp)
    simpa using h
  map_zero' := by
    have h := aux_eq_lem_15499 (p := 0) (q := 1) hxy (by simp)
    simpa using h
  map_mul' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have h_step_55426 : aeval y (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    change aux_sym_42 x y (aeval x p / aeval x q * (aeval x p' / aeval x q')) =
      aux_sym_42 x y (aeval x p / aeval x q) * aux_sym_42 x y (aeval x p' / aeval x q')
    rw [← mul_div_mul_comm, ← map_mul, ← map_mul, aux_eq_lem_15499 hxy h_step_55426, aux_eq_lem_15499 hxy hq, aux_eq_lem_15499 hxy hq',
      map_mul, map_mul, mul_div_mul_comm]
  map_add' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have h_step_55426 : aeval y (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    change aux_sym_42 x y (aeval x p / aeval x q + aeval x p' / aeval x q') =
      aux_sym_42 x y (aeval x p / aeval x q) + aux_sym_42 x y (aeval x p' / aeval x q')
    rw [div_add_div _ _ (aeval_ne_zero_lem_27 hxy hq) (aeval_ne_zero_lem_27 hxy hq'), ← map_mul, ← map_mul, ← map_mul,
      ← map_add, aux_eq_lem_15499 hxy h_step_55426, aux_eq_lem_15499 hxy hq, aux_eq_lem_15499 hxy hq', div_add_div _ _ hq hq', map_add,
      map_mul, map_mul, map_mul]

def aux_sym_296 (hxy : AuxNs3351 x y) : AuxStruct13 K F := ⟨subringDef_9 x y hxy, ringHomDef_118 x y hxy⟩

theorem aeval_eq_of_mvpoly_lem_193 {x : ι → K} {y : ι → F} (hxy : AuxNs3351 x y) {p q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : (aux_sym_296 x y hxy).val (aeval x p / aeval x q) = aeval y p / aeval y q := by
  have hmem : aeval x p / aeval x q ∈ (aux_sym_296 x y hxy).A := ⟨p, q, hq, rfl⟩
  rw [AuxStruct13.val, dif_pos hmem]
  exact aux_eq_lem_15499 hxy hq

theorem aux_eq_lem_161 {x : ι → K} {y : ι → F} (hx : gen x = ⊤) (hxy : AuxNs3351 x y) :
    Subfield.closure ((aux_sym_296 x y hxy).A : Set K) = ⊤ := by
  set S := Subfield.closure ((aux_sym_296 x y hxy).A : Set K)
  let L : IntermediateField ℚ K := S.toIntermediateField fun q => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem S q
  have hL : gen x ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    refine Subfield.subset_closure ⟨X b, 1, by simp, by simp⟩
  rw [hx] at hL
  exact eq_top_iff.2 fun f _ => hL (IntermediateField.mem_top (x := f))

end AuxNs903

open AuxNs903 in
theorem aux_lem_10474 : AuxNs903 := by
  intro K F ι _ _ _ _ x y hx hxy
  refine ⟨aux_sym_296 x y hxy, fun b => ⟨X b, 1, by simp, by simp⟩, ?_, ?_, aux_eq_lem_161 hx hxy⟩
  · funext b
    have h := aeval_eq_of_mvpoly_lem_193 (p := X b) (q := 1) hxy (by simp)
    simpa using h
  · rintro _ ⟨p, q, hq, rfl⟩ aux_sym_6589
    rw [aeval_eq_of_mvpoly_lem_193 hxy hq] at aux_sym_6589
    have hp : aeval y p ≠ 0 := fun h => aux_sym_6589 (by rw [h, zero_div])
    exact ⟨q, p, hp, by rw [inv_div]⟩

end aux_sym_5167.AuxNs5494
