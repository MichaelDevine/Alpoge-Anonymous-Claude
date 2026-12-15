import Proofs.PolynomialRings.PolynomialRingsNs1842AbelianHeightsLe

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs306

variable {K F ι : Type} [Field K] [CharZero K] [Field F] [CharZero F] (x : ι → K) (y : ι → F)

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 {x : ι → K} {y : ι → F} (hxy : Specialises x y) {q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : aeval x q ≠ 0 := fun h => hq (hxy q h)

def artinGaloisDef_378 (hxy : Specialises x y) : Subring K where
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
    rw [div_add_div _ _ (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hxy hq) (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hxy hq')]
    simp only [map_add, map_mul]
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩

open Classical in
def value_2 (f : K) : F :=
  if h : ∃ p q : MvPolynomial ι ℤ, aeval y q ≠ 0 ∧ f = aeval x p / aeval x q then
    aeval y h.choose / aeval y h.choose_spec.choose else 0

theorem core_arithmetic_eq_lem_24068 {x : ι → K} {y : ι → F} (hxy : Specialises x y) {p q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : value_2 x y (aeval x p / aeval x q) = aeval y p / aeval y q := by
  have h : ∃ p' q' : MvPolynomial ι ℤ, aeval y q' ≠ 0 ∧ aeval x p / aeval x q = aeval x p' / aeval x q' :=
    ⟨p, q, hq, rfl⟩
  unfold value_2
  rw [dif_pos h]
  obtain ⟨hq', he⟩ := h.choose_spec.choose_spec
  set p' := h.choose
  set q' := h.choose_spec.choose
  rw [div_eq_div_iff (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hxy hq) (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hxy hq')] at he
  have h0 : aeval y (p * q' - p' * q) = 0 := hxy _ (by rw [map_sub, map_mul, map_mul, he, sub_self])
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
  rw [div_eq_div_iff hq' hq]
  exact h0.symm

def mvpolyPolyDef_1042 (hxy : Specialises x y) : artinGaloisDef_378 x y hxy →+* F where
  toFun f := value_2 x y f
  map_one' := by
    have h := core_arithmetic_eq_lem_24068 (p := 1) (q := 1) hxy (by simp)
    simpa using h
  map_zero' := by
    have h := core_arithmetic_eq_lem_24068 (p := 0) (q := 1) hxy (by simp)
    simpa using h
  map_mul' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have h_step_hyp_62604 : aeval y (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    change value_2 x y (aeval x p / aeval x q * (aeval x p' / aeval x q')) =
      value_2 x y (aeval x p / aeval x q) * value_2 x y (aeval x p' / aeval x q')
    rw [← mul_div_mul_comm, ← map_mul, ← map_mul, core_arithmetic_eq_lem_24068 hxy h_step_hyp_62604, core_arithmetic_eq_lem_24068 hxy hq, core_arithmetic_eq_lem_24068 hxy hq',
      map_mul, map_mul, mul_div_mul_comm]
  map_add' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have h_step_hyp_62604 : aeval y (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    change value_2 x y (aeval x p / aeval x q + aeval x p' / aeval x q') =
      value_2 x y (aeval x p / aeval x q) + value_2 x y (aeval x p' / aeval x q')
    rw [div_add_div _ _ (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hxy hq) (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hxy hq'), ← map_mul, ← map_mul, ← map_mul,
      ← map_add, core_arithmetic_eq_lem_24068 hxy h_step_hyp_62604, core_arithmetic_eq_lem_24068 hxy hq, core_arithmetic_eq_lem_24068 hxy hq', div_add_div _ _ hq hq', map_add,
      map_mul, map_mul, map_mul]

def core_arithmetic_nonempty_lem (hxy : Specialises x y) : CoreArithmeticNs62 K F := ⟨artinGaloisDef_378 x y hxy, mvpolyPolyDef_1042 x y hxy⟩

theorem artin_galois_eq_of_mvpoly_poly_lem_332 {x : ι → K} {y : ι → F} (hxy : Specialises x y) {p q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : (core_arithmetic_nonempty_lem x y hxy).val (aeval x p / aeval x q) = aeval y p / aeval y q := by
  have hmem : aeval x p / aeval x q ∈ (core_arithmetic_nonempty_lem x y hxy).A := ⟨p, q, hq, rfl⟩
  rw [CoreArithmeticNs62.val, dif_pos hmem]
  exact core_arithmetic_eq_lem_24068 hxy hq

theorem abs_eq_lem_20 {x : ι → K} {y : ι → F} (hx : gen x = ⊤) (hxy : Specialises x y) :
    Subfield.closure ((core_arithmetic_nonempty_lem x y hxy).A : Set K) = ⊤ := by
  set S := Subfield.closure ((core_arithmetic_nonempty_lem x y hxy).A : Set K)
  let L : IntermediateField ℚ K := S.toIntermediateField fun q => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem S q
  have hL : gen x ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    refine Subfield.subset_closure ⟨X b, 1, by simp, by simp⟩
  rw [hx] at hL
  exact eq_top_iff.2 fun f _ => hL (IntermediateField.mem_top (x := f))

end ArtinGaloisNs306

open ArtinGaloisNs306 in
theorem artin_galois_eq_lem_3192 : ArtinGaloisNs306 := by
  intro K F ι _ _ _ _ x y hx hxy
  refine ⟨core_arithmetic_nonempty_lem x y hxy, fun b => ⟨X b, 1, by simp, by simp⟩, ?_, ?_, abs_eq_lem_20 hx hxy⟩
  · funext b
    have h := artin_galois_eq_of_mvpoly_poly_lem_332 (p := X b) (q := 1) hxy (by simp)
    simpa using h
  · rintro _ ⟨p, q, hq, rfl⟩ core_arithmetic_eq_lem_15176
    rw [artin_galois_eq_of_mvpoly_poly_lem_332 hxy hq] at core_arithmetic_eq_lem_15176
    have hp : aeval y p ≠ 0 := fun h => core_arithmetic_eq_lem_15176 (by rw [h, zero_div])
    exact ⟨q, p, hp, by rw [inv_div]⟩

end Arithmetic2.PolynomialRingsNs1842
