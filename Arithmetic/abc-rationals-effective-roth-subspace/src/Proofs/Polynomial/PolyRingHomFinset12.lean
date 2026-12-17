import Mathlib

noncomputable section

namespace aux_sym_4781

open Polynomial

section CommRing

variable {R : Type} [CommRing R]

def aux_decl_487 (u : R[X][X]) : R[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def auxDef_413 (G u : R[X][X]) : R[X][X] :=
  derivative G * aux_decl_487 u - aux_decl_487 G * derivative u

def polyDef_202 (G u : R[X][X]) : R[X][X] :=
  derivative G * auxDef_413 G u - u * auxDef_413 G (derivative G)

end CommRing

def polyDef_214 {K : Type} [Field K] (G u w : K[X][X]) : Prop := polyDef_202 G u = G * w

section CommRing

variable {R : Type} [CommRing R]

theorem aux_sym_3529 (u : R[X][X]) (i : ℕ) :
    (aux_decl_487 u).coeff i = derivative (u.coeff i) := by
  classical
  simp only [aux_decl_487, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

end CommRing

theorem poly_eq_zero_lem_9 {K : Type} [Field K] : aux_decl_487 (0 : K[X][X]) = 0 := by
  simp [aux_decl_487]

theorem eq_of_poly_lem_281 {R : Type} [CommRing R] (P Q : R[X][X]) :
    aux_decl_487 (P + Q) = aux_decl_487 P + aux_decl_487 Q := by
  ext1 i
  simp [aux_sym_3529]

section Field

variable {K : Type} [Field K]

theorem eq_of_poly_lem_263 (a b : K[X][X]) :
    aux_decl_487 (a * b) = aux_decl_487 a * b + a * aux_decl_487 b := by
  ext1 n
  simp [aux_sym_3529, coeff_mul, derivative_mul, Finset.sum_add_distrib]

theorem eq_of_poly_lem_219 (q : K[X]) : aux_decl_487 (C q) = C (derivative q) := by
  ext1 i
  rcases eq_or_ne i 0 with rfl | hi <;> simp [aux_sym_3529, coeff_C, *]

theorem poly_eq_zero_lem_3 (c : K) : aux_decl_487 (C (C c) : K[X][X]) = 0 := by
  rw [eq_of_poly_lem_219, derivative_C, map_zero]

end Field

theorem eq_of_poly_lem_309 {R : Type} [CommRing R] (c : R) (P : R[X][X]) :
    aux_decl_487 (C (C c) * P) = C (C c) * aux_decl_487 P := by
  ext1 i
  simp [aux_sym_3529, coeff_C_mul]

theorem poly_le_lem_121 {K : Type} [Field K] (Q : K[X][X]) :
    (aux_decl_487 Q).natDegree ≤ Q.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [aux_sym_3529, coeff_eq_zero_of_natDegree_lt hn, derivative_zero]

theorem eq_of_poly_ring_hom_lem_43 {R : Type} [CommRing R] {K : Type} [CommRing K] (φ : R →+* K)
    (u : R[X][X]) :
    (aux_decl_487 u).map (mapRingHom φ) = aux_decl_487 (u.map (mapRingHom φ)) := by
  ext1 i
  simp [aux_sym_3529, derivative_map]

section Field

variable {K : Type} [Field K]
variable (G : K[X][X])

private theorem sum_eq_of_poly_finset_lem_9 {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    aux_decl_487 (∑ i ∈ s, f i) = ∑ i ∈ s, aux_decl_487 (f i) := by
  ext1 n
  simp [aux_sym_3529, finsetSum_coeff]

theorem eq_of_poly_lem_230 (a b : K[X][X]) :
    auxDef_413 G (a + b) = auxDef_413 G a + auxDef_413 G b := by
  simp only [auxDef_413, eq_of_poly_lem_281, derivative_add]
  ring

theorem sum_eq_of_poly_finset_lem_6 {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    auxDef_413 G (∑ i ∈ s, f i) = ∑ i ∈ s, auxDef_413 G (f i) := by
  simp only [auxDef_413, sum_eq_of_poly_finset_lem_9, derivative_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]

theorem eq_of_poly_lem_165 (a b : K[X][X]) :
    auxDef_413 G (a * b) = auxDef_413 G a * b + a * auxDef_413 G b := by
  simp only [auxDef_413, eq_of_poly_lem_263, derivative_mul]
  ring

theorem eq_of_poly_lem_295 (q : K[X]) :
    auxDef_413 G (C q) = derivative G * C (derivative q) := by
  simp [auxDef_413, eq_of_poly_lem_219]

theorem aux_eq_zero_lem_1813 : auxDef_413 G 1 = 0 := by
  simpa using eq_of_poly_lem_295 G 1

theorem aux_eq_zero_lem_2047 : auxDef_413 G G = 0 := by
  rw [auxDef_413, mul_comm, sub_self]

end Field

section Field

variable {K : Type} [Field K]

theorem eq_of_poly_lem_234 (G u : K[X][X]) (c : K) :
    auxDef_413 G (C (C c) * u) = C (C c) * auxDef_413 G u := by
  simp only [auxDef_413, eq_of_poly_lem_309, derivative_C_mul]
  ring

theorem of_poly_ring_hom_lem_2 {L : Type} [Field L] (f : K →+* L) (G u : K[X][X]) :
    (auxDef_413 G u).map (mapRingHom f) =
      auxDef_413 (G.map (mapRingHom f)) (u.map (mapRingHom f)) := by
  simp [auxDef_413, derivative_map, eq_of_poly_ring_hom_lem_43]

end Field

section CommRing

variable {R : Type} [CommRing R]

theorem eq_of_poly_lem_140 (G P Q : R[X][X]) :
    polyDef_202 G (P + Q) = polyDef_202 G P + polyDef_202 G Q := by
  simp only [polyDef_202, auxDef_413, eq_of_poly_lem_281, derivative_add]
  ring

theorem eq_of_poly_lem_203 (G : R[X][X]) (c : R) (P : R[X][X]) :
    polyDef_202 G (C (C c) * P) = C (C c) * polyDef_202 G P := by
  simp only [polyDef_202, auxDef_413, eq_of_poly_lem_309, derivative_C_mul]
  ring

theorem sum_eq_of_poly_finset_lem_13 (G : R[X][X]) {ι : Type} (s : Finset ι) (v : ι → R) (m : ι → R[X][X]) :
    polyDef_202 G (∑ k ∈ s, C (C (v k)) * m k) = ∑ k ∈ s, C (C (v k)) * polyDef_202 G (m k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyDef_202, auxDef_413, aux_decl_487]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, eq_of_poly_lem_140, eq_of_poly_lem_203, ih]

theorem eq_zero_of_poly_lem_36 (G : R[X][X]) : polyDef_202 G (derivative G) = 0 := by
  rw [polyDef_202, mul_comm, sub_self]

theorem of_poly_ring_hom_lem_35 {K : Type} [CommRing K] (φ : R →+* K) (G u : R[X][X]) :
    (polyDef_202 G u).map (mapRingHom φ) =
      polyDef_202 (G.map (mapRingHom φ)) (u.map (mapRingHom φ)) := by
  simp [polyDef_202, auxDef_413, derivative_map, eq_of_poly_ring_hom_lem_43]

end CommRing

section Field

variable {K : Type} [Field K]

theorem of_poly_ring_hom_lem_22 {L : Type} [Field L] (f : K →+* L) {G u w : K[X][X]}
    (h : polyDef_214 G u w) :
    polyDef_214 (G.map (mapRingHom f)) (u.map (mapRingHom f)) (w.map (mapRingHom f)) := by
  unfold polyDef_214 at *
  rw [← of_poly_ring_hom_lem_35, h, Polynomial.map_mul]

theorem of_poly_lem_215 (G₁ G₂ : K[X][X]) :
    polyDef_214 (G₁ * G₂) (derivative G₁ * G₂)
      (-(2 * (derivative G₁ * derivative G₂ *
          (derivative G₂ * aux_decl_487 G₁ - aux_decl_487 G₂ * derivative G₁))) +
        derivative G₂ * auxDef_413 (G₁ * G₂) (derivative G₁) -
          derivative G₁ * auxDef_413 (G₁ * G₂) (derivative G₂)) := by
  simp only [polyDef_214, polyDef_202, auxDef_413, derivative_mul, derivative_add,
    eq_of_poly_lem_263, eq_of_poly_lem_281]
  ring

theorem ne_zero_of_poly_lem_36 {P : K[X][X]} (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : (P.natDegree : K) ≠ 0) : derivative P ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
  have h' := congrArg (coeff · m) h
  simp only [coeff_derivative, coeff_zero, ← hm, hP.coeff_natDegree, one_mul] at h'
  exact hc (by simpa [hm] using congrArg (coeff · 0) h')

end Field

end aux_sym_4781
