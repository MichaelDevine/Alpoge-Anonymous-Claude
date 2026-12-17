import Proofs.Matrix.MatrixDetTrace18
import Proofs.NumberField.NumberFieldDerivationMvpoly44

open aux_sym_4781.AuxNs5210
namespace AuxNs4304.AuxNs2639

open Finset Matrix

variable {R S : Type} [CommRing R] [CommRing S] {g M : ℕ} (l u : (Fin g → ℤ) × (Fin g → ℤ))

theorem aux_eq_lem_5677 (φ : R →+* S) (ζ : R) (y : auxDef_246 (Fin g) M → R) :
    φ (aux_sym_201 ζ y l u) = aux_sym_201 (φ ζ) (φ ∘ y) l u := by
  simp only [aux_sym_201, map_sum, map_mul, map_pow, Function.comp_apply]

theorem aux_lem_30958 (ζ c : R) (y : auxDef_246 (Fin g) M → R) :
    aux_sym_201 ζ (c • y) l u = c * aux_sym_201 ζ y l u := by
  simp only [aux_sym_201, mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem eq_of_matrix_complex_lem_35 (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : AuxNs628 Ω) :
    aux_sym_201 (complexExpDef_7 (1 / M ^ 2)) (aux_sym_1156 M Ω) l u = aux_decl_655 1 (aux_decl_185 M u) (matrixComplexDef_110 Ω)
      (aux_decl_185 M l) := by
  have := NeZero.mk hM
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℤ) ≠ 0 := NeZero.ne _
  obtain ⟨r, hr⟩ := aux_eq_lem_2996 (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show auxDef_12637 (0 : auxDef_246 (Fin g) M) = 0 from rfl, zero_add, zero_add] at hq
  have e : aux_decl_185 M l + aux_decl_185 M u = auxDef_9866 r + aux_sym_1429 q := by
    rw [aux_decl_185, aux_decl_185, ← smul_add, ← aux_eq_lem_5877, hq, aux_eq_lem_5877,
      aux_eq_lem_14980, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← aux_eq_lem_14743]
  have one {a b : Fin M} {x : ℤ} (d : (M : ℤ) ∣ (a : ℕ) + M * x - (b : ℕ)) : b = a := by
    have := (Int.modEq_iff_dvd.2 d).trans (Int.modEq_add_fac_self (a := (a : ℕ)) (t := x))
    exact Fin.ext ((Int.natCast_modEq_iff.1 this).eq_of_lt_of_lt b.2 a.2)
  have quotient (a : Fin M) (x : ℤ) : ((a : ℕ) + M * x) / M = x := by
    rw [Int.add_mul_ediv_left _ _ M₂, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _)
      (Int.ofNat_lt.2 a.2), zero_add]
  have f : (univ.filter fun r' : auxDef_246 (Fin g) M => aux_decl_141 M (l + u) (auxDef_12637 r')) =
    {r} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, fun r' b => ?_⟩
    · simp [hq]
    · have c := (mem_filter.1 b).2
      rw [hq] at c
      exact Prod.ext (funext fun i => one (c i).1) (funext fun i => one (c i).2)
  have q₁ : (fun i => (l + u).1 i / M) = q.1 := hq ▸ funext fun i => quotient (r.1 i) (q.1 i)
  have q₂ : (fun i => (l + u).2 i / M) = q.2 := hq ▸ funext fun i => quotient (r.2 i) (q.2 i)
  have power (n : ℤ) : complexExpDef_7 (1 / M ^ 2) ^ (n % (2 * M ^ 2)).toNat = complexExpDef_7 (n * (1 / M ^ 2)) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), ← eq_of_complex_lem_295,
      Int.emod_def]
    refine eq_of_complex_lem_233 (-(n / (2 * M ^ 2))) ?_
    generalize n / (2 * M ^ 2) = k
    push_cast
    field_simp
    ring
  rw [aux_sym_201, f, sum_singleton]
  simp only [q₁, q₂, power]
  rw [aux_decl_655, e, complex_eq_lem_394 h, ← aux_eq_lem_11303, ← eq_of_complex_lem_1045,
    ← mul_assoc, ← eq_of_complex_lem_1045, aux_sym_1156]
  congr 2
  rw [aux_eq_lem_14743 r, aux_decl_185, aux_decl_185, aux_eq_lem_8181,
    aux_eq_lem_14144, aux_eq_lem_14144, aux_eq_lem_11825,
    aux_eq_lem_11825,
    dotProduct_comm q.1 (auxDef_12637 r).2, dotProduct_comm q.2 (auxDef_12637 r).1]
  push_cast
  field_simp
  ring

end AuxNs4304.AuxNs2639
