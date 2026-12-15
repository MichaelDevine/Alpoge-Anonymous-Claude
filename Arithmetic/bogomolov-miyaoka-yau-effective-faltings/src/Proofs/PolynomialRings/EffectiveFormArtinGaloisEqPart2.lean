import Proofs.ArtinGalois.EffectiveFormArtinGaloisExists
noncomputable section
namespace Arithmetic2.EffectiveForm
namespace PolynomialRingsNs154
open MvPolynomial V.SchemeSetting SearchHeights Encodable

theorem artin_galois_eq_lem_8756 {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (v : ℕ → R) (c : SearchProcedure) : c.val (fun i => f (v i)) = f (c.val v) := by
  unfold SearchProcedure.val
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, map_mul, map_list_prod, List.map_map]
  split_ifs <;> simp [Function.comp_def]

theorem mvpoly_poly_eq_lem_1990 {R : Type} [CommRing R] (v : ℕ → R) (c : SearchProcedure) :
    c.val v = aeval v (c.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  rw [← artin_galois_eq_lem_8756 (aeval (R := ℤ) v)]; simp only [aeval_X]

def matrixDef_316 (c : SearchProcedure) : SearchProcedure := c.map fun m => (m.1, m.2.map (2 * ·))

def nz (c : SearchProcedure) : SearchProcedure := ((matrixDef_316 c).map fun m => (m.1, 1 :: m.2)) ++ [(true, [])]

def artinGaloisDef_976 (l : List SearchProcedure) : SearchProcedure := l.foldr SearchProcedure.mul [(false, [])]

theorem polynomial_rings_eq_lem_6892 {R : Type} [CommRing R] (c : SearchProcedure) (v : ℕ → R) : (matrixDef_316 c).val v = c.val fun j => v (2 * j) := by
  simp [matrixDef_316, SearchProcedure.val, List.map_map, Function.comp_def]

theorem polynomial_rings_eq_lem_1942 {R : Type} [CommRing R] (c : SearchProcedure) (v : ℕ → R) : (nz c).val v = v 1 * (matrixDef_316 c).val v - 1 := by
  simp only [nz, SearchProcedure.val, List.map_append, List.sum_append, List.map_map, Function.comp_def, List.map_cons,
    List.prod_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_nil]
  rw [← List.sum_map_mul_left]
  simp only [mul_left_comm (v 1)]
  simp [sub_eq_add_neg]

theorem core_arithmetic_eq_lem_16074 (x y : ℕ → ℂ) (j : ℕ) : coreArithmeticDef_1216 x y (2 * j) = x j := by simp [coreArithmeticDef_1216]

theorem zmod_exists_lem_20 (x y : ℕ → ℂ) : coreArithmeticDef_1216 x y 1 = y 0 := by simp [coreArithmeticDef_1216]

theorem polynomial_rings_eq_lem_6368 (h : IsMvpolyPolyDerivIffPred) (l : List SearchProcedure) (x : ℕ → ℂ) :
    (artinGaloisDef_976 l).val x = (l.map fun c => c.val x).prod := by
  induction l with
  | nil => simp [artinGaloisDef_976, SearchProcedure.val]
  | cons c l ih =>
    simp only [artinGaloisDef_976, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [mvpoly_poly_eq_lem_1990, (h c _).2.2.1, map_mul, ← mvpoly_poly_eq_lem_1990, ← mvpoly_poly_eq_lem_1990, ih]

open scoped Classical in
def IsSubmoduleAbsExistsPred66 (E : List SearchProcedure) (x : ℕ → ℂ) : ℕ → List SearchProcedure
  | 0 => E
  | n + 1 => match (decode n : Option SearchProcedure) with
    | none => []
    | some c => if c.val x = 0 then [matrixDef_316 c] else [nz c]

theorem polynomial_rings_iff_lem_262 (c : SearchProcedure) (x : ℕ → ℂ) : IsLinearRecurrenceExistsPred2 [matrixDef_316 c] x ↔ c.val x = 0 := by
  simp only [IsLinearRecurrenceExistsPred2, List.mem_singleton, forall_eq, polynomial_rings_eq_lem_6892, core_arithmetic_eq_lem_16074, exists_const]

theorem mvpoly_poly_iff_lem_112 (c : SearchProcedure) (x : ℕ → ℂ) : IsLinearRecurrenceExistsPred2 [nz c] x ↔ c.val x ≠ 0 := by
  simp only [IsLinearRecurrenceExistsPred2, List.mem_singleton, forall_eq, polynomial_rings_eq_lem_1942, polynomial_rings_eq_lem_6892, core_arithmetic_eq_lem_16074, zmod_exists_lem_20]
  constructor
  · rintro ⟨y, hy⟩ h0
    rw [h0, mul_zero, zero_sub] at hy
    exact one_ne_zero (neg_eq_zero.mp hy)
  · intro h0
    exact ⟨fun _ => (c.val x)⁻¹, by simp [h0]⟩

end PolynomialRingsNs154
open MvPolynomial V.SchemeSetting SearchHeights Encodable PolynomialRingsNs154
open scoped Classical

theorem polynomial_rings_exists_lem_646 : IsArtinGaloisEqPred786 := by
  intro core_arithmetic_eq_lem_14920 IsMatrixLinearExistsPred212 matrix_linear_exists_lem_198 E x hx
  obtain ⟨N, hN⟩ : ∃ N, ¬∃ x', ∀ i ≤ N, IsLinearRecurrenceExistsPred2 (IsSubmoduleAbsExistsPred66 E x i) x' := by
    by_contra hc
    obtain ⟨x', hx'⟩ := matrix_linear_exists_lem_198 (IsSubmoduleAbsExistsPred66 E x) fun N => by
      by_contra h
      exact hc ⟨N, h⟩
    refine hx (IsMatrixLinearExistsPred212.shadow E x' x (fun p => ?_) (hx' 0))
    obtain ⟨r, hr, -⟩ := (core_arithmetic_eq_lem_14920.code [] []).2.2.2.2.2.2 p
    have key := hx' (encode r + 1)
    simp only [IsSubmoduleAbsExistsPred66, encodek] at key
    rw [← hr, ← mvpoly_poly_eq_lem_1990, ← mvpoly_poly_eq_lem_1990]
    split_ifs at key with h0
    · exact ⟨fun _ => h0, fun _ => (polynomial_rings_iff_lem_262 r x').mp key⟩
    · exact ⟨fun h1 => absurd h1 ((mvpoly_poly_iff_lem_112 r x').mp key), fun h1 => absurd h1 h0⟩
  let L : List SearchProcedure := (List.range N).filterMap fun n => (decode n : Option SearchProcedure)
  refine ⟨L.filter fun c => c.val x = 0, artinGaloisDef_976 (L.filter fun c => c.val x ≠ 0), ?_, ?_, ?_⟩
  · intro c hc
    simpa using (List.mem_filter.mp hc).2
  · rw [polynomial_rings_eq_lem_6368 core_arithmetic_eq_lem_14920.code]
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨c, hc, e⟩ := List.mem_map.mp h0
    exact (by simpa using (List.mem_filter.mp hc).2 : c.val x ≠ 0) e
  · intro x' hA hd hE
    refine hN ⟨x', fun i hi => ?_⟩
    cases i with
    | zero => exact hE
    | succ n =>
      simp only [IsSubmoduleAbsExistsPred66]
      cases h_exists_hyp_268 : (decode n : Option SearchProcedure) with
      | none => exact ⟨0, by simp⟩
      | some c =>
        have prop_fld_2202 : c ∈ L := List.mem_filterMap.mpr ⟨n, List.mem_range.mpr (by omega), h_exists_hyp_268⟩
        simp only
        split_ifs with h0
        · exact (polynomial_rings_iff_lem_262 c x').mpr (hA c (List.mem_filter.mpr ⟨prop_fld_2202, by simpa using h0⟩))
        · refine (mvpoly_poly_iff_lem_112 c x').mpr fun h1 => hd ?_
          rw [polynomial_rings_eq_lem_6368 core_arithmetic_eq_lem_14920.code]
          exact List.prod_eq_zero (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨prop_fld_2202, by simpa using h0⟩, h1⟩)

end Arithmetic2.EffectiveForm
