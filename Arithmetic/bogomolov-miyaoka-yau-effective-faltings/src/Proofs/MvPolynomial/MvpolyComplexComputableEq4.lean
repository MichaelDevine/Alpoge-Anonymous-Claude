import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix40
noncomputable section
namespace aux_sym_5167.aux_sym_7037
namespace MvpolyComplexNs
open MvPolynomial V.aux_sym_956 AuxNs5782 Encodable

theorem aux_eq_lem_13763 {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (v : ℕ → R) (c : AuxNs44) : c.val (fun i => f (v i)) = f (c.val v) := by
  unfold AuxNs44.val
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, map_mul, map_list_prod, List.map_map]
  split_ifs <;> simp [Function.comp_def]

theorem aeval_eq_lem_120 {R : Type} [CommRing R] (v : ℕ → R) (c : AuxNs44) :
    c.val v = aeval v (c.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  rw [← aux_eq_lem_13763 (aeval (R := ℤ) v)]; simp only [aeval_X]

def aux_sym_3228 (c : AuxNs44) : AuxNs44 := c.map fun m => (m.1, m.2.map (2 * ·))

def nz (c : AuxNs44) : AuxNs44 := ((aux_sym_3228 c).map fun m => (m.1, 1 :: m.2)) ++ [(true, [])]

def listDef_60 (l : List AuxNs44) : AuxNs44 := l.foldr AuxNs44.mul [(false, [])]

theorem aux_eq_lem_15444 {R : Type} [CommRing R] (c : AuxNs44) (v : ℕ → R) : (aux_sym_3228 c).val v = c.val fun j => v (2 * j) := by
  simp [aux_sym_3228, AuxNs44.val, List.map_map, Function.comp_def]

theorem aux_eq_lem_4553 {R : Type} [CommRing R] (c : AuxNs44) (v : ℕ → R) : (nz c).val v = v 1 * (aux_sym_3228 c).val v - 1 := by
  simp only [nz, AuxNs44.val, List.map_append, List.sum_append, List.map_map, Function.comp_def, List.map_cons,
    List.prod_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_nil]
  rw [← List.sum_map_mul_left]
  simp only [mul_left_comm (v 1)]
  simp [sub_eq_add_neg]

theorem eq_of_complex_lem_674 (x y : ℕ → ℂ) (j : ℕ) : aux_sym_4646 x y (2 * j) = x j := by simp [aux_sym_4646]

theorem aux_eq_lem_4154 (x y : ℕ → ℂ) : aux_sym_4646 x y 1 = y 0 := by simp [aux_sym_4646]

theorem prod_eq_of_complex_list_lem_4 (h : mvpolyCoeffMultisetDef) (l : List AuxNs44) (x : ℕ → ℂ) :
    (listDef_60 l).val x = (l.map fun c => c.val x).prod := by
  induction l with
  | nil => simp [listDef_60, AuxNs44.val]
  | cons c l ih =>
    simp only [listDef_60, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [aeval_eq_lem_120, (h c _).2.2.1, map_mul, ← aeval_eq_lem_120, ← aeval_eq_lem_120, ih]

open scoped Classical in
def auxDef_10440 (E : List AuxNs44) (x : ℕ → ℂ) : ℕ → List AuxNs44
  | 0 => E
  | n + 1 => match (decode n : Option AuxNs44) with
    | none => []
    | some c => if c.val x = 0 then [aux_sym_3228 c] else [nz c]

theorem iff_of_complex_lem_56 (c : AuxNs44) (x : ℕ → ℂ) : auxDef_258 [aux_sym_3228 c] x ↔ c.val x = 0 := by
  simp only [auxDef_258, List.mem_singleton, forall_eq, aux_eq_lem_15444, eq_of_complex_lem_674, exists_const]

theorem iff_of_complex_lem_83 (c : AuxNs44) (x : ℕ → ℂ) : auxDef_258 [nz c] x ↔ c.val x ≠ 0 := by
  simp only [auxDef_258, List.mem_singleton, forall_eq, aux_eq_lem_4553, aux_eq_lem_15444, eq_of_complex_lem_674, aux_eq_lem_4154]
  constructor
  · rintro ⟨y, hy⟩ h0
    rw [h0, mul_zero, zero_sub] at hy
    exact one_ne_zero (neg_eq_zero.mp hy)
  · intro h0
    exact ⟨fun _ => (c.val x)⁻¹, by simp [h0]⟩

end MvpolyComplexNs
open MvPolynomial V.aux_sym_956 AuxNs5782 Encodable MvpolyComplexNs
open scoped Classical

theorem aux_sym_8453 : auxDef_4809 := by
  intro aux_sym_6476 aux_sym_4070 aux_sym_1588 E x hx
  obtain ⟨N, hN⟩ : ∃ N, ¬∃ x', ∀ i ≤ N, auxDef_258 (auxDef_10440 E x i) x' := by
    by_contra hc
    obtain ⟨x', hx'⟩ := aux_sym_1588 (auxDef_10440 E x) fun N => by
      by_contra h
      exact hc ⟨N, h⟩
    refine hx (aux_sym_4070.shadow E x' x (fun p => ?_) (hx' 0))
    obtain ⟨r, hr, -⟩ := (aux_sym_6476.code [] []).2.2.2.2.2.2 p
    have key := hx' (encode r + 1)
    simp only [auxDef_10440, encodek] at key
    rw [← hr, ← aeval_eq_lem_120, ← aeval_eq_lem_120]
    split_ifs at key with h0
    · exact ⟨fun _ => h0, fun _ => (iff_of_complex_lem_56 r x').mp key⟩
    · exact ⟨fun h1 => absurd h1 ((iff_of_complex_lem_83 r x').mp key), fun h1 => absurd h1 h0⟩
  let L : List AuxNs44 := (List.range N).filterMap fun n => (decode n : Option AuxNs44)
  refine ⟨L.filter fun c => c.val x = 0, listDef_60 (L.filter fun c => c.val x ≠ 0), ?_, ?_, ?_⟩
  · intro c hc
    simpa using (List.mem_filter.mp hc).2
  · rw [prod_eq_of_complex_list_lem_4 aux_sym_6476.code]
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨c, hc, e⟩ := List.mem_map.mp h0
    exact (by simpa using (List.mem_filter.mp hc).2 : c.val x ≠ 0) e
  · intro x' hA hd hE
    refine hN ⟨x', fun i hi => ?_⟩
    cases i with
    | zero => exact hE
    | succ n =>
      simp only [auxDef_10440]
      cases h_step_31253 : (decode n : Option AuxNs44) with
      | none => exact ⟨0, by simp⟩
      | some c =>
        have aux_sym_10160 : c ∈ L := List.mem_filterMap.mpr ⟨n, List.mem_range.mpr (by omega), h_step_31253⟩
        simp only
        split_ifs with h0
        · exact (iff_of_complex_lem_56 c x').mpr (hA c (List.mem_filter.mpr ⟨aux_sym_10160, by simpa using h0⟩))
        · refine (iff_of_complex_lem_83 c x').mpr fun h1 => hd ?_
          rw [prod_eq_of_complex_list_lem_4 aux_sym_6476.code]
          exact List.prod_eq_zero (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨aux_sym_10160, by simpa using h0⟩, h1⟩)

end aux_sym_5167.aux_sym_7037
