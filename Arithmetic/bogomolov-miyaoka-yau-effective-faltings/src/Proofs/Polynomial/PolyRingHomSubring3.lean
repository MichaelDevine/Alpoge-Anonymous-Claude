import Proofs.Polynomial.PolySubmoduleIdealNeZero

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs6146
open Polynomial

variable {K Ω : Type} [Field K] [Field Ω] {B : Subring K} {g : B →+* Ω}

def aux_sym_1951 (g : B →+* Ω) (p : B[X]) : Prop := ∀ i, g (p.coeff i) = 0

theorem poly_eval_eq_lem_5 {x : K} (x0 : x ≠ 0) (q : B[X]) (h : eval₂ B.subtype x⁻¹ q = 1) :
    eval₂ B.subtype x (reflect q.natDegree q) = x ^ q.natDegree := by
  let _ : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero x0)
  have e := eval₂_reflect_mul_pow B.subtype x⁻¹ q.natDegree q le_rfl
  rw [h, invOf_eq_inv, inv_inv] at e
  calc eval₂ B.subtype x (reflect q.natDegree q)
      = eval₂ B.subtype x (reflect q.natDegree q) * x⁻¹ ^ q.natDegree * x ^ q.natDegree := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ x0, one_pow, mul_one]
    _ = x ^ q.natDegree := by rw [e, one_mul]

theorem reduce (hE : polyRingHomSubringDef B g) {x : K} (x0 : x ≠ 0) {p q : B[X]} (hp : aux_sym_1951 g p) (hq : aux_sym_1951 g q)
    (hpx : eval₂ B.subtype x p = 1) (h_step_14307 : eval₂ B.subtype x⁻¹ q = 1) (hd : q.natDegree ≤ p.natDegree)
    (hn : 0 < p.natDegree) :
    ∃ p' : B[X], aux_sym_1951 g p' ∧ eval₂ B.subtype x p' = 1 ∧ p'.natDegree < p.natDegree := by
  set n := p.natDegree
  set k := q.natDegree
  set s : B[X] := reflect k q - X ^ k
  have aux_sym_10903 : eval₂ B.subtype x s = 0 := by
    rw [eval₂_sub, poly_eval_eq_lem_5 x0 q h_step_14307, eval₂_X_pow, sub_self]
  set u : B := q.coeff 0 - 1
  have aux_sym_9835 : g u ≠ 0 := by simp [u, hq 0]
  set v : B := ⟨_, aux_decl_367 hE aux_sym_9835⟩
  have aux_sym_6921 : u * v = 1 := Subtype.ext (mul_inv_cancel₀ (aux_ne_zero_lem_180 aux_sym_9835))
  have sk : s.coeff k = u := by
    rw [coeff_sub, coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_X_pow_self]
  have aux_sym_5901 : s.natDegree ≤ k := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have rj : revAt k j = j := by rw [← revAtFun_eq]; exact ite_eq_right (by omega)
    rw [coeff_sub, coeff_reflect, rj,
      coeff_eq_zero_of_natDegree_lt hj, coeff_X_pow, ite_eq_right (by omega), sub_zero]
  set r : B[X] := X ^ (n - k) * s
  have aux_sym_1009 : r.coeff n = u := by
    rw [coeff_X_pow_mul', ite_eq_left (Nat.sub_le n k), show n - (n - k) = k by omega, sk]
  have h_step_32663 : r.natDegree ≤ n :=
    natDegree_mul_le.trans (by have := natDegree_X_pow_le (R := B) (n - k); omega)
  set c : B := p.coeff n * v
  refine ⟨p - C c * r, fun i => ?_, ?_, ?_⟩
  · rw [coeff_sub, coeff_C_mul, map_sub, map_mul, map_mul, hp i, hp n]
    ring
  · rw [eval₂_sub, eval₂_mul, eval₂_mul, aux_sym_10903, mul_zero, mul_zero, sub_zero, hpx]
  · have aux_sym_5441 : (p - C c * r).natDegree ≤ n :=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le _ _).trans h_step_32663))
    have cn : (p - C c * r).coeff n = 0 := by
      rw [coeff_sub, coeff_C_mul, aux_sym_1009, mul_assoc, mul_comm v u, aux_sym_6921, mul_one, sub_self]
    refine lt_of_le_of_ne aux_sym_5441 fun e => ?_
    have aux_sym_7933 : (p - C c * r).leadingCoeff = 0 := by rw [leadingCoeff, e, cn]
    rw [leadingCoeff_eq_zero] at aux_sym_7933
    rw [aux_sym_7933, natDegree_zero] at e
    omega

theorem aux_sym_363 {x : K} {p : B[X]} (hp : aux_sym_1951 g p) (hpx : eval₂ B.subtype x p = 1) (h0 : p.natDegree = 0) : False := by
  rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at hpx
  have e : p.coeff 0 = 1 := Subtype.ext hpx
  have z := hp 0
  rw [e, map_one] at z
  exact one_ne_zero z

theorem aux_sym_5 (hE : polyRingHomSubringDef B g) (N : ℕ) : ∀ x : K, x ≠ 0 → ∀ p q : B[X], aux_sym_1951 g p → aux_sym_1951 g q →
    eval₂ B.subtype x p = 1 → eval₂ B.subtype x⁻¹ q = 1 → p.natDegree + q.natDegree ≤ N → False := by
  induction N with
  | zero => intro x _ p q hp _ hpx _ hN; exact aux_sym_363 hp hpx (by omega)
  | succ N ih =>
    intro x x0 p q hp hq hpx h_step_14307 hN
    rcases le_total q.natDegree p.natDegree with h | h
    · rcases Nat.eq_zero_or_pos p.natDegree with h0 | h0
      · exact aux_sym_363 hp hpx h0
      · obtain ⟨p', h1, h2, h3⟩ := reduce hE x0 hp hq hpx h_step_14307 h h0
        exact ih x x0 p' q h1 hq h2 h_step_14307 (by omega)
    · rcases Nat.eq_zero_or_pos q.natDegree with h0 | h0
      · exact aux_sym_363 hq h_step_14307 h0
      · have h_step_1773 : eval₂ B.subtype x⁻¹⁻¹ p = 1 := by rwa [inv_inv]
        obtain ⟨q', h1, h2, h3⟩ := reduce hE (inv_ne_zero x0) hq hp h_step_14307 h_step_1773 h h0
        exact ih x x0 p q' hp h1 hpx h2 (by omega)

theorem val [IsAlgClosed Ω] (hE : polyRingHomSubringDef B g) {x : K} (x0 : x ≠ 0) : x ∈ B ∨ x⁻¹ ∈ B := by
  by_contra c
  rw [not_or] at c
  rcases aux_sym_144 hE x with ⟨ω, hω⟩ | ⟨p, hp, hpx⟩
  · exact c.1 (hE x ω hω)
  rcases aux_sym_144 hE x⁻¹ with ⟨ω, hω⟩ | ⟨q, hq, h_step_14307⟩
  · exact c.2 (hE _ ω hω)
  exact aux_sym_5 hE _ x x0 p q hp hq hpx h_step_14307 le_rfl

end aux_sym_5167.AuxNs99.AuxNs6146
