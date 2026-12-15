import Proofs.SchemesCurves.HyperbolicHyperbolicFinite

open Polynomial

namespace Arithmetic2.Hyperbolic.PolynomialRingsNs334

variable {k : Type} [Field k] {n : ℕ}

def Bounded2 (j : ℕ) (P : Polynomial (MvPolynomial (Fin n) k)) : Prop :=
  ∀ r, (P.coeff r).totalDegree ≤ j * (P.natDegree - r)

theorem mvpoly_poly_nat_deg_le_lem_24 {P : Polynomial (MvPolynomial (Fin n) k)} (hP : P.Monic) :
    P.natDegree ≤ ((MvPolynomial.finSuccEquiv k n).symm P).totalDegree := by
  set f := (MvPolynomial.finSuccEquiv k n).symm P
  have hf : MvPolynomial.finSuccEquiv k n f = P := by simp [f]
  have h := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le f P.natDegree
    (by rw [hf, hP.coeff_natDegree]; exact one_ne_zero)
  rw [hf, hP.coeff_natDegree, MvPolynomial.totalDegree_one] at h
  omega

theorem mvpoly_poly_coeff_eq_zero_lem_50 {P : Polynomial (MvPolynomial (Fin n) k)} (r : ℕ) :
    (P.coeff r).totalDegree + r ≤ ((MvPolynomial.finSuccEquiv k n).symm P).totalDegree ∨
      P.coeff r = 0 := by
  by_cases h0 : P.coeff r = 0
  · exact Or.inr h0
  left
  set f := (MvPolynomial.finSuccEquiv k n).symm P
  have hf : MvPolynomial.finSuccEquiv k n f = P := by simp [f]
  have h := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le f r (by rw [hf]; exact h0)
  rwa [hf] at h

theorem mvpoly_poly_nat_deg_le_lem_18 {P : Polynomial (MvPolynomial (Fin n) k)} (hP : Bounded2 1 P) :
    ((MvPolynomial.finSuccEquiv k n).symm P).totalDegree ≤ P.natDegree := by
  set f := (MvPolynomial.finSuccEquiv k n).symm P
  have hf : MvPolynomial.finSuccEquiv k n f = P := by simp [f]
  refine Finset.sup_le fun s hs => ?_
  have hs' : (P.coeff (s 0)).coeff (Finsupp.tail s) ≠ 0 := by
    rw [← hf, MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
    exact MvPolynomial.mem_support_iff.mp hs
  have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hs')
  have h2 := hP (s 0)
  have h3 : s 0 ≤ P.natDegree := by
    by_contra h
    exact hs' (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp)
  have h4 : (s.sum fun _ e => e) = s 0 + ((Finsupp.tail s).sum fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fin.sum_univ_succ]
    simp [Finsupp.tail_apply]
  change (s.sum fun _ e => e) ≤ P.natDegree
  omega

theorem polynomial_rings_prop_of_mvpoly_poly_lem_252 {P : Polynomial (MvPolynomial (Fin n) k)}
    (hP : ((MvPolynomial.finSuccEquiv k n).symm P).totalDegree ≤ P.natDegree) : Bounded2 1 P := by
  intro r
  rcases mvpoly_poly_coeff_eq_zero_lem_50 (P := P) r with h | h
  · omega
  · simp [h]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_606 {Q B : Polynomial (MvPolynomial (Fin n) k)} (hQ : Q.Monic) (hB : B.Monic)
    (h : Bounded2 1 (Q * B)) : Bounded2 1 Q := by
  apply polynomial_rings_prop_of_mvpoly_poly_lem_252
  have hA := mvpoly_poly_nat_deg_le_lem_18 h
  have hB' := mvpoly_poly_nat_deg_le_lem_24 hB
  rw [map_mul, MvPolynomial.totalDegree_mul_of_isDomain (by simpa using hQ.ne_zero)
    (by simpa using hB.ne_zero),
    hQ.natDegree_mul hB] at hA
  omega

theorem polynomial_rings_iff_of_mvpoly_poly_lem_50 {j : ℕ} (hj : 0 < j) (P : Polynomial (MvPolynomial (Fin n) k)) :
    Bounded2 j P ↔ Bounded2 1 (expand _ j P) := by
  constructor
  · intro h m
    rw [coeff_expand hj, natDegree_expand]
    split_ifs with hm
    · obtain ⟨r, rfl⟩ := hm
      rw [Nat.mul_div_cancel_left _ hj]
      have := h r
      rw [Nat.mul_sub] at this
      rw [one_mul, Nat.mul_comm P.natDegree j]
      omega
    · simp
  · intro h r
    have := h (j * r)
    rw [mul_comm j r, coeff_expand_mul hj, natDegree_expand, one_mul] at this
    rw [Nat.mul_sub, mul_comm j P.natDegree, mul_comm j r]
    exact this

theorem polynomial_rings_prop_of_mvpoly_poly_lem_822 {Q B : Polynomial (MvPolynomial (Fin n) k)} (hQ : Q.Monic)
    (hB : B.Monic)
    (h : Bounded2 0 (Q * B)) : Bounded2 0 Q := by
  set m := Q.natDegree + 1
  have hm : 0 < m := Nat.succ_pos _
  let e : MvPolynomial (Fin n) k →+* MvPolynomial (Fin n) k := (MvPolynomial.expand m).toRingHom
  have hmul : Bounded2 1 ((Q.map e) * (B.map e)) := by
    intro r
    rw [← Polynomial.map_mul, coeff_map]
    have := h r
    simp only [zero_mul, Nat.le_zero] at this
    simp [e, MvPolynomial.totalDegree_expand, this]
  have hQ' := polynomial_rings_prop_of_mvpoly_poly_lem_606 (hQ.map e) (hB.map e) hmul
  intro r
  have := hQ' r
  rw [coeff_map, hQ.natDegree_map] at this
  simp only [e, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.totalDegree_expand]
    at this
  simp only [zero_mul, Nat.le_zero]
  by_contra coeff_ne_zero_of_val_lem
  have : m ≤ (Q.coeff r).totalDegree * m := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero coeff_ne_zero_of_val_lem)
  omega

theorem polynomial_rings_prop_of_mvpoly_poly_lem_492 {j : ℕ} {Q B : Polynomial (MvPolynomial (Fin n) k)} (hQ : Q.Monic)
    (hB : B.Monic)
    (h : Bounded2 j (Q * B)) : Bounded2 j Q := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact polynomial_rings_prop_of_mvpoly_poly_lem_822 hQ hB h
  rw [polynomial_rings_iff_of_mvpoly_poly_lem_50 hj] at h ⊢
  rw [map_mul] at h
  exact polynomial_rings_prop_of_mvpoly_poly_lem_606 (hQ.expand hj) (hB.expand hj) h

end Arithmetic2.Hyperbolic.PolynomialRingsNs334
