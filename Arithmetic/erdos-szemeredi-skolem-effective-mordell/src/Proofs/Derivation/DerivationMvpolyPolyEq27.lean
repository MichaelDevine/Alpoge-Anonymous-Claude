module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem mvpoly_poly_eq_lem_64 (f : aux_sym_1448 p) (n : ℕ) :
    (f.sum fun j q => Polynomial.monomial j (pderiv 0 q)).coeff n = pderiv 0 (f.coeff n) := by
  rw [Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> first | rfl | simp [h] | simp_all

theorem mvpoly_coeff_eq_lem_49 (b : ℕ) (f : aux_sym_1448 p) (n : ℕ) :
    (mvpolyPolySumDef_10 p b f).coeff n = pderiv 0 (f.coeff n) -
      C (b : aux_sym_7328 p) * X 1 ^ p * X 0 ^ (p - 1) * (f.coeff (n + 1) * ((n : aux_sym_7579 p) + 1)) := by
  rw [mvpolyPolySumDef_10, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative, mvpoly_poly_eq_lem_64]

theorem aux_eq_lem_9748 (b : ℕ) (f g : aux_sym_1448 p) : mvpolyPolySumDef_10 p b (f + g) = mvpolyPolySumDef_10 p b f + mvpolyPolySumDef_10 p b g := by
  refine Polynomial.ext fun n => ?_
  simp only [mvpoly_coeff_eq_lem_49, Polynomial.coeff_add, map_add]
  ring

theorem aux_eq_lem_2312 (b : ℕ) (f g : aux_sym_1448 p) : mvpolyPolySumDef_10 p b (f * g) = mvpolyPolySumDef_10 p b f * g + f * mvpolyPolySumDef_10 p b g := by
  have hD : ((f * g).sum fun j q => Polynomial.monomial j (pderiv 0 q)) =
      (f.sum fun j q => Polynomial.monomial j (pderiv 0 q)) * g +
        f * (g.sum fun j q => Polynomial.monomial j (pderiv 0 q)) := by
    refine Polynomial.ext fun n => ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul, mvpoly_poly_eq_lem_64, map_sum, Derivation.leibniz,
      smul_eq_mul, Finset.sum_add_distrib]
    refine (add_comm _ _).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [mvpolyPolySumDef_10]
  rw [hD, Polynomial.derivative_mul]
  ring

theorem poly_le_lem_159 (b : ℕ) (f : aux_sym_1448 p) : (mvpolyPolySumDef_10 p b f).natDegree ≤ f.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [mvpoly_coeff_eq_lem_49, Polynomial.coeff_eq_zero_of_natDegree_lt hN,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < N + 1)]
  simp

end

theorem mvpoly_lem_309 {R : Type*} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) :
    (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

theorem mvpoly_eq_zero_lem_66 {R : Type*} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) (hn : n < w i) :
    pderiv i φ = 0 := by
  ext m
  rw [coeff_pderiv, MvPolynomial.coeff_zero]
  by_contra hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

section
variable {p : ℕ} [Fact p.Prime]

theorem aux_lem_22553 {a b E : ℕ} {f : aux_sym_1448 p} (hf : coeffDef_16 p a b E f) : coeffDef_16 p a b (E - a) (mvpolyPolySumDef_10 p b f) := by
  have hp := (Fact.out : p.Prime).pos
  have hw0 : aux_sym_5167.AuxNs191.wt a b 0 = a := rfl
  intro j
  obtain ⟨h1, h2⟩ := hf j
  obtain ⟨h3, h4⟩ := hf (j + 1)
  have hsplit : p * (a + b) * (j + 1) = p * (a + b) * j + p * a + p * b := by ring
  have hpa : a ≤ p * a := Nat.le_mul_of_pos_left a hp
  rw [mvpoly_coeff_eq_lem_49]
  constructor
  · have hd : (pderiv 0 (f.coeff j)).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (E - a - p * (a + b) * j) := by
      have := mvpoly_lem_309 h1 0
      rwa [hw0, Nat.sub_right_comm] at this
    by_cases hE : p * (a + b) * (j + 1) ≤ E
    · have hB : (C (b : aux_sym_7328 p) * X 1 ^ p * X 0 ^ (p - 1) : aux_sym_7579 p).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b)
          (p * b + (p - 1) * a) := by
        have := ((isWeightedHomogeneous_C (aux_sym_5167.AuxNs191.wt a b) (b : aux_sym_7328 p)).mul
          ((isWeightedHomogeneous_X (aux_sym_7328 p) (aux_sym_5167.AuxNs191.wt a b) 1).pow p)).mul
          ((isWeightedHomogeneous_X (aux_sym_7328 p) (aux_sym_5167.AuxNs191.wt a b) 0).pow (p - 1))
        simpa [aux_sym_5167.AuxNs191.wt, smul_eq_mul] using this
      have hn : ((j : aux_sym_7579 p) + 1) = C ((j : aux_sym_7328 p) + 1) := by simp
      have hc : (f.coeff (j + 1) * ((j : aux_sym_7579 p) + 1)).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b)
          (E - p * (a + b) * (j + 1)) := by
        rw [hn]
        simpa using h3.mul (isWeightedHomogeneous_C (aux_sym_5167.AuxNs191.wt a b) ((j : aux_sym_7328 p) + 1))
      have aux_sym_8200 := hB.mul hc
      have hwt : p * b + (p - 1) * a + (E - p * (a + b) * (j + 1)) = E - a - p * (a + b) * j := by
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        have e1 : (q + 1) * (a + b) * (j + 1) = (q + 1) * (a + b) * j + (q + 1) * b + (q + 1 - 1) * a + a := by
          simp only [Nat.add_sub_cancel]; ring
        omega
      rw [hwt] at aux_sym_8200
      exact (mem_weightedHomogeneousSubmodule _ _ _ _).1
        (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hd)
          ((mem_weightedHomogeneousSubmodule _ _ _ _).2 aux_sym_8200))
    · rw [h4 (by omega), zero_mul, mul_zero, sub_zero]
      exact hd
  · intro hlt
    have aux_sym_10234 : f.coeff (j + 1) = 0 := h4 (by omega)
    have h_step_18726 : pderiv 0 (f.coeff j) = 0 := by
      by_cases hE : E < p * (a + b) * j
      · rw [h2 hE, map_zero]
      · exact mvpoly_eq_zero_lem_66 h1 0 (by rw [hw0]; omega)
    rw [h_step_18726, aux_sym_10234]
    simp

end

theorem aux_lem_26769 : polyPrimeDef_10 := fun _ _ _ b _ f g =>
  ⟨aux_lem_22553, poly_le_lem_159 b f, aux_eq_lem_2312 b f g, aux_eq_lem_9748 b f g⟩

end aux_sym_5167.AuxNs191.aux_sym_9507
