module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem poly_deriv_eq_of_mvpoly_lem_50 (f : ArtinGaloisNs444 p) (n : ℕ) :
    (f.sum fun j q => Polynomial.monomial j (pderiv 0 q)).coeff n = pderiv 0 (f.coeff n) := by
  rw [Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> first | rfl | simp [h] | simp_all

theorem deriv_coeff_eq_lem_52 (b : ℕ) (f : ArtinGaloisNs444 p) (n : ℕ) :
    (mvpolyPolyDerivDef_70 p b f).coeff n = pderiv 0 (f.coeff n) -
      C (b : CoreArithmeticNs2718 p) * X 1 ^ p * X 0 ^ (p - 1) * (f.coeff (n + 1) * ((n : MatrixLinearNs1918 p) + 1)) := by
  rw [mvpolyPolyDerivDef_70, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative, poly_deriv_eq_of_mvpoly_lem_50]

theorem poly_coeff_eq_lem_32 (b : ℕ) (f g : ArtinGaloisNs444 p) : mvpolyPolyDerivDef_70 p b (f + g) = mvpolyPolyDerivDef_70 p b f + mvpolyPolyDerivDef_70 p b g := by
  refine Polynomial.ext fun n => ?_
  simp only [deriv_coeff_eq_lem_52, Polynomial.coeff_add, map_add]
  ring

theorem poly_deriv_eq_lem_12 (b : ℕ) (f g : ArtinGaloisNs444 p) : mvpolyPolyDerivDef_70 p b (f * g) = mvpolyPolyDerivDef_70 p b f * g + f * mvpolyPolyDerivDef_70 p b g := by
  have hD : ((f * g).sum fun j q => Polynomial.monomial j (pderiv 0 q)) =
      (f.sum fun j q => Polynomial.monomial j (pderiv 0 q)) * g +
        f * (g.sum fun j q => Polynomial.monomial j (pderiv 0 q)) := by
    refine Polynomial.ext fun n => ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul, poly_deriv_eq_of_mvpoly_lem_50, map_sum, Derivation.leibniz,
      smul_eq_mul, Finset.sum_add_distrib]
    refine (add_comm _ _).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [mvpolyPolyDerivDef_70]
  rw [hD, Polynomial.derivative_mul]
  ring

theorem mvpoly_poly_weighted_homog_le_lem_4 (b : ℕ) (f : ArtinGaloisNs444 p) : (mvpolyPolyDerivDef_70 p b f).natDegree ≤ f.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [deriv_coeff_eq_lem_52, Polynomial.coeff_eq_zero_of_natDegree_lt hN,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < N + 1)]
  simp

end

theorem weighted_homog_deriv_prop_of_mvpoly_poly_lem_2 {R : Type*} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) :
    (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

theorem deriv_eq_zero_of_mvpoly_poly_lem_54 {R : Type*} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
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

theorem witt_subspace_eq_lem_2418 {a b E : ℕ} {f : ArtinGaloisNs444 p} (hf : IsWeightedHomogCoeffEqZeroPred p a b E f) : IsWeightedHomogCoeffEqZeroPred p a b (E - a) (mvpolyPolyDerivDef_70 p b f) := by
  have hp := (Fact.out : p.Prime).pos
  have hw0 : Arithmetic2.Roth.wt a b 0 = a := rfl
  intro j
  obtain ⟨h1, h2⟩ := hf j
  obtain ⟨h3, h4⟩ := hf (j + 1)
  have hsplit : p * (a + b) * (j + 1) = p * (a + b) * j + p * a + p * b := by ring
  have hpa : a ≤ p * a := Nat.le_mul_of_pos_left a hp
  rw [deriv_coeff_eq_lem_52]
  constructor
  · have hd : (pderiv 0 (f.coeff j)).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (E - a - p * (a + b) * j) := by
      have := weighted_homog_deriv_prop_of_mvpoly_poly_lem_2 h1 0
      rwa [hw0, Nat.sub_right_comm] at this
    by_cases hE : p * (a + b) * (j + 1) ≤ E
    · have hB : (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * X 0 ^ (p - 1) : MatrixLinearNs1918 p).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b)
          (p * b + (p - 1) * a) := by
        have := ((isWeightedHomogeneous_C (Arithmetic2.Roth.wt a b) (b : CoreArithmeticNs2718 p)).mul
          ((isWeightedHomogeneous_X (CoreArithmeticNs2718 p) (Arithmetic2.Roth.wt a b) 1).pow p)).mul
          ((isWeightedHomogeneous_X (CoreArithmeticNs2718 p) (Arithmetic2.Roth.wt a b) 0).pow (p - 1))
        simpa [Arithmetic2.Roth.wt, smul_eq_mul] using this
      have hn : ((j : MatrixLinearNs1918 p) + 1) = C ((j : CoreArithmeticNs2718 p) + 1) := by simp
      have hc : (f.coeff (j + 1) * ((j : MatrixLinearNs1918 p) + 1)).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b)
          (E - p * (a + b) * (j + 1)) := by
        rw [hn]
        simpa using h3.mul (isWeightedHomogeneous_C (Arithmetic2.Roth.wt a b) ((j : CoreArithmeticNs2718 p) + 1))
      have mvpoly_poly_tot_deg_le_lem_206 := hB.mul hc
      have hwt : p * b + (p - 1) * a + (E - p * (a + b) * (j + 1)) = E - a - p * (a + b) * j := by
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        have e1 : (q + 1) * (a + b) * (j + 1) = (q + 1) * (a + b) * j + (q + 1) * b + (q + 1 - 1) * a + a := by
          simp only [Nat.add_sub_cancel]; ring
        omega
      rw [hwt] at mvpoly_poly_tot_deg_le_lem_206
      exact (mem_weightedHomogeneousSubmodule _ _ _ _).1
        (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hd)
          ((mem_weightedHomogeneousSubmodule _ _ _ _).2 mvpoly_poly_tot_deg_le_lem_206))
    · rw [h4 (by omega), zero_mul, mul_zero, sub_zero]
      exact hd
  · intro hlt
    have matrix_linear_eq_lem_13028 : f.coeff (j + 1) = 0 := h4 (by omega)
    have h_step_hyp_21172 : pderiv 0 (f.coeff j) = 0 := by
      by_cases hE : E < p * (a + b) * j
      · rw [h2 hE, map_zero]
      · exact deriv_eq_zero_of_mvpoly_poly_lem_54 h1 0 (by rw [hw0]; omega)
    rw [h_step_hyp_21172, matrix_linear_eq_lem_13028]
    simp

end

theorem witt_subspace_eq_lem_2846 : IsPrimeNatDegLePred := fun _ _ _ b _ f g =>
  ⟨witt_subspace_eq_lem_2418, mvpoly_poly_weighted_homog_le_lem_4 b f, poly_deriv_eq_lem_12 b f g, poly_coeff_eq_lem_32 b f g⟩

end Arithmetic2.Roth.WittSubspaceNs1056
