module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs288.AuxNs4518
namespace AuxNs158.AuxNs2733

open MvPolynomial
open scoped Polynomial

variable {K : Type*} [Field K]

theorem coeff_eq_of_poly_lem_21 (p : K[X][X]) (j k : ℕ) :
    ((Polynomial.Bivariate.swap p).coeff j).coeff k = (p.coeff k).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, Polynomial.coeff_add, hf, hg]
    | monomial m r =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      by_cases hm : m = j <;> by_cases hn : n = k <;> simp [Polynomial.coeff_monomial, hm, hn]

theorem poly_eq_lem_77 (c : K[X]) :
    (c.map Polynomial.C - Polynomial.C c).natDegree = c.natDegree := by
  rw [Polynomial.natDegree_sub_C,
    Polynomial.natDegree_map_eq_of_injective (Polynomial.C_injective) c]

theorem poly_le_of_coeff_lem_5 {Φ : K[X][X]} {c : K[X]} {i : ℕ}
    (hi : Φ.coeff i = c) (hc : 0 < c.natDegree)
    (hdvd : Φ ∣ c.map Polynomial.C - Polynomial.C c) : c.natDegree ≤ Φ.natDegree := by
  classical
  set D : K[X][X] := c.map Polynomial.C - Polynomial.C c with hD
  obtain ⟨χ, hχ⟩ := hdvd
  have h_step_44953 : D.natDegree = c.natDegree := poly_eq_lem_77 c
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hlc : c.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hc0
  have h_step_27374 : D.leadingCoeff = Polynomial.C c.leadingCoeff := by
    rw [Polynomial.leadingCoeff, h_step_44953, hD, Polynomial.coeff_sub,
      Polynomial.coeff_C_of_ne_zero (Nat.pos_iff_ne_zero.mp hc), sub_zero, Polynomial.coeff_map]
    rfl
  have hD0 : D ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at h_step_44953; omega
  have h_step_33768 : Polynomial.Bivariate.swap D = -D := by
    rw [hD, map_sub, Polynomial.Bivariate.swap_C, Polynomial.Bivariate.swap_map_C, neg_sub]
  have h_step_6692 : Φ ≠ 0 := by rintro rfl; exact hD0 (by simpa using hχ)
  have h_step_30991 : χ ≠ 0 := by rintro rfl; exact hD0 (by simpa using hχ)
  have h_step_13946 : Polynomial.Bivariate.swap Φ ≠ 0 := by
    simpa using (Polynomial.Bivariate.swap (R := K)).injective.ne h_step_6692
  have h_step_29466 : Polynomial.Bivariate.swap χ ≠ 0 := by
    simpa using (Polynomial.Bivariate.swap (R := K)).injective.ne h_step_30991
  have h_step_37467 : c.natDegree ≤ (Polynomial.Bivariate.swap Φ).natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    intro h
    have := congrArg (fun q : K[X] => q.coeff i) h
    simp only [coeff_eq_of_poly_lem_21, hi, Polynomial.coeff_zero] at this
    exact hlc this
  have aux_sym_8200 : Polynomial.Bivariate.swap D =
      Polynomial.Bivariate.swap Φ * Polynomial.Bivariate.swap χ := by
    rw [hχ, map_mul]
  have h_step_23445 := congrArg Polynomial.natDegree aux_sym_8200
  rw [Polynomial.natDegree_mul h_step_13946 h_step_29466, h_step_33768, Polynomial.natDegree_neg, h_step_44953] at h_step_23445
  have h_step_17672 : (Polynomial.Bivariate.swap χ).natDegree = 0 := by omega
  set w := (Polynomial.Bivariate.swap χ).coeff 0 with hw
  have h_step_32879 : Polynomial.Bivariate.swap χ = Polynomial.C w :=
    Polynomial.eq_C_of_natDegree_eq_zero h_step_17672
  have hw0 : w ≠ 0 := by
    intro h; rw [h, map_zero] at h_step_32879; exact h_step_29466 h_step_32879
  have h_step_10083 := congrArg Polynomial.leadingCoeff aux_sym_8200
  rw [h_step_32879, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, h_step_33768,
    Polynomial.leadingCoeff_neg, h_step_27374] at h_step_10083
  have h_step_36184 : w.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree h_step_10083
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_C,
      Polynomial.natDegree_mul (Polynomial.leadingCoeff_ne_zero.mpr h_step_13946) hw0] at h1
    omega
  obtain ⟨e, he⟩ : ∃ e : K, w = Polynomial.C e := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero h_step_36184⟩
  have he0 : e ≠ 0 := by
    intro h; rw [h, map_zero] at he; exact hw0 he
  have h_step_24300 : χ = Polynomial.C (Polynomial.C e) := by
    rw [← Polynomial.Bivariate.swap_swap_apply χ, h_step_32879, he, Polynomial.Bivariate.swap_C_C]
  have hfin := congrArg Polynomial.natDegree hχ
  rw [h_step_24300, Polynomial.natDegree_mul_C (by simpa using he0), h_step_44953] at hfin
  exact hfin.le

end AuxNs158.AuxNs2733

end aux_sym_5167.AuxNs288.AuxNs4518
