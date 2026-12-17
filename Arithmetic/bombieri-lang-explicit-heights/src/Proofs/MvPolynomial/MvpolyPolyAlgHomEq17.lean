module
public import Proofs.MvPolynomial.MvpolyPolyMatrix120

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs3220

open MvPolynomial Polynomial

namespace AuxNs2040

attribute [local instance] MvPolynomial.gradedAlgebra

theorem finsupp_eq_lem_14 {q : ℕ} (i : ℕ) (s : Fin q →₀ ℕ) :
    (Finsupp.cons i s).degree = i + s.degree := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_succ]

theorem poly_of_mvpoly_coeff_lem {K : Type} [Field K] {q m : ℕ} {f : MvPolynomial (Fin (q + 1)) K}
    (hf : f.IsHomogeneous m) (h1 : f.coeff (Finsupp.single 0 m) = 1) :
    (finSuccEquiv K q f).Monic ∧ (finSuccEquiv K q f).natDegree = m := by
  have hle : (finSuccEquiv K q f).natDegree ≤ m := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    ext s
    rw [finSuccEquiv_coeff_coeff]
    simp
    by_contra aux_sym_8036
    have hd : (Finsupp.cons N s).degree = m := by
      rw [Finsupp.degree_eq_weight_one]; exact hf aux_sym_8036
    rw [finsupp_eq_lem_14] at hd
    omega
  have hc : (finSuccEquiv K q f).coeff m = 1 := by
    ext s
    rw [finSuccEquiv_coeff_coeff, MvPolynomial.coeff_one]
    by_cases hs : s = 0
    · subst hs
      have : (Finsupp.cons m (0 : Fin q →₀ ℕ)) = Finsupp.single 0 m := by
        ext i; cases i using Fin.cases <;> simp
      simp [this, h1]
    · simp only [Ne.symm hs, ite_false]
      by_contra aux_sym_8036
      have hd : (Finsupp.cons m s).degree = m := by
        rw [Finsupp.degree_eq_weight_one]; exact hf aux_sym_8036
      rw [finsupp_eq_lem_14] at hd
      have : s.degree = 0 := by omega
      exact hs ((Finsupp.degree_eq_zero_iff s).1 this)
  have h_step_16576 := Polynomial.monic_of_natDegree_le_of_coeff_eq_one m hle hc
  refine ⟨h_step_16576, le_antisymm hle ?_⟩
  exact Polynomial.le_natDegree_of_ne_zero (by simp [hc])

theorem mvpoly_eq_lem_140 {σ K : Type} [Field K] (p : MvPolynomial σ K) (n : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule σ K) p n : MvPolynomial σ K) = homogeneousComponent n p :=
  decomposition.decompose'_apply p n

theorem eq_of_mvpoly_lem_271 {σ K : Type} [Field K] {m D : ℕ} (p : MvPolynomial σ K)
    {φ : MvPolynomial σ K} (hφ : φ.IsHomogeneous m) (h_step_23288 : m ≤ D) :
    homogeneousComponent D (p * φ) = homogeneousComponent (D - m) p * φ := by
  have := DirectSum.coe_decompose_mul_of_right_mem_of_le (homogeneousSubmodule σ K) (a := p) (n := D)
    ((mem_homogeneousSubmodule m φ).2 hφ) h_step_23288
  rwa [mvpoly_eq_lem_140, mvpoly_eq_lem_140] at this

theorem of_mvpoly_lem_398 {K : Type} [Field K] {q D : ℕ} (j : ℕ) (hj : j ≤ D)
    (ρ : MvPolynomial (Fin q) K) :
    homogeneousComponent D (X 0 ^ j * rename Fin.succ ρ) =
      X 0 ^ j * rename Fin.succ (homogeneousComponent (D - j) ρ) := by
  have := DirectSum.coe_decompose_mul_of_left_mem_of_le (homogeneousSubmodule (Fin (q + 1)) K)
    (b := rename Fin.succ ρ) (n := D) ((mem_homogeneousSubmodule j _).2 (isHomogeneous_X_pow 0 j)) hj
  rwa [mvpoly_eq_lem_140, mvpoly_eq_lem_140, ← rename_homogeneousComponent] at this

theorem poly_eq_of_mvpoly_lem_27 {K : Type} [Field K] {q : ℕ} (ρ : MvPolynomial (Fin q) K) :
    finSuccEquiv K q (rename Fin.succ ρ) = Polynomial.C ρ := by
  have key : ((finSuccEquiv K q).toAlgHom.comp (rename Fin.succ)) = Polynomial.CAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [finSuccEquiv_X_succ]
  exact congrArg (fun F => F ρ) key

theorem aux_lem_33464 {K : Type} [Field K] {q m : ℕ} {f : MvPolynomial (Fin (q + 1)) K} (hm : 0 < m)
    (hf : f.IsHomogeneous m) (h1 : f.coeff (Finsupp.single 0 m) = 1) (g : MvPolynomial (Fin (q + 1)) K) :
    ∃ (h : MvPolynomial (Fin (q + 1)) K) (ρ : Fin m → MvPolynomial (Fin q) K),
      g = h * f + ∑ j : Fin m, X 0 ^ (j : ℕ) * rename Fin.succ (ρ j) := by
  obtain ⟨h_step_16576, aux_sym_8921⟩ := poly_of_mvpoly_coeff_lem hf h1
  set e := finSuccEquiv K q
  set F := e f
  set G := e g
  have aux_sym_2568 : F ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at aux_sym_8921
    omega
  have hlt : (G %ₘ F).natDegree < m := aux_sym_8921 ▸ Polynomial.natDegree_modByMonic_lt G h_step_16576 aux_sym_2568
  refine ⟨e.symm (G /ₘ F), fun j => (G %ₘ F).coeff j, ?_⟩
  have hsum : e.symm (G %ₘ F) = ∑ j : Fin m, X 0 ^ (j : ℕ) * rename Fin.succ ((G %ₘ F).coeff j) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (G %ₘ F) hlt]
    rw [map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, ← finSuccEquiv_X_zero, ← poly_eq_of_mvpoly_lem_27, AlgEquiv.symm_apply_apply,
      AlgEquiv.symm_apply_apply, mul_comm]
  calc g = e.symm G := (e.symm_apply_apply g).symm
    _ = e.symm (G %ₘ F + F * (G /ₘ F)) := by rw [Polynomial.modByMonic_add_div]
    _ = _ := by
      rw [map_add, map_mul, hsum, AlgEquiv.symm_apply_apply]
      ring

end AuxNs2040

theorem aux_lem_32724 : AuxNs2040 := by
  intro K _ q m D f g hm h_step_23288 hf h1 hg
  obtain ⟨h₀, ρ, aux_sym_2075⟩ := AuxNs2040.aux_lem_33464 hm hf h1 g
  refine ⟨homogeneousComponent (D - m) h₀, fun j => homogeneousComponent (D - j) (ρ j),
    fun j => homogeneousComponent_isHomogeneous _ _, ?_⟩
  calc g = homogeneousComponent D g := (homogeneousComponent_eq_self hg).symm
    _ = _ := by
      rw [aux_sym_2075, map_add, map_sum, AuxNs2040.eq_of_mvpoly_lem_271 h₀ hf h_step_23288]
      congr 1
      exact Finset.sum_congr rfl fun j _ =>
        AuxNs2040.of_mvpoly_lem_398 (j : ℕ) (by omega) (ρ j)

end aux_sym_5167.AuxNs409.AuxNs3220
