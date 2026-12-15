import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open MvPolynomial

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.MatrixLinearNs1668

open Arithmetic2.MilnorWood.PolynomialRingsNs482

variable {R : Type} [CommRing R]

private def mvpolyPolyDegDef_2 : PolynomialRingsNs232 R ≃ₐ[R] Polynomial (MvPolynomial (Fin 2) R) :=
  (renameEquiv R (Equiv.swap (0 : Fin 3) 2)).trans (finSuccEquiv R 2)

private lemma deg_nat_deg_eq_lem_4 (P : PolynomialRingsNs232 R) :
    (mvpolyPolyDegDef_2 P).natDegree = degreeOf 2 P := by
  simp only [mvpolyPolyDegDef_2, AlgEquiv.trans_apply, renameEquiv_apply]
  rw [natDegree_finSuccEquiv]
  have h := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 3) 2).injective 2
  rwa [Equiv.swap_apply_right] at h

private lemma coeff_eq_lem_796 (P : PolynomialRingsNs232 R) (i : ℕ) :
    ((mvpolyPolyDegDef_2 P).coeff i).coeff 0 = P.coeff (Finsupp.single 2 i) := by
  simp only [mvpolyPolyDegDef_2, AlgEquiv.trans_apply, renameEquiv_apply]
  rw [finSuccEquiv_coeff_coeff]
  have hs : (0 : Fin 2 →₀ ℕ).cons i = (Finsupp.single 2 i).mapDomain (Equiv.swap (0 : Fin 3) 2) := by
    rw [Finsupp.mapDomain_single, Equiv.swap_apply_right]
    ext j
    cases j using Fin.cases <;> simp
  rw [hs, coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 3) 2).injective]

private lemma coeff_nat_deg_le_lem_104 {δ : ℕ} {G : PolynomialRingsNs232 R} (hG : G.IsHomogeneous δ)
    (h1 : G.coeff (Finsupp.single 2 δ) = 1) :
    (mvpolyPolyDegDef_2 G).coeff δ = 1 ∧ (mvpolyPolyDegDef_2 G).natDegree ≤ δ := by
  refine ⟨?_, ?_⟩
  · have hh : ((mvpolyPolyDegDef_2 G).coeff δ).IsHomogeneous 0 := by
      simp only [mvpolyPolyDegDef_2, AlgEquiv.trans_apply, renameEquiv_apply]
      exact hG.rename_isHomogeneous.finSuccEquiv_coeff_isHomogeneous δ 0 (add_zero δ)
    ext m
    by_cases hm : m = 0
    · subst hm
      rw [coeff_eq_lem_796, h1]
      simp
    · have h0 : (1 : MvPolynomial (Fin 2) R).coeff m = 0 := by
        rw [coeff_one]
        simp [Ne.symm hm]
      rw [h0]
      by_contra coeff_ne_zero_of_val_lem
      apply hm
      have hw := hh coeff_ne_zero_of_val_lem
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hw
      ext j
      have hj : m j ≤ m.sum fun _ e => e := by
        by_cases hj : j ∈ m.support
        · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hj
        · simp [Finsupp.notMem_support_iff.mp hj]
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
  · rw [deg_nat_deg_eq_lem_4]
    exact (degreeOf_le_totalDegree G 2).trans hG.totalDegree_le

private lemma deg_lt_of_coeff_lem {δ : ℕ} (hδ : 0 < δ) {G : PolynomialRingsNs232 R} (hG : G.IsHomogeneous δ)
    (h1 : G.coeff (Finsupp.single 2 δ) = 1) (H : PolynomialRingsNs232 R) :
    ∃ Q H₀ : PolynomialRingsNs232 R, degreeOf 2 H₀ < δ ∧ H = G * Q + H₀ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨0, 0, by simpa using hδ, Subsingleton.elim _ _⟩
  obtain ⟨hc, hle⟩ := coeff_nat_deg_le_lem_104 hG h1
  have hm : (mvpolyPolyDegDef_2 G).Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one δ hle hc
  have IsPolyCoeffNatDegLePred6 : (mvpolyPolyDegDef_2 G).natDegree = δ :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  have coeff_ne_zero_of_val_lem : mvpolyPolyDegDef_2 G ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at IsPolyCoeffNatDegLePred6
    omega
  set P := mvpolyPolyDegDef_2 H
  refine ⟨mvpolyPolyDegDef_2.symm (P /ₘ mvpolyPolyDegDef_2 G), mvpolyPolyDegDef_2.symm (P %ₘ mvpolyPolyDegDef_2 G), ?_, ?_⟩
  · rw [← deg_nat_deg_eq_lem_4, AlgEquiv.apply_symm_apply, ← IsPolyCoeffNatDegLePred6]
    exact Polynomial.natDegree_modByMonic_lt P hm coeff_ne_zero_of_val_lem
  · apply mvpolyPolyDegDef_2.injective
    rw [map_add, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, add_comm]
    exact (Polynomial.modByMonic_add_div P (mvpolyPolyDegDef_2 G)).symm

private lemma matrix_linear_eq_lem_9362 {δ : ℕ} {G : PolynomialRingsNs232 R} (hG : G.IsHomogeneous δ)
    (Q : PolynomialRingsNs232 R) (k : ℕ) :
    homogeneousComponent (δ + k) (G * Q) = G * homogeneousComponent k Q := by
  conv_lhs => rw [← sum_homogeneousComponent Q, Finset.mul_sum, map_sum]
  by_cases hk : k ∈ Finset.range (Q.totalDegree + 1)
  · rw [Finset.sum_eq_single k]
    · rw [homogeneousComponent_of_mem
        ((mem_homogeneousSubmodule _ _).2 (hG.mul (homogeneousComponent_isHomogeneous k Q)))]
      simp
    · intro j _ hj
      rw [homogeneousComponent_of_mem
        ((mem_homogeneousSubmodule _ _).2 (hG.mul (homogeneousComponent_isHomogeneous j Q)))]
      simp only [ite_eq_right_iff]
      intro h
      omega
    · intro h
      exact absurd hk h
  · rw [Finset.mem_range, not_lt] at hk
    rw [homogeneousComponent_eq_zero k Q (by omega), mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [homogeneousComponent_of_mem
      ((mem_homogeneousSubmodule _ _).2 (hG.mul (homogeneousComponent_isHomogeneous j Q)))]
    simp only [ite_eq_right_iff]
    intro h
    omega

private lemma deg_lt_lem_4 {δ n : ℕ} (hδ : 0 < δ) {P : PolynomialRingsNs232 R}
    (hP : degreeOf 2 P < δ) : degreeOf 2 (homogeneousComponent n P) < δ := by
  rw [degreeOf_lt_iff hδ] at hP ⊢
  intro m hm
  apply hP m
  rw [mem_support_iff] at hm ⊢
  rw [coeff_homogeneousComponent] at hm
  intro h
  simp [h] at hm

theorem nat_deg_exists_of_matrix_det_lem {δ n : ℕ} (hδ : 0 < δ) {G H : PolynomialRingsNs232 R} (hG : G.IsHomogeneous δ)
    (h1 : G.coeff (Finsupp.single 2 δ) = 1) (hH : H.IsHomogeneous n) :
    ∃ Q H₀ : PolynomialRingsNs232 R, H₀.IsHomogeneous n ∧ degreeOf 2 H₀ < δ ∧ H = G * Q + H₀ := by
  rcases lt_or_ge n δ with hn | hn
  · exact ⟨0, H, hH, ((degreeOf_le_totalDegree H 2).trans hH.totalDegree_le).trans_lt hn,
      by simp⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨Q, H₀, hd, hQ⟩ := deg_lt_of_coeff_lem hδ hG h1 H
  refine ⟨homogeneousComponent k Q, homogeneousComponent (δ + k) H₀,
    homogeneousComponent_isHomogeneous _ _, deg_lt_lem_4 hδ hd, ?_⟩
  rw [← matrix_linear_eq_lem_9362 hG, ← map_add, ← hQ, homogeneousComponent_eq_self hH]

theorem matrix_linear_eq_lem_13466 [IsDomain R] {δ : ℕ} {G H₀ H₁ : PolynomialRingsNs232 R}
    (h1 : G.coeff (Finsupp.single 2 δ) = 1) (h₀ : degreeOf 2 H₀ < δ) (h₁ : degreeOf 2 H₁ < δ)
    (hd : G ∣ H₀ - H₁) : H₀ = H₁ := by
  obtain ⟨Q, hQ⟩ := hd
  by_cases h_ne_zero_hyp_604 : Q = 0
  · rw [h_ne_zero_hyp_604, mul_zero] at hQ
    exact sub_eq_zero.mp hQ
  have h_ne_zero_hyp_1506 : G ≠ 0 := by
    intro h
    rw [h] at h1
    simp at h1
  have hmem : Finsupp.single 2 δ ∈ G.support := by
    rw [mem_support_iff, h1]
    exact one_ne_zero
  have hG : δ ≤ degreeOf 2 G := by simpa using monomial_le_degreeOf 2 hmem
  have hle := degreeOf_sub_le 2 H₀ H₁
  rw [hQ, degreeOf_mul_eq h_ne_zero_hyp_1506 h_ne_zero_hyp_604] at hle
  have := max_lt h₀ h₁
  omega

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.MatrixLinearNs1668
