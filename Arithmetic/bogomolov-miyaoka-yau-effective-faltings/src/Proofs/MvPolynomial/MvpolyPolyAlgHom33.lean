import Proofs.General.AuxLemmas912

noncomputable section

open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyPolyNs55

open aux_sym_5167.aux_sym_7962.AuxNs1513

variable {R : Type} [CommRing R]

private def mvpolyPolyAlgHomDef_3 : AuxNs781 R ≃ₐ[R] Polynomial (MvPolynomial (Fin 2) R) :=
  (renameEquiv R (Equiv.swap (0 : Fin 3) 2)).trans (finSuccEquiv R 2)

private lemma poly_eq_lem_41 (P : AuxNs781 R) :
    (mvpolyPolyAlgHomDef_3 P).natDegree = degreeOf 2 P := by
  simp only [mvpolyPolyAlgHomDef_3, AlgEquiv.trans_apply, renameEquiv_apply]
  rw [natDegree_finSuccEquiv]
  have h := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 3) 2).injective 2
  rwa [Equiv.swap_apply_right] at h

private lemma coeff_finsupp_eq_lem_15 (P : AuxNs781 R) (i : ℕ) :
    ((mvpolyPolyAlgHomDef_3 P).coeff i).coeff 0 = P.coeff (Finsupp.single 2 i) := by
  simp only [mvpolyPolyAlgHomDef_3, AlgEquiv.trans_apply, renameEquiv_apply]
  rw [finSuccEquiv_coeff_coeff]
  have hs : (0 : Fin 2 →₀ ℕ).cons i = (Finsupp.single 2 i).mapDomain (Equiv.swap (0 : Fin 3) 2) := by
    rw [Finsupp.mapDomain_single, Equiv.swap_apply_right]
    ext j
    cases j using Fin.cases <;> simp
  rw [hs, coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 3) 2).injective]

private lemma poly_coeff_le_of_finsupp_lem {δ : ℕ} {G : AuxNs781 R} (hG : G.IsHomogeneous δ)
    (h1 : G.coeff (Finsupp.single 2 δ) = 1) :
    (mvpolyPolyAlgHomDef_3 G).coeff δ = 1 ∧ (mvpolyPolyAlgHomDef_3 G).natDegree ≤ δ := by
  refine ⟨?_, ?_⟩
  · have hh : ((mvpolyPolyAlgHomDef_3 G).coeff δ).IsHomogeneous 0 := by
      simp only [mvpolyPolyAlgHomDef_3, AlgEquiv.trans_apply, renameEquiv_apply]
      exact hG.rename_isHomogeneous.finSuccEquiv_coeff_isHomogeneous δ 0 (add_zero δ)
    ext m
    by_cases hm : m = 0
    · subst hm
      rw [coeff_finsupp_eq_lem_15, h1]
      simp
    · have h0 : (1 : MvPolynomial (Fin 2) R).coeff m = 0 := by
        rw [coeff_one]
        simp [Ne.symm hm]
      rw [h0]
      by_contra aux_sym_8036
      apply hm
      have hw := hh aux_sym_8036
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hw
      ext j
      have hj : m j ≤ m.sum fun _ e => e := by
        by_cases hj : j ∈ m.support
        · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hj
        · simp [Finsupp.notMem_support_iff.mp hj]
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
  · rw [poly_eq_lem_41]
    exact (degreeOf_le_totalDegree G 2).trans hG.totalDegree_le

private lemma lt_of_coeff_finsupp_lem {δ : ℕ} (hδ : 0 < δ) {G : AuxNs781 R} (hG : G.IsHomogeneous δ)
    (h1 : G.coeff (Finsupp.single 2 δ) = 1) (H : AuxNs781 R) :
    ∃ Q H₀ : AuxNs781 R, degreeOf 2 H₀ < δ ∧ H = G * Q + H₀ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨0, 0, by simpa using hδ, Subsingleton.elim _ _⟩
  obtain ⟨hc, hle⟩ := poly_coeff_le_of_finsupp_lem hG h1
  have hm : (mvpolyPolyAlgHomDef_3 G).Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one δ hle hc
  have aux_sym_8921 : (mvpolyPolyAlgHomDef_3 G).natDegree = δ :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  have aux_sym_8036 : mvpolyPolyAlgHomDef_3 G ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at aux_sym_8921
    omega
  set P := mvpolyPolyAlgHomDef_3 H
  refine ⟨mvpolyPolyAlgHomDef_3.symm (P /ₘ mvpolyPolyAlgHomDef_3 G), mvpolyPolyAlgHomDef_3.symm (P %ₘ mvpolyPolyAlgHomDef_3 G), ?_, ?_⟩
  · rw [← poly_eq_lem_41, AlgEquiv.apply_symm_apply, ← aux_sym_8921]
    exact Polynomial.natDegree_modByMonic_lt P hm aux_sym_8036
  · apply mvpolyPolyAlgHomDef_3.injective
    rw [map_add, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, add_comm]
    exact (Polynomial.modByMonic_add_div P (mvpolyPolyAlgHomDef_3 G)).symm

private lemma aux_eq_lem_11002 {δ : ℕ} {G : AuxNs781 R} (hG : G.IsHomogeneous δ)
    (Q : AuxNs781 R) (k : ℕ) :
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

private lemma aux_lt_lem_263 {δ n : ℕ} (hδ : 0 < δ) {P : AuxNs781 R}
    (hP : degreeOf 2 P < δ) : degreeOf 2 (homogeneousComponent n P) < δ := by
  rw [degreeOf_lt_iff hδ] at hP ⊢
  intro m hm
  apply hP m
  rw [mem_support_iff] at hm ⊢
  rw [coeff_homogeneousComponent] at hm
  intro h
  simp [h] at hm

theorem aux_lem_21029 {δ n : ℕ} (hδ : 0 < δ) {G H : AuxNs781 R} (hG : G.IsHomogeneous δ)
    (h1 : G.coeff (Finsupp.single 2 δ) = 1) (hH : H.IsHomogeneous n) :
    ∃ Q H₀ : AuxNs781 R, H₀.IsHomogeneous n ∧ degreeOf 2 H₀ < δ ∧ H = G * Q + H₀ := by
  rcases lt_or_ge n δ with hn | hn
  · exact ⟨0, H, hH, ((degreeOf_le_totalDegree H 2).trans hH.totalDegree_le).trans_lt hn,
      by simp⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨Q, H₀, hd, hQ⟩ := lt_of_coeff_finsupp_lem hδ hG h1 H
  refine ⟨homogeneousComponent k Q, homogeneousComponent (δ + k) H₀,
    homogeneousComponent_isHomogeneous _ _, aux_lt_lem_263 hδ hd, ?_⟩
  rw [← aux_eq_lem_11002 hG, ← map_add, ← hQ, homogeneousComponent_eq_self hH]

theorem aux_eq_lem_15941 [IsDomain R] {δ : ℕ} {G H₀ H₁ : AuxNs781 R}
    (h1 : G.coeff (Finsupp.single 2 δ) = 1) (h₀ : degreeOf 2 H₀ < δ) (h₁ : degreeOf 2 H₁ < δ)
    (hd : G ∣ H₀ - H₁) : H₀ = H₁ := by
  obtain ⟨Q, hQ⟩ := hd
  by_cases h_step_17208 : Q = 0
  · rw [h_step_17208, mul_zero] at hQ
    exact sub_eq_zero.mp hQ
  have h_step_41509 : G ≠ 0 := by
    intro h
    rw [h] at h1
    simp at h1
  have hmem : Finsupp.single 2 δ ∈ G.support := by
    rw [mem_support_iff, h1]
    exact one_ne_zero
  have hG : δ ≤ degreeOf 2 G := by simpa using monomial_le_degreeOf 2 hmem
  have hle := degreeOf_sub_le 2 H₀ H₁
  rw [hQ, degreeOf_mul_eq h_step_41509 h_step_17208] at hle
  have := max_lt h₀ h₁
  omega

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyPolyNs55
