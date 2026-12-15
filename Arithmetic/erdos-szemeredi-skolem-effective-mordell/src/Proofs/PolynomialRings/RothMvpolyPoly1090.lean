module
public import Proofs.WittSubspace.RothWittPrime20

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open MvPolynomial

def mvpolyPolyDef_1090 (R : Type) [CommRing R] : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  aeval ![Polynomial.X, 1]

variable {R : Type} [CommRing R]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_354 {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (mvpolyPolyDef_1090 R F).homogenize d = F :=
  Polynomial.homogenize_eq_of_isHomogeneous hF rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_512 {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h

theorem supp_coeff_mem_of_mvpoly_poly_lem_10 (F : MvPolynomial (Fin 2) R) (k : ℕ) :
    (mvpolyPolyDef_1090 R F).coeff k = ∑ m ∈ F.support, if m 0 = k then F.coeff m else 0 := by
  rw [mvpolyPolyDef_1090, aeval_def, eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases eq_or_ne (m 0) k with h | h
  · subst h
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  · simp [Fin.prod_univ_two, Polynomial.algebraMap_eq, h, h.symm]

theorem coeff_eq_of_mvpoly_poly_lem_280 {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    {k : ℕ} (hk : k ≤ d) :
    (mvpolyPolyDef_1090 R F).coeff k = F.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) := by
  have h := Polynomial.coeff_homogenize (mvpolyPolyDef_1090 R F) d
    (Finsupp.single 0 k + Finsupp.single 1 (d - k))
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_354 hF] at h
  rw [h]
  simp [Nat.add_sub_cancel' hk]

theorem nat_deg_le_of_mvpoly_poly_lem {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (mvpolyPolyDef_1090 R F).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [supp_coeff_mem_of_mvpoly_poly_lem_10]
  refine Finset.sum_eq_zero fun m hm => ?_
  have h := polynomial_rings_eq_of_mvpoly_poly_lem_512 hF hm
  rw [ite_eq_right_iff]
  intro
  omega

theorem polynomial_rings_eq_of_mvpoly_poly_lem_380 {F G : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    (hG : G.IsHomogeneous d) (h : mvpolyPolyDef_1090 R F = mvpolyPolyDef_1090 R G) : F = G := by
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_354 hF, ← polynomial_rings_eq_of_mvpoly_poly_lem_354 hG, h]

theorem mvpoly_poly_eq_of_nat_deg_lem (g : Polynomial R) {n : ℕ} (hn : g.natDegree ≤ n) :
    ∃ G : MvPolynomial (Fin 2) R, G.IsHomogeneous n ∧ mvpolyPolyDef_1090 R G = g :=
  ⟨g.homogenize n, Polynomial.isHomogeneous_homogenize g, Polynomial.aeval_homogenize_X_one g hn⟩

theorem coeff_eq_of_mvpoly_poly_lem_190 {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    eval ![1, 0] F = F.coeff (Finsupp.single 0 d) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 0 d)]
  · simp [Fin.prod_univ_two]
  · intro m hm coeff_ne_zero_of_val_lem
    have h := polynomial_rings_eq_of_mvpoly_poly_lem_512 hF hm
    have h1 : m 1 ≠ 0 := by
      intro h1
      apply coeff_ne_zero_of_val_lem
      ext i
      fin_cases i <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h1]
  · intro hm
    simp [notMem_support_iff.mp hm]

theorem mvpoly_poly_eq_lem_104 {S : Type} [CommRing S] (φ : R →+* S) (F : MvPolynomial (Fin 2) R) :
    mvpolyPolyDef_1090 S (MvPolynomial.map φ F) = (mvpolyPolyDef_1090 R F).map φ := by
  have h : (mvpolyPolyDef_1090 S).toRingHom.comp (MvPolynomial.map φ) =
      (Polynomial.mapRingHom φ).comp (mvpolyPolyDef_1090 R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvpolyPolyDef_1090]
    · intro i
      fin_cases i <;> simp [mvpolyPolyDef_1090]
  exact RingHom.congr_fun h F

theorem polynomial_rings_prop_of_mvpoly_poly_lem_218 {K : Type} [Field K] {F : MvPolynomial (Fin 2) K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hsq : Squarefree F) : Squarefree (mvpolyPolyDef_1090 K F) := by
  have hF' := polynomial_rings_eq_of_mvpoly_poly_lem_354 hF
  have core_arithmetic_eq_zero_lem_46 : mvpolyPolyDef_1090 K F ≠ 0 := by
    intro h0
    apply hsq.ne_zero
    rw [← hF', h0, Polynomial.homogenize_zero]
  intro g ⟨h, hgh⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact core_arithmetic_eq_zero_lem_46 (by simpa using hgh)
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by
    rintro rfl
    exact core_arithmetic_eq_zero_lem_46 (by simpa using hgh)
  have IsPolyCoeffNatDegLePred6 : g.natDegree + g.natDegree + h.natDegree ≤ d := by
    have := nat_deg_le_of_mvpoly_poly_lem hF
    rwa [hgh, Polynomial.natDegree_mul (mul_ne_zero hg0 hg0) infPlaceFinPlaceDiscrDef,
      Polynomial.natDegree_mul hg0 hg0] at this
  obtain ⟨k, hdk, hk⟩ : ∃ k, d = g.natDegree + g.natDegree + k ∧ h.natDegree ≤ k :=
    ⟨d - (g.natDegree + g.natDegree), by omega, by omega⟩
  have mvpoly_poly_tot_deg_le_lem_206 : F = g.homogenize g.natDegree * g.homogenize g.natDegree * h.homogenize k := by
    rw [← hF', hgh, hdk, Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le hk,
      Polynomial.homogenize_mul _ _ le_rfl le_rfl]
  have hu := (hsq _ ⟨_, mvpoly_poly_tot_deg_le_lem_206⟩).map (mvpolyPolyDef_1090 K)
  rwa [show mvpolyPolyDef_1090 K (g.homogenize g.natDegree) = g from
    Polynomial.aeval_homogenize_X_one g le_rfl] at hu

end Arithmetic2.Roth
