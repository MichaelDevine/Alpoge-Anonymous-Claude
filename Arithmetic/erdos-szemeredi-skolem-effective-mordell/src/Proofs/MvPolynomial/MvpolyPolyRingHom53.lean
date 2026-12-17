module
public import Proofs.WittVector.WittMvpolyIdeal9

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open MvPolynomial

def mvpolyPolyAlgHomDef_28 (R : Type) [CommRing R] : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  aeval ![Polynomial.X, 1]

variable {R : Type} [CommRing R]

theorem eq_of_mvpoly_lem_81 {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (mvpolyPolyAlgHomDef_28 R F).homogenize d = F :=
  Polynomial.homogenize_eq_of_isHomogeneous hF rfl

theorem eq_of_mvpoly_lem_113 {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h

theorem coeff_sum_eq_of_mvpoly_lem_3 (F : MvPolynomial (Fin 2) R) (k : ℕ) :
    (mvpolyPolyAlgHomDef_28 R F).coeff k = ∑ m ∈ F.support, if m 0 = k then F.coeff m else 0 := by
  rw [mvpolyPolyAlgHomDef_28, aeval_def, eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases eq_or_ne (m 0) k with h | h
  · subst h
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  · simp [Fin.prod_univ_two, Polynomial.algebraMap_eq, h, h.symm]

theorem coeff_finsupp_eq_of_mvpoly_lem_31 {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    {k : ℕ} (hk : k ≤ d) :
    (mvpolyPolyAlgHomDef_28 R F).coeff k = F.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) := by
  have h := Polynomial.coeff_homogenize (mvpolyPolyAlgHomDef_28 R F) d
    (Finsupp.single 0 k + Finsupp.single 1 (d - k))
  rw [eq_of_mvpoly_lem_81 hF] at h
  rw [h]
  simp [Nat.add_sub_cancel' hk]

theorem poly_le_of_mvpoly_lem {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (mvpolyPolyAlgHomDef_28 R F).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_sum_eq_of_mvpoly_lem_3]
  refine Finset.sum_eq_zero fun m hm => ?_
  have h := eq_of_mvpoly_lem_113 hF hm
  rw [ite_eq_right_iff]
  intro
  omega

theorem eq_of_mvpoly_lem_84 {F G : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    (hG : G.IsHomogeneous d) (h : mvpolyPolyAlgHomDef_28 R F = mvpolyPolyAlgHomDef_28 R G) : F = G := by
  rw [← eq_of_mvpoly_lem_81 hF, ← eq_of_mvpoly_lem_81 hG, h]

theorem mvpoly_eq_of_poly_lem (g : Polynomial R) {n : ℕ} (hn : g.natDegree ≤ n) :
    ∃ G : MvPolynomial (Fin 2) R, G.IsHomogeneous n ∧ mvpolyPolyAlgHomDef_28 R G = g :=
  ⟨g.homogenize n, Polynomial.isHomogeneous_homogenize g, Polynomial.aeval_homogenize_X_one g hn⟩

theorem coeff_finsupp_eq_of_mvpoly_lem_17 {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    eval ![1, 0] F = F.coeff (Finsupp.single 0 d) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 0 d)]
  · simp [Fin.prod_univ_two]
  · intro m hm aux_sym_8036
    have h := eq_of_mvpoly_lem_113 hF hm
    have h1 : m 1 ≠ 0 := by
      intro h1
      apply aux_sym_8036
      ext i
      fin_cases i <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h1]
  · intro hm
    simp [notMem_support_iff.mp hm]

theorem mvpoly_eq_of_ring_hom_lem {S : Type} [CommRing S] (φ : R →+* S) (F : MvPolynomial (Fin 2) R) :
    mvpolyPolyAlgHomDef_28 S (MvPolynomial.map φ F) = (mvpolyPolyAlgHomDef_28 R F).map φ := by
  have h : (mvpolyPolyAlgHomDef_28 S).toRingHom.comp (MvPolynomial.map φ) =
      (Polynomial.mapRingHom φ).comp (mvpolyPolyAlgHomDef_28 R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvpolyPolyAlgHomDef_28]
    · intro i
      fin_cases i <;> simp [mvpolyPolyAlgHomDef_28]
  exact RingHom.congr_fun h F

theorem of_mvpoly_lem_81 {K : Type} [Field K] {F : MvPolynomial (Fin 2) K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hsq : Squarefree F) : Squarefree (mvpolyPolyAlgHomDef_28 K F) := by
  have hF' := eq_of_mvpoly_lem_81 hF
  have aux_sym_706 : mvpolyPolyAlgHomDef_28 K F ≠ 0 := by
    intro h0
    apply hsq.ne_zero
    rw [← hF', h0, Polynomial.homogenize_zero]
  intro g ⟨h, hgh⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact aux_sym_706 (by simpa using hgh)
  have aux_sym_8602 : h ≠ 0 := by
    rintro rfl
    exact aux_sym_706 (by simpa using hgh)
  have aux_sym_8921 : g.natDegree + g.natDegree + h.natDegree ≤ d := by
    have := poly_le_of_mvpoly_lem hF
    rwa [hgh, Polynomial.natDegree_mul (mul_ne_zero hg0 hg0) aux_sym_8602,
      Polynomial.natDegree_mul hg0 hg0] at this
  obtain ⟨k, hdk, hk⟩ : ∃ k, d = g.natDegree + g.natDegree + k ∧ h.natDegree ≤ k :=
    ⟨d - (g.natDegree + g.natDegree), by omega, by omega⟩
  have aux_sym_8200 : F = g.homogenize g.natDegree * g.homogenize g.natDegree * h.homogenize k := by
    rw [← hF', hgh, hdk, Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le hk,
      Polynomial.homogenize_mul _ _ le_rfl le_rfl]
  have hu := (hsq _ ⟨_, aux_sym_8200⟩).map (mvpolyPolyAlgHomDef_28 K)
  rwa [show mvpolyPolyAlgHomDef_28 K (g.homogenize g.natDegree) = g from
    Polynomial.aeval_homogenize_X_one g le_rfl] at hu

end aux_sym_5167.AuxNs191
