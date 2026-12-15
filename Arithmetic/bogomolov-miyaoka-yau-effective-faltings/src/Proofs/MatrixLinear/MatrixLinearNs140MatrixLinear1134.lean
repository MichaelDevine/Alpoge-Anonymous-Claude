import Proofs.PolynomialRings.MatrixLinearNs140MvpolyPoly372
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.MatrixLinearNs140

open Arithmetic2.CoreArithmeticNs3662

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem matrix_linear_prop_lem_1134 [MatrixLinearNs232 k F] (hL : LinearRecurrenceNs64) {P : Place k F} {E : SchemesCurvesNs8 k F}
    (hE : ∀ Q, Q ≠ P → E Q = 0) {h : F} (hh : h ∈ matrixDef_200 k E) {Q : Place k F} (hQ : Q ≠ P) :
    Q.suppSumProdDef 0 h := by
  have := (hL.val_fld_2362 k F E h).mp hh Q
  rwa [hE Q hQ, neg_zero] at this

theorem matrix_linear_iff_lem_24 [MatrixLinearNs232 k F] (hL : LinearRecurrenceNs64) (Q : Place k F) {h : F} (hh : Q.suppSumProdDef 1 h) :
    Q.val h = 0 :=
  Q.matrix_linear_eq_lem_226 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 (by simpa using hh)

theorem matrix_linear_prop_lem_1102 [MatrixLinearNs232 k F] (hL : LinearRecurrenceNs64) (Q : Place k F) {h : F} {c : k} {m : ℤ}
    (hm : 0 ≤ m) (hh : Q.suppSumProdDef m (h - algebraMap k F c)) : Q.suppSumProdDef 0 h := by
  have e : h = (h - algebraMap k F c) + algebraMap k F c := by ring
  rw [e]
  exact hL.artinGaloisDef_482 k F Q 0 _ _ (Q.sum_mem_lem_1812 hm hh) (Q.artin_galois_eq_lem_1500 hL.val_fld_270 c)

theorem matrix_linear_prop_lem_1342 [MatrixLinearNs232 k F] (hL : LinearRecurrenceNs64) (Q : Place k F) {z h : F} (hz : Q.nat_deg_exists_lem z = 1) {m : ℤ}
    (hh : Q.suppSumProdDef (m + 1) h) : Q.suppSumProdDef m (h / z) := by
  have h_step_hyp_21172 : z ≠ 0 := by
    rintro rfl
    rw [Q.artin_galois_eq_zero_lem_4] at hz
    exact absurd hz (by norm_num)
  have hi : Q.suppSumProdDef (-1) z⁻¹ := Or.inr (by rw [Q.artin_galois_eq_lem_9850 hL.val_eq_lem_308 h_step_hyp_21172, hz])
  have := Q.matrix_linear_le_lem_176 hL.val_eq_lem_308 hh hi
  rw [div_eq_mul_inv]
  simpa using this

theorem matrix_linear_exists_lem_620 [MatrixLinearNs232 k F] (hL : LinearRecurrenceNs64) (P : Place k F) (v : Fin 2 → F) (p : Fin 2 → k)
    (h_step_hyp_47996 : (∃ Q : Place k F, ∀ i, Q.suppSumProdDef 1 (v i - algebraMap k F (p i))) ∧
      ∀ Q : Place k F, (∀ i, Q.suppSumProdDef 1 (v i - algebraMap k F (p i))) →
        (∀ Q' : Place k F, (∀ i, Q'.suppSumProdDef 1 (v i - algebraMap k F (p i))) → Q' = Q) →
        ∀ i, Q.suppSumProdDef 2 (v i - algebraMap k F (p i)))
    (hP : ∀ Q : Place k F, (∀ i, Q.suppSumProdDef 1 (v i - algebraMap k F (p i))) → Q ≠ P) :
    ∃ (S : Finset (Place k F)) (τ : Place k F → F),
      (∀ Q ∈ S, ∀ i, Q.suppSumProdDef 1 (v i - algebraMap k F (p i))) ∧ (∀ Q ∈ S, Q.suppSumProdDef 0 (τ Q)) ∧
      ∀ E : SchemesCurvesNs8 k F, (∀ Q, Q ≠ P → E Q = 0) → ∃ lam : matrixDef_200 k E →ₗ[k] k,
        (∀ h : matrixDef_200 k E, (∃ g : MvPolynomial (Fin 2) k, (h : F) = MvPolynomial.aeval v g) →
          lam h = 0) ∧
        (∀ h : matrixDef_200 k E, (∀ Q ∈ S, Q.suppSumProdDef 2 (h : F)) → lam h = 0) ∧
        (∀ h : matrixDef_200 k E, (∀ Q ∈ S, Q.suppSumProdDef 2 ((h : F) - τ Q)) → lam h = 1) := by
  classical
  obtain ⟨⟨Q, hQ⟩, huniq⟩ := h_step_hyp_47996
  have hM := hL.val_eq_lem_308
  have hA := hL.artinGaloisDef_482
  have hC := hL.val_fld_270
  have hV := hL.val_fld_4816
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ R : Place k F, (∀ i, R.suppSumProdDef 1 (v i - algebraMap k F (p i))) →
      ∀ g : MvPolynomial (Fin 2) k, R.val (MvPolynomial.aeval v g) = MvPolynomial.eval p g :=
    fun R hR g => R.matrix_linear_eq_lem_226 hM hA hC hV
      (mvpoly_poly_prop_lem_372 hL R v p (fun i => matrix_linear_prop_lem_1102 hL R zero_le_one (hR i)) hR g)
  by_cases h2 : ∃ Q' : Place k F, (∀ i, Q'.suppSumProdDef 1 (v i - algebraMap k F (p i))) ∧ Q' ≠ Q
  · obtain ⟨Q', hQ', coeff_ne_zero_of_val_lem⟩ := h2
    refine ⟨{Q, Q'}, fun R => if R = Q then 1 else 0, ?_, ?_, ?_⟩
    · intro R hR
      rcases Finset.mem_insert.mp hR with rfl | hR
      · exact hQ
      · rw [Finset.mem_singleton.mp hR]; exact hQ'
    · intro R _
      show R.suppSumProdDef 0 (if R = Q then (1 : F) else 0)
      split_ifs
      · simpa using R.artin_galois_eq_lem_1500 hC 1
      · exact Or.inl rfl
    intro E hE
    have hreg : ∀ R : Place k F, (∀ i, R.suppSumProdDef 1 (v i - algebraMap k F (p i))) →
        ∀ h : matrixDef_200 k E, R.suppSumProdDef 0 (h : F) := fun R hR h => matrix_linear_prop_lem_1134 hL hE h.2 (hP R hR)
    refine ⟨{ toFun := fun h => Q.val (h : F) - Q'.val (h : F), map_add' := ?_, map_smul' := ?_ },
      ?_, ?_, ?_⟩
    · intro h h'
      simp only [Submodule.coe_add]
      rw [Q.artin_galois_mem_lem_22 hM hA hC hV (hreg Q hQ h) (hreg Q hQ h'),
        Q'.artin_galois_mem_lem_22 hM hA hC hV (hreg Q' hQ' h) (hreg Q' hQ' h')]
      ring
    · intro c h
      simp only [Submodule.coe_smul, Algebra.smul_def, RingHom.id_apply]
      rw [Q.artin_galois_mem_lem_24 hM hA hC hV (Q.artin_galois_eq_lem_1500 hC c) (hreg Q hQ h),
        Q'.artin_galois_mem_lem_24 hM hA hC hV (Q'.artin_galois_eq_lem_1500 hC c) (hreg Q' hQ' h),
        Q.val_iff_lem_102 hM hA hC hV, Q'.val_iff_lem_102 hM hA hC hV]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      ring
    · rintro h ⟨g, hg⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hg, matrix_linear_eq_of_mvpoly_poly_lem_444 Q hQ g, matrix_linear_eq_of_mvpoly_poly_lem_444 Q' hQ' g, sub_self]
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [matrix_linear_iff_lem_24 hL Q (Q.sum_mem_lem_1812 (by norm_num) (hh Q (by simp))),
        matrix_linear_iff_lem_24 hL Q' (Q'.sum_mem_lem_1812 (by norm_num) (hh Q' (by simp))), sub_self]
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 := hh Q (by simp)
      have h0 := hh Q' (by simp)
      simp only [ite_true] at h1
      simp only [coeff_ne_zero_of_val_lem, ite_false, sub_zero] at h0
      rw [Q.matrix_linear_eq_lem_226 hM hA hC hV (c := 1) (by simpa using Q.sum_mem_lem_1812 (by norm_num) h1),
        matrix_linear_iff_lem_24 hL Q' (Q'.sum_mem_lem_1812 (by norm_num) h0), sub_zero]
  · push Not at h2
    have h_le_hyp_5894 := huniq Q hQ h2
    have hz := Q.matrix_linear_exists_lem_1188 hL.val_fld_3306
    have h_step_hyp_21172 := Q.matrix_linear_ne_zero_lem_230 hL.val_fld_3306
    refine ⟨{Q}, fun _ => Q.polynomial_rings_exists_lem_18, ?_, ?_, ?_⟩
    · intro R hR
      rw [Finset.mem_singleton.mp hR]
      exact hQ
    · intro R hR
      rw [Finset.mem_singleton.mp hR]
      show Q.suppSumProdDef 0 Q.polynomial_rings_exists_lem_18
      exact Or.inr (by rw [hz]; norm_num)
    intro E hE
    have hreg : ∀ h : matrixDef_200 k E, Q.suppSumProdDef 0 (h : F) := fun h => matrix_linear_prop_lem_1134 hL hE h.2 (hP Q hQ)
    have hq : ∀ h : F, Q.suppSumProdDef 0 h → Q.suppSumProdDef 0 ((h - algebraMap k F (Q.val h)) / Q.polynomial_rings_exists_lem_18) :=
      fun h hh => matrix_linear_prop_lem_1342 hL Q hz (by simpa using Q.matrix_linear_prop_lem_254 hV hh)
    let derivAbsDef_4 : F → k := fun h => Q.val ((h - algebraMap k F (Q.val h)) / Q.polynomial_rings_exists_lem_18)
    refine ⟨{ toFun := fun h => derivAbsDef_4 h, map_add' := ?_, map_smul' := ?_ }, ?_, ?_, ?_⟩
    · intro h h'
      simp only [Submodule.coe_add, derivAbsDef_4]
      have e : ((h : F) + h' - algebraMap k F (Q.val ((h : F) + h'))) / Q.polynomial_rings_exists_lem_18 =
          ((h : F) - algebraMap k F (Q.val h)) / Q.polynomial_rings_exists_lem_18 +
            ((h' : F) - algebraMap k F (Q.val h')) / Q.polynomial_rings_exists_lem_18 := by
        rw [Q.artin_galois_mem_lem_22 hM hA hC hV (hreg h) (hreg h'), map_add]
        ring
      rw [e, Q.artin_galois_mem_lem_22 hM hA hC hV (hq _ (hreg h)) (hq _ (hreg h'))]
    · intro c h
      simp only [Submodule.coe_smul, Algebra.smul_def, RingHom.id_apply, derivAbsDef_4]
      have e : (algebraMap k F c * h - algebraMap k F (Q.val (algebraMap k F c * h))) / Q.polynomial_rings_exists_lem_18 =
          algebraMap k F c * (((h : F) - algebraMap k F (Q.val h)) / Q.polynomial_rings_exists_lem_18) := by
        rw [Q.artin_galois_mem_lem_24 hM hA hC hV (Q.artin_galois_eq_lem_1500 hC c) (hreg h), Q.val_iff_lem_102 hM hA hC hV, map_mul]
        ring
      rw [e, Q.artin_galois_mem_lem_24 hM hA hC hV (Q.artin_galois_eq_lem_1500 hC c) (hq _ (hreg h)), Q.val_iff_lem_102 hM hA hC hV]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
    · rintro h ⟨g, hg⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk, derivAbsDef_4]
      rw [hg, matrix_linear_eq_of_mvpoly_poly_lem_444 Q hQ g]
      refine matrix_linear_iff_lem_24 hL Q (matrix_linear_prop_lem_1342 hL Q hz ?_)
      simpa using mvpoly_poly_prop_lem_372 hL Q v p (fun i => matrix_linear_prop_lem_1102 hL Q zero_le_one (hQ i)) h_le_hyp_5894 g
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk, derivAbsDef_4]
      have h2' := hh Q (by simp)
      rw [matrix_linear_iff_lem_24 hL Q (Q.sum_mem_lem_1812 (by norm_num) h2'), map_zero, sub_zero]
      exact matrix_linear_iff_lem_24 hL Q (matrix_linear_prop_lem_1342 hL Q hz (by simpa using h2'))
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk, derivAbsDef_4]
      have h2' := hh Q (by simp)
      have matrix_linear_eq_lem_13028 : Q.suppSumProdDef 1 Q.polynomial_rings_exists_lem_18 := Or.inr (by rw [hz])
      have h1 : Q.suppSumProdDef 1 (h : F) := by
        have e : (h : F) = ((h : F) - Q.polynomial_rings_exists_lem_18) + Q.polynomial_rings_exists_lem_18 := by ring
        rw [e]
        exact hA k F Q 1 _ _ (Q.sum_mem_lem_1812 (by norm_num) h2') matrix_linear_eq_lem_13028
      rw [matrix_linear_iff_lem_24 hL Q h1, map_zero, sub_zero]
      apply Q.matrix_linear_eq_lem_226 hM hA hC hV
      have e : (h : F) / Q.polynomial_rings_exists_lem_18 - algebraMap k F 1 = ((h : F) - Q.polynomial_rings_exists_lem_18) / Q.polynomial_rings_exists_lem_18 := by
        rw [map_one, sub_div, div_self h_step_hyp_21172]
      rw [e]
      exact matrix_linear_prop_lem_1342 hL Q hz (by simpa using h2')

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.MatrixLinearNs140
