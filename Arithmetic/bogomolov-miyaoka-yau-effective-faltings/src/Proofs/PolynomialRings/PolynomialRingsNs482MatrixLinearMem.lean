import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs494CardDegLe
import Proofs.PolynomialRings.PolynomialRingsNs1878DegSumEq
import Proofs.MatrixLinear.MatrixLinearNs2078MatrixLinearLt
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs828MvpolyPolyStruct38

noncomputable section

open MvPolynomial Matrix

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482

open ConvexMeasureNs1032.CombinatoricsGraphNs18.CombinatoricsGraphNs494 ConvexMeasureNs1032.CombinatoricsGraphNs18.PolynomialRingsNs1878
  ConvexMeasureNs1032.CombinatoricsGraphNs18.MatrixLinearNs2078 ConvexMeasureNs1032.CombinatoricsGraphNs18.CombinatoricsGraphNs828


variable {R : Type*} [CommRing R]

private theorem matrix_linear_mem_of_deg_lem {n : ℕ} {μ : Fin 3 →₀ ℕ} :
    μ ∈ IsCardDegLePred n ↔ μ.degree = n := by
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private theorem sum_eq_lem_1700 {δ : ℕ} (hδ : 2 ≤ δ) (α : IsCardDegLePred (δ - 2)) :
    ∑ i, α.1 i + 1 = δ - 1 := by
  have : ∑ i, α.1 i = δ - 2 := (Finset.mem_finsuppAntidiag.1 α.2).1
  omega

private theorem coeff_sum_mem_of_mvpoly_poly_lem_28 {n : ℕ} {p : MvPolynomial (Fin 3) R}
    (hp : p.IsHomogeneous n) : p = ∑ γ ∈ IsCardDegLePred n, monomial γ (p.coeff γ) := by
  ext ν
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact hp.coeff_eq_zero fun h' => h (matrix_linear_mem_of_deg_lem.2 h')

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_500 {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (α : Fin 3 →₀ ℕ)
    (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    map φ (matrix_linear_prop_lem_1608 n α F j) = matrix_linear_prop_lem_1608 n α (map φ F) j := by
  simp only [matrix_linear_prop_lem_1608, map_sum, apply_ite, map_monomial, map_zero, coeff_map]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_810 {S : Type*} [CommRing S] (φ : R →+* S) (δ : ℕ)
    (G : MvPolynomial (Fin 3) R) (r : CombinatoricsGraphStruct24 δ) :
    matrixMvpolyPolyDef_14 δ (map φ G) r = map φ (matrixMvpolyPolyDef_14 δ G r) := by
  rcases r with ⟨i, β⟩ | α
  · simp [matrixMvpolyPolyDef_14, pderiv_map]
  · simp only [matrixMvpolyPolyDef_14]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [mvpolyPolyMatrixDef_50, polynomial_rings_eq_of_mvpoly_poly_lem_500, pderiv_map]

private theorem mvpoly_poly_coeff_eq_lem_212 {L : Type} [CommRing L] {δ : ℕ} {G : PolynomialRingsNs232 L}
    (hG : G.IsHomogeneous δ) :
    map (aeval fun m => G.coeff m : MvPolynomial (Fin 3 →₀ ℕ) ℤ →ₐ[ℤ] L).toRingHom
      (mvpolyPolySumDef_76 δ) = G := by
  conv_rhs => rw [coeff_sum_mem_of_mvpoly_poly_lem_28 hG]
  simp [mvpolyPolySumDef_76, map_sum, map_monomial]

private theorem det_eq_lem_160 {L : Type} [CommRing L] {δ : ℕ} {G : PolynomialRingsNs232 L}
    (hG : G.IsHomogeneous δ) : value_2 (mvpolyPolyDetDef_16 δ) G = (mvpolyPolyMatrixDef_60 δ G).det := by
  set ψ := (aeval fun m => G.coeff m : MvPolynomial (Fin 3 →₀ ℕ) ℤ →ₐ[ℤ] L).toRingHom
  have : value_2 (mvpolyPolyDetDef_16 δ) G = ψ (mvpolyPolyDetDef_16 δ) := rfl
  rw [this, mvpolyPolyDetDef_16, RingHom.map_det]
  congr 1
  ext c γ
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, mvpolyPolyMatrixDef_60, matrixCoeffDef_24,
    Matrix.submatrix_apply, Matrix.of_apply, id]
  conv_rhs => rw [← mvpoly_poly_coeff_eq_lem_212 hG]
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_810, coeff_map]

private theorem coeff_eq_of_mvpoly_poly_lem_68 {L : Type} [CommRing L] {n : ℕ} {p : MvPolynomial (Fin 3) L}
    (hp : p.IsHomogeneous n) (x : Fin 3 → L) :
    ∑ γ : IsCardDegLePred n, p.coeff γ.1 * eval x (monomial γ.1 1) = eval x p := by
  conv_rhs => rw [coeff_sum_mem_of_mvpoly_poly_lem_28 hp]
  rw [map_sum]
  simp only [Finset.sum_coe_sort (IsCardDegLePred n) (fun γ => p.coeff γ * eval x (monomial γ 1))]
  exact Finset.sum_congr rfl fun γ _ => by simp [eval_monomial]

private theorem polynomial_rings_eq_zero_lem_502 {L : Type} [Field L] {δ : ℕ} (hδ : 2 ≤ δ) {G : PolynomialRingsNs232 L}
    (hG : G.IsHomogeneous δ) {x : Fin 3 → L} (hx : x ≠ 0) (h_log_height_hyp_54 : deriv_sum_eq_lem_42 G x = 0)
    (r : CombinatoricsGraphStruct24 δ) : eval x (matrixMvpolyPolyDef_14 δ G r) = 0 := by
  have witt_subspace_eq_zero_lem_174 : ∀ i, eval x (pderiv i G) = 0 := fun i => by
    simpa [deriv_sum_eq_lem_42, coe_aeval_eq_eval] using congrFun h_log_height_hyp_54 i
  rcases r with ⟨i, β⟩ | α
  · simp [matrixMvpolyPolyDef_14, witt_subspace_eq_zero_lem_174]
  · exact det_eq_zero_of_mvpoly_poly_lem (fun i => hG.pderiv) (sum_eq_lem_1700 hδ α) hx witt_subspace_eq_zero_lem_174

private theorem deg_eq_lem_22 {δ : ℕ} {β : Fin 3 →₀ ℕ} (h : β ∈ IsCombinatoricsGraphLePred76 δ) :
    β.degree = δ - 3 := by
  unfold IsCombinatoricsGraphLePred76 at h
  split_ifs at h
  · exact matrix_linear_mem_of_deg_lem.1 h
  · simp at h

private theorem polynomial_rings_eq_zero_of_sum_lem_14 {L : Type} [Field L] [IsAlgClosed L] (h_step_hyp_3070 : ArtinGaloisNs1256)
    (hSo : IdealMatrixDetStruct) {δ : ℕ} (hδ : 2 ≤ δ) {G : PolynomialRingsNs232 L} (hG : G.IsHomogeneous δ)
    (witt_subspace_eq_zero_lem_174 : ∀ x : Fin 3 → L, deriv_sum_eq_lem_42 G x = 0 → x = 0) (c : CombinatoricsGraphStruct24 δ → L)
    (hc : ∑ r, c r • matrixMvpolyPolyDef_14 δ G r = 0) : c = 0 := by
  set F : Fin 3 → PolynomialRingsNs232 L := fun i => pderiv i G with h_step_hyp_33128
  have hF : ∀ i, (F i).IsHomogeneous (δ - 1) := fun i => hG.pderiv
  have hzero' : ∀ x : Fin 3 → L, (∀ i, eval x (F i) = 0) → x = 0 := fun x hx =>
    witt_subspace_eq_zero_lem_174 x (funext fun i => by simpa [deriv_sum_eq_lem_42, coe_aeval_eq_eval] using hx i)
  have h_mem_hyp_2252 : ∀ α : IsCardDegLePred (δ - 2), c (.inr α) = 0 := by
    intro α
    by_contra coeff_ne_zero_of_val_lem
    set I := Ideal.span (Set.range F)
    have hmem : ∀ r ≠ (.inr α : CombinatoricsGraphStruct24 δ),
        c r • (monomial α.1 1 * matrixMvpolyPolyDef_14 δ G r) ∈ I := by
      intro r hr
      rw [smul_eq_C_mul]
      apply Ideal.mul_mem_left
      rcases r with ⟨i, β⟩ | α'
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
      · apply ideal_det_mem_of_mvpoly_poly_lem hF (sum_eq_lem_1700 hδ α')
        · have := sum_eq_lem_1700 hδ α; have := sum_eq_lem_1700 hδ α'; omega
        · intro h
          exact hr (by rw [Subtype.ext h])
    have hsum : ∑ r, c r • (monomial α.1 1 * matrixMvpolyPolyDef_14 δ G r) = 0 := by
      simp only [← mul_smul_comm, ← Finset.mul_sum, hc, mul_zero]
    have hα_mem : c (.inr α) • (monomial α.1 1 * matrixMvpolyPolyDef_14 δ G (.inr α)) ∈ I := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (.inr α))] at hsum
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact I.neg_mem (I.sum_mem fun r hr => hmem r (Finset.ne_of_mem_erase hr))
    apply ideal_det_prop_of_mvpoly_poly_lem hSo hF (sum_eq_lem_1700 hδ α) hzero'
    have := I.mul_mem_left (C (c (.inr α))⁻¹) hα_mem
    rw [smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ coeff_ne_zero_of_val_lem, C_1, one_mul] at this
    exact this
  have h_eq_hyp_6100 : ∀ i (β : IsCombinatoricsGraphLePred76 δ), c (.inl (i, β)) = 0 := by
    set q : Fin 3 → PolynomialRingsNs232 L := fun i => ∑ β : IsCombinatoricsGraphLePred76 δ, monomial β.1 (c (.inl (i, β)))
    have hq : q = 0 := by
      apply (h_step_hyp_3070 L).2 (δ - 1) F q hF hzero'
      · intro i
        have hhom : (q i).IsHomogeneous (δ - 3) :=
          IsHomogeneous.sum _ _ _ fun β _ => isHomogeneous_monomial _
            (deg_eq_lem_22 β.2)
        exact lt_of_le_of_lt hhom.totalDegree_le (by omega)
      · rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hc
        simp only [h_mem_hyp_2252, zero_smul, Finset.sum_const_zero, add_zero] at hc
        rw [← hc]
        simp only [q, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β _ => ?_
        simp only [matrixMvpolyPolyDef_14]
        rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
    intro i β
    have := congrArg (fun p => (p i).coeff β.1) hq
    simpa [q, coeff_sum, coeff_monomial] using this
  funext r
  rcases r with ⟨i, β⟩ | α
  · exact h_eq_hyp_6100 i β
  · exact h_mem_hyp_2252 α

private theorem det_iff_lem {L : Type} [Field L] [IsAlgClosed L] (h_step_hyp_3070 : ArtinGaloisNs1256)
    (hSo : IdealMatrixDetStruct) {δ : ℕ} (hδ : 2 ≤ δ) {G : PolynomialRingsNs232 L} (hG : G.IsHomogeneous δ) :
    (mvpolyPolyMatrixDef_60 δ G).det = 0 ↔ ∃ x ≠ (0 : Fin 3 → L), deriv_sum_eq_lem_42 G x = 0 := by
  have artin_galois_le_lem_3434 := matrix_linear_prop_of_mvpoly_poly_lem_162 hδ hG
  constructor
  · intro diff_det_eq_of_matrix_lem_6
    by_contra hno
    push Not at hno
    have witt_subspace_eq_zero_lem_174 : ∀ x, deriv_sum_eq_lem_42 G x = 0 → x = 0 := fun x hx => by_contra fun h => hno x h hx
    obtain ⟨v, core_arithmetic_eq_lem_15176, h_eq_hyp_2232⟩ := Matrix.exists_vecMul_eq_zero_iff.2 diff_det_eq_of_matrix_lem_6
    apply core_arithmetic_eq_lem_15176
    have hc := polynomial_rings_eq_zero_of_sum_lem_14 h_step_hyp_3070 hSo hδ hG witt_subspace_eq_zero_lem_174 (fun r => v ((mvpolyPolyMatrixDef_150 δ).symm r)) ?_
    · funext γ
      simpa using congrFun hc (mvpolyPolyMatrixDef_150 δ γ)
    · ext ν
      rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      simp only [coeff_smul, smul_eq_mul]
      by_cases hν : ν ∈ IsCardDegLePred (2 * δ - 4)
      · have := congrFun h_eq_hyp_2232 ⟨ν, hν⟩
        simp only [vecMul, dotProduct, mvpolyPolyMatrixDef_60, matrixCoeffDef_24, submatrix_apply, of_apply, id,
          Pi.zero_apply] at this
        rw [← Equiv.sum_comp (mvpolyPolyMatrixDef_150 δ)]
        simpa using this
      · exact Finset.sum_eq_zero fun r _ => by
          rw [(artin_galois_le_lem_3434 r).coeff_eq_zero fun h => hν (matrix_linear_mem_of_deg_lem.2 h), mul_zero]
  · rintro ⟨x, hx, h_log_height_hyp_54⟩
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun γ => eval x (monomial γ.1 1), ?_, ?_⟩
    · obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      intro h0
      have hmem : Finsupp.single k (2 * δ - 4) ∈ IsCardDegLePred (2 * δ - 4) := by
        generalize 2 * δ - 4 = n
        rw [matrix_linear_mem_of_deg_lem, Finsupp.degree_eq_sum]
        simp [Finsupp.single_apply]
      have := congrFun h0 ⟨_, hmem⟩
      simp only [eval_monomial, Finsupp.prod_single_index, pow_zero, one_mul, Pi.zero_apply] at this
      exact pow_ne_zero _ hk this
    · funext γ
      simp only [mulVec, dotProduct, mvpolyPolyMatrixDef_60, matrixCoeffDef_24, submatrix_apply, of_apply, id,
        Pi.zero_apply]
      rw [coeff_eq_of_mvpoly_poly_lem_68 (artin_galois_le_lem_3434 _) x]
      exact polynomial_rings_eq_zero_lem_502 hδ hG hx h_log_height_hyp_54 _

theorem polynomial_rings_eq_lem_752 : ArtinGaloisNs440 := by
  intro h_step_hyp_3070 hSo δ hδ
  refine ⟨mvpolyPolyDetDef_16 δ, matrix_linear_prop_lem_142 hδ,
    supp_coeff_sum_le_lem_4 hδ, fun L _ _ G hG => ?_⟩
  rw [det_eq_lem_160 hG]
  exact det_iff_lem h_step_hyp_3070 hSo hδ hG

end Arithmetic2.MilnorWood.PolynomialRingsNs482
