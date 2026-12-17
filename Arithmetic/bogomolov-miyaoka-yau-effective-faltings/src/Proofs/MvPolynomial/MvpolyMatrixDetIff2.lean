import Proofs.General.AuxLemmas912
import Proofs.MvPolynomial.MvpolyMatrixDet142
import Proofs.MvPolynomial.MvpolyMatrixDetEq39
import Proofs.MvPolynomial.MvpolyMatrixDetLt
import Proofs.MvPolynomial.MvpolyMatrixDetDefs8

noncomputable section

open MvPolynomial Matrix

namespace aux_sym_5167.aux_sym_7962.AuxNs1513

open AuxNs3344.AuxNs287.MvpolyMatrixNs22 AuxNs3344.AuxNs287.MvpolyMatrixNs38
  AuxNs3344.AuxNs287.MvpolyMatrixNs35 AuxNs3344.AuxNs287.MvpolyMatrixNs37


variable {R : Type*} [CommRing R]

private theorem aux_lem_8527 {n : ℕ} {μ : Fin 3 →₀ ℕ} :
    μ ∈ finsetDef_264 n ↔ μ.degree = n := by
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private theorem sum_eq_lem_591 {δ : ℕ} (hδ : 2 ≤ δ) (α : finsetDef_264 (δ - 2)) :
    ∑ i, α.1 i + 1 = δ - 1 := by
  have : ∑ i, α.1 i = δ - 2 := (Finset.mem_finsuppAntidiag.1 α.2).1
  omega

private theorem coeff_sum_eq_of_mvpoly_lem_30 {n : ℕ} {p : MvPolynomial (Fin 3) R}
    (hp : p.IsHomogeneous n) : p = ∑ γ ∈ finsetDef_264 n, monomial γ (p.coeff γ) := by
  ext ν
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact hp.coeff_eq_zero fun h' => h (aux_lem_8527.2 h')

private theorem eq_of_mvpoly_ring_hom_lem_24 {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (α : Fin 3 →₀ ℕ)
    (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    map φ (aux_decl_810 n α F j) = aux_decl_810 n α (map φ F) j := by
  simp only [aux_decl_810, map_sum, apply_ite, map_monomial, map_zero, coeff_map]

private theorem eq_of_mvpoly_ring_hom_lem_43 {S : Type*} [CommRing S] (φ : R →+* S) (δ : ℕ)
    (G : MvPolynomial (Fin 3) R) (r : auxDef_7774 δ) :
    mvpolyDetDef_7 δ (map φ G) r = map φ (mvpolyDetDef_7 δ G r) := by
  rcases r with ⟨i, β⟩ | α
  · simp [mvpolyDetDef_7, pderiv_map]
  · simp only [mvpolyDetDef_7]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [matrixDef_138, eq_of_mvpoly_ring_hom_lem_24, pderiv_map]

private theorem mvpoly_alg_hom_eq_lem_67 {L : Type} [CommRing L] {δ : ℕ} {G : AuxNs781 L}
    (hG : G.IsHomogeneous δ) :
    map (aeval fun m => G.coeff m : MvPolynomial (Fin 3 →₀ ℕ) ℤ →ₐ[ℤ] L).toRingHom
      (mvpolySumDef_38 δ) = G := by
  conv_rhs => rw [coeff_sum_eq_of_mvpoly_lem_30 hG]
  simp [mvpolySumDef_38, map_sum, map_monomial]

private theorem det_eq_lem_26 {L : Type} [CommRing L] {δ : ℕ} {G : AuxNs781 L}
    (hG : G.IsHomogeneous δ) : aux_sym_42 (mvpolyDetDef_4 δ) G = (mvpolyMatrixDef_11 δ G).det := by
  set ψ := (aeval fun m => G.coeff m : MvPolynomial (Fin 3 →₀ ℕ) ℤ →ₐ[ℤ] L).toRingHom
  have : aux_sym_42 (mvpolyDetDef_4 δ) G = ψ (mvpolyDetDef_4 δ) := rfl
  rw [this, mvpolyDetDef_4, RingHom.map_det]
  congr 1
  ext c γ
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, mvpolyMatrixDef_11, matrixCoeffDef_5,
    Matrix.submatrix_apply, Matrix.of_apply, id]
  conv_rhs => rw [← mvpoly_alg_hom_eq_lem_67 hG]
  rw [eq_of_mvpoly_ring_hom_lem_43, coeff_map]

private theorem coeff_eval_eq_of_mvpoly_lem_2 {L : Type} [CommRing L] {n : ℕ} {p : MvPolynomial (Fin 3) L}
    (hp : p.IsHomogeneous n) (x : Fin 3 → L) :
    ∑ γ : finsetDef_264 n, p.coeff γ.1 * eval x (monomial γ.1 1) = eval x p := by
  conv_rhs => rw [coeff_sum_eq_of_mvpoly_lem_30 hp]
  rw [map_sum]
  simp only [Finset.sum_coe_sort (finsetDef_264 n) (fun γ => p.coeff γ * eval x (monomial γ 1))]
  exact Finset.sum_congr rfl fun γ _ => by simp [eval_monomial]

private theorem eval_eq_zero_lem_16 {L : Type} [Field L] {δ : ℕ} (hδ : 2 ≤ δ) {G : AuxNs781 L}
    (hG : G.IsHomogeneous δ) {x : Fin 3 → L} (hx : x ≠ 0) (h_step_31858 : aux_sym_5438 G x = 0)
    (r : auxDef_7774 δ) : eval x (mvpolyDetDef_7 δ G r) = 0 := by
  have aux_sym_6647 : ∀ i, eval x (pderiv i G) = 0 := fun i => by
    simpa [aux_sym_5438, coe_aeval_eq_eval] using congrFun h_step_31858 i
  rcases r with ⟨i, β⟩ | α
  · simp [mvpolyDetDef_7, aux_sym_6647]
  · exact det_eval_eq_zero_of_mvpoly_lem (fun i => hG.pderiv) (sum_eq_lem_591 hδ α) hx aux_sym_6647

private theorem aux_eq_lem_3809 {δ : ℕ} {β : Fin 3 →₀ ℕ} (h : β ∈ finsetDef_396 δ) :
    β.degree = δ - 3 := by
  unfold finsetDef_396 at h
  split_ifs at h
  · exact aux_lem_8527.1 h
  · simp at h

private theorem eq_zero_of_sum_lem_23 {L : Type} [Field L] [IsAlgClosed L] (h_step_2653 : AuxNs2876)
    (hSo : auxDef_13564) {δ : ℕ} (hδ : 2 ≤ δ) {G : AuxNs781 L} (hG : G.IsHomogeneous δ)
    (aux_sym_6647 : ∀ x : Fin 3 → L, aux_sym_5438 G x = 0 → x = 0) (c : auxDef_7774 δ → L)
    (hc : ∑ r, c r • mvpolyDetDef_7 δ G r = 0) : c = 0 := by
  set F : Fin 3 → AuxNs781 L := fun i => pderiv i G with h_step_29193
  have hF : ∀ i, (F i).IsHomogeneous (δ - 1) := fun i => hG.pderiv
  have hzero' : ∀ x : Fin 3 → L, (∀ i, eval x (F i) = 0) → x = 0 := fun x hx =>
    aux_sym_6647 x (funext fun i => by simpa [aux_sym_5438, coe_aeval_eq_eval] using hx i)
  have h_step_29447 : ∀ α : finsetDef_264 (δ - 2), c (.inr α) = 0 := by
    intro α
    by_contra aux_sym_8036
    set I := Ideal.span (Set.range F)
    have hmem : ∀ r ≠ (.inr α : auxDef_7774 δ),
        c r • (monomial α.1 1 * mvpolyDetDef_7 δ G r) ∈ I := by
      intro r hr
      rw [smul_eq_C_mul]
      apply Ideal.mul_mem_left
      rcases r with ⟨i, β⟩ | α'
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
      · apply det_ideal_mem_of_mvpoly_lem hF (sum_eq_lem_591 hδ α')
        · have := sum_eq_lem_591 hδ α; have := sum_eq_lem_591 hδ α'; omega
        · intro h
          exact hr (by rw [Subtype.ext h])
    have hsum : ∑ r, c r • (monomial α.1 1 * mvpolyDetDef_7 δ G r) = 0 := by
      simp only [← mul_smul_comm, ← Finset.mul_sum, hc, mul_zero]
    have hα_mem : c (.inr α) • (monomial α.1 1 * mvpolyDetDef_7 δ G (.inr α)) ∈ I := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (.inr α))] at hsum
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact I.neg_mem (I.sum_mem fun r hr => hmem r (Finset.ne_of_mem_erase hr))
    apply det_ideal_of_mvpoly_lem hSo hF (sum_eq_lem_591 hδ α) hzero'
    have := I.mul_mem_left (C (c (.inr α))⁻¹) hα_mem
    rw [smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ aux_sym_8036, C_1, one_mul] at this
    exact this
  have h_step_35130 : ∀ i (β : finsetDef_396 δ), c (.inl (i, β)) = 0 := by
    set q : Fin 3 → AuxNs781 L := fun i => ∑ β : finsetDef_396 δ, monomial β.1 (c (.inl (i, β)))
    have hq : q = 0 := by
      apply (h_step_2653 L).2 (δ - 1) F q hF hzero'
      · intro i
        have hhom : (q i).IsHomogeneous (δ - 3) :=
          IsHomogeneous.sum _ _ _ fun β _ => isHomogeneous_monomial _
            (aux_eq_lem_3809 β.2)
        exact lt_of_le_of_lt hhom.totalDegree_le (by omega)
      · rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hc
        simp only [h_step_29447, zero_smul, Finset.sum_const_zero, add_zero] at hc
        rw [← hc]
        simp only [q, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β _ => ?_
        simp only [mvpolyDetDef_7]
        rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
    intro i β
    have := congrArg (fun p => (p i).coeff β.1) hq
    simpa [q, coeff_sum, coeff_monomial] using this
  funext r
  rcases r with ⟨i, β⟩ | α
  · exact h_step_35130 i β
  · exact h_step_29447 α

private theorem det_iff_lem {L : Type} [Field L] [IsAlgClosed L] (h_step_2653 : AuxNs2876)
    (hSo : auxDef_13564) {δ : ℕ} (hδ : 2 ≤ δ) {G : AuxNs781 L} (hG : G.IsHomogeneous δ) :
    (mvpolyMatrixDef_11 δ G).det = 0 ↔ ∃ x ≠ (0 : Fin 3 → L), aux_sym_5438 G x = 0 := by
  have aux_sym_10077 := of_mvpoly_lem_112 hδ hG
  constructor
  · intro aux_sym_6395
    by_contra hno
    push Not at hno
    have aux_sym_6647 : ∀ x, aux_sym_5438 G x = 0 → x = 0 := fun x hx => by_contra fun h => hno x h hx
    obtain ⟨v, aux_sym_6589, h_step_12914⟩ := Matrix.exists_vecMul_eq_zero_iff.2 aux_sym_6395
    apply aux_sym_6589
    have hc := eq_zero_of_sum_lem_23 h_step_2653 hSo hδ hG aux_sym_6647 (fun r => v ((auxDef_13351 δ).symm r)) ?_
    · funext γ
      simpa using congrFun hc (auxDef_13351 δ γ)
    · ext ν
      rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      simp only [coeff_smul, smul_eq_mul]
      by_cases hν : ν ∈ finsetDef_264 (2 * δ - 4)
      · have := congrFun h_step_12914 ⟨ν, hν⟩
        simp only [vecMul, dotProduct, mvpolyMatrixDef_11, matrixCoeffDef_5, submatrix_apply, of_apply, id,
          Pi.zero_apply] at this
        rw [← Equiv.sum_comp (auxDef_13351 δ)]
        simpa using this
      · exact Finset.sum_eq_zero fun r _ => by
          rw [(aux_sym_10077 r).coeff_eq_zero fun h => hν (aux_lem_8527.2 h), mul_zero]
  · rintro ⟨x, hx, h_step_31858⟩
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun γ => eval x (monomial γ.1 1), ?_, ?_⟩
    · obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      intro h0
      have hmem : Finsupp.single k (2 * δ - 4) ∈ finsetDef_264 (2 * δ - 4) := by
        generalize 2 * δ - 4 = n
        rw [aux_lem_8527, Finsupp.degree_eq_sum]
        simp [Finsupp.single_apply]
      have := congrFun h0 ⟨_, hmem⟩
      simp only [eval_monomial, Finsupp.prod_single_index, pow_zero, one_mul, Pi.zero_apply] at this
      exact pow_ne_zero _ hk this
    · funext γ
      simp only [mulVec, dotProduct, mvpolyMatrixDef_11, matrixCoeffDef_5, submatrix_apply, of_apply, id,
        Pi.zero_apply]
      rw [coeff_eval_eq_of_mvpoly_lem_2 (aux_sym_10077 _) x]
      exact eval_eq_zero_lem_16 hδ hG hx h_step_31858 _

theorem aux_lem_3583 : AuxNs1168 := by
  intro h_step_2653 hSo δ hδ
  refine ⟨mvpolyDetDef_4 δ, aux_lem_2030 hδ,
    coeff_sum_le_lem_4 hδ, fun L _ _ G hG => ?_⟩
  rw [det_eq_lem_26 hG]
  exact det_iff_lem h_step_2653 hSo hδ hG

end aux_sym_5167.aux_sym_7962.AuxNs1513
