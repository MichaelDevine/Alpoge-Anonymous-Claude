import Proofs.MvPolynomial.MvpolyMatrixFinsetEq2

noncomputable section
namespace aux_sym_5167.AuxNs108.AuxNs5160
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs108.AuxNs1882
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : AuxNs455 (Fin d) 0} {a : Fin d → k} (ξ : Fin N → MvPolynomial (Fin d) ℤ)

def mvpolyMatrixDef_5 (c : 𝓛.γ → k) : Matrix (AuxNs105 𝓛 a ξ) (AuxNs105 𝓛 a ξ) k :=
  fun δ δ' => aux_sym_636 c (aux_sym_296 𝓛 a ξ) (pderiv (.inr (.inr ((aux_sym_329 𝓛 a ξ).symm δ'))) (aux_sym_2690 𝓛 a ξ δ))

omit [Field k] in
theorem mvpoly_aeval_eq_lem_36 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k) (Q : MvPolynomial ι ℤ)
    (n : ι) : ∑ l, aeval x (pderiv l Q) * (if l = n then 1 else 0) = aeval x (pderiv n Q) := by
  simp

omit [Field k] in
theorem mvpoly_eq_lem_202 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k) (x : ι → k) (n : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : mvpolySumDef_4 c x (fun l => if l = n then 1 else 0) P = aux_sym_636 c x (pderiv (.inr n) P) := by
  simp [mvpolySumDef_4]

theorem mvpoly_aeval_eq_lem_93 (m : Fin d) (u : finsetDef_145 𝓛) :
    aeval (aux_sym_296 𝓛 a ξ) (pderiv (.inr ((aux_sym_329 𝓛 a ξ).symm (.inl u))) (aux_sym_271 𝓛 a ξ m)) = if m = u.1 then 1 else 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    have aux_sym_8036 : 𝓛.e j ≠ u.1 := fun he => u.2 (he ▸ aux_sym_10782 𝓛 j)
    rw [aux_eq_lem_1527, pderiv_X, if_neg aux_sym_8036]
    simp [Pi.single_apply]
  · rw [aux_lem_15641 𝓛 a ξ ⟨m, h⟩, mvpolyDef_57]
    simp only [map_sub, pderiv_C, sub_zero, pderiv_X, Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq,
      Sum.inl.injEq, Subtype.ext_iff]
    split_ifs <;> simp_all

theorem mvpoly_aeval_eq_zero_lem (m : Fin d) (ε : Unit ⊕ aevalDef_26 a ξ) :
    aeval (aux_sym_296 𝓛 a ξ) (pderiv (.inr ((aux_sym_329 𝓛 a ξ).symm (.inr ε))) (aux_sym_271 𝓛 a ξ m)) = 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [aux_eq_lem_1527, pderiv_X]
    simp [Pi.single_apply]
  · rw [aux_lem_15641 𝓛 a ξ ⟨m, h⟩, mvpolyDef_57]
    simp [pderiv_X, Pi.single_apply]

theorem mvpoly_aeval_lem_51 (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) (δ : AuxNs105 𝓛 a ξ) :
    aux_sym_636 c (aux_sym_296 𝓛 a ξ) (pderiv (.inr (.inr ((aux_sym_329 𝓛 a ξ).symm δ))) (lift 𝓛 a ξ P)) =
      ∑ m, aux_sym_636 c a (pderiv (.inr m) P) *
        aeval (aux_sym_296 𝓛 a ξ) (pderiv (.inr ((aux_sym_329 𝓛 a ξ).symm δ)) (aux_sym_271 𝓛 a ξ m)) := by
  classical
  rw [← mvpoly_eq_lem_202, mvpoly_aeval_lem_53]
  simp only [mvpoly_aeval_eq_lem_36]

theorem mvpoly_eq_lem_109 (c : 𝓛.γ → k) (u u' : finsetDef_145 𝓛) :
    mvpolyMatrixDef_5 (a := a) ξ c (.inl u) (.inl u') = aux_sym_636 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
  rw [mvpolyMatrixDef_5, aux_sym_2690, mvpoly_aeval_lem_51]
  simp only [mvpoly_aeval_eq_lem_93, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem aux_eq_zero_lem_479 (c : 𝓛.γ → k) (u : finsetDef_145 𝓛) (ε : Unit ⊕ aevalDef_26 a ξ) :
    mvpolyMatrixDef_5 (a := a) ξ c (.inl u) (.inr ε) = 0 := by
  rw [mvpolyMatrixDef_5, aux_sym_2690, mvpoly_aeval_lem_51]
  simp [mvpoly_aeval_eq_zero_lem]

theorem aux_eq_lem_3655 (c : 𝓛.γ → k) (ε ε' : Unit ⊕ aevalDef_26 a ξ) :
    mvpolyMatrixDef_5 (a := a) ξ c (.inr ε) (.inr ε') = if ε = ε' then 1 else 0 := by
  classical
  rcases ε with _ | z
  · simp only [mvpolyMatrixDef_5, aux_sym_2690, mvpolyDef_57, rename_X, map_sub, pderiv_X, Pi.single_apply, Sum.inr.injEq,
      Equiv.apply_eq_iff_eq, map_one, Derivation.map_one_eq_zero, sub_zero]
    split_ifs <;> simp_all [eq_comm]
  · rw [mvpolyMatrixDef_5, aux_sym_2690, map_sub, map_sub, mvpoly_aeval_lem_51]
    simp only [mvpoly_aeval_eq_zero_lem, mul_zero, Finset.sum_const_zero, sub_zero, mvpolyDef_57, rename_X, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all [eq_comm]

theorem mvpoly_matrix_ne_zero_lem_7 (c : 𝓛.γ → k) (hS : auxDef_13735 𝓛 c a) :
    (Matrix.of fun u u' : finsetDef_145 𝓛 => aux_sym_636 c a (pderiv (.inr u'.1) (𝓛.R u.1))).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨w, hw, h_step_49038⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw
  have key := hS.2 (fun l => if h : l ∈ Finset.univ.map 𝓛.e then 0 else w ⟨l, h⟩) (fun l hl => by simp [hl])
    (fun i hi => ?_)
  · funext u
    simpa [u.2] using congrFun key u.1
  · have h1 := congrFun h_step_49038 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Finset.univ.map 𝓛.e)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mvpoly_lem_10, aux_sym_2151, dif_neg u.2, mul_comm]

theorem det_ne_zero_lem_2 (c : 𝓛.γ → k) (hS : auxDef_13735 𝓛 c a) : (mvpolyMatrixDef_5 (a := a) ξ c).det ≠ 0 := by
  classical
  have h12 : (mvpolyMatrixDef_5 (a := a) ξ c).toBlocks₁₂ = 0 := by
    ext u ε
    exact aux_eq_zero_lem_479 ξ c u ε
  have h_step_11716 : (mvpolyMatrixDef_5 (a := a) ξ c).toBlocks₂₂ = 1 := by
    ext ε ε'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, aux_eq_lem_3655, Matrix.one_apply]
  have h_step_11541 : (mvpolyMatrixDef_5 (a := a) ξ c).toBlocks₁₁ = Matrix.of fun u u' : finsetDef_145 𝓛 => aux_sym_636 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
    ext u u'
    exact mvpoly_eq_lem_109 ξ c u u'
  rw [← Matrix.fromBlocks_toBlocks (mvpolyMatrixDef_5 (a := a) ξ c), h12, Matrix.det_fromBlocks_zero₁₂, h_step_11716, Matrix.det_one, mul_one,
    h_step_11541]
  exact mvpoly_matrix_ne_zero_lem_7 c hS

theorem mvpoly_aeval_lem_14 (c : 𝓛.γ → k) (i j : Fin (aux_decl_128 𝓛 a ξ)) :
    aeval (aux_sym_296 𝓛 a ξ) (pderiv (Sum.inr j : AuxNs985 𝓛 a ξ) (subst c (aux_sym_2690 𝓛 a ξ (aux_sym_329 𝓛 a ξ i)))) =
      aux_sym_636 c (aux_sym_296 𝓛 a ξ) (pderiv (.inr (.inr j)) (aux_sym_2690 𝓛 a ξ (aux_sym_329 𝓛 a ξ i))) := by
  classical
  rw [mvpoly_lem_10, aux_sym_2151]

theorem aeval_ne_zero_lem_18 (c : 𝓛.γ → k) (hS : auxDef_13735 𝓛 c a) :
    aeval (aux_sym_296 𝓛 a ξ) (aux_sym_5167.V.AuxNs391.aux_sym_343 fun j => subst c ((aux_sym_2671 𝓛 a ξ).ρ j)) ≠ 0 := by
  classical
  rw [aux_sym_5167.V.AuxNs391.aux_sym_343, AlgHom.map_det]
  have hE : (aeval (aux_sym_296 𝓛 a ξ)).mapMatrix (Matrix.of fun i j => pderiv (.inr j) (subst c ((aux_sym_2671 𝓛 a ξ).ρ i))) =
      (mvpolyMatrixDef_5 (a := a) ξ c).submatrix (aux_sym_329 𝓛 a ξ) (aux_sym_329 𝓛 a ξ) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, mvpolyMatrixDef_5,
      Equiv.symm_apply_apply]
    exact mvpoly_aeval_lem_14 ξ c i j
  rw [hE, Matrix.det_submatrix_equiv_self]
  exact det_ne_zero_lem_2 ξ c hS

end aux_sym_5167.AuxNs108.AuxNs5160
