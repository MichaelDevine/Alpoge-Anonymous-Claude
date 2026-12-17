import Proofs.MvPolynomial.MvpolyMatrixFinset2

noncomputable section
namespace aux_sym_5167.AuxNs108.AuxNs5160
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs108.AuxNs1882
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : AuxNs455 (Fin d) 0} {a : Fin d → k} (ξ : Fin N → MvPolynomial (Fin d) ℤ)

omit [Field k] in
theorem mvpoly_aeval_eq_lem_130 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x w : ι → k) (n : ι) :
    ∑ l, aeval x (pderiv l (X n : MvPolynomial ι ℤ)) * w l = w n := by
  simp [pderiv_X, Pi.single_apply]

omit [Field k] in
theorem mvpoly_eq_lem_224 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k) (x w : ι → k) (n : ι) :
    mvpolySumDef_4 c x w (X (.inr n) : MvPolynomial (γ ⊕ ι) ℤ) = w n := by
  classical
  simp [mvpolySumDef_4, pderiv_X, Pi.single_apply]

theorem mvpoly_aeval_lem_53 (c : 𝓛.γ → k) (w : AuxNs985 𝓛 a ξ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    mvpolySumDef_4 c (aux_sym_296 𝓛 a ξ) w (lift 𝓛 a ξ P) =
      ∑ m, aux_sym_636 c a (pderiv (.inr m) P) * ∑ l, aeval (aux_sym_296 𝓛 a ξ) (pderiv l (aux_sym_271 𝓛 a ξ m)) * w l := by
  classical
  have aux_sym_6589 : (fun n => aux_sym_636 c (aux_sym_296 𝓛 a ξ)
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (aux_sym_271 𝓛 a ξ l)) n : MvPolynomial _ ℤ)) =
      Sum.elim c a := by
    simp only [aeval_eq_of_mvpoly_lem_60]
    exact mvpoly_aeval_lem_42 𝓛 a ξ c
  rw [lift, mvpoly_aeval_eq_lem_34, aux_sym_6589, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mvpoly_eq_zero_lem_46, mul_zero, Finset.sum_const_zero, zero_add,
    mvpoly_aeval_eq_lem_115, aeval_eq_of_mvpoly_lem_60]

theorem mvpoly_aeval_eq_of_matrix_lem_4 {v : Matrix (Fin 𝓛.s) (Fin d) k} (aux_sym_6589 : ∀ i j, v i (𝓛.e j) = if i = j then 1 else 0)
    (i : Fin 𝓛.s) (m : Fin d) :
    ∑ l, aeval (aux_sym_296 𝓛 a ξ) (pderiv l (aux_sym_271 𝓛 a ξ m)) * aux_decl_207 𝓛 a ξ v i l = v i m := by
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [aux_eq_lem_1527, mvpoly_aeval_eq_lem_130, aux_sym_6589]
    rfl
  · rw [aux_lem_15641 𝓛 a ξ ⟨m, h⟩]
    simp only [map_sub, pderiv_C, sub_zero, mvpolyDef_57, mvpoly_aeval_eq_lem_130, aux_decl_207, Sum.elim_inr,
      Equiv.apply_symm_apply, mvpolyMatrixAevalDef_2]

theorem mvpoly_aeval_lem_26 (c : 𝓛.γ → k) (Q : MvPolynomial (Fin d) ℤ) (m : Fin d) :
    aux_sym_636 c a (pderiv (.inr m) (rename .inr Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ)) = aeval a (pderiv m Q) := by
  rw [pderiv_rename Sum.inr_injective, aeval_eq_of_mvpoly_lem_60, aeval_rename]
  rfl

theorem eq_zero_of_matrix_lem_18 (c : 𝓛.γ → k) {v : Matrix (Fin 𝓛.s) (Fin d) k} (aux_sym_6589 : mvpolyMatrixSumDef_7 𝓛 c a v)
    (i : Fin 𝓛.s) (δ : AuxNs105 𝓛 a ξ) : mvpolySumDef_4 c (aux_sym_296 𝓛 a ξ) (aux_decl_207 𝓛 a ξ v i) (aux_sym_2690 𝓛 a ξ δ) = 0 := by
  classical
  rcases δ with u | _ | z
  · rw [aux_sym_2690, mvpoly_aeval_lem_53]
    simp only [mvpoly_aeval_eq_of_matrix_lem_4 ξ aux_sym_6589.1]
    exact aux_sym_6589.2 i u.1 u.2
  · rw [aux_sym_2690, eq_of_mvpoly_lem_70, mvpoly_eq_zero_lem_69, mvpolyDef_57, rename_X, mvpoly_eq_lem_224]
    simp [aux_decl_207, mvpolyMatrixAevalDef_2]
  · rw [aux_sym_2690, eq_of_mvpoly_lem_70, mvpoly_aeval_lem_53, mvpolyDef_57, rename_X, mvpoly_eq_lem_224]
    simp only [mvpoly_aeval_eq_of_matrix_lem_4 ξ aux_sym_6589.1, mvpoly_aeval_lem_26]
    simp [aux_decl_207, mvpolyMatrixAevalDef_2]

end aux_sym_5167.AuxNs108.AuxNs5160
