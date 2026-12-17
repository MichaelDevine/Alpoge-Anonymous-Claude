import Proofs.Derivation.DerivationMvpolyMatrixEq53

noncomputable section
namespace aux_sym_5167.AuxNs108.AuxNs5160
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs108.AuxNs1882
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : AuxNs455 (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

omit [Field k] in
theorem mvpoly_aeval_eq_lem_130 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x w : ι → k) (n : ι) :
    ∑ l, aeval x (pderiv l (X n : MvPolynomial ι ℤ)) * w l = w n := by
  simp [pderiv_X, Pi.single_apply]

omit [Field k] in
theorem mvpoly_eq_lem_224 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x w : ι → k) (n : ι) :
    mvpolySumDef_4 c x w (X (.inr n) : MvPolynomial (γ ⊕ ι) ℤ) = w n := by
  classical
  simp [mvpolySumDef_4, pderiv_X, Pi.single_apply]

theorem mvpoly_aeval_lem_53 (c : 𝓛.γ → k) (w : AuxNs985 𝓛 a ξ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    mvpolySumDef_4 c (aux_sym_296 𝓛 a ξ) w (lift 𝓛 a ξ P) =
      ∑ m, aux_sym_636 c a (pderiv (.inr m) P) * ∑ l,
          aeval (aux_sym_296 𝓛 a ξ) (pderiv l (aux_sym_271 𝓛 a ξ m)) * w l := by
  classical
  have aux_sym_6589 : (fun n => aux_sym_636 c (aux_sym_296 𝓛 a ξ)
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (aux_sym_271 𝓛 a ξ l)) n :
          MvPolynomial _ ℤ)) =
      Sum.elim c a := by
    simp only [aeval_eq_of_mvpoly_lem_60]
    exact mvpoly_aeval_lem_42 𝓛 a ξ c
  rw [lift, mvpoly_aeval_eq_lem_34, aux_sym_6589, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mvpoly_eq_zero_lem_46, mul_zero, Finset.sum_const_zero,
      zero_add,
    mvpoly_aeval_eq_lem_115, aeval_eq_of_mvpoly_lem_60]

theorem mvpoly_aeval_eq_of_matrix_lem_4 {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (aux_sym_6589 : ∀ i j, v i (𝓛.e j) = if i = j then 1 else 0)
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
    aux_sym_636 c a (pderiv (.inr m) (rename .inr Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ)) =
        aeval a (pderiv m Q) := by
  rw [pderiv_rename Sum.inr_injective, aeval_eq_of_mvpoly_lem_60, aeval_rename]
  rfl

theorem eq_zero_of_matrix_lem_18 (c : 𝓛.γ → k) {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (aux_sym_6589 : mvpolyMatrixSumDef_7 𝓛 c a v)
    (i : Fin 𝓛.s) (δ : AuxNs105 𝓛 a ξ) : mvpolySumDef_4 c (aux_sym_296 𝓛 a ξ) (aux_decl_207 𝓛 a ξ v i)
        (aux_sym_2690 𝓛 a ξ δ) = 0 := by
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

end

noncomputable section
namespace aux_sym_5167.AuxNs108.AuxNs5160
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs108.AuxNs1882
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : AuxNs455 (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

def mvpolyMatrixDef_5 (c : 𝓛.γ → k) : Matrix (AuxNs105 𝓛 a ξ) (AuxNs105 𝓛 a ξ) k :=
  fun δ δ' => aux_sym_636 c (aux_sym_296 𝓛 a ξ) (pderiv (.inr (.inr ((aux_sym_329 𝓛 a ξ).symm δ'))) (aux_sym_2690 𝓛 a ξ δ))

omit [Field k] in
theorem mvpoly_aeval_eq_lem_36 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k)
    (Q : MvPolynomial ι ℤ)
    (n : ι) : ∑ l, aeval x (pderiv l Q) * (if l = n then 1 else 0) = aeval x (pderiv n Q) := by
  simp

omit [Field k] in
theorem mvpoly_eq_lem_202 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x : ι → k) (n : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : mvpolySumDef_4 c x (fun l => if l = n then 1 else 0) P =
        aux_sym_636 c x (pderiv (.inr n) P) := by
  simp [mvpolySumDef_4]

theorem mvpoly_aeval_eq_lem_93 (m : Fin d) (u : finsetDef_145 𝓛) :
    aeval (aux_sym_296 𝓛 a ξ) (pderiv (.inr ((aux_sym_329 𝓛 a ξ).symm (.inl u))) (aux_sym_271 𝓛 a ξ m)) = if m =
        u.1 then 1 else 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    have aux_sym_8036 : 𝓛.e j ≠ u.1 := fun he => u.2 (he ▸ aux_sym_10782 𝓛 j)
    rw [aux_eq_lem_1527, pderiv_X, if_neg aux_sym_8036]
    simp [Pi.single_apply]
  · rw [aux_lem_15641 𝓛 a ξ ⟨m, h⟩, mvpolyDef_57]
    simp only [map_sub, pderiv_C, sub_zero, pderiv_X, Pi.single_apply, Sum.inr.injEq,
        Equiv.apply_eq_iff_eq,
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
  simp only [mvpoly_aeval_eq_lem_93, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

theorem aux_eq_zero_lem_479 (c : 𝓛.γ → k) (u : finsetDef_145 𝓛) (ε : Unit ⊕ aevalDef_26 a ξ) :
    mvpolyMatrixDef_5 (a := a) ξ c (.inl u) (.inr ε) = 0 := by
  rw [mvpolyMatrixDef_5, aux_sym_2690, mvpoly_aeval_lem_51]
  simp [mvpoly_aeval_eq_zero_lem]

theorem aux_eq_lem_3655 (c : 𝓛.γ → k) (ε ε' : Unit ⊕ aevalDef_26 a ξ) :
    mvpolyMatrixDef_5 (a := a) ξ c (.inr ε) (.inr ε') = if ε = ε' then 1 else 0 := by
  classical
  rcases ε with _ | z
  · simp only [mvpolyMatrixDef_5, aux_sym_2690, mvpolyDef_57, rename_X, map_sub, pderiv_X, Pi.single_apply,
        Sum.inr.injEq,
      Equiv.apply_eq_iff_eq, map_one, Derivation.map_one_eq_zero, sub_zero]
    split_ifs <;> simp_all [eq_comm]
  · rw [mvpolyMatrixDef_5, aux_sym_2690, map_sub, map_sub, mvpoly_aeval_lem_51]
    simp only [mvpoly_aeval_eq_zero_lem, mul_zero, Finset.sum_const_zero, sub_zero, mvpolyDef_57,
        rename_X, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all [eq_comm]

theorem mvpoly_matrix_ne_zero_lem_7 (c : 𝓛.γ → k) (hS : auxDef_13735 𝓛 c a) :
    (Matrix.of fun u u' : finsetDef_145 𝓛 => aux_sym_636 c a (pderiv (.inr u'.1) (𝓛.R u.1))).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨w, hw, h_step_49038⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw
  have key := hS.2 (fun l => if h : l ∈ Finset.univ.map 𝓛.e then 0 else w ⟨l, h⟩)
      (fun l hl => by simp [hl])
    (fun i hi => ?_)
  · funext u
    simpa [u.2] using congrFun key u.1
  · have h1 := congrFun h_step_49038 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Finset.univ.map 𝓛.e)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mvpoly_lem_10, aux_sym_2151, dif_neg u.2, mul_comm]

theorem det_ne_zero_lem_2 (c : 𝓛.γ → k) (hS : auxDef_13735 𝓛 c a) :
    (mvpolyMatrixDef_5 (a := a) ξ c).det ≠ 0 := by
  classical
  have h12 : (mvpolyMatrixDef_5 (a := a) ξ c).toBlocks₁₂ = 0 := by
    ext u ε
    exact aux_eq_zero_lem_479 ξ c u ε
  have h_step_11716 : (mvpolyMatrixDef_5 (a := a) ξ c).toBlocks₂₂ = 1 := by
    ext ε ε'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, aux_eq_lem_3655, Matrix.one_apply]
  have h_step_11541 : (mvpolyMatrixDef_5 (a := a) ξ c).toBlocks₁₁ = Matrix.of fun u u' : finsetDef_145 𝓛 =>
      aux_sym_636 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
    ext u u'
    exact mvpoly_eq_lem_109 ξ c u u'
  rw [← Matrix.fromBlocks_toBlocks (mvpolyMatrixDef_5 (a := a) ξ c), h12, Matrix.det_fromBlocks_zero₁₂,
      h_step_11716, Matrix.det_one, mul_one,
    h_step_11541]
  exact mvpoly_matrix_ne_zero_lem_7 c hS

theorem mvpoly_aeval_lem_14 (c : 𝓛.γ → k) (i j : Fin (aux_decl_128 𝓛 a ξ)) :
    aeval (aux_sym_296 𝓛 a ξ) (pderiv (Sum.inr j : AuxNs985 𝓛 a ξ)
        (subst c (aux_sym_2690 𝓛 a ξ (aux_sym_329 𝓛 a ξ i)))) =
      aux_sym_636 c (aux_sym_296 𝓛 a ξ) (pderiv (.inr (.inr j)) (aux_sym_2690 𝓛 a ξ (aux_sym_329 𝓛 a ξ i))) := by
  classical
  rw [mvpoly_lem_10, aux_sym_2151]

theorem aeval_ne_zero_lem_18 (c : 𝓛.γ → k) (hS : auxDef_13735 𝓛 c a) :
    aeval (aux_sym_296 𝓛 a ξ) (aux_sym_5167.V.AuxNs391.aux_sym_343 fun j => subst c ((aux_sym_2671 𝓛 a ξ).ρ j)) ≠ 0 := by
  classical
  rw [aux_sym_5167.V.AuxNs391.aux_sym_343, AlgHom.map_det]
  have hE : (aeval (aux_sym_296 𝓛 a ξ)).mapMatrix
      (Matrix.of fun i j => pderiv (.inr j) (subst c ((aux_sym_2671 𝓛 a ξ).ρ i))) =
      (mvpolyMatrixDef_5 (a := a) ξ c).submatrix (aux_sym_329 𝓛 a ξ) (aux_sym_329 𝓛 a ξ) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
        mvpolyMatrixDef_5,
      Equiv.symm_apply_apply]
    exact mvpoly_aeval_lem_14 ξ c i j
  rw [hE, Matrix.det_submatrix_equiv_self]
  exact det_ne_zero_lem_2 ξ c hS

end aux_sym_5167.AuxNs108.AuxNs5160

end

noncomputable section
namespace aux_sym_5167.AuxNs108.AuxNs5160
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_10678.AuxNs6472

theorem eq_of_mvpoly_lem_278 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (rename f P) = mvpolyCoeffSumDef_18 P := by
  classical
  unfold mvpolyCoeffSumDef_18
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
      Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem le_of_mvpoly_lem_46 {σ : Type} (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (P - Q) ≤
    mvpolyCoeffSumDef_18 P + mvpolyCoeffSumDef_18 Q := by
  rw [sub_eq_add_neg]
  exact (le_of_mvpoly_lem_32 _ _).trans (by rw [eq_of_mvpoly_lem_133])

theorem aux_lem_12292 {σ : Type} (n : σ) : aux_sym_270 2 1 (X n : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X n).le, ?_⟩
  rw [X, aux_lem_10125]
  norm_num

theorem mvpoly_lem_124 {σ : Type} (n : σ) {t : ℤ} (ht : t.natAbs ≤ 1) :
    aux_sym_270 2 1 (X n - C t : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X n).le (by rw [totalDegree_C]; omega)),
    (le_of_mvpoly_lem_46 _ _).trans ?_⟩
  rw [X, C_apply, aux_lem_10125, aux_lem_10125]
  norm_num
  omega

theorem aeval_of_mvpoly_lem_47 {σ τ : Type} {b : ℕ} (Φ : σ → MvPolynomial τ ℤ) (hΦ : ∀ m, aux_sym_270 2 1 (Φ m))
    {P : MvPolynomial σ ℤ} (hP : aux_sym_388 b P) :
    (aeval Φ P).totalDegree ≤ b ∧ mvpolyCoeffSumDef_18 (aeval Φ P) ≤ 2 ^ b * 2 ^ b := by
  have hm : ∀ m ∈ P.support, 1 * (m.sum fun _ e => e) ≤ b := fun m hm => by
    rw [one_mul]
    exact (le_totalDegree hm).trans hP.1
  rw [P.as_sum, map_sum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm' => (mvpoly_aeval_le_lem_19 Φ hΦ m _).1.trans (hm m hm'))
  · refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
    calc ∑ m ∈ P.support, mvpolyCoeffSumDef_18 (aeval Φ (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ b := Finset.sum_le_sum fun m hm' =>
          (mvpoly_aeval_le_lem_19 Φ hΦ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hm m hm')))
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hP.2

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : AuxNs455 (Fin d) 0) (a : Fin d → k)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

theorem aux_lem_10574 (l : Fin d) : aux_sym_270 2 1 (aux_sym_271 𝓛 a ξ l) := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [aux_eq_lem_1527]
    exact aux_lem_12292 _
  · rw [aux_lem_15641 𝓛 a ξ ⟨l, h⟩, mvpolyDef_57]
    exact mvpoly_lem_124 _ (aux_le_lem_8672 a l)

theorem mvpoly_lem_132 (m : 𝓛.γ ⊕ Fin d) :
    aux_sym_270 2 1 (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (aux_sym_271 𝓛 a ξ l)) m :
      MvPolynomial (𝓛.γ ⊕ AuxNs985 𝓛 a ξ) ℤ) := by
  rcases m with g | l
  · exact aux_lem_12292 _
  · have h := aux_lem_10574 𝓛 a ξ l
    exact ⟨(totalDegree_rename_le _ _).trans
        h.1, by rw [Sum.elim_inr, eq_of_mvpoly_lem_278 Sum.inr_injective]; exact h.2⟩

theorem mvpoly_le_lem_353 {b : ℕ} {P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ} (hP : aux_sym_388 b P) :
    (lift 𝓛 a ξ P).totalDegree ≤ b ∧ mvpolyCoeffSumDef_18 (lift 𝓛 a ξ P) ≤ 2 ^ b * 2 ^ b :=
  aeval_of_mvpoly_lem_47 _ (mvpoly_lem_132 𝓛 a ξ) hP

theorem aux_sym_10023 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ}
    (hP : aux_sym_388 b P) : aux_sym_388 b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (eq_of_mvpoly_lem_278 hf P).trans_le hP.2⟩

theorem aux_lem_1313 {g e : ℕ} (hg : 𝓛.AuxNs32 g) (h_step_7586 : e ≤ g) (hξ : ∀ i, aux_sym_388 e (ξ i))
    (δ : AuxNs105 𝓛 a ξ) :
    aux_sym_388 (2 * g + 1) (aux_sym_2690 𝓛 a ξ δ) := by
  have h2 : ∀ n : ℕ, n ≤ g → 2 ^ n * 2 ^ n ≤ 2 ^ (2 * g) := fun n hn => by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * g + 1) = 2 ^ (2 * g) + 2 ^ (2 * g) := by ring
  have h4 : 1 ≤ 2 ^ (2 * g) := Nat.one_le_two_pow
  rcases δ with u | _ | z
  · have h := mvpoly_le_lem_353 𝓛 a ξ (hg.2.1 u.1)
    exact ⟨h.1.trans (by omega), h.2.trans ((h2 g le_rfl).trans (by omega))⟩
  · rw [aux_sym_2690, mvpolyDef_57, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (by simp)),
      (le_of_mvpoly_lem_46 _ _).trans ?_⟩
    rw [X, aux_lem_10125, mvpoly_eq_lem_190]
    omega
  · have h := mvpoly_le_lem_353 𝓛 a ξ (aux_sym_10023 Sum.inr_injective (hξ z.1))
    rw [aux_sym_2690, mvpolyDef_57, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
        (h.1.trans (by omega))),
      (le_of_mvpoly_lem_46 _ _).trans ?_⟩
    rw [X, aux_lem_10125]
    have := (h.2.trans (h2 e h_step_7586))
    simp only [Int.natAbs_one]
    omega

theorem aux_lem_22507 {g e : ℕ} (hg : 𝓛.AuxNs32 g) (h_step_7586 : e ≤ g) (hξ : ∀ i, aux_sym_388 e (ξ i)) :
    (aux_sym_2671 𝓛 a ξ).AuxNs32 (2 * g + 1) :=
  ⟨hg.1.trans (by omega), fun _ => ⟨by simp [aux_sym_2671], by simp [aux_sym_2671]⟩,
    fun j => aux_lem_1313 𝓛 a ξ hg h_step_7586 hξ (aux_sym_329 𝓛 a ξ j)⟩

theorem mvpoly_aeval_eq_lem_68 {e : ℕ} (he : 0 < e) (hξ : ∀ i, aux_sym_388 e (ξ i)) (l : AuxNs985 𝓛 a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, aux_sym_388 e P ∧ aux_sym_296 𝓛 a ξ l = aeval a P := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases l with j | j
  · refine ⟨X (𝓛.e j), ⟨(totalDegree_X _).trans_le he, ?_⟩, by simp [aux_sym_296]⟩
    have := (aux_lem_12292 (𝓛.e j)).2
    exact this.trans (by simpa using h2)
  · simp only [aux_sym_296, Sum.elim_inr]
    rcases aux_sym_329 𝓛 a ξ j with u | _ | z
    · have hs := mvpoly_lem_124 u.1 (t := -shift a u.1) (by simpa using aux_le_lem_8672 a u.1)
      refine ⟨X u.1 - C (-shift a u.1), ⟨hs.1.trans he, hs.2.trans (by simpa using h2)⟩, ?_⟩
      simp [aevalDef_19]
    · exact ⟨1, ⟨by simp, by rw [← mvpolyCoeffSumDef_18, mvpoly_eq_lem_190]; exact Nat.one_le_two_pow⟩, by
          simp [aevalDef_19]⟩
    · exact ⟨ξ z.1, hξ z.1, rfl⟩

end aux_sym_5167.AuxNs108.AuxNs5160

end
