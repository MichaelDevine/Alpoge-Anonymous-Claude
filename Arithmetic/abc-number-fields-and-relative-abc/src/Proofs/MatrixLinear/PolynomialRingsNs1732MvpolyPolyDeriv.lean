import Proofs.PolynomialRings.PolynomialRingsNs592SubstitutionPolynomialRingsEqPart2

noncomputable section
namespace Arithmetic2.RelativeForm.PolynomialRingsNs1732
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.RelativeForm.PolynomialRingsNs592
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : PolynomialRingsNs116 (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

omit [Field k] in
theorem mvpoly_poly_deriv_eq_lem_272 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x w : ι → k) (n : ι) :
    ∑ l, aeval x (pderiv l (X n : MvPolynomial ι ℤ)) * w l = w n := by
  simp [pderiv_X, Pi.single_apply]

omit [Field k] in
theorem mvpoly_poly_eq_lem_2532 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x w : ι → k) (n : ι) :
    mvpolyPolyDerivDef_6 c x w (X (.inr n) : MvPolynomial (γ ⊕ ι) ℤ) = w n := by
  classical
  simp [mvpolyPolyDerivDef_6, pderiv_X, Pi.single_apply]

theorem deriv_sum_eq_of_mvpoly_poly_lem_122 (c : 𝓛.γ → k) (w : ConvexMeasureNs240 𝓛 a ξ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    mvpolyPolyDerivDef_6 c (core_arithmetic_nonempty_lem 𝓛 a ξ) w (lift 𝓛 a ξ P) =
      ∑ m, abelianHeightsDef_36 c a (pderiv (.inr m) P) * ∑ l,
          aeval (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv l (artinGaloisDef_50 𝓛 a ξ m)) * w l := by
  classical
  have core_arithmetic_eq_lem_15176 : (fun n => abelianHeightsDef_36 c (core_arithmetic_nonempty_lem 𝓛 a ξ)
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (artinGaloisDef_50 𝓛 a ξ l)) n :
          MvPolynomial _ ℤ)) =
      Sum.elim c a := by
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_400]
    exact mvpoly_poly_eq_lem_1674 𝓛 a ξ c
  rw [lift, deriv_sum_eq_of_mvpoly_poly_lem_48, core_arithmetic_eq_lem_15176, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mvpoly_poly_deriv_eq_zero_lem_22, mul_zero, Finset.sum_const_zero,
      zero_add,
    mvpoly_poly_deriv_eq_lem_244, polynomial_rings_eq_of_mvpoly_poly_lem_400]

theorem deriv_sum_eq_of_matrix_lem_4 {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (core_arithmetic_eq_lem_15176 : ∀ i j, v i (𝓛.e j) = if i = j then 1 else 0)
    (i : Fin 𝓛.s) (m : Fin d) :
    ∑ l, aeval (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv l (artinGaloisDef_50 𝓛 a ξ m)) * tangent_2 𝓛 a ξ v i l = v i m := by
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [polynomial_rings_eq_lem_614, mvpoly_poly_deriv_eq_lem_272, core_arithmetic_eq_lem_15176]
    rfl
  · rw [mvpoly_poly_eq_lem_1262 𝓛 a ξ ⟨m, h⟩]
    simp only [map_sub, pderiv_C, sub_zero, mvpolyPolyDef_260, mvpoly_poly_deriv_eq_lem_272, tangent_2, Sum.elim_inr,
      Equiv.apply_symm_apply, matrixMatrixDerivDef]

theorem deriv_eq_of_mvpoly_poly_lem_72 (c : 𝓛.γ → k) (Q : MvPolynomial (Fin d) ℤ) (m : Fin d) :
    abelianHeightsDef_36 c a (pderiv (.inr m) (rename .inr Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ)) =
        aeval a (pderiv m Q) := by
  rw [pderiv_rename Sum.inr_injective, polynomial_rings_eq_of_mvpoly_poly_lem_400, aeval_rename]
  rfl

theorem polynomial_rings_eq_zero_of_matrix_lem_4 (c : 𝓛.γ → k) {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (core_arithmetic_eq_lem_15176 : IsDerivSumMatrixEqZeroPred 𝓛 c a v)
    (i : Fin 𝓛.s) (δ : Variants 𝓛 a ξ) : mvpolyPolyDerivDef_6 c (core_arithmetic_nonempty_lem 𝓛 a ξ) (tangent_2 𝓛 a ξ v i)
        (mvpolyPolyDef_368 𝓛 a ξ δ) = 0 := by
  classical
  rcases δ with u | _ | z
  · rw [mvpolyPolyDef_368, deriv_sum_eq_of_mvpoly_poly_lem_122]
    simp only [deriv_sum_eq_of_matrix_lem_4 ξ core_arithmetic_eq_lem_15176.1]
    exact core_arithmetic_eq_lem_15176.2 i u.1 u.2
  · rw [mvpolyPolyDef_368, polynomial_rings_eq_of_mvpoly_poly_lem_334, mvpoly_poly_eq_zero_lem_278, mvpolyPolyDef_260, rename_X, mvpoly_poly_eq_lem_2532]
    simp [tangent_2, matrixMatrixDerivDef]
  · rw [mvpolyPolyDef_368, polynomial_rings_eq_of_mvpoly_poly_lem_334, deriv_sum_eq_of_mvpoly_poly_lem_122, mvpolyPolyDef_260, rename_X, mvpoly_poly_eq_lem_2532]
    simp only [deriv_sum_eq_of_matrix_lem_4 ξ core_arithmetic_eq_lem_15176.1, deriv_eq_of_mvpoly_poly_lem_72]
    simp [tangent_2, matrixMatrixDerivDef]

end Arithmetic2.RelativeForm.PolynomialRingsNs1732

end

noncomputable section
namespace Arithmetic2.RelativeForm.PolynomialRingsNs1732
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.RelativeForm.PolynomialRingsNs592
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : PolynomialRingsNs116 (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

def mvpolyPolyMatrixDef_28 (c : 𝓛.γ → k) : Matrix (Variants 𝓛 a ξ) (Variants 𝓛 a ξ) k :=
  fun δ δ' => abelianHeightsDef_36 c (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv (.inr (.inr ((cardDef_6 𝓛 a ξ).symm δ'))) (mvpolyPolyDef_368 𝓛 a ξ δ))

omit [Field k] in
theorem deriv_sum_eq_of_mvpoly_poly_lem_50 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k)
    (Q : MvPolynomial ι ℤ)
    (n : ι) : ∑ l, aeval x (pderiv l Q) * (if l = n then 1 else 0) = aeval x (pderiv n Q) := by
  simp

omit [Field k] in
theorem deriv_eq_of_mvpoly_poly_lem_184 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x : ι → k) (n : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : mvpolyPolyDerivDef_6 c x (fun l => if l = n then 1 else 0) P =
        abelianHeightsDef_36 c x (pderiv (.inr n) P) := by
  simp [mvpolyPolyDerivDef_6]

theorem deriv_eq_lem_576 (m : Fin d) (u : PolynomialRingsStruct146 𝓛) :
    aeval (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv (.inr ((cardDef_6 𝓛 a ξ).symm (.inl u))) (artinGaloisDef_50 𝓛 a ξ m)) = if m =
        u.1 then 1 else 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    have coeff_ne_zero_of_val_lem : 𝓛.e j ≠ u.1 := fun he => u.2 (he ▸ poly_mem_lem_46 𝓛 j)
    rw [polynomial_rings_eq_lem_614, pderiv_X, if_neg coeff_ne_zero_of_val_lem]
    simp [Pi.single_apply]
  · rw [mvpoly_poly_eq_lem_1262 𝓛 a ξ ⟨m, h⟩, mvpolyPolyDef_260]
    simp only [map_sub, pderiv_C, sub_zero, pderiv_X, Pi.single_apply, Sum.inr.injEq,
        Equiv.apply_eq_iff_eq,
      Sum.inl.injEq, Subtype.ext_iff]
    split_ifs <;> simp_all

theorem deriv_eq_zero_lem_2 (m : Fin d) (ε : Unit ⊕ PolynomialRingsStruct324 a ξ) :
    aeval (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv (.inr ((cardDef_6 𝓛 a ξ).symm (.inr ε))) (artinGaloisDef_50 𝓛 a ξ m)) = 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [polynomial_rings_eq_lem_614, pderiv_X]
    simp [Pi.single_apply]
  · rw [mvpoly_poly_eq_lem_1262 𝓛 a ξ ⟨m, h⟩, mvpolyPolyDef_260]
    simp [pderiv_X, Pi.single_apply]

theorem deriv_sum_eq_of_mvpoly_poly_lem_120 (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) (δ : Variants 𝓛 a ξ) :
    abelianHeightsDef_36 c (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv (.inr (.inr ((cardDef_6 𝓛 a ξ).symm δ))) (lift 𝓛 a ξ P)) =
      ∑ m, abelianHeightsDef_36 c a (pderiv (.inr m) P) *
        aeval (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv (.inr ((cardDef_6 𝓛 a ξ).symm δ)) (artinGaloisDef_50 𝓛 a ξ m)) := by
  classical
  rw [← deriv_eq_of_mvpoly_poly_lem_184, deriv_sum_eq_of_mvpoly_poly_lem_122]
  simp only [deriv_sum_eq_of_mvpoly_poly_lem_50]

theorem matrix_linear_prop_lem_1148 (c : 𝓛.γ → k) (u u' : PolynomialRingsStruct146 𝓛) :
    mvpolyPolyMatrixDef_28 (a := a) ξ c (.inl u) (.inl u') = abelianHeightsDef_36 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
  rw [mvpolyPolyMatrixDef_28, mvpolyPolyDef_368, deriv_sum_eq_of_mvpoly_poly_lem_120]
  simp only [deriv_eq_lem_576, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

theorem matrix_linear_prop_lem_510 (c : 𝓛.γ → k) (u : PolynomialRingsStruct146 𝓛) (ε : Unit ⊕ PolynomialRingsStruct324 a ξ) :
    mvpolyPolyMatrixDef_28 (a := a) ξ c (.inl u) (.inr ε) = 0 := by
  rw [mvpolyPolyMatrixDef_28, mvpolyPolyDef_368, deriv_sum_eq_of_mvpoly_poly_lem_120]
  simp [deriv_eq_zero_lem_2]

theorem matrix_linear_prop_lem_502 (c : 𝓛.γ → k) (ε ε' : Unit ⊕ PolynomialRingsStruct324 a ξ) :
    mvpolyPolyMatrixDef_28 (a := a) ξ c (.inr ε) (.inr ε') = if ε = ε' then 1 else 0 := by
  classical
  rcases ε with _ | z
  · simp only [mvpolyPolyMatrixDef_28, mvpolyPolyDef_368, mvpolyPolyDef_260, rename_X, map_sub, pderiv_X, Pi.single_apply,
        Sum.inr.injEq,
      Equiv.apply_eq_iff_eq, map_one, Derivation.map_one_eq_zero, sub_zero]
    split_ifs <;> simp_all [eq_comm]
  · rw [mvpolyPolyMatrixDef_28, mvpolyPolyDef_368, map_sub, map_sub, deriv_sum_eq_of_mvpoly_poly_lem_120]
    simp only [deriv_eq_zero_lem_2, mul_zero, Finset.sum_const_zero, sub_zero, mvpolyPolyDef_260,
        rename_X, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all [eq_comm]

theorem matrix_det_deriv_ne_zero_lem (c : 𝓛.γ → k) (hS : IsMvpolyPolyPropPred234 𝓛 c a) :
    (Matrix.of fun u u' : PolynomialRingsStruct146 𝓛 => abelianHeightsDef_36 c a (pderiv (.inr u'.1) (𝓛.R u.1))).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨w, hw, h_eq_hyp_8578⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw
  have key := hS.2 (fun l => if h : l ∈ Finset.univ.map 𝓛.e then 0 else w ⟨l, h⟩)
      (fun l hl => by simp [hl])
    (fun i hi => ?_)
  · funext u
    simpa [u.2] using congrFun key u.1
  · have h1 := congrFun h_eq_hyp_8578 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Finset.univ.map 𝓛.e)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [deriv_eq_of_mvpoly_poly_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_232, dif_neg u.2, mul_comm]

theorem det_ne_zero_lem_4 (c : 𝓛.γ → k) (hS : IsMvpolyPolyPropPred234 𝓛 c a) :
    (mvpolyPolyMatrixDef_28 (a := a) ξ c).det ≠ 0 := by
  classical
  have h12 : (mvpolyPolyMatrixDef_28 (a := a) ξ c).toBlocks₁₂ = 0 := by
    ext u ε
    exact matrix_linear_prop_lem_510 ξ c u ε
  have h_step_hyp_13280 : (mvpolyPolyMatrixDef_28 (a := a) ξ c).toBlocks₂₂ = 1 := by
    ext ε ε'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, matrix_linear_prop_lem_502, Matrix.one_apply]
  have h_step_hyp_13094 : (mvpolyPolyMatrixDef_28 (a := a) ξ c).toBlocks₁₁ = Matrix.of fun u u' : PolynomialRingsStruct146 𝓛 =>
      abelianHeightsDef_36 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
    ext u u'
    exact matrix_linear_prop_lem_1148 ξ c u u'
  rw [← Matrix.fromBlocks_toBlocks (mvpolyPolyMatrixDef_28 (a := a) ξ c), h12, Matrix.det_fromBlocks_zero₁₂,
      h_step_hyp_13280, Matrix.det_one, mul_one,
    h_step_hyp_13094]
  exact matrix_det_deriv_ne_zero_lem c hS

theorem deriv_eq_lem_224 (c : 𝓛.γ → k) (i j : Fin (inj_exists_of_matrix_lem 𝓛 a ξ)) :
    aeval (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv (Sum.inr j : ConvexMeasureNs240 𝓛 a ξ)
        (subst c (mvpolyPolyDef_368 𝓛 a ξ (cardDef_6 𝓛 a ξ i)))) =
      abelianHeightsDef_36 c (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv (.inr (.inr j)) (mvpolyPolyDef_368 𝓛 a ξ (cardDef_6 𝓛 a ξ i))) := by
  classical
  rw [deriv_eq_of_mvpoly_poly_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_232]

theorem matrix_linear_ne_zero_lem_474 (c : 𝓛.γ → k) (hS : IsMvpolyPolyPropPred234 𝓛 c a) :
    aeval (core_arithmetic_nonempty_lem 𝓛 a ξ) (Arithmetic2.V.WittSubspaceNs66.matrixDetDerivDef fun j => subst c ((abelianHeightsDef_224 𝓛 a ξ).ρ j)) ≠ 0 := by
  classical
  rw [Arithmetic2.V.WittSubspaceNs66.matrixDetDerivDef, AlgHom.map_det]
  have hE : (aeval (core_arithmetic_nonempty_lem 𝓛 a ξ)).mapMatrix
      (Matrix.of fun i j => pderiv (.inr j) (subst c ((abelianHeightsDef_224 𝓛 a ξ).ρ i))) =
      (mvpolyPolyMatrixDef_28 (a := a) ξ c).submatrix (cardDef_6 𝓛 a ξ) (cardDef_6 𝓛 a ξ) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
        mvpolyPolyMatrixDef_28,
      Equiv.symm_apply_apply]
    exact deriv_eq_lem_224 ξ c i j
  rw [hE, Matrix.det_submatrix_equiv_self]
  exact det_ne_zero_lem_4 ξ c hS

end Arithmetic2.RelativeForm.PolynomialRingsNs1732

end

noncomputable section
namespace Arithmetic2.RelativeForm.PolynomialRingsNs1732
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1322 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (rename f P) = mvpolyPolySuppDef_48 P := by
  classical
  unfold mvpolyPolySuppDef_48
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
      Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem mvpoly_poly_card_le_lem_22 {σ : Type} (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (P - Q) ≤
    mvpolyPolySuppDef_48 P + mvpolyPolySuppDef_48 Q := by
  rw [sub_eq_add_neg]
  exact (mvpoly_poly_supp_le_lem_46 _ _).trans (by rw [mvpoly_poly_supp_le_lem_90])

theorem mvpoly_poly_prop_lem_158 {σ : Type} (n : σ) : ConvexMeasurePermNs 2 1 (X n : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X n).le, ?_⟩
  rw [X, mvpoly_poly_supp_eq_zero_lem_6]
  norm_num

theorem mvpoly_poly_tot_deg_le_lem_102 {σ : Type} (n : σ) {t : ℤ} (ht : t.natAbs ≤ 1) :
    ConvexMeasurePermNs 2 1 (X n - C t : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X n).le (by rw [totalDegree_C]; omega)),
    (mvpoly_poly_card_le_lem_22 _ _).trans ?_⟩
  rw [X, C_apply, mvpoly_poly_supp_eq_zero_lem_6, mvpoly_poly_supp_eq_zero_lem_6]
  norm_num
  omega

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_82 {σ τ : Type} {b : ℕ} (Φ : σ → MvPolynomial τ ℤ) (hΦ : ∀ m, ConvexMeasurePermNs 2 1 (Φ m))
    {P : MvPolynomial σ ℤ} (hP : Bounded2 b P) :
    (aeval Φ P).totalDegree ≤ b ∧ mvpolyPolySuppDef_48 (aeval Φ P) ≤ 2 ^ b * 2 ^ b := by
  have hm : ∀ m ∈ P.support, 1 * (m.sum fun _ e => e) ≤ b := fun m hm => by
    rw [one_mul]
    exact (le_totalDegree hm).trans hP.1
  rw [P.as_sum, map_sum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm' => (tot_deg_le_of_mvpoly_poly_lem_138 Φ hΦ m _).1.trans (hm m hm'))
  · refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
    calc ∑ m ∈ P.support, mvpolyPolySuppDef_48 (aeval Φ (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ b := Finset.sum_le_sum fun m hm' =>
          (tot_deg_le_of_mvpoly_poly_lem_138 Φ hΦ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hm m hm')))
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hP.2

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : PolynomialRingsNs116 (Fin d) 0) (a : Fin d → k)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

theorem polynomial_rings_mem_lem_218 (l : Fin d) : ConvexMeasurePermNs 2 1 (artinGaloisDef_50 𝓛 a ξ l) := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [polynomial_rings_eq_lem_614]
    exact mvpoly_poly_prop_lem_158 _
  · rw [mvpoly_poly_eq_lem_1262 𝓛 a ξ ⟨l, h⟩, mvpolyPolyDef_260]
    exact mvpoly_poly_tot_deg_le_lem_102 _ (mvpoly_poly_le_lem_290 a l)

theorem mvpoly_poly_eq_lem_1146 (m : 𝓛.γ ⊕ Fin d) :
    ConvexMeasurePermNs 2 1 (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (artinGaloisDef_50 𝓛 a ξ l)) m :
      MvPolynomial (𝓛.γ ⊕ ConvexMeasureNs240 𝓛 a ξ) ℤ) := by
  rcases m with g | l
  · exact mvpoly_poly_prop_lem_158 _
  · have h := polynomial_rings_mem_lem_218 𝓛 a ξ l
    exact ⟨(totalDegree_rename_le _ _).trans
        h.1, by rw [Sum.elim_inr, polynomial_rings_eq_of_mvpoly_poly_lem_1322 Sum.inr_injective]; exact h.2⟩

theorem tot_deg_le_of_mvpoly_poly_lem_368 {b : ℕ} {P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ} (hP : Bounded2 b P) :
    (lift 𝓛 a ξ P).totalDegree ≤ b ∧ mvpolyPolySuppDef_48 (lift 𝓛 a ξ P) ≤ 2 ^ b * 2 ^ b :=
  combinatorics_graph_prop_of_mvpoly_poly_lem_82 _ (mvpoly_poly_eq_lem_1146 𝓛 a ξ) hP

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ}
    (hP : Bounded2 b P) : Bounded2 b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (polynomial_rings_eq_of_mvpoly_poly_lem_1322 hf P).trans_le hP.2⟩

theorem polynomial_rings_prop_lem_80 {g e : ℕ} (hg : 𝓛.PolynomialRingsNs10 g) (h_eq_hyp_1312 : e ≤ g) (hξ : ∀ i, Bounded2 e (ξ i))
    (δ : Variants 𝓛 a ξ) :
    Bounded2 (2 * g + 1) (mvpolyPolyDef_368 𝓛 a ξ δ) := by
  have h2 : ∀ n : ℕ, n ≤ g → 2 ^ n * 2 ^ n ≤ 2 ^ (2 * g) := fun n hn => by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * g + 1) = 2 ^ (2 * g) + 2 ^ (2 * g) := by ring
  have h4 : 1 ≤ 2 ^ (2 * g) := Nat.one_le_two_pow
  rcases δ with u | _ | z
  · have h := tot_deg_le_of_mvpoly_poly_lem_368 𝓛 a ξ (hg.2.1 u.1)
    exact ⟨h.1.trans (by omega), h.2.trans ((h2 g le_rfl).trans (by omega))⟩
  · rw [mvpolyPolyDef_368, mvpolyPolyDef_260, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (by simp)),
      (mvpoly_poly_card_le_lem_22 _ _).trans ?_⟩
    rw [X, mvpoly_poly_supp_eq_zero_lem_6, mvpoly_poly_prod_le_lem_10]
    omega
  · have h := tot_deg_le_of_mvpoly_poly_lem_368 𝓛 a ξ (polynomial_rings_prop_of_mvpoly_poly_lem_1020 Sum.inr_injective (hξ z.1))
    rw [mvpolyPolyDef_368, mvpolyPolyDef_260, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
        (h.1.trans (by omega))),
      (mvpoly_poly_card_le_lem_22 _ _).trans ?_⟩
    rw [X, mvpoly_poly_supp_eq_zero_lem_6]
    have := (h.2.trans (h2 e h_eq_hyp_1312))
    simp only [Int.natAbs_one]
    omega

theorem polynomial_rings_prop_lem_1384 {g e : ℕ} (hg : 𝓛.PolynomialRingsNs10 g) (h_eq_hyp_1312 : e ≤ g) (hξ : ∀ i, Bounded2 e (ξ i)) :
    (abelianHeightsDef_224 𝓛 a ξ).PolynomialRingsNs10 (2 * g + 1) :=
  ⟨hg.1.trans (by omega), fun _ => ⟨by simp [abelianHeightsDef_224], by simp [abelianHeightsDef_224]⟩,
    fun j => polynomial_rings_prop_lem_80 𝓛 a ξ hg h_eq_hyp_1312 hξ (cardDef_6 𝓛 a ξ j)⟩

theorem mvpoly_poly_eq_lem_1276 {e : ℕ} (he : 0 < e) (hξ : ∀ i, Bounded2 e (ξ i)) (l : ConvexMeasureNs240 𝓛 a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, Bounded2 e P ∧ core_arithmetic_nonempty_lem 𝓛 a ξ l = aeval a P := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases l with j | j
  · refine ⟨X (𝓛.e j), ⟨(totalDegree_X _).trans_le he, ?_⟩, by simp [core_arithmetic_nonempty_lem]⟩
    have := (mvpoly_poly_prop_lem_158 (𝓛.e j)).2
    exact this.trans (by simpa using h2)
  · simp only [core_arithmetic_nonempty_lem, Sum.elim_inr]
    rcases cardDef_6 𝓛 a ξ j with u | _ | z
    · have hs := mvpoly_poly_tot_deg_le_lem_102 u.1 (t := -shift a u.1) (by simpa using mvpoly_poly_le_lem_290 a u.1)
      refine ⟨X u.1 - C (-shift a u.1), ⟨hs.1.trans he, hs.2.trans (by simpa using h2)⟩, ?_⟩
      simp [absDef_338]
    · exact ⟨1, ⟨by simp, by rw [← mvpolyPolySuppDef_48, mvpoly_poly_prod_le_lem_10]; exact Nat.one_le_two_pow⟩, by
          simp [absDef_338]⟩
    · exact ⟨ξ z.1, hξ z.1, rfl⟩

end Arithmetic2.RelativeForm.PolynomialRingsNs1732

end
