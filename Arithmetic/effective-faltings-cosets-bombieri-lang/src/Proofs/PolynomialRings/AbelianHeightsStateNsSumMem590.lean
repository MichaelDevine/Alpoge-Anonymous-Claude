module
public import Proofs.PolynomialRings.WittSubspaceNs874PairAbelianHeightsState
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq
public import Proofs.PolynomialRings.WittSubspaceNs1084DerivEqMvpoly

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs874.AbelianHeightsStateNs
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : AbelianHeightsStateNs r p γ K)

private theorem sum_mem_lem_590 {ι : Type} (d : ι → Derivation ℚ K K) (s : Finset ι) (c : ι → K) (x : K) :
    (∑ a ∈ s, c a • d a) x = ∑ a ∈ s, c a * d a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem witt_subspace_prop_of_matrix_det_lem_20 {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → K)
    (d : ι → Derivation ℚ K K) (h : (Matrix.of fun a i => d a (y i)).det ≠ 0) : AlgebraicIndependent ℚ y := by
  set A := Matrix.of fun a i => d a (y i)
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 h
  have hd : ∀ c i, (∑ a, A⁻¹ c a • d a) (y i) = if c = i then 1 else 0 := by
    intro c i
    rw [sum_mem_lem_590]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hu) c) i
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simpa [A] using h1
  set e := Fintype.equivFin ι
  have hw := Arithmetic2.V.WittSubspaceNs1084.polynomial_rings_prop_lem_658 (y ∘ e.symm)
    (fun j => ∑ a, A⁻¹ (e.symm j) a • d a) fun i j => by
      rw [Function.comp_apply, hd]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg fun h => hij (e.symm.injective h).symm, if_neg hij]
  have := hw.comp e e.injective
  convert this using 1
  funext i
  simp

private theorem matrix_det_prod_eq_lem_56 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Q : ι → κ → K) (E : κ → ι → K) :
    (Matrix.of fun t t' => ∑ l, Q t l * E l t').det =
      ∑ φ : ι → κ, (∏ t, Q t (φ t)) * (Matrix.of fun t t' => E (φ t) t').det := by
  calc (Matrix.of fun t t' => ∑ l, Q t l * E l t').det
      = Matrix.detRowAlternating (fun t => ∑ l, Q t l • E l) := by
        show Matrix.detRowAlternating _ = _
        congr 1
        ext t t'
        simp [Finset.sum_apply]
    _ = ∑ φ : ι → κ, Matrix.detRowAlternating (fun t => Q t (φ t) • E (φ t)) :=
        Matrix.detRowAlternating.toMultilinearMap.map_sum _
    _ = _ := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        rw [show Matrix.detRowAlternating (fun t => Q t (φ t) • E (φ t)) =
          Matrix.detRowAlternating.toMultilinearMap (fun t => Q t (φ t) • E (φ t)) from rfl,
          MultilinearMap.map_smul_univ, smul_eq_mul]
        rfl

private theorem polynomial_rings_prop_lem_1796 (hX : X.MatrixLinearNs104 g) (i : γ ⊕ Fin (r + 1)) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range X.v)) (X.W i) := by
  obtain ⟨H, hH, -, h_ne_zero_hyp_280⟩ := hX.size i
  have hn : ¬AlgebraicIndependent ℚ fun o : Option (X.U ⊕ X.T) => o.elim (X.W i) X.v := by
    intro h
    refine hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
    rw [map_zero]
    refine algebraicIndependent_iff.1 h _ ?_
    rw [MvPolynomial.aeval_map_algebraMap]
    exact h_ne_zero_hyp_280
  rw [hX.indep.option_iff_transcendental] at hn
  by_contra h
  exact hn h

private theorem polynomial_rings_eq_lem_3316 (hX : X.MatrixLinearNs104 g) : IsTranscendenceBasis ℚ X.v := by
  refine hX.indep.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set L := IntermediateField.adjoin ℚ (Set.range X.v)
  have hgen : IntermediateField.adjoin L (Set.range X.W) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have hle : gen X.W ≤ (IntermediateField.adjoin L (Set.range X.W)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin L _ hx
    rw [hX.sum_prod_eq_lem_94] at hle
    exact hle IntermediateField.mem_top
  have hA := IntermediateField.isAlgebraic_adjoin (K := L) (S := Set.range X.W) (by
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.isAlgebraic_adjoin_iff.2 (X.polynomial_rings_prop_lem_1796 hX i)).isIntegral)
  rw [hgen] at hA
  exact ⟨fun z => (hA.isAlgebraic ⟨z, trivial⟩).algHom (⊤ : IntermediateField L K).val⟩

private theorem abs_eq_zero_lem_150 (hX : X.MatrixLinearNs104 g) (t : X.T) (a : X.U ⊕ X.T) :
    X.D t (X.v a) = if Sum.inr t = a then 1 else 0 := by
  cases a with
  | inl j => simp [v, (hX.dual t).1 j]
  | inr t' =>
    have h := (hX.dual t).2 t'
    simp only [polynomialRingsDef_44] at h
    simp [v, h]

theorem sum_eq_lem_2288 (hX : X.MatrixLinearNs104 g) : ∃ deriv_sum_eq_of_coeff_lem : Basis (X.U ⊕ X.T) K (Derivation ℚ K K), X.AbelianHeightsStruct226 deriv_sum_eq_of_coeff_lem := by
  classical
  have hT := X.polynomial_rings_eq_lem_3316 hX
  obtain ⟨b, hb⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (E := ℚ) (C := K) (K := K) hT
  refine ⟨b, fun j a => ?_, fun t => ?_⟩
  · rw [hb]
    by_cases h : a = .inl j
    · subst h; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (Ne.symm h), if_neg h]
  · have witt_subspace_eq_zero_lem_174 : X.D t - b (.inr t) = 0 := by
      ext x
      rw [Derivation.zero_apply]
      refine MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 (E := ℚ) (C := K) (K := K) _ ?_
        (hT.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨a, rfl⟩
      rw [Derivation.sub_apply, hb, X.abs_eq_zero_lem_150 hX]
      split_ifs <;> simp_all
    exact (sub_eq_zero.1 witt_subspace_eq_zero_lem_174).symm

private theorem artin_galois_eq_zero_lem_638 (hX : X.MatrixLinearNs104 g) {deriv_sum_eq_of_coeff_lem : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (diff_deriv_eq_lem_12 : X.AbelianHeightsStruct226 deriv_sum_eq_of_coeff_lem)
    (c a : X.U ⊕ X.T) : deriv_sum_eq_of_coeff_lem c (X.v a) = if a = c then 1 else 0 := by
  cases c with
  | inl j =>
    have h := diff_deriv_eq_lem_12.1 j a
    split_ifs at h ⊢ <;> simp_all
  | inr t =>
    rw [diff_deriv_eq_lem_12.2 t, X.abs_eq_zero_lem_150 hX]
    split_ifs <;> simp_all

private theorem matrix_det_eq_of_prod_lem_2 (hX : X.MatrixLinearNs104 g) {deriv_sum_eq_of_coeff_lem : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)}
    (diff_deriv_eq_lem_12 : X.AbelianHeightsStruct226 deriv_sum_eq_of_coeff_lem) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    Arithmetic2.V.abelianHeightsDef_608 (fun a => deriv_sum_eq_of_coeff_lem a) (X.matrixDef_10 b ε φ) * ∏ j : X.U, X.W (.inl j) =
      (Matrix.of fun t t' : X.T => X.D t' (X.coreArithmeticDef_646 b ε (φ t)) / X.coreArithmeticDef_646 b ε (φ t)).det := by
  have hW : ∀ j : X.U, X.W (.inl j) ≠ 0 := fun j => hX.indep.ne_zero (.inl j)
  unfold Arithmetic2.V.abelianHeightsDef_608
  set M := Matrix.of fun a i => deriv_sum_eq_of_coeff_lem a (X.matrixDef_10 b ε φ i) / X.matrixDef_10 b ε φ i
  have h21 : M.toBlocks₂₁ = 0 := by
    ext t j
    simp [M, Matrix.toBlocks₂₁, matrixDef_10, diff_deriv_eq_lem_12.2 t, (hX.dual t).1 j]
  have h_step_hyp_13094 : M.toBlocks₁₁ = Matrix.diagonal fun j : X.U => (X.W (.inl j))⁻¹ := by
    ext j j'
    have h := X.artin_galois_eq_zero_lem_638 hX diff_deriv_eq_lem_12 (.inl j) (.inl j')
    change deriv_sum_eq_of_coeff_lem (.inl j) (X.W (.inl j')) = _ at h
    simp only [M, Matrix.toBlocks₁₁, Matrix.of_apply, matrixDef_10, Sum.elim_inl, Matrix.diagonal_apply, h]
    by_cases hj : j = j'
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have h_step_hyp_13280 : M.toBlocks₂₂ =
      Matrix.transpose (Matrix.of fun t t' : X.T => X.D t' (X.coreArithmeticDef_646 b ε (φ t)) / X.coreArithmeticDef_646 b ε (φ t)) := by
    ext t t'
    simp [M, Matrix.toBlocks₂₂, matrixDef_10, diff_deriv_eq_lem_12.2 t]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁, h_step_hyp_13094, h_step_hyp_13280, Matrix.det_diagonal,
    Matrix.det_transpose, mul_comm, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp [fun j => mul_inv_cancel₀ (hW j)]

private theorem coeff_sum_eq_lem_8 (hX : X.MatrixLinearNs104 g) (b : Fin (r + 1)) (hb : X.polynomialRingsDef_44 b ≠ 0) (ε : Fin (r + 1) → Bool)
    (i : Fin p) (t' : X.T) :
    X.convexMeasureDef_8 i t' = ∑ l, (X.coeff b i l * X.mvpolyPolyIdealDef b ε l) * (X.D t' (X.coreArithmeticDef_646 b ε l) / X.coreArithmeticDef_646 b ε l) := by
  rw [((hX.artin_galois_eq_lem_7100 b hb).2 i t'), mvpolyPolyDef_402]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hr : X.polynomialRingsDef_44 l / X.polynomialRingsDef_44 b = X.artin_galois_eq_lem_56 b l := rfl
  have h_discr_eq_hyp_4 : X.D t' (X.coreArithmeticDef_646 b ε l) = X.D t' (X.artin_galois_eq_lem_56 b l) := by
    unfold coreArithmeticDef_646
    split_ifs
    · rw [map_add, Derivation.map_one_eq_zero, zero_add]
    · rfl
  rw [hr, show aeval (Sum.elim (fun j => X.W (.inl j)) fun j => X.polynomialRingsDef_44 j / X.polynomialRingsDef_44 b) (X.q i b l) = X.coeff b i l from rfl]
  by_cases hl : l ∈ X.Λ b
  · have h_step_hyp_62560 : X.coreArithmeticDef_646 b ε l = X.artin_galois_eq_lem_56 b l := by simp [coreArithmeticDef_646, hl]
    simp only [mvpolyPolyIdealDef, if_pos hl, h_step_hyp_62560, mul_one]
  · simp only [mvpolyPolyIdealDef, if_neg hl]
    rcases eq_or_ne (X.coreArithmeticDef_646 b ε l) 0 with h0 | h0
    · have : X.D t' (X.artin_galois_eq_lem_56 b l) = 0 := by rw [← h_discr_eq_hyp_4, h0, map_zero]
      rw [this, h0]; simp
    · rw [mul_assoc, mul_div_cancel₀ _ h0, h_discr_eq_hyp_4]

theorem coeff_prod_eq_of_sum_lem_2 (hX : X.MatrixLinearNs104 g) {deriv_sum_eq_of_coeff_lem : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (diff_deriv_eq_lem_12 : X.AbelianHeightsStruct226 deriv_sum_eq_of_coeff_lem)
    (b : Fin (r + 1)) (hb : X.polynomialRingsDef_44 b ≠ 0) (ε : Fin (r + 1) → Bool) (s : Option X.T) :
    X.f s = ∑ φ : X.T → Fin (r + 1), (∏ t, X.coeff b (X.J s t) (φ t) * X.mvpolyPolyIdealDef b ε (φ t)) *
      (∏ j : X.U, X.W (.inl j)) * Arithmetic2.V.abelianHeightsDef_608 (fun a => deriv_sum_eq_of_coeff_lem a) (X.matrixDef_10 b ε φ) := by
  have hf : X.f s = (Matrix.of fun t t' : X.T => ∑ l, (X.coeff b (X.J s t) l * X.mvpolyPolyIdealDef b ε l) *
      (X.D t' (X.coreArithmeticDef_646 b ε l) / X.coreArithmeticDef_646 b ε l)).det := by
    simp only [f, X.coeff_sum_eq_lem_8 hX b hb ε]
  rw [hf, matrix_det_prod_eq_lem_56 (fun t l => X.coeff b (X.J s t) l * X.mvpolyPolyIdealDef b ε l)
    (fun l (t' : X.T) => X.D t' (X.coreArithmeticDef_646 b ε l) / X.coreArithmeticDef_646 b ε l)]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [mul_assoc, mul_comm (∏ j : X.U, X.W (.inl j)), X.matrix_det_eq_of_prod_lem_2 hX diff_deriv_eq_lem_12 b ε φ]

theorem polynomial_rings_eq_lem_4198 (hX : X.MatrixLinearNs104 g) (deriv_sum_eq_of_coeff_lem : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    (X.mvpoly_poly_eq_lem_28 hX deriv_sum_eq_of_coeff_lem).matrixDetDef_90 (X.IsWittSubspaceNePred2 hX deriv_sum_eq_of_coeff_lem b ε φ) = Arithmetic2.V.abelianHeightsDef_608 (fun a => deriv_sum_eq_of_coeff_lem a) (X.matrixDef_10 b ε φ) := by
  set e := Fintype.equivFin (X.U ⊕ X.T)
  set M := Matrix.of fun a i => deriv_sum_eq_of_coeff_lem a (X.matrixDef_10 b ε φ i) / X.matrixDef_10 b ε φ i
  change (Matrix.of fun i j => (deriv_sum_eq_of_coeff_lem.reindex e) j (X.matrixDef_10 b ε φ (e.symm i)) / X.matrixDef_10 b ε φ (e.symm i)).det = M.det
  refine Eq.trans ?_ ((Matrix.det_submatrix_equiv_self e.symm M.transpose).trans (Matrix.det_transpose M))
  congr 1
  ext i j
  simp [M, Basis.reindex_apply]

private theorem artin_galois_ne_zero_lem_532 (hX : X.MatrixLinearNs104 g) (a : X.U ⊕ X.T) : X.combinatorics_graph_eq_of_finrank_lem (X.index a) = X.v a := by
  have hva : X.W (Sum.map Subtype.val Subtype.val a) = X.v a := by cases a <;> rfl
  have coeff_ne_zero_of_val_lem : X.v a ≠ 0 := hX.indep.ne_zero a
  simp [combinatorics_graph_eq_of_finrank_lem, index, ArtinGaloisNs2802.cardDef_42, ArtinGaloisNs2802.artinGaloisDef_62, hva, coeff_ne_zero_of_val_lem]

theorem matrixSumDef_8 (hX : X.MatrixLinearNs104 g) {deriv_sum_eq_of_coeff_lem : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (diff_deriv_eq_lem_12 : X.AbelianHeightsStruct226 deriv_sum_eq_of_coeff_lem) :
    CoreArithmeticNs3310.IsWittSubspaceEqPred632 (X.mvpoly_poly_eq_lem_28 hX deriv_sum_eq_of_coeff_lem) (X.polynomialRingsDef_90 hX deriv_sum_eq_of_coeff_lem) := by
  set e := Fintype.equivFin (X.U ⊕ X.T)
  have key : ∀ i j : Fin (Fintype.card (X.U ⊕ X.T)),
      (deriv_sum_eq_of_coeff_lem.reindex e) j (X.combinatorics_graph_eq_of_finrank_lem (X.index (e.symm i))) = if i = j then 1 else 0 := by
    intro i j
    rw [Basis.reindex_apply, X.artin_galois_ne_zero_lem_532 hX, X.artin_galois_eq_zero_lem_638 hX diff_deriv_eq_lem_12]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg fun h => hij (e.symm.injective h), if_neg hij]
  exact key

theorem polynomial_rings_eq_lem_2888 (hX : X.MatrixLinearNs104 g) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : X.U => X.W (.inl j)) fun s : X.T => X.f (some s) / X.f none) := by
  obtain ⟨deriv_sum_eq_of_coeff_lem, diff_deriv_eq_lem_12⟩ := X.sum_eq_lem_2288 hX
  refine witt_subspace_prop_of_matrix_det_lem_20 _ (fun a => deriv_sum_eq_of_coeff_lem a) ?_
  set N := Matrix.of fun a i => deriv_sum_eq_of_coeff_lem a (Sum.elim (fun j : X.U => X.W (.inl j))
    (fun s : X.T => X.f (some s) / X.f none) i)
  have h21 : N.toBlocks₂₁ = 0 := by
    ext t j
    simp [N, Matrix.toBlocks₂₁, diff_deriv_eq_lem_12.2 t, (hX.dual t).1 j]
  have h_step_hyp_13094 : N.toBlocks₁₁ = 1 := by
    ext j j'
    have h := X.artin_galois_eq_zero_lem_638 hX diff_deriv_eq_lem_12 (.inl j) (.inl j')
    change deriv_sum_eq_of_coeff_lem (.inl j) (X.W (.inl j')) = _ at h
    simp only [N, Matrix.toBlocks₁₁, Matrix.of_apply, Sum.elim_inl, h, Matrix.one_apply]
    by_cases hj : j = j'
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have h_step_hyp_13280 : N.toBlocks₂₂ = Matrix.transpose (Matrix.of fun s t : X.T => X.D t (X.f (some s) / X.f none)) := by
    ext t s
    simp [N, Matrix.toBlocks₂₂, diff_deriv_eq_lem_12.2 t]
  rw [← Matrix.fromBlocks_toBlocks N, h21, Matrix.det_fromBlocks_zero₂₁, h_step_hyp_13094, h_step_hyp_13280, Matrix.det_one, one_mul,
    Matrix.det_transpose]
  exact hX.jacobian

end Corollaries.LogCotangent.WittSubspaceNs874.AbelianHeightsStateNs
