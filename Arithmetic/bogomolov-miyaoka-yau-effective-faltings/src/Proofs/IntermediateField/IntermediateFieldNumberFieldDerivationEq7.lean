module
public import Proofs.NumberField.NumberFieldDerivationMvpolyDefs
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32
public import Proofs.Derivation.DerivationMvpolyRingHomEq10

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4994.AuxNs409
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : AuxNs409 r p γ K)

private theorem sum_eq_lem_245 {ι : Type} (d : ι → Derivation ℚ K K) (s : Finset ι) (c : ι → K) (x : K) :
    (∑ a ∈ s, c a • d a) x = ∑ a ∈ s, c a * d a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem of_derivation_matrix_lem_8 {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → K)
    (d : ι → Derivation ℚ K K) (h : (Matrix.of fun a i => d a (y i)).det ≠ 0) : AlgebraicIndependent ℚ y := by
  set A := Matrix.of fun a i => d a (y i)
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 h
  have hd : ∀ c i, (∑ a, A⁻¹ c a • d a) (y i) = if c = i then 1 else 0 := by
    intro c i
    rw [sum_eq_lem_245]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hu) c) i
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simpa [A] using h1
  set e := Fintype.equivFin ι
  have hw := aux_sym_5167.V.AuxNs6103.of_derivation_lem_100 (y ∘ e.symm)
    (fun j => ∑ a, A⁻¹ (e.symm j) a • d a) fun i j => by
      rw [Function.comp_apply, hd]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg fun h => hij (e.symm.injective h).symm, if_neg hij]
  have := hw.comp e e.injective
  convert this using 1
  funext i
  simp

private theorem matrix_det_lem_31 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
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

private theorem aux_lem_29890 (hX : X.AuxNs327 g) (i : γ ⊕ Fin (r + 1)) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range X.v)) (X.W i) := by
  obtain ⟨H, hH, -, h_step_8519⟩ := hX.size i
  have hn : ¬AlgebraicIndependent ℚ fun o : Option (X.U ⊕ X.T) => o.elim (X.W i) X.v := by
    intro h
    refine hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
    rw [map_zero]
    refine algebraicIndependent_iff.1 h _ ?_
    rw [MvPolynomial.aeval_map_algebraMap]
    exact h_step_8519
  rw [hX.indep.option_iff_transcendental] at hn
  by_contra h
  exact hn h

private theorem aux_lem_14979 (hX : X.AuxNs327 g) : IsTranscendenceBasis ℚ X.v := by
  refine hX.indep.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set L := IntermediateField.adjoin ℚ (Set.range X.v)
  have hgen : IntermediateField.adjoin L (Set.range X.W) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have hle : gen X.W ≤ (IntermediateField.adjoin L (Set.range X.W)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin L _ hx
    rw [hX.aux_sym_6354] at hle
    exact hle IntermediateField.mem_top
  have hA := IntermediateField.isAlgebraic_adjoin (K := L) (S := Set.range X.W) (by
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.isAlgebraic_adjoin_iff.2 (X.aux_lem_29890 hX i)).isIntegral)
  rw [hgen] at hA
  exact ⟨fun z => (hA.isAlgebraic ⟨z, trivial⟩).algHom (⊤ : IntermediateField L K).val⟩

private theorem aux_lem_11302 (hX : X.AuxNs327 g) (t : X.T) (a : X.U ⊕ X.T) :
    X.D t (X.v a) = if Sum.inr t = a then 1 else 0 := by
  cases a with
  | inl j => simp [v, (hX.dual t).1 j]
  | inr t' =>
    have h := (hX.dual t).2 t'
    simp only [auxDef_261] at h
    simp [v, h]

theorem derivation_lem_7 (hX : X.AuxNs327 g) : ∃ aux_sym_1508 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K), X.auxDef_13547 aux_sym_1508 := by
  classical
  have hT := X.aux_lem_14979 hX
  obtain ⟨b, hb⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (E := ℚ) (C := K) (K := K) hT
  refine ⟨b, fun j a => ?_, fun t => ?_⟩
  · rw [hb]
    by_cases h : a = .inl j
    · subst h; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (Ne.symm h), if_neg h]
  · have aux_sym_6647 : X.D t - b (.inr t) = 0 := by
      ext x
      rw [Derivation.zero_apply]
      refine IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 (E := ℚ) (C := K) (K := K) _ ?_
        (hT.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨a, rfl⟩
      rw [Derivation.sub_apply, hb, X.aux_lem_11302 hX]
      split_ifs <;> simp_all
    exact (sub_eq_zero.1 aux_sym_6647).symm

private theorem of_derivation_lem_207 (hX : X.AuxNs327 g) {aux_sym_1508 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (aux_sym_2511 : X.auxDef_13547 aux_sym_1508)
    (c a : X.U ⊕ X.T) : aux_sym_1508 c (X.v a) = if a = c then 1 else 0 := by
  cases c with
  | inl j =>
    have h := aux_sym_2511.1 j a
    split_ifs at h ⊢ <;> simp_all
  | inr t =>
    rw [aux_sym_2511.2 t, X.aux_lem_11302 hX]
    split_ifs <;> simp_all

private theorem matrix_det_of_derivation_lem_10 (hX : X.AuxNs327 g) {aux_sym_1508 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)}
    (aux_sym_2511 : X.auxDef_13547 aux_sym_1508) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    aux_sym_5167.V.aux_sym_7846 (fun a => aux_sym_1508 a) (X.aux_sym_288 b ε φ) * ∏ j : X.U, X.W (.inl j) =
      (Matrix.of fun t t' : X.T => X.D t' (X.aux_sym_2394 b ε (φ t)) / X.aux_sym_2394 b ε (φ t)).det := by
  have hW : ∀ j : X.U, X.W (.inl j) ≠ 0 := fun j => hX.indep.ne_zero (.inl j)
  unfold aux_sym_5167.V.aux_sym_7846
  set M := Matrix.of fun a i => aux_sym_1508 a (X.aux_sym_288 b ε φ i) / X.aux_sym_288 b ε φ i
  have h21 : M.toBlocks₂₁ = 0 := by
    ext t j
    simp [M, Matrix.toBlocks₂₁, aux_sym_288, aux_sym_2511.2 t, (hX.dual t).1 j]
  have h_step_11541 : M.toBlocks₁₁ = Matrix.diagonal fun j : X.U => (X.W (.inl j))⁻¹ := by
    ext j j'
    have h := X.of_derivation_lem_207 hX aux_sym_2511 (.inl j) (.inl j')
    change aux_sym_1508 (.inl j) (X.W (.inl j')) = _ at h
    simp only [M, Matrix.toBlocks₁₁, Matrix.of_apply, aux_sym_288, Sum.elim_inl, Matrix.diagonal_apply, h]
    by_cases hj : j = j'
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have h_step_11716 : M.toBlocks₂₂ =
      Matrix.transpose (Matrix.of fun t t' : X.T => X.D t' (X.aux_sym_2394 b ε (φ t)) / X.aux_sym_2394 b ε (φ t)) := by
    ext t t'
    simp [M, Matrix.toBlocks₂₂, aux_sym_288, aux_sym_2511.2 t]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁, h_step_11541, h_step_11716, Matrix.det_diagonal,
    Matrix.det_transpose, mul_comm, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp [fun j => mul_inv_cancel₀ (hW j)]

private theorem coeff_sum_eq_lem_12 (hX : X.AuxNs327 g) (b : Fin (r + 1)) (hb : X.auxDef_261 b ≠ 0) (ε : Fin (r + 1) → Bool)
    (i : Fin p) (t' : X.T) :
    X.aux_decl_88 i t' = ∑ l, (X.coeff b i l * X.aux_sym_257 b ε l) * (X.D t' (X.aux_sym_2394 b ε l) / X.aux_sym_2394 b ε l) := by
  rw [((hX.aux_sym_7565 b hb).2 i t'), aux_sym_3112]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hr : X.auxDef_261 l / X.auxDef_261 b = X.aux_sym_177 b l := rfl
  have h_step_44293 : X.D t' (X.aux_sym_2394 b ε l) = X.D t' (X.aux_sym_177 b l) := by
    unfold aux_sym_2394
    split_ifs
    · rw [map_add, Derivation.map_one_eq_zero, zero_add]
    · rfl
  rw [hr, show aeval (Sum.elim (fun j => X.W (.inl j)) fun j => X.auxDef_261 j / X.auxDef_261 b) (X.q i b l) = X.coeff b i l from rfl]
  by_cases hl : l ∈ X.Λ b
  · have h_step_55390 : X.aux_sym_2394 b ε l = X.aux_sym_177 b l := by simp [aux_sym_2394, hl]
    simp only [aux_sym_257, if_pos hl, h_step_55390, mul_one]
  · simp only [aux_sym_257, if_neg hl]
    rcases eq_or_ne (X.aux_sym_2394 b ε l) 0 with h0 | h0
    · have : X.D t' (X.aux_sym_177 b l) = 0 := by rw [← h_step_44293, h0, map_zero]
      rw [this, h0]; simp
    · rw [mul_assoc, mul_div_cancel₀ _ h0, h_step_44293]

theorem coeff_sum_eq_of_derivation_lem_2 (hX : X.AuxNs327 g) {aux_sym_1508 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (aux_sym_2511 : X.auxDef_13547 aux_sym_1508)
    (b : Fin (r + 1)) (hb : X.auxDef_261 b ≠ 0) (ε : Fin (r + 1) → Bool) (s : Option X.T) :
    X.f s = ∑ φ : X.T → Fin (r + 1), (∏ t, X.coeff b (X.J s t) (φ t) * X.aux_sym_257 b ε (φ t)) *
      (∏ j : X.U, X.W (.inl j)) * aux_sym_5167.V.aux_sym_7846 (fun a => aux_sym_1508 a) (X.aux_sym_288 b ε φ) := by
  have hf : X.f s = (Matrix.of fun t t' : X.T => ∑ l, (X.coeff b (X.J s t) l * X.aux_sym_257 b ε l) *
      (X.D t' (X.aux_sym_2394 b ε l) / X.aux_sym_2394 b ε l)).det := by
    simp only [f, X.coeff_sum_eq_lem_12 hX b hb ε]
  rw [hf, matrix_det_lem_31 (fun t l => X.coeff b (X.J s t) l * X.aux_sym_257 b ε l)
    (fun l (t' : X.T) => X.D t' (X.aux_sym_2394 b ε l) / X.aux_sym_2394 b ε l)]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [mul_assoc, mul_comm (∏ j : X.U, X.W (.inl j)), X.matrix_det_of_derivation_lem_10 hX aux_sym_2511 b ε φ]

theorem eq_of_derivation_lem_429 (hX : X.AuxNs327 g) (aux_sym_1508 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    (X.aux_sym_352 hX aux_sym_1508).aux_sym_10671 (X.auxDef_6562 hX aux_sym_1508 b ε φ) = aux_sym_5167.V.aux_sym_7846 (fun a => aux_sym_1508 a) (X.aux_sym_288 b ε φ) := by
  set e := Fintype.equivFin (X.U ⊕ X.T)
  set M := Matrix.of fun a i => aux_sym_1508 a (X.aux_sym_288 b ε φ i) / X.aux_sym_288 b ε φ i
  change (Matrix.of fun i j => (aux_sym_1508.reindex e) j (X.aux_sym_288 b ε φ (e.symm i)) / X.aux_sym_288 b ε φ (e.symm i)).det = M.det
  refine Eq.trans ?_ ((Matrix.det_submatrix_equiv_self e.symm M.transpose).trans (Matrix.det_transpose M))
  congr 1
  ext i j
  simp [M, Basis.reindex_apply]

private theorem aux_eq_lem_10151 (hX : X.AuxNs327 g) (a : X.U ⊕ X.T) : X.aux_sym_313 (X.index a) = X.v a := by
  have hva : X.W (Sum.map Subtype.val Subtype.val a) = X.v a := by cases a <;> rfl
  have aux_sym_8036 : X.v a ≠ 0 := hX.indep.ne_zero a
  simp [aux_sym_313, index, AuxNs6077.cardDef_55, AuxNs6077.auxDef_271, hva, aux_sym_8036]

theorem aux_decl_625 (hX : X.AuxNs327 g) {aux_sym_1508 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (aux_sym_2511 : X.auxDef_13547 aux_sym_1508) :
    aux_sym_8946.auxDef_5423 (X.aux_sym_352 hX aux_sym_1508) (X.auxDef_812 hX aux_sym_1508) := by
  set e := Fintype.equivFin (X.U ⊕ X.T)
  have key : ∀ i j : Fin (Fintype.card (X.U ⊕ X.T)),
      (aux_sym_1508.reindex e) j (X.aux_sym_313 (X.index (e.symm i))) = if i = j then 1 else 0 := by
    intro i j
    rw [Basis.reindex_apply, X.aux_eq_lem_10151 hX, X.of_derivation_lem_207 hX aux_sym_2511]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg fun h => hij (e.symm.injective h), if_neg hij]
  exact key

theorem aux_lem_13036 (hX : X.AuxNs327 g) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : X.U => X.W (.inl j)) fun s : X.T => X.f (some s) / X.f none) := by
  obtain ⟨aux_sym_1508, aux_sym_2511⟩ := X.derivation_lem_7 hX
  refine of_derivation_matrix_lem_8 _ (fun a => aux_sym_1508 a) ?_
  set N := Matrix.of fun a i => aux_sym_1508 a (Sum.elim (fun j : X.U => X.W (.inl j))
    (fun s : X.T => X.f (some s) / X.f none) i)
  have h21 : N.toBlocks₂₁ = 0 := by
    ext t j
    simp [N, Matrix.toBlocks₂₁, aux_sym_2511.2 t, (hX.dual t).1 j]
  have h_step_11541 : N.toBlocks₁₁ = 1 := by
    ext j j'
    have h := X.of_derivation_lem_207 hX aux_sym_2511 (.inl j) (.inl j')
    change aux_sym_1508 (.inl j) (X.W (.inl j')) = _ at h
    simp only [N, Matrix.toBlocks₁₁, Matrix.of_apply, Sum.elim_inl, h, Matrix.one_apply]
    by_cases hj : j = j'
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have h_step_11716 : N.toBlocks₂₂ = Matrix.transpose (Matrix.of fun s t : X.T => X.D t (X.f (some s) / X.f none)) := by
    ext t s
    simp [N, Matrix.toBlocks₂₂, aux_sym_2511.2 t]
  rw [← Matrix.fromBlocks_toBlocks N, h21, Matrix.det_fromBlocks_zero₂₁, h_step_11541, h_step_11716, Matrix.det_one, one_mul,
    Matrix.det_transpose]
  exact hX.jacobian

end AuxNs3019.AuxNs3294.AuxNs4994.AuxNs409
