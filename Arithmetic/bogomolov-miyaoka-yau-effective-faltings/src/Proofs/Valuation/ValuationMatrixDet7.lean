import Proofs.Valuation.ValuationSubmoduleNnreal

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair.AuxNs1236

open Module
open scoped NNReal

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'} {w : Ω}

def aux_decl_500 (r : ℕ) (w : Ω) : Matrix (Fin (r + r)) (Fin (r + r)) Ω :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 1 0 (w • 1))

theorem det_eq_lem_55 (w : Ω) : (aux_decl_500 r w).det = w ^ r := by
  simp [aux_decl_500, Matrix.det_fromBlocks_zero₂₁]

theorem sum_eq_lem_144 (f : Fin r → V) (f' : Fin r → V') (w : Ω) (k : Fin (r + r)) :
    auxDef_6562 f f' w k = ∑ l, aux_decl_500 r w k l • auxDef_1377 f f' l := by
  rw [sum_eq_lem_460]
  induction k using Fin.addCases with
  | left i =>
    simp only [auxDef_6562, aux_decl_500, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Fin.append_left,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    simp [Matrix.one_apply]
  | right i =>
    simp only [auxDef_6562, aux_decl_500, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    simp [Matrix.one_apply]

theorem of_submodule_lin_indep_lem_4 (hN : aux_decl_590 Ω (V × V') (V × V') b) {μ : V × V' → ℝ≥0}
    (h_step_2341 : AuxNs3290 b μ (auxDef_6562 f f' w)) (hf : AuxNs3290 b ν f) (hf' : AuxNs3290 b ν' f') (hw0 : w ≠ 0) (n : ℕ)
    (u : Fin n → V × V') (hu : LinearIndependent Ω u)
    (hmem : ∀ i, u i ∈ Submodule.span Ω (Set.range (auxDef_6562 f f' w))) (hn : n = r + r) :
    aux_sym_6360 (aux_sym_10069 Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) u) - aux_sym_6360 (aux_sym_10069 Ω μ u) = r * aux_sym_6360 (b w) := by
  subst hn
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (hmem i)
  have hu' : u = fun i => ∑ k, M i k • auxDef_6562 f f' w k := funext fun i => (hM i).symm
  have h1 : aux_sym_10069 Ω μ u = b (Matrix.of M).det := by
    rw [hu', ← hN.aux_sym_3275 μ (r + r) _ (Matrix.of M) h_step_2341]
    rfl
  have h2 : aux_sym_10069 Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) u = b (Matrix.of M * aux_decl_500 r w).det := by
    rw [← hN.aux_sym_3275 _ (r + r) _ _ (of_nnreal_lem_250 hf hf')]
    congr 1
    rw [hu']
    funext i
    simp only [sum_eq_lem_144, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul, Matrix.of_apply]
    exact Finset.sum_comm
  have aux_sym_6395 : (Matrix.of M).det ≠ 0 := by
    intro h
    obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    apply aux_sym_10642
    funext i
    refine Fintype.linearIndependent_iff.mp hu v ?_ i
    rw [hu']
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := congrFun aux_sym_6589 k
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [this, zero_smul]
  rw [h1, h2, Matrix.det_mul, det_eq_lem_55, map_mul, map_pow,
    aux_lem_10854 ((b.ne_zero_iff).mpr aux_sym_6395) (pow_ne_zero _ ((b.ne_zero_iff).mpr hw0)), aux_lem_27474]
  ring

theorem submodule_prod_le_of_sum_lem (hG : AuxStruct2) (hN : aux_decl_590 Ω (V × V') (V × V') b) (hf : AuxNs3290 b ν f)
    (hf' : AuxNs3290 b ν' f') (hw0 : w ≠ 0) (hw : b w ≤ 1) {A : Set (V × V')}
    (hA₁ : ∀ k, auxDef_6562 f f' w k ∈ A)
    (hA₂ : A ⊆ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')))
    (h_step_6807 : ∀ p ∈ A, ∃ a x : Fin r → Ω, p = (∑ i, a i • f i, ∑ i, x i • f' i) ∧
      ∀ i, b (x i) ≤ 1 ∧ b (a i - x i) ≤ b w) :
    Submodule.span Ω A = (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) ∧
      AuxNs420 b (aux_sym_156 b A) ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) ∧
      drop (fun p : V × V' => ν p.1 ⊔ ν' p.2) (aux_sym_156 b A)
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) = r * aux_sym_6360 (b w) ∧
      ∀ p ∈ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')),
        ν p.1 ⊔ ν' p.2 ≤ aux_sym_156 b A p ∧ b w * aux_sym_156 b A p ≤ ν p.1 ⊔ ν' p.2 := by
  have h_step_2341 := of_sum_lem_36 hG hf hf' hw0 hA₁ h_step_6807
  have h_step_26873 := submodule_prod_lem f f' hw0
  rw [← h_step_26873]
  refine ⟨le_antisymm ((Submodule.span_le.mpr hA₂).trans h_step_26873.ge)
    (Submodule.span_mono (Set.range_subset_iff.mpr hA₁)), ⟨r + r, _, rfl, h_step_2341⟩, ?_, ?_⟩
  · have : FiniteDimensional Ω (Submodule.span Ω (Set.range (auxDef_6562 f f' w))) :=
      FiniteDimensional.span_of_finite Ω (Set.finite_range _)
    unfold drop
    exact of_submodule_lin_indep_lem_4 hN h_step_2341 hf hf' hw0 _ _ (submodule_lin_indep_eq_lem_5 _).1 (aux_sym_10392 _) (AuxNs420.finrank_eq_lem h_step_2341 rfl)
  · intro p hp
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp
    exact sum_le_of_nnreal_lem_15 h_step_2341 hf hf' hw c

end aux_sym_5167.AuxNs6291.Pair.AuxNs1236
