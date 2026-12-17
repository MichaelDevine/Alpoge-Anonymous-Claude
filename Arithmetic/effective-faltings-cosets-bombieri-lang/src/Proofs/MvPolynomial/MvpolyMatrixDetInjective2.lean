module
public import Proofs.NumberField.NumberFieldMvpolyMatrix105

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open MvPolynomial

private lemma aux_injective_lem_11 (q N : ℕ) : Function.Injective (AuxNs3235.finsuppDef_2 (q := q) (N := N)) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have := congrArg (fun f : Fin q →₀ ℕ => f i) h
  simpa [AuxNs3235.finsuppDef_2] using this

private lemma coeff_sum_le_of_mvpoly_lem_17 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (q N : ℕ)
    (p : MvPolynomial (Fin q) K) : ∑ μ : AuxNs3235 q N, v (p.coeff μ.finsuppDef_2) ≤ coeffSumDef_11 v p := by
  classical
  rw [← Finset.sum_image (f := fun m => v (p.coeff m)) (fun μ _ ν _ h => aux_injective_lem_11 q N h),
    ← Finset.sum_filter_of_ne (p := fun m => m ∈ p.support)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (Finset.mem_filter.1 hm).2)
      (fun _ _ _ => v.nonneg _)
  · intro m _ hm
    rw [mem_support_iff]
    intro h0
    exact hm (by simp [h0])

private lemma coeff_le_of_mvpoly_lem_24 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K)
    (m : σ →₀ ℕ) : v (p.coeff m) ≤ mvpolyCoeffISupDef v p := by
  by_cases hm : m ∈ p.support
  · exact le_ciSup (f := fun μ : p.support => v (p.coeff μ)) (Set.finite_range _).bddAbove ⟨m, hm⟩
  · rw [notMem_support_iff.1 hm, map_zero]
    exact Real.iSup_nonneg fun _ => v.nonneg _

private lemma sum_le_of_finset_lem_71 {K ι : Type} [Field K] (v : AbsoluteValue K ℝ) (aux_sym_6589 : IsNonarchimedean v)
    (s : Finset ι) (g : ι → K) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ i ∈ s, v (g i) ≤ B) : v (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (aux_sym_6589 _ _).trans (max_le (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)))

private lemma prod_eq_of_matrix_lem_2 {K n : Type} [Field K] [Fintype n] [DecidableEq n] (v : AbsoluteValue K ℝ)
    (M : Matrix n n K) (σ : Equiv.Perm n) :
    v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) = ∏ i, v (M (σ i) i) := by
  rw [← v.map_prod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem aux_lem_3698 : mvpolyDetProdDef := by
  classical
  intro K _ v q N e
  set M := matrixCoeffDef_6 e
  have aux_sym_6395 : M.det = ∑ σ : Equiv.Perm (AuxNs3235 q N), Equiv.Perm.sign σ • ∏ k, M (σ k) k :=
    Matrix.det_apply M
  refine ⟨?_, fun aux_sym_6589 => ?_⟩
  · calc v M.det ≤ ∑ σ : Equiv.Perm (AuxNs3235 q N), ∏ k, v (M (σ k) k) := by
          rw [aux_sym_6395]
          refine (v.sum_le _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun σ _ => prod_eq_of_matrix_lem_2 v M σ
      _ = ∑ f ∈ Finset.univ.map ⟨fun σ : Equiv.Perm (AuxNs3235 q N) => (σ : AuxNs3235 q N → AuxNs3235 q N),
            DFunLike.coe_injective⟩, ∏ k, v (M (f k) k) := by rw [Finset.sum_map]; rfl
      _ ≤ ∑ f : AuxNs3235 q N → AuxNs3235 q N, ∏ k, v (M (f k) k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => v.nonneg _)
      _ = ∏ k, ∑ μ : AuxNs3235 q N, v (M μ k) := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ ≤ ∏ k, coeffSumDef_11 v (e k) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => v.nonneg _)
            (fun k _ => coeff_sum_le_of_mvpoly_lem_17 v q N (e k))
  · rw [aux_sym_6395]
    refine sum_le_of_finset_lem_71 v aux_sym_6589 _ _ (Finset.prod_nonneg fun k _ =>
      (v.nonneg _).trans (coeff_le_of_mvpoly_lem_24 v (e k) 0)) fun σ _ => ?_
    rw [prod_eq_of_matrix_lem_2]
    exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun k _ => coeff_le_of_mvpoly_lem_24 v (e k) _

end aux_sym_5167.AuxNs409.AuxNs952
