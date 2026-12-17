module

public import Proofs.Matrix.MatrixFilterExp
public import Proofs.Matrix.MatrixTendstoEventuallyEq2
public import Proofs.General.AuxModule21

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4112
open AuxStruct26 AuxStruct26.Sub

section aux_sym_3327
variable {M : AuxStruct26.{0} ℚ} {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

theorem aux_lem_25864 (v : σ → ℚ) {U U' : M.Sub Unit} (h : U ≤ U') : aux_sym_139 v U ≤ aux_sym_139 v U' := aux_lem_91 _ h

theorem aux_eq_lem_1683 (v : σ → ℚ) (U U' : M.Sub Unit) : aux_sym_139 v (U ⊔ U') = aux_sym_139 v U ⊔ aux_sym_139 v U' := Sub.of_matrix_lem_4 _ _ _

theorem aux_le_lem_1026 (v : σ → ℚ) (U : M.Sub Unit) : aux_sym_139 v U ≤ pow σ U := by
  simpa only [aux_eq_lem_16223, aux_sym_139] using le_of_matrix_lem_94 (Matrix.of fun i (_ : Unit) => v i) U

theorem aux_lem_28399 (U : M.Sub Unit) : aux_sym_139 (fun _ : σ => (0 : ℚ)) U = ⊥ :=
  le_bot_iff.1 (iff_of_matrix_lem_2.2 (le_top.trans (matrix_eq_lem _).ge))

theorem aux_lem_22845 {U U' : M.Sub Unit} (h : U ≤ U') : pow σ U ≤ pow σ U' :=
  fun _ hx => Sub.aux_lem_614.2 fun i => h (Sub.aux_lem_614.1 hx i)

theorem le_of_matrix_lem_77 (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : aux_sym_139 (fun m => q m i) (U i) ≤ aux_sym_3327 q U :=
  le_sup (f := fun i => aux_sym_139 (fun m => q m i) (U i)) (mem_univ i)

theorem le_of_matrix_lem_97 (q : Matrix σ ι ℚ) {U U' : ι → M.Sub Unit} (h : ∀ i, U i ≤ U' i) : aux_sym_3327 q U ≤ aux_sym_3327 q U' :=
  sup_mono_fun fun i _ => aux_lem_25864 _ (h i)

theorem le_of_matrix_lem_132 (q : Matrix σ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    aux_sym_3327 q U ≤ pow σ A :=
  Finset.sup_le fun i _ => (aux_lem_25864 _ (h i)).trans (aux_le_lem_1026 _ _)

theorem aux_le_lem_2072 (v : σ → ℚ) (U K : M.Sub Unit) : aux_sym_139 v (U ⊔ K) ≤ aux_sym_139 v U ⊔ pow σ K := by
  rw [aux_eq_lem_1683]
  exact sup_le_sup_left (aux_le_lem_1026 _ _) _

theorem eq_of_matrix_lem_663 {q q' : Matrix σ ι ℚ} {U U' : ι → M.Sub Unit} {T : M.Sub σ}
    (h : ∀ i, aux_sym_139 (fun m => q m i) (U i) ⊔ T = aux_sym_139 (fun m => q' m i) (U' i) ⊔ T) : aux_sym_3327 q U ⊔ T = aux_sym_3327 q' U' ⊔ T := by
  refine le_antisymm (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
    (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
  · exact le_sup_left.trans ((h i).le.trans (sup_le_sup_right (le_of_matrix_lem_77 q' U' i) T))
  · exact le_sup_left.trans ((h i).ge.trans (sup_le_sup_right (le_of_matrix_lem_77 q U i) T))

theorem aux_sym_8394 (q : Matrix σ ι ℚ) (q' : Matrix σ κ ℚ) (U : ι → M.Sub Unit) (U' : κ → M.Sub Unit) :
    aux_sym_3327 (Matrix.fromCols q q') (Sum.elim U U') = aux_sym_3327 q U ⊔ aux_sym_3327 q' U' := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_))
  · cases i
    exacts [le_sup_of_le_left (le_of_matrix_lem_77 q U _), le_sup_of_le_right (le_of_matrix_lem_77 q' U' _)]
  · exact le_of_matrix_lem_77 (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact le_of_matrix_lem_77 (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

variable [DecidableEq σ]

theorem matrix_eq_lem_342 (K : M.Sub Unit) : aux_sym_6674 (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  refine aux_eq_lem_16641 fun x => ?_
  rw [aux_sym_6674, iff_of_finset_lem_65, Sub.aux_lem_614]
  refine forall_congr' fun k => ?_
  rw [imp_iff_right (mem_univ k), ← eq_of_matrix_lem_220 (fun _ => k) (fun (_ : Unit) m => (1 : Matrix σ σ ℚ) k m)
    (fun _ => Matrix.one_apply_eq k) (fun _ _ hm => Matrix.one_apply_ne hm.symm) x]
  exact iff_of_matrix_lem

theorem matrix_eq_lem_307 (U : M.Sub Unit) : aux_sym_3327 (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U := by
  refine le_antisymm (le_of_matrix_lem_132 _ fun _ => le_rfl) ?_
  rw [← matrix_eq_lem_342]
  refine finset_le_of_matrix_sum_lem _ (fun j m (_ : Unit) => (1 : Matrix σ σ ℚ) m j) ?_ fun j => le_of_matrix_lem_77 1 (fun _ => U) j
  ext k m
  rw [Matrix.sum_apply]
  refine (sum_congr rfl fun j _ => Matrix.mul_apply).trans ?_
  simp [Matrix.one_apply]

theorem aux_eq_lem_14886 (U K : M.Sub Unit) : pow σ (U ⊔ K) = pow σ U ⊔ pow σ K := by
  refine le_antisymm ?_ (sup_le (aux_lem_22845 le_sup_left) (aux_lem_22845 le_sup_right))
  rw [← matrix_eq_lem_307, ← matrix_eq_lem_307 U]
  exact Finset.sup_le fun j _ => (aux_le_lem_2072 _ _ _).trans (sup_le_sup_right (le_of_matrix_lem_77 1 (fun _ => U) j) _)
end aux_sym_3327

section rel
variable (M : AuxStruct318.{0} ℚ) {ι σ : Type} [Fintype ι] [Fintype σ]

theorem aux_le_lem_7190 (A B C : M.toAuxStruct26.Sub σ) : M.rel (A ⊔ B) C ≤ M.rel A C + M.rel B C := by
  refine (M.aux_le_lem_7259 _ (C ⊔ B) _).trans (add_le_add (M.aux_le_lem_7067 _ _ _) (M.aux_eq_lem_3497 _ _).le)

theorem sum_le_of_finset_lem_35 {J : Type} (s : Finset J) (A : J → M.toAuxStruct26.Sub σ) (C : M.toAuxStruct26.Sub σ) :
    M.rel (s.sup A) C ≤ ∑ j ∈ s, M.rel (A j) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.aux_sym_7315]
  | insert j s hj ih =>
    rw [sup_insert, sum_insert hj]
    exact (aux_le_lem_7190 M _ _ _).trans (add_le_add le_rfl ih)

theorem sum_le_of_matrix_lem_24 (q : Matrix σ ι ℚ) (U X : ι → M.toAuxStruct26.Sub Unit) {T : M.toAuxStruct26.Sub σ}
    (h : ∀ i, aux_sym_139 (fun m => q m i) (X i) ≤ T) : M.rel (aux_sym_3327 q U) T ≤ ∑ i, M.rel (U i) (X i) :=
  (sum_le_of_finset_lem_35 M _ _ _).trans
    (sum_le_sum fun i _ => (M.aux_le_lem_9646 _ (h i)).trans (M.aux_le_lem_1306 _ _ _))
end rel

section aux_sym_6851
variable {M : AuxStruct328.{0} ℚ} {A B : M.toAuxStruct26.Sub Unit} (W : AuxNs218 M A B) {ι σ : Type} [Fintype ι] [Fintype σ]

omit [Fintype ι] in
theorem of_matrix_finset_lem_4 (hBA : B ≤ A) (q : Matrix σ ι ℚ) {U : ι → M.toAuxStruct26.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) (s : Finset ι) : W.read σ ((s.sup fun i => aux_sym_139 (fun m => q m i) (U i)) ⊔ pow σ B) =
      s.sup fun i => aux_sym_139 (fun m => q m i) (W.read Unit (U i)) := by
  classical
  have up : ∀ i, aux_sym_139 (fun m => q m i) (U i) ≤ pow σ A := fun i => (aux_lem_25864 _ (hA i)).trans (aux_le_lem_1026 _ _)
  induction s using Finset.induction_on with
  | empty => rw [sup_empty, sup_empty, bot_sup_eq, W.fld_2356]
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, W.fld_2773 _ _ _ le_sup_right (sup_le (up j) (aux_lem_22845 hBA))
      le_sup_right (sup_le (Finset.sup_le fun i _ => up i) (aux_lem_22845 hBA)), ih]
    exact congrArg (· ⊔ _) (W.matrix_fld_14 _ _ (by rw [aux_eq_lem_16223]; exact hB j) (by rw [aux_eq_lem_16223]; exact hA j))

theorem of_matrix_lem_292 (hBA : B ≤ A) (v : Matrix σ ι ℤ) {U : ι → M.toAuxStruct26.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) : aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => W.read Unit (U i)) =
      (M.rel (aux_sym_3327 (v.map (↑)) U ⊔ pow σ B) (pow σ B)).toReal := by
  rw [← W.aux_sym_7505 _ _ _ le_sup_right (sup_le (le_of_matrix_lem_132 _ hA) (aux_lem_22845 hBA)) le_rfl (aux_lem_22845 hBA), aux_sym_3327,
    of_matrix_finset_lem_4 W hBA _ hB hA, W.fld_2356, matrixISupDef_2, ← Finset.sup_univ_eq_iSup]
  rfl
end aux_sym_6851

section aux_decl_489
variable {C R : Type} [Preorder C] [Preorder R] {r r' : AuxNs1445 C R} {ρ : AuxNs2179 r} {ρ' : AuxNs2179 r'}
  {ι σ : Type} [Fintype ι] [Fintype σ]

theorem aux_eq_lem_12478 (ρ : AuxNs2179 r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [AuxNs2179.low]

theorem aux_lem_4371 (k : R) : AuxNs2179.AuxNs504 ρ ρ' (fun _ : Unit => k) σ (pow σ (ρ.K k)) (pow σ (ρ'.K k)) := by
  have := AuxNs2179.AuxNs504.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k) (μ := σ) (ν := Empty)
    (Empty.elim : Empty → C) (Empty.elim : Empty → R) 0 0 0
  rwa [aux_eq_lem_13290 (_ ⊓ _) ⊥, aux_eq_lem_13290 (_ ⊓ _) ⊥, Sub.eq_of_matrix_lem_14, Sub.eq_of_matrix_lem_14, bot_sup_eq, bot_sup_eq, aux_eq_lem_12478,
    aux_eq_lem_12478] at this

theorem of_matrix_lem_60 {k : R} (q : Matrix σ ι ℚ) {U : ι → ρ.Sub Unit} {U' : ι → ρ'.Sub Unit}
    (h : ∀ i, AuxNs2179.AuxNs504 ρ ρ' (fun _ : Unit => k) Unit (U i) (U' i)) :
    AuxNs2179.AuxNs504 ρ ρ' (fun _ : Unit => k) σ (aux_sym_3327 q U ⊔ pow σ (ρ.K k)) (aux_sym_3327 q U' ⊔ pow σ (ρ'.K k)) := by
  classical
  rw [aux_sym_3327, aux_sym_3327]
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [sup_empty, bot_sup_eq] using aux_lem_4371 k
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, sup_sup_distrib_right (aux_sym_139 _ (U' j))]
    refine .sup ?_ ih
    simpa only [aux_eq_lem_12478, aux_sym_139] using (h j).map (Matrix.of fun m _ => q m j)
end aux_decl_489

end aux_sym_4249.AuxNs65.AuxNs4112
