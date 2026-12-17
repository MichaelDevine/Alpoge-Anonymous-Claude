module

public import Proofs.Matrix.MatrixFilterExp3
public import Proofs.Matrix.MatrixTendstoEventuallyEq4
public import Proofs.General.AuxModule21

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4112
open AuxStruct26 AuxStruct26.Sub

section aux_sym_3327
variable {M : AuxStruct26.{0} ℚ} {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

theorem aux_lem_25864 (v : σ → ℚ) {U U' : M.Sub Unit} (h : U ≤ U') : aux_sym_139 v U ≤ aux_sym_139 v U' :=
  aux_lem_91 _ h

theorem aux_eq_lem_1683 (v : σ → ℚ) (U U' : M.Sub Unit) : aux_sym_139 v (U ⊔ U') = aux_sym_139 v U ⊔ aux_sym_139 v U' :=
  Sub.of_matrix_lem_4 _ _ _

theorem aux_le_lem_1026 (v : σ → ℚ) (U : M.Sub Unit) : aux_sym_139 v U ≤ pow σ U := by
  have h := le_of_matrix_lem_94 (M := M) (Matrix.of fun (i : σ) (_ : Unit) => v i) U
  rw [aux_eq_lem_16223] at h
  exact h

theorem aux_lem_28399 (U : M.Sub Unit) : aux_sym_139 (fun _ : σ => (0 : ℚ)) U = ⊥ :=
  le_bot_iff.1 <| iff_of_matrix_lem_2.2 <| le_top.trans (matrix_eq_lem (ι := Unit) (⊥ : M.Sub σ)).ge

theorem aux_lem_22845 {U U' : M.Sub Unit} (h : U ≤ U') : pow σ U ≤ pow σ U' :=
  fun _ hx => Sub.aux_lem_614.2 fun i => h (Sub.aux_lem_614.1 hx i)

theorem le_of_matrix_lem_77 (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) :
    aux_sym_139 (fun m => q m i) (U i) ≤ aux_sym_3327 q U :=
  le_sup (f := fun i => aux_sym_139 (fun m => q m i) (U i)) (mem_univ i)

theorem le_of_matrix_lem_97 (q : Matrix σ ι ℚ) {U U' : ι → M.Sub Unit} (h : ∀ i, U i ≤ U' i) :
    aux_sym_3327 q U ≤ aux_sym_3327 q U' :=
  sup_mono_fun fun i _ => aux_lem_25864 _ (h i)

theorem le_of_matrix_lem_132 (q : Matrix σ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    aux_sym_3327 q U ≤ pow σ A :=
  Finset.sup_le fun i _ => (aux_le_lem_1026 _ _).trans (aux_lem_22845 (h i))

theorem aux_le_lem_2072 (v : σ → ℚ) (U K : M.Sub Unit) : aux_sym_139 v (U ⊔ K) ≤ aux_sym_139 v U ⊔ pow σ K :=
  (aux_eq_lem_1683 v U K).le.trans (sup_le_sup_left (aux_le_lem_1026 v K) _)

theorem eq_of_matrix_lem_663 {q q' : Matrix σ ι ℚ} {U U' : ι → M.Sub Unit} {T : M.Sub σ}
    (h : ∀ i, aux_sym_139 (fun m => q m i) (U i) ⊔ T = aux_sym_139 (fun m => q' m i) (U' i) ⊔ T) :
    aux_sym_3327 q U ⊔ T = aux_sym_3327 q' U' ⊔ T := by
  refine le_antisymm ?_ ?_ <;> refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  · exact le_sup_left.trans ((h i).le.trans (sup_le_sup_right (le_of_matrix_lem_77 _ _ i) _))
  · exact le_sup_left.trans ((h i).ge.trans (sup_le_sup_right (le_of_matrix_lem_77 _ _ i) _))

theorem aux_sym_8394 (q : Matrix σ ι ℚ) (q' : Matrix σ κ ℚ) (U : ι → M.Sub Unit)
    (U' : κ → M.Sub Unit) :
    aux_sym_3327 (Matrix.fromCols q q') (Sum.elim U U') = aux_sym_3327 q U ⊔ aux_sym_3327 q' U' := by
  rw [aux_sym_3327, ← univ_disjSum_univ, sup_disjSum]
  rfl

variable [DecidableEq σ]

theorem matrix_eq_lem_342 (K : M.Sub Unit) : aux_sym_6674 (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  refine aux_eq_lem_16641 fun x => ?_
  rw [aux_sym_6674, iff_of_finset_lem_65, Sub.aux_lem_614]
  refine forall_congr' fun k => ?_
  simp only [mem_univ, true_implies]
  have e := eq_of_matrix_lem_220 (W := M.W) (fun _ : Unit => k) (Matrix.of fun _ m => (1 : Matrix σ σ ℚ) k m)
    (fun _ => Matrix.one_apply_eq k) (fun _ i hi => Matrix.one_apply_ne hi.symm) x
  exact iff_of_matrix_lem.trans (e ▸ Iff.rfl)

theorem matrix_eq_lem_307 (U : M.Sub Unit) : aux_sym_3327 (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U := by
  refine le_antisymm (le_of_matrix_lem_132 _ fun _ => le_rfl) ?_
  rw [← matrix_eq_lem_342, aux_sym_6674]
  refine finset_le_of_matrix_sum_lem (A := fun _ => U) (B := aux_sym_3327 (1 : Matrix σ σ ℚ) fun _ => U)
    (fun j => Matrix.of fun _ m => (1 : Matrix σ σ ℚ) j m)
    (fun j => Matrix.of fun m _ => (1 : Matrix σ σ ℚ) m j) ?_
    fun j => le_of_matrix_lem_77 (1 : Matrix σ σ ℚ) (fun _ => U) j
  refine Matrix.ext fun a b => ?_
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]

theorem aux_eq_lem_14886 (U K : M.Sub Unit) : pow σ (U ⊔ K) = pow σ U ⊔ pow σ K := by
  refine le_antisymm ?_ (sup_le (aux_lem_22845 le_sup_left) (aux_lem_22845 le_sup_right))
  rw [← matrix_eq_lem_307, ← matrix_eq_lem_307 (U := U)]
  exact Finset.sup_le fun i _ => (aux_le_lem_2072 (fun m => (1 : Matrix σ σ ℚ) m i) U K).trans
    (sup_le_sup_right (le_of_matrix_lem_77 (1 : Matrix σ σ ℚ) (fun _ => U) i) _)
end aux_sym_3327

section rel
variable (M : AuxStruct318.{0} ℚ) {ι σ : Type} [Fintype ι] [Fintype σ]

theorem aux_le_lem_7190 (A B C : M.toAuxStruct26.Sub σ) : M.rel (A ⊔ B) C ≤ M.rel A C + M.rel B C :=
  (M.aux_le_lem_7259 _ (C ⊔ B) _).trans (add_le_add (M.aux_le_lem_7067 A C B) (M.aux_eq_lem_3497 B C).le)

theorem sum_le_of_finset_lem_35 {J : Type} (s : Finset J) (A : J → M.toAuxStruct26.Sub σ) (C : M.toAuxStruct26.Sub σ) :
    M.rel (s.sup A) C ≤ ∑ j ∈ s, M.rel (A j) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.aux_sym_7315 bot_le]
  | insert j s hj ih =>
    rw [sup_insert, sum_insert hj]
    exact (aux_le_lem_7190 M _ _ _).trans (add_le_add le_rfl ih)

theorem sum_le_of_matrix_lem_24 (q : Matrix σ ι ℚ) (U X : ι → M.toAuxStruct26.Sub Unit) {T : M.toAuxStruct26.Sub σ}
    (h : ∀ i, aux_sym_139 (fun m => q m i) (X i) ≤ T) : M.rel (aux_sym_3327 q U) T ≤ ∑ i, M.rel (U i) (X i) :=
  (sum_le_of_finset_lem_35 M _ _ _).trans <| sum_le_sum fun i _ =>
    (M.aux_le_lem_9646 _ (h i)).trans (M.aux_le_lem_1306 _ _ _)
end rel

section aux_sym_6851
variable {M : AuxStruct328.{0} ℚ} {A B : M.toAuxStruct26.Sub Unit} (W : AuxNs218 M A B)
  {ι σ : Type} [Fintype ι] [Fintype σ]

omit [Fintype ι] in
theorem of_matrix_finset_lem_4 (hBA : B ≤ A) (q : Matrix σ ι ℚ) {U : ι → M.toAuxStruct26.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) (s : Finset ι) :
    W.read σ ((s.sup fun i => aux_sym_139 (fun m => q m i) (U i)) ⊔ pow σ B) =
      s.sup fun i => aux_sym_139 (fun m => q m i) (W.read Unit (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [W.fld_2356]
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, W.fld_2773 _ _ _ le_sup_right
      (sup_le ((aux_le_lem_1026 _ _).trans (aux_lem_22845 (hA j))) (aux_lem_22845 hBA)) le_sup_right
      (sup_le (Finset.sup_le fun i _ => (aux_le_lem_1026 _ _).trans (aux_lem_22845 (hA i))) (aux_lem_22845 hBA)),
      ih]
    congr 1
    exact W.matrix_fld_14 _ (U j) (by rw [aux_eq_lem_16223]; exact hB j) (by rw [aux_eq_lem_16223]; exact hA j)

theorem of_matrix_lem_292 (hBA : B ≤ A) (v : Matrix σ ι ℤ) {U : ι → M.toAuxStruct26.Sub Unit}
    (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) : aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => W.read Unit (U i)) =
      (M.rel (aux_sym_3327 (v.map (↑)) U ⊔ pow σ B) (pow σ B)).toReal := by
  rw [← W.aux_sym_7505 σ _ _ le_sup_right (sup_le (le_of_matrix_lem_132 _ hA) (aux_lem_22845 hBA)) le_rfl
      (aux_lem_22845 hBA),
    W.fld_2356, aux_sym_3327, of_matrix_finset_lem_4 W hBA _ hB hA univ, aux_sym_3844.aux_sym_6360, matrixISupDef_2, sup_univ_eq_iSup]
  rfl
end aux_sym_6851

section aux_decl_489
variable {C R : Type} [Preorder C] [Preorder R] {r r' : AuxNs1445 C R} {ρ : AuxNs2179 r}
  {ρ' : AuxNs2179 r'} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem aux_eq_lem_12478 (ρ : AuxNs2179 r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by
  simp [AuxNs2179.low]

theorem aux_lem_4371 (k : R) :
    AuxNs2179.AuxNs504 ρ ρ' (fun _ : Unit => k) σ (pow σ (ρ.K k)) (pow σ (ρ'.K k)) := by
  have h := AuxNs2179.AuxNs504.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k) (ν := Empty) (μ := σ)
    (Empty.elim : Empty → C) (Empty.elim : Empty → R) 0 0 0
  rwa [aux_eq_lem_13290 (_ ⊓ _) ⊥, aux_eq_lem_13290 (_ ⊓ _) ⊥, Sub.eq_of_matrix_lem_14, Sub.eq_of_matrix_lem_14, bot_sup_eq,
    bot_sup_eq, aux_eq_lem_12478, aux_eq_lem_12478] at h

theorem of_matrix_lem_60 {k : R} (q : Matrix σ ι ℚ) {U : ι → ρ.Sub Unit} {U' : ι → ρ'.Sub Unit}
    (h : ∀ i, AuxNs2179.AuxNs504 ρ ρ' (fun _ : Unit => k) Unit (U i) (U' i)) :
    AuxNs2179.AuxNs504 ρ ρ' (fun _ : Unit => k) σ (aux_sym_3327 q U ⊔ pow σ (ρ.K k))
      (aux_sym_3327 q U' ⊔ pow σ (ρ'.K k)) := by
  classical
  rw [aux_sym_3327, aux_sym_3327]
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_4371 k
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right (aux_sym_139 _ (U j)),
      sup_sup_distrib_right (aux_sym_139 _ (U' j))]
    have hj := (h j).map (Matrix.of fun m (_ : Unit) => q m j)
    rw [aux_eq_lem_12478, aux_eq_lem_12478] at hj
    exact hj.sup ih
end aux_decl_489

end aux_sym_4249.AuxNs65.AuxNs4112
