module

public import Proofs.Matrix.MatrixTendstoNhdsDefs3
public import Proofs.Matrix.MatrixFilterEnnrealEq
public import Proofs.General.AuxModule21

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5675
open AuxStruct26.Sub

section aux_lem_3530
variable {M : AuxStruct26.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem le_of_matrix_lem_77 (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : aux_sym_139 (fun m => q m i) (U i) ≤ aux_sym_3327 q U :=
  Finset.le_sup (f := fun i => aux_sym_139 (fun m => q m i) (U i)) (mem_univ i)

theorem le_of_matrix_lem_192 {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {B : M.Sub μ}
    (h : ∀ i, aux_sym_139 (fun m => q m i) (U i) ≤ B) : aux_sym_3327 q U ≤ B := Finset.sup_le fun i _ => h i

theorem aux_iff_lem_2056 {v : μ → ℚ} {U : M.Sub Unit} {x} :
    x ∈ (aux_sym_139 v U).1 ↔ ∃ y, (fun _ => y) ∈ U.1 ∧ x = fun m => v m • y := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun m => Fintype.sum_unique fun i => v m • y i⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, funext fun m => Fintype.sum_unique fun _ : Unit => v m • y⟩

theorem aux_iff_lem_1925 {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {x} :
    x ∈ (aux_sym_3327 q U).1 ↔ ∃ y : ι → M.W, (∀ i, (fun _ => y i) ∈ (U i).1) ∧ x = aux_sym_47 M.W q y := by
  classical
  constructor
  · have h : aux_sym_3327 q U ≤ (univ.inf fun i => (U i).aux_sym_254 (matrixDef_26 ℚ fun _ : Unit => i)).map q := by
      refine le_of_matrix_lem_192 fun i x hx => ?_
      obtain ⟨y, hy, rfl⟩ := aux_iff_lem_2056.1 hx
      refine ⟨Pi.single i y, iff_of_finset_lem_65.2 fun j _ => ?_, ?_⟩
      · rw [iff_of_matrix_lem, aux_eq_lem_2384]
        by_cases hj : j = i
        · subst hj; simpa using hy
        · rw [Pi.single_eq_of_ne hj]; exact (U j).1.zero_mem
      · funext m
        simp [aux_sym_9294, Pi.single_apply]
    intro hx
    obtain ⟨y, hy, rfl⟩ := h hx
    refine ⟨y, fun i => ?_, rfl⟩
    have := iff_of_finset_lem_65.1 hy i (mem_univ i)
    rwa [iff_of_matrix_lem, aux_eq_lem_2384] at this
  · rintro ⟨y, hy, rfl⟩
    have : aux_sym_47 M.W q y = ∑ i, fun m => q m i • y i := by funext m; simp [aux_sym_9294]
    rw [this]
    exact (aux_sym_3327 q U).1.sum_mem fun i _ => le_of_matrix_lem_77 q U i (aux_iff_lem_2056.2 ⟨_, hy i, rfl⟩)

theorem aux_iff_lem_1206 {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (aux_sym_6674 p K).1 ↔ ∀ k, (fun _ => aux_sym_47 M.W p x k) ∈ (K k).1 := by
  simp only [aux_sym_6674, iff_of_finset_lem_65, mem_univ, forall_true_left]
  rfl

theorem matrix_eq_lem_342 [DecidableEq μ] (K : M.Sub Unit) : aux_sym_6674 (1 : Matrix μ μ ℚ) (fun _ => K) = pow μ K :=
  aux_eq_lem_16641 fun x => by simp only [aux_iff_lem_1206, aux_sym_324, aux_lem_614]

theorem matrix_eq_lem_307 [DecidableEq μ] (U : μ → M.Sub Unit) : aux_sym_3327 (1 : Matrix μ μ ℚ) U = aux_sym_6674 1 U :=
  aux_eq_lem_16641 fun x => by
    simp only [aux_iff_lem_1206, aux_iff_lem_1925, aux_sym_324]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem aux_eq_lem_10144 : pow μ (⊤ : M.Sub Unit) = ⊤ := aux_eq_lem_16641 fun x => by simp only [aux_lem_614, aux_lem_554, implies_true]

theorem aux_lem_22845 {U V : M.Sub Unit} (h : U ≤ V) : pow μ U ≤ pow μ V :=
  fun _ hx => aux_lem_614.2 fun i => h (aux_lem_614.1 hx i)

theorem aux_le_lem_1026 (v : μ → ℚ) (U : M.Sub Unit) : aux_sym_139 v U ≤ pow μ U := by
  have h := le_of_matrix_lem_94 (fun i (_ : Unit) => v i) U
  rwa [aux_eq_lem_16223] at h

theorem aux_eq_lem_1683 (v : μ → ℚ) (U V : M.Sub Unit) : aux_sym_139 v (U ⊔ V) = aux_sym_139 v U ⊔ aux_sym_139 v V := AuxStruct26.Sub.of_matrix_lem_4 _ U V

theorem le_of_matrix_lem_132 (q : Matrix μ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    aux_sym_3327 q U ≤ pow μ A := le_of_matrix_lem_192 fun i => (aux_le_lem_1026 _ _).trans (aux_lem_22845 (h i))

theorem aux_sym_8394 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    aux_sym_3327 (Matrix.fromCols q q') (Sum.elim U U') = aux_sym_3327 q U ⊔ aux_sym_3327 q' U' := by
  refine le_antisymm (le_of_matrix_lem_192 ?_) (sup_le (le_of_matrix_lem_192 fun i => ?_) (le_of_matrix_lem_192 fun i => ?_))
  · rintro (i | i)
    exacts [(le_of_matrix_lem_77 q U i).trans le_sup_left, (le_of_matrix_lem_77 q' U' i).trans le_sup_right]
  · exact le_of_matrix_lem_77 (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact le_of_matrix_lem_77 (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

theorem eq_of_matrix_lem_311 (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    aux_sym_6674 (Matrix.fromRows p p') (Sum.elim K K') = aux_sym_6674 p K ⊓ aux_sym_6674 p' K' :=
  aux_eq_lem_16641 fun x => by simp only [aux_iff_lem_1206, aux_iff_lem_49, aux_sym_7577, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem eq_of_matrix_lem_62 [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : aux_sym_6674 p K = ⊤ :=
  aux_eq_lem_16641 fun x => by simp only [aux_iff_lem_1206, aux_lem_554, IsEmpty.forall_iff]

theorem le_of_matrix_sum_lem (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) {U : ι → M.Sub Unit} {U' : ι' → M.Sub Unit}
    {K : M.Sub Unit} (h : ∀ i, ∃ (c : ι' → ℚ), (∀ m, q m i = ∑ j, q' m j * c j) ∧ ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    aux_sym_3327 q U ≤ aux_sym_3327 q' U' ⊔ pow μ K := by
  classical
  refine le_of_matrix_lem_192 fun i x hx => ?_
  obtain ⟨c, hc, hU⟩ := h i
  obtain ⟨y, hy, rfl⟩ := aux_iff_lem_2056.1 hx
  have : (fun m => q m i • y) = ∑ j, c j • fun m => q' m j • y := by
    funext m; simp [hc, Finset.sum_smul, smul_smul, mul_comm]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : c j = 0
  · rw [hj, zero_smul]; exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  have h₁ : aux_sym_139 (fun m => q' m j) (U i) ≤ aux_sym_3327 q' U' ⊔ pow μ K :=
    (aux_lem_91 _ (hU j hj)).trans ((AuxStruct26.Sub.of_matrix_lem_4 _ _ _).le.trans (sup_le_sup (le_of_matrix_lem_77 q' U' j) (aux_le_lem_1026 _ K)))
  exact h₁ (aux_iff_lem_2056.2 ⟨y, hy, rfl⟩)

def left (κ : Type) [Fintype κ] (S : M.Sub ι) : M.Sub (ι × κ) :=
  univ.inf fun k : κ => S.aux_sym_254 (matrixDef_26 ℚ fun i => (i, k))
def right (ι : Type) [Fintype ι] (T : M.Sub κ) : M.Sub (ι × κ) :=
  univ.inf fun i : ι => T.aux_sym_254 (matrixDef_26 ℚ fun k => (i, k))

theorem aux_iff_lem_571 {S : M.Sub ι} {x} : x ∈ (left κ S).1 ↔ ∀ k, (fun i => x (i, k)) ∈ S.1 := by
  simp only [left, iff_of_finset_lem_65, mem_univ, forall_true_left, iff_of_matrix_lem, aux_eq_lem_2384]
theorem aux_iff_lem_1172 {T : M.Sub κ} {x} : x ∈ (right ι T).1 ↔ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  simp only [right, iff_of_finset_lem_65, mem_univ, forall_true_left, iff_of_matrix_lem, aux_eq_lem_2384]

theorem aux_eq_lem_595 (S : M.Sub ι) (T : M.Sub κ) : S.aux_decl_828 T = left κ S ⊓ right ι T := by
  refine aux_eq_lem_16641 fun x => ?_
  rw [aux_iff_lem_49, aux_iff_lem_571, aux_iff_lem_1172]
  refine and_congr aux_sym_46 (iff_of_matrix_lem.trans (aux_sym_46.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (eq_of_matrix_lem_220 Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

omit [Fintype μ] in
theorem matrix_eq_lem_189 [DecidableEq κ] (t : Matrix μ ι ℚ) (x : ι × κ → M.W) (p : μ × κ) :
    aux_sym_47 M.W (t ⊗ₖ (1 : Matrix κ κ ℚ)) x p = aux_sym_47 M.W t (fun i => x (i, p.2)) p.1 := by
  simp [aux_sym_9294, Fintype.sum_prod_type, Matrix.one_apply]

omit [Fintype μ] in
theorem matrix_eq_lem_181 [DecidableEq ι] (t : Matrix μ κ ℚ) (x : ι × κ → M.W) (p : ι × μ) :
    aux_sym_47 M.W ((1 : Matrix ι ι ℚ) ⊗ₖ t) x p = aux_sym_47 M.W t (fun k => x (p.1, k)) p.2 := by
  simp [aux_sym_9294, Fintype.sum_prod_type, Matrix.one_apply]

theorem matrix_eq_lem_300 [DecidableEq μ'] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    left μ' (aux_sym_6674 p K) = aux_sym_6674 (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun k => K k.1 :=
  aux_eq_lem_16641 fun x => by simp only [aux_iff_lem_571, aux_iff_lem_1206, matrix_eq_lem_189, Prod.forall]; exact forall_comm

theorem matrix_eq_lem_275 [DecidableEq μ] (p : Matrix κ μ' ℚ) (K : κ → M.Sub Unit) :
    right μ (aux_sym_6674 p K) = aux_sym_6674 ((1 : Matrix μ μ ℚ) ⊗ₖ p) fun k => K k.2 :=
  aux_eq_lem_16641 fun x => by simp only [aux_iff_lem_1172, aux_iff_lem_1206, matrix_eq_lem_181, Prod.forall]

theorem matrix_eq_lem_160 [DecidableEq μ'] (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    left μ' (aux_sym_3327 q U) = aux_sym_3327 (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => U i.1 := by
  refine aux_eq_lem_16641 fun x => ?_
  simp only [aux_iff_lem_571, aux_iff_lem_1925]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.2 i.1, fun i => hy i.2 i.1, funext fun p => by rw [matrix_eq_lem_189, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (i, k), fun i => hy (i, k), funext fun i => matrix_eq_lem_189 q y (i, k)⟩

theorem matrix_eq_lem_58 [DecidableEq μ] (q : Matrix μ' ι ℚ) (U : ι → M.Sub Unit) :
    right μ (aux_sym_3327 q U) = aux_sym_3327 ((1 : Matrix μ μ ℚ) ⊗ₖ q) fun i => U i.2 := by
  refine aux_eq_lem_16641 fun x => ?_
  simp only [aux_iff_lem_1172, aux_iff_lem_1925]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.1 i.2, fun i => hy i.1 i.2, funext fun p => by rw [matrix_eq_lem_181, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (k, i), fun i => hy (k, i), funext fun i => matrix_eq_lem_181 q y (k, i)⟩
end aux_lem_3530

theorem aux_eq_lem_11406 {M : aux_sym_3844.{0} ℚ} {B : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (h : AuxNs362 B ι S) : ∃ (κ : Type) (_ : Fintype κ) (U : κ → M.Sub Unit), (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧
      ((∃ q, S = aux_sym_3327 q U) ∨ ∃ p, S = aux_sym_6674 p U) := by
  induction h with
  | @sum κ _ _ v U hU =>
    exact ⟨κ, inferInstance, U, fun k => (hU k).imp_right .inl, .inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | @ker κ _ _ _ v U hU =>
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, ?_, .inr ⟨Matrix.fromRows 1 v, ?_⟩⟩
    · rintro (i | k)
      exacts [(hU i).imp_right .inl, .inr (.inr rfl)]
    · rw [eq_of_matrix_lem_311, ← matrix_eq_lem_307]
      congr 1
      · rw [← Finset.sup_univ_eq_iSup, aux_sym_3327]
        congr 1
        funext i
        congr 1
        funext m
        simp [Matrix.one_apply, Pi.single_apply]
      · exact aux_eq_lem_16641 fun x => by simp only [aux_iff_lem_1206, iff_of_matrix_lem, aux_sym_334, funext_iff, Pi.zero_apply, forall_const]

end aux_sym_4249.AuxNs65.AuxNs5675
