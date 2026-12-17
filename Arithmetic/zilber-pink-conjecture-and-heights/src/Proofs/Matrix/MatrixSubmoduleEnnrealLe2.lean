module

public import Proofs.Matrix.MatrixTendstoNhdsDefs6
public import Proofs.Matrix.MatrixFilterEnnrealEq4
public import Proofs.General.AuxModule21
import Proofs.Matrix.MatrixEnnrealNnrealLe4
import Proofs.Matrix.MatrixSubmoduleFinsetIff2

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5675
open AuxStruct26.Sub

section aux_lem_3530
variable {M : AuxStruct26.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem le_of_matrix_lem_77 (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) (i : ι) :
    aux_sym_139 (fun m => q m i) (U i) ≤ aux_sym_3327 q U :=
  AuxNs4112.le_of_matrix_lem_77 q U i

theorem le_of_matrix_lem_192 {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {B : M.Sub μ}
    (h : ∀ i, aux_sym_139 (fun m => q m i) (U i) ≤ B) : aux_sym_3327 q U ≤ B :=
  Finset.sup_le fun i _ => h i

theorem aux_iff_lem_2056 {v : μ → ℚ} {U : M.Sub Unit} {x} :
    x ∈ (aux_sym_139 v U).1 ↔ ∃ y, (fun _ => y) ∈ U.1 ∧ x = fun m => v m • y :=
  AuxStruct26.Sub.aux_iff_lem_2056

theorem aux_iff_lem_1925 {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {x} :
    x ∈ (aux_sym_3327 q U).1 ↔ ∃ y : ι → M.W, (∀ i, (fun _ => y i) ∈ (U i).1) ∧ x = aux_sym_47 M.W q y := by
  classical
  constructor
  · intro hx
    have hle : aux_sym_3327 q U ≤ (univ.inf fun i => (U i).aux_sym_254 (matrixDef_26 ℚ fun _ : Unit => i)).map q := by
      refine le_of_matrix_lem_192 fun i => fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := aux_iff_lem_2056.1 hx
      refine ⟨Pi.single i y, iff_of_finset_lem_65.2 fun j _ => aux_iff_lem_77.2 ?_, ?_⟩
      · by_cases h : j = i
        · subst h; simpa using hy
        · simp only [Pi.single_eq_of_ne h]; exact (U j).1.zero_mem
      · funext m; simp [aux_sym_9294, Pi.single_apply]
    obtain ⟨y, hy, rfl⟩ := hle hx
    exact ⟨y, fun i => aux_iff_lem_77.1 (iff_of_finset_lem_65.1 hy i (mem_univ i)), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have : aux_sym_47 M.W q y = ∑ i, fun m => q m i • y i := by
      funext m; simp [aux_sym_9294, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => le_of_matrix_lem_77 q U i (aux_iff_lem_2056.2 ⟨y i, hy i, rfl⟩)

theorem aux_iff_lem_1206 {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (aux_sym_6674 p K).1 ↔ ∀ k, (fun _ => aux_sym_47 M.W p x k) ∈ (K k).1 := by
  simp only [AuxNs65.aux_sym_6674, iff_of_finset_lem_65, mem_univ, true_implies]
  rfl

theorem matrix_eq_lem_342 [DecidableEq μ] (K : M.Sub Unit) :
    aux_sym_6674 (1 : Matrix μ μ ℚ) (fun _ => K) = pow μ K :=
  aux_eq_lem_16641 fun x => by simp only [AuxNs5675.aux_iff_lem_1206, aux_sym_324, aux_lem_614]

theorem matrix_eq_lem_307 [DecidableEq μ] (U : μ → M.Sub Unit) : aux_sym_3327 (1 : Matrix μ μ ℚ) U = aux_sym_6674 1 U :=
  aux_eq_lem_16641 fun x => by simp [AuxNs5675.aux_iff_lem_1925, AuxNs5675.aux_iff_lem_1206, aux_sym_324]

theorem aux_eq_lem_10144 : pow μ (⊤ : M.Sub Unit) = ⊤ :=
  AuxStruct26.Sub.aux_eq_lem_10144

theorem aux_lem_22845 {U V : M.Sub Unit} (h : U ≤ V) : pow μ U ≤ pow μ V :=
  AuxNs4112.aux_lem_22845 h

theorem aux_le_lem_1026 (v : μ → ℚ) (U : M.Sub Unit) : aux_sym_139 v U ≤ pow μ U :=
  AuxNs4112.aux_le_lem_1026 v U

theorem aux_eq_lem_1683 (v : μ → ℚ) (U V : M.Sub Unit) : aux_sym_139 v (U ⊔ V) = aux_sym_139 v U ⊔ aux_sym_139 v V :=
  AuxNs4112.aux_eq_lem_1683 v U V

theorem le_of_matrix_lem_132 (q : Matrix μ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    aux_sym_3327 q U ≤ pow μ A :=
  AuxNs4112.le_of_matrix_lem_132 q h

theorem aux_sym_8394 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit)
    (U' : ι' → M.Sub Unit) :
    aux_sym_3327 (Matrix.fromCols q q') (Sum.elim U U') = aux_sym_3327 q U ⊔ aux_sym_3327 q' U' :=
  AuxNs4112.aux_sym_8394 q q' U U'

theorem eq_of_matrix_lem_311 (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit)
    (K' : κ' → M.Sub Unit) :
    aux_sym_6674 (Matrix.fromRows p p') (Sum.elim K K') = aux_sym_6674 p K ⊓ aux_sym_6674 p' K' :=
  aux_eq_lem_16641 fun x => by
    simp only [AuxNs5675.aux_iff_lem_1206, aux_sym_7577, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      AuxStruct26.Sub.aux_iff_lem_49]

theorem eq_of_matrix_lem_62 [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : aux_sym_6674 p K = ⊤ := by
  rw [AuxNs65.aux_sym_6674, Finset.univ_eq_empty, Finset.inf_empty]

theorem le_of_matrix_sum_lem (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) {U : ι → M.Sub Unit}
    {U' : ι' → M.Sub Unit} {K : M.Sub Unit}
    (h : ∀ i, ∃ (c : ι' → ℚ), (∀ m, q m i = ∑ j, q' m j * c j) ∧
      ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    aux_sym_3327 q U ≤ aux_sym_3327 q' U' ⊔ pow μ K := by
  refine le_of_matrix_lem_192 fun i x hx => ?_
  obtain ⟨c, hq, hc⟩ := h i
  obtain ⟨y, hy, rfl⟩ := aux_iff_lem_2056.1 hx
  have e : (fun m => q m i • y) = ∑ j, c j • fun m => q' m j • y := by
    funext m
    simp only [hq m, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, smul_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases h0 : c j = 0
  · simp [h0]
  refine Submodule.smul_mem _ _ ?_
  refine ((AuxStruct26.Sub.aux_lem_91 _ (hc j h0)).trans ?_) (aux_iff_lem_2056.2 ⟨y, hy, rfl⟩)
  exact (AuxStruct26.Sub.of_matrix_lem_4 _ _ _).le.trans (sup_le_sup (le_of_matrix_lem_77 q' U' j) (aux_le_lem_1026 _ K))

def left (κ : Type) [Fintype κ] (S : M.Sub ι) : M.Sub (ι × κ) :=
  univ.inf fun k : κ => S.aux_sym_254 (matrixDef_26 ℚ fun i => (i, k))
def right (ι : Type) [Fintype ι] (T : M.Sub κ) : M.Sub (ι × κ) :=
  univ.inf fun i : ι => T.aux_sym_254 (matrixDef_26 ℚ fun k => (i, k))

theorem aux_iff_lem_571 {S : M.Sub ι} {x} : x ∈ (left κ S).1 ↔ ∀ k, (fun i => x (i, k)) ∈ S.1 := by
  simp [left, iff_of_finset_lem_65, aux_eq_lem_2384]
theorem aux_iff_lem_1172 {T : M.Sub κ} {x} : x ∈ (right ι T).1 ↔ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  simp [right, iff_of_finset_lem_65, aux_eq_lem_2384]

theorem aux_eq_lem_595 (S : M.Sub ι) (T : M.Sub κ) : S.aux_decl_828 T = left κ S ⊓ right ι T :=
  aux_eq_lem_16641 fun x => by simp only [MatrixSubmoduleNs6.aux_iff_lem_1798, AuxStruct26.Sub.aux_iff_lem_49, aux_iff_lem_571, aux_iff_lem_1172]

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
  aux_eq_lem_16641 fun x => by
    simp only [aux_iff_lem_571, AuxNs5675.aux_iff_lem_1206, matrix_eq_lem_189, Prod.forall]
    exact forall_comm

theorem matrix_eq_lem_275 [DecidableEq μ] (p : Matrix κ μ' ℚ) (K : κ → M.Sub Unit) :
    right μ (aux_sym_6674 p K) = aux_sym_6674 ((1 : Matrix μ μ ℚ) ⊗ₖ p) fun k => K k.2 :=
  aux_eq_lem_16641 fun x => by simp only [aux_iff_lem_1172, AuxNs5675.aux_iff_lem_1206, matrix_eq_lem_181, Prod.forall]

theorem matrix_eq_lem_160 [DecidableEq μ'] (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    left μ' (aux_sym_3327 q U) = aux_sym_3327 (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => U i.1 := by
  refine aux_eq_lem_16641 fun x => ?_
  simp only [aux_iff_lem_571, AuxNs5675.aux_iff_lem_1925]
  constructor
  · intro h
    choose y hy hx using h
    exact ⟨fun p => y p.2 p.1, fun p => hy p.2 p.1,
      funext fun p => by rw [matrix_eq_lem_189]; exact congrFun (hx p.2) p.1⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (i, k), fun i => hy (i, k), funext fun m => matrix_eq_lem_189 q y (m, k)⟩

theorem matrix_eq_lem_58 [DecidableEq μ] (q : Matrix μ' ι ℚ) (U : ι → M.Sub Unit) :
    right μ (aux_sym_3327 q U) = aux_sym_3327 ((1 : Matrix μ μ ℚ) ⊗ₖ q) fun i => U i.2 := by
  refine aux_eq_lem_16641 fun x => ?_
  simp only [aux_iff_lem_1172, AuxNs5675.aux_iff_lem_1925]
  constructor
  · intro h
    choose y hy hx using h
    exact ⟨fun p => y p.1 p.2, fun p => hy p.1 p.2,
      funext fun p => by rw [matrix_eq_lem_181]; exact congrFun (hx p.1) p.2⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨fun k => y (i, k), fun k => hy (i, k), funext fun m => matrix_eq_lem_181 q y (i, m)⟩
end aux_lem_3530

theorem aux_eq_lem_11406 {M : aux_sym_3844.{0} ℚ} {B : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (h : AuxNs362 B ι S) : ∃ (κ : Type) (_ : Fintype κ) (U : κ → M.Sub Unit),
      (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧ ((∃ q, S = aux_sym_3327 q U) ∨ ∃ p, S = aux_sym_6674 p U) := by
  cases h with
  | sum v U hU =>
    exact ⟨_, inferInstance, U, fun k => (hU k).imp_right Or.inl,
      Or.inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | ker v U hU =>
    refine ⟨_, inferInstance, Sum.elim U fun _ => ⊥, ?_, Or.inr ⟨Matrix.fromRows 1 v, ?_⟩⟩
    · rintro (i | k)
      · exact (hU i).imp_right Or.inl
      · exact Or.inr (Or.inr rfl)
    rw [eq_of_matrix_lem_311, ← matrix_eq_lem_307, AuxNs65.aux_sym_3327, Finset.sup_univ_eq_iSup]
    congr 1
    · exact iSup_congr fun i => congrArg (aux_sym_139 · (U i)) (funext fun m => by
        simp [Matrix.one_apply, Pi.single_apply])
    · exact aux_eq_lem_16641 fun x => by
        simp [AuxNs5675.aux_iff_lem_1206, iff_of_matrix_lem, aux_sym_334, funext_iff]

end aux_sym_4249.AuxNs65.AuxNs5675
