module

public import Proofs.Measure.MeasureIntegralMatrix4
import Proofs.Matrix.MatrixEnnrealNnrealEq2
import Proofs.Matrix.MatrixEnnrealEqZero

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs4932
open AuxStruct26.Sub aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}
variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem aux_iff_lem_1798 {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.aux_decl_828 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr aux_sym_46 (iff_of_matrix_lem.trans (aux_sym_46.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (eq_of_matrix_lem_220 Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

theorem aux_le_lem_10294 {S S' : M.Sub ι} {T T' : M.Sub κ} (h : S ≤ S') (h' : T ≤ T') : S.aux_decl_828 T ≤ S'.aux_decl_828 T' :=
  fun _ hx => aux_iff_lem_1798.2 ⟨fun k => h ((aux_iff_lem_1798.1 hx).1 k), fun i => h' ((aux_iff_lem_1798.1 hx).2 i)⟩

theorem aux_eq_lem_15812 (S S' : M.Sub ι) (T : M.Sub κ) : (S ⊓ S').aux_decl_828 T = S.aux_decl_828 T ⊓ S'.aux_decl_828 T := aux_eq_lem_16641 fun x => by
  simp only [aux_iff_lem_1798, aux_iff_lem_49, forall_and]
  tauto

theorem aux_eq_lem_4362 (T : M.Sub κ) : (⊥ : M.Sub ι).aux_decl_828 T = ⊥ := bot_unique fun _ hx =>
  aux_sym_334.2 (funext fun p => congrFun (aux_sym_334.1 ((aux_iff_lem_1798.1 hx).1 p.2)) p.1)

theorem aux_eq_lem_5245 (S : M.Sub ι) (T : M.Sub κ) : T.aux_decl_828 S = (S.aux_decl_828 T).aux_sym_254 (aux_sym_10991 K (Equiv.prodComm ι κ)) :=
  aux_eq_lem_16641 fun x => by
    rw [aux_iff_lem_777, aux_iff_lem_1798, aux_iff_lem_1798]
    exact and_comm

theorem aux_iff_lem_411 {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.aux_decl_828 S ≤ B.aux_sym_254 (aux_sym_10991 K (Equiv.prodComm ι κ)) ↔ S.aux_decl_828 T ≤ B := by
  refine ⟨fun h x hx => ?_, fun h => (aux_eq_lem_5245 S T).trans_le (aux_lem_427 _ h)⟩
  exact aux_iff_lem_777 (x := fun p => x p.swap).1 (h (aux_iff_lem_1798.2 (aux_iff_lem_1798.1 hx).symm))

omit [Fintype ι'] [Fintype κ'] in
theorem sum_eq_of_matrix_lem_4 (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (k' : κ') :
    (fun i' => aux_sym_47 M.W (t ⊗ₖ t') x (i', k')) = aux_sym_47 M.W t (∑ k, t' k' k • fun i => x (i, k)) := by
  funext i'
  simp [aux_sym_9294, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

omit [Fintype ι'] [Fintype κ'] in
theorem sum_eq_of_matrix_lem_39 (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (i' : ι') :
    (fun k' => aux_sym_47 M.W (t ⊗ₖ t') x (i', k')) = aux_sym_47 M.W t' (∑ i, t i' i • fun k => x (i, k)) := by
  funext k'
  simp [aux_sym_9294, Fintype.sum_prod_type_right, Finset.smul_sum, smul_smul, mul_comm]

theorem le_of_matrix_lem_11 (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.aux_decl_828 T).map (t ⊗ₖ t') ≤ (S.map t).aux_decl_828 (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := aux_iff_lem_1798.1 hx
  refine aux_iff_lem_1798.2 ⟨fun k' => ?_, fun i' => ?_⟩
  · exact ⟨_, S.1.sum_mem fun k _ => S.1.smul_mem _ (col k), (sum_eq_of_matrix_lem_4 t t' x k').symm⟩
  · exact ⟨_, T.1.sum_mem fun i _ => T.1.smul_mem _ (row i), (sum_eq_of_matrix_lem_39 t t' x i').symm⟩

theorem le_of_matrix_lem_140 (S : M.Sub ι') (T : M.Sub κ') (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.aux_sym_254 t).aux_decl_828 (T.aux_sym_254 t') ≤ (S.aux_decl_828 T).aux_sym_254 (t ⊗ₖ t') :=
  iff_of_matrix_lem_7.1 ((le_of_matrix_lem_11 _ _ t t').trans (aux_le_lem_10294 (iff_of_matrix_lem_7.2 le_rfl) (iff_of_matrix_lem_7.2 le_rfl)))

theorem eq_of_matrix_lem_198 [DecidableEq κ] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) :
    S.aux_decl_828 T ⊓ aux_sym_254 (t ⊗ₖ (1 : Matrix κ κ K)) ⊥ = (S ⊓ aux_sym_254 t ⊥).aux_decl_828 T := by
  have col : ∀ (x : ι × κ → M.W) k, (fun i' => aux_sym_47 M.W (t ⊗ₖ (1 : Matrix κ κ K)) x (i', k)) =
      aux_sym_47 M.W t fun i => x (i, k) := fun x k => by
    simp [sum_eq_of_matrix_lem_4, Matrix.one_apply]
  refine aux_eq_lem_16641 fun x => ?_
  simp only [aux_iff_lem_49, aux_iff_lem_1798, iff_of_matrix_lem, aux_sym_334, forall_and, ← col, funext_iff, Prod.forall, Pi.zero_apply]
  tauto

def AuxNs6627 (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), AuxStruct26.AuxNs457 𝒰 ι S → AuxStruct26.AuxNs457 𝒰' κ T →
    aux_sym_6360 (M := M) (S.aux_decl_828 T) = aux_sym_6360 S * aux_sym_6360 T

namespace AuxNs6627
variable {𝒰 𝒰' : Set (M.Sub Unit)} (h : AuxNs6627 𝒰 𝒰')
include h

theorem symm : AuxNs6627 𝒰' 𝒰 := fun _ _ _ _ T S hT hS => by
  rw [aux_eq_lem_5245, aux_eq_lem_7229, h S T hS hT, mul_comm]

theorem matrix_eq_lem_7 [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : AuxStruct26.AuxNs457 𝒰 ι S) (hT : AuxStruct26.AuxNs457 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.aux_decl_828 T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).aux_decl_828 T := by
  refine aux_eq_lem_8229 ((le_of_matrix_lem_11 S T t 1).trans_eq (by rw [AuxStruct26.Sub.aux_lem_78])) (le_of_eq ?_)
  have aux_sym_545 := eq_of_matrix_lem_354 (t ⊗ₖ (1 : Matrix κ κ K)) (S.aux_decl_828 T)
  rw [eq_of_matrix_lem_198, h _ _ hS hT, h _ _ (hS.inf ((AuxStruct26.AuxNs457.bot _).comap t)) hT, eq_of_matrix_lem_354 t S] at aux_sym_545
  rw [h _ _ (hS.map t) hT]
  linarith

theorem matrix_eq_lem_5 [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : AuxStruct26.AuxNs457 𝒰 ι S) (hT : AuxStruct26.AuxNs457 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.aux_decl_828 T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.aux_decl_828 (T.map t) := by
  refine le_antisymm ((le_of_matrix_lem_11 S T 1 t).trans_eq (by rw [AuxStruct26.Sub.aux_lem_78])) fun y hy => ?_
  obtain ⟨x, hx, e⟩ := (h.symm.matrix_eq_lem_7 hT hS t).ge
    (aux_iff_lem_1798 (x := fun p => y p.swap).2 (aux_iff_lem_1798.1 hy).symm)
  refine ⟨fun p => x p.swap, aux_iff_lem_1798.2 (aux_iff_lem_1798.1 hx).symm, funext fun p => ?_⟩
  refine Eq.trans ?_ (congrFun e p.swap)
  exact Fintype.sum_equiv (Equiv.prodComm ι κ) _ _ fun q => congrArg (· • _) (mul_comm _ _)

theorem eq_of_matrix_lem_173 {S : M.Sub ι} {T : M.Sub κ} (hS : AuxStruct26.AuxNs457 𝒰 ι S) (hT : AuxStruct26.AuxNs457 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.aux_decl_828 T).map (t ⊗ₖ t') = (S.map t).aux_decl_828 (T.map t') := by
  classical
  rw [← h.matrix_eq_lem_5 (hS.map t) hT, ← h.matrix_eq_lem_7 hS hT, aux_eq_lem_195, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

theorem aux_eq_lem_6099 {S S' : M.Sub ι} {T : M.Sub κ} (hS : AuxStruct26.AuxNs457 𝒰 ι S) (hS' : AuxStruct26.AuxNs457 𝒰 ι S')
    (hT : AuxStruct26.AuxNs457 𝒰' κ T) : (S ⊔ S').aux_decl_828 T = S.aux_decl_828 T ⊔ S'.aux_decl_828 T := by
  refine (aux_eq_lem_8229 (sup_le (aux_le_lem_10294 le_sup_left le_rfl) (aux_le_lem_10294 le_sup_right le_rfl))
    (le_of_eq ?_)).symm
  have aux_sym_10970 := aux_eq_lem_14465 (M := M) (S.aux_decl_828 T) (S'.aux_decl_828 T)
  rw [← aux_eq_lem_15812, h _ _ hS hT, h _ _ hS' hT, h _ _ (hS.inf hS') hT] at aux_sym_10970
  rw [h _ _ (hS.sup hS') hT]
  linear_combination aux_sym_6360 T * aux_eq_lem_14465 S S' - aux_sym_10970

theorem i_sup_le_lem_21 {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, AuxStruct26.AuxNs457 𝒰 ι (S j))
    (hT : AuxStruct26.AuxNs457 𝒰' κ T) : AuxStruct26.Sub.aux_decl_828 (⨆ j, S j : M.Sub ι) T ≤ (⨆ j, (S j).aux_decl_828 T : M.Sub (ι × κ)) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => exact (aux_eq_lem_4362 T).le
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.aux_eq_lem_6099 (hS j) (AuxStruct26.AuxNs457.of_finset_lem s fun j _ => hS j) hT]
    exact sup_le_sup_left ih _

theorem i_sup_le_lem_15 {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, AuxStruct26.AuxNs457 𝒰 ι (S j)) (hT : ∀ j, AuxStruct26.AuxNs457 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).aux_decl_828 (T j') ≤ B) : AuxStruct26.Sub.aux_decl_828 (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have word : AuxStruct26.AuxNs457 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ AuxStruct26.AuxNs457.of_finset_lem _ fun j _ => hT j
  refine (h.i_sup_le_lem_21 hS word).trans (iSup_le (α := M.Sub _) fun j => ?_)
  exact aux_iff_lem_411.1 ((h.symm.i_sup_le_lem_21 hT (hS j)).trans
    (iSup_le (α := M.Sub _) fun j' => aux_iff_lem_411.2 (hB j j')))
end AuxNs6627

end AuxNs4932
end aux_sym_10033
end aux_sym_4249
