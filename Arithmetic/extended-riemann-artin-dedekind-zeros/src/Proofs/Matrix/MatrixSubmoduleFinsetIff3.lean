module
public import Proofs.Measure.MeasureIntegralMatrix4
import Proofs.Matrix.MatrixSubmoduleEnnrealEq9
import Proofs.Matrix.MatrixEnnrealEqZero2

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
  rw [AuxStruct26.Sub.aux_decl_828, aux_eq_lem_33, Submodule.mem_inf, aux_sym_46]
  refine and_congr Iff.rfl (iff_of_matrix_lem.trans (aux_sym_46.trans (forall_congr' fun i => ?_)))
  refine iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_))
  show ∑ q : ι × κ, _ • x q = x (i, k)
  rw [Finset.sum_eq_single (i, k) (fun q _ hq => by aesop (add simp Prod.ext_iff)) (by simp)]
  simp

theorem aux_le_lem_10294 {S S' : M.Sub ι} {T T' : M.Sub κ} (h : S ≤ S') (h' : T ≤ T') : S.aux_decl_828 T ≤ S'.aux_decl_828 T' :=
  fun _ hx => aux_iff_lem_1798.2 ⟨fun k => h ((aux_iff_lem_1798.1 hx).1 k), fun i => h' ((aux_iff_lem_1798.1 hx).2 i)⟩

theorem aux_eq_lem_15812 (S S' : M.Sub ι) (T : M.Sub κ) : (S ⊓ S').aux_decl_828 T = S.aux_decl_828 T ⊓ S'.aux_decl_828 T := by
  ext x
  simp [aux_iff_lem_1798, forall_and]
  tauto

theorem aux_eq_lem_4362 (T : M.Sub κ) : (⊥ : M.Sub ι).aux_decl_828 T = ⊥ :=
  bot_unique fun _ hx => (Submodule.mem_bot K).2 <| funext fun p =>
    congrFun ((Submodule.mem_bot K).1 ((aux_iff_lem_1798.1 hx).1 p.2)) p.1

theorem aux_eq_lem_5245 (S : M.Sub ι) (T : M.Sub κ) : T.aux_decl_828 S = (S.aux_decl_828 T).aux_sym_254 (aux_sym_10991 K (Equiv.prodComm ι κ)) := by
  ext x
  rw [aux_iff_lem_777, aux_iff_lem_1798, aux_iff_lem_1798]
  exact And.comm

theorem aux_iff_lem_411 {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.aux_decl_828 S ≤ B.aux_sym_254 (aux_sym_10991 K (Equiv.prodComm ι κ)) ↔ S.aux_decl_828 T ≤ B := by
  refine ⟨fun h x hx => ?_, fun h => (aux_eq_lem_5245 S T).trans_le (aux_lem_427 _ h)⟩
  have := aux_iff_lem_777.1 (h (show x ∘ Prod.swap ∈ (T.aux_decl_828 S).1 from aux_iff_lem_1798.2 (aux_iff_lem_1798.1 hx).symm))
  exact this

omit [Fintype ι'] [Fintype κ'] in
theorem sum_eq_of_matrix_lem_4 (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (k' : κ') :
    (fun i' => aux_sym_47 M.W (t ⊗ₖ t') x (i', k')) = aux_sym_47 M.W t (∑ k, t' k' k • fun i => x (i, k)) := by
  funext i'
  simp [aux_sym_9294, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

omit [Fintype ι'] [Fintype κ'] in
theorem sum_eq_of_matrix_lem_39 (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (i' : ι') :
    (fun k' => aux_sym_47 M.W (t ⊗ₖ t') x (i', k')) = aux_sym_47 M.W t' (∑ i, t i' i • fun k => x (i, k)) := by
  funext k'
  simp [aux_sym_9294, Fintype.sum_prod_type, Finset.smul_sum, mul_smul, smul_comm (t _ _)]
  exact Finset.sum_comm

theorem le_of_matrix_lem_11 (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.aux_decl_828 T).map (t ⊗ₖ t') ≤ (S.map t).aux_decl_828 (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hc, hr⟩ := aux_iff_lem_1798.1 hx
  refine aux_iff_lem_1798.2 ⟨fun k' => ?_, fun i' => ?_⟩
  · rw [sum_eq_of_matrix_lem_4]
    exact aux_sym_206.2 ⟨_, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hc k), rfl⟩
  · rw [sum_eq_of_matrix_lem_39]
    exact aux_sym_206.2 ⟨_, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hr i), rfl⟩

theorem le_of_matrix_lem_140 (S : M.Sub ι') (T : M.Sub κ') (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.aux_sym_254 t).aux_decl_828 (T.aux_sym_254 t') ≤ (S.aux_decl_828 T).aux_sym_254 (t ⊗ₖ t') :=
  iff_of_matrix_lem_7.1 <| (le_of_matrix_lem_11 _ _ t t').trans <|
    aux_le_lem_10294 ((of_matrix_lem t).l_u_le S) ((of_matrix_lem t').l_u_le T)

theorem eq_of_matrix_lem_198 [DecidableEq κ] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) :
    S.aux_decl_828 T ⊓ aux_sym_254 (t ⊗ₖ (1 : Matrix κ κ K)) ⊥ = (S ⊓ aux_sym_254 t ⊥).aux_decl_828 T := by
  ext x
  have hcol : ∀ k, aux_sym_47 M.W t (fun i => x (i, k)) = fun i' => aux_sym_47 M.W (t ⊗ₖ (1 : Matrix κ κ K)) x (i', k) :=
    fun k => by simp [sum_eq_of_matrix_lem_4, Matrix.one_apply]
  simp only [aux_eq_lem_33, Submodule.mem_inf, aux_iff_lem_1798, iff_of_matrix_lem, aux_eq_lem_65, Submodule.mem_bot, hcol,
    funext_iff, Prod.forall, Pi.zero_apply, forall_and]
  tauto

private theorem matrix_eq_lem_218 [DecidableEq ι] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix κ' κ K) :
    S.aux_decl_828 T ⊓ aux_sym_254 ((1 : Matrix ι ι K) ⊗ₖ t) ⊥ = S.aux_decl_828 (T ⊓ aux_sym_254 t ⊥) := by
  ext x
  have aux_sym_10077 : ∀ i, aux_sym_47 M.W t (fun k => x (i, k)) = fun k' => aux_sym_47 M.W ((1 : Matrix ι ι K) ⊗ₖ t) x (i, k') :=
    fun i => by simp [sum_eq_of_matrix_lem_39, Matrix.one_apply]
  simp only [aux_eq_lem_33, Submodule.mem_inf, aux_iff_lem_1798, iff_of_matrix_lem, aux_eq_lem_65, Submodule.mem_bot, aux_sym_10077,
    funext_iff, Prod.forall, Pi.zero_apply, forall_and]
  tauto

def AuxNs6627 (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), AuxStruct26.AuxNs457 𝒰 ι S → AuxStruct26.AuxNs457 𝒰' κ T →
    aux_sym_6360 (M := M) (S.aux_decl_828 T) = aux_sym_6360 S * aux_sym_6360 T

namespace AuxNs6627
variable {𝒰 𝒰' : Set (M.Sub Unit)} (h : AuxNs6627 𝒰 𝒰')
include h

theorem symm : AuxNs6627 𝒰' 𝒰 := fun _ _ _ _ S T hS hT => by
  rw [aux_eq_lem_5245 T S, aux_eq_lem_7229, h T S hT hS, mul_comm]

theorem matrix_eq_lem_7 [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : AuxStruct26.AuxNs457 𝒰 ι S) (hT : AuxStruct26.AuxNs457 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.aux_decl_828 T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).aux_decl_828 T := by
  refine aux_eq_lem_8229 ((le_of_matrix_lem_11 S T t 1).trans_eq (by simp)) ?_
  have e₁ := eq_of_matrix_lem_354 (t ⊗ₖ (1 : Matrix κ κ K)) (S.aux_decl_828 T)
  rw [eq_of_matrix_lem_198, h S T hS hT, h _ T (hS.inf ((AuxStruct26.AuxNs457.bot ι').comap t)) hT] at e₁
  rw [h _ T (hS.map t) hT]
  linear_combination e₁ - aux_sym_6360 T * eq_of_matrix_lem_354 t S

theorem matrix_eq_lem_5 [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : AuxStruct26.AuxNs457 𝒰 ι S) (hT : AuxStruct26.AuxNs457 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.aux_decl_828 T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.aux_decl_828 (T.map t) := by
  refine aux_eq_lem_8229 ((le_of_matrix_lem_11 S T 1 t).trans_eq (by simp)) ?_
  have e₁ := eq_of_matrix_lem_354 ((1 : Matrix ι ι K) ⊗ₖ t) (S.aux_decl_828 T)
  rw [matrix_eq_lem_218, h S T hS hT, h S _ hS (hT.inf ((AuxStruct26.AuxNs457.bot κ').comap t))] at e₁
  rw [h S _ hS (hT.map t)]
  linear_combination e₁ - aux_sym_6360 S * eq_of_matrix_lem_354 t T

theorem eq_of_matrix_lem_173 {S : M.Sub ι} {T : M.Sub κ} (hS : AuxStruct26.AuxNs457 𝒰 ι S) (hT : AuxStruct26.AuxNs457 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.aux_decl_828 T).map (t ⊗ₖ t') = (S.map t).aux_decl_828 (T.map t') := by
  classical
  rw [← Matrix.mul_one t, ← Matrix.one_mul t', Matrix.mul_kronecker_mul, ← aux_eq_lem_195,
    h.matrix_eq_lem_5 hS hT, h.matrix_eq_lem_7 hS (hT.map t'), Matrix.mul_one, Matrix.one_mul]

theorem aux_eq_lem_6099 {S S' : M.Sub ι} {T : M.Sub κ} (hS : AuxStruct26.AuxNs457 𝒰 ι S) (hS' : AuxStruct26.AuxNs457 𝒰 ι S')
    (hT : AuxStruct26.AuxNs457 𝒰' κ T) : (S ⊔ S').aux_decl_828 T = S.aux_decl_828 T ⊔ S'.aux_decl_828 T := by
  refine (aux_eq_lem_8229 (sup_le (aux_le_lem_10294 le_sup_left le_rfl) (aux_le_lem_10294 le_sup_right le_rfl)) ?_).symm
  have e₁ := aux_eq_lem_14465 (S.aux_decl_828 T) (S'.aux_decl_828 T)
  rw [← aux_eq_lem_15812, h S T hS hT, h S' T hS' hT, h _ T (hS.inf hS') hT] at e₁
  rw [h _ T (hS.sup hS') hT]
  linear_combination aux_sym_6360 T * aux_eq_lem_14465 S S' - e₁

theorem i_sup_le_lem_21 {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, AuxStruct26.AuxNs457 𝒰 ι (S j))
    (hT : AuxStruct26.AuxNs457 𝒰' κ T) : AuxStruct26.Sub.aux_decl_828 (⨆ j, S j : M.Sub ι) T ≤ (⨆ j, (S j).aux_decl_828 T : M.Sub (ι × κ)) := by
  classical
  suffices ∀ s : Finset J, (s.sup S).aux_decl_828 T ≤ s.sup fun j => (S j).aux_decl_828 T by
    simpa only [Finset.sup_univ_eq_iSup] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_lem_4362]
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.aux_eq_lem_6099 (hS j) (.of_finset_lem s fun j _ => hS j) hT]
    exact sup_le_sup_left ih _

theorem i_sup_le_lem_15 {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, AuxStruct26.AuxNs457 𝒰 ι (S j)) (hT : ∀ j, AuxStruct26.AuxNs457 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).aux_decl_828 (T j') ≤ B) : AuxStruct26.Sub.aux_decl_828 (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have hT' : AuxStruct26.AuxNs457 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ .of_finset_lem _ fun j _ => hT j
  refine (h.i_sup_le_lem_21 hS hT').trans (iSup_le fun j => aux_iff_lem_411.1 ?_)
  exact (h.symm.i_sup_le_lem_21 hT (hS j)).trans (iSup_le fun j' => aux_iff_lem_411.2 (hB j j'))
end AuxNs6627

end AuxNs4932
end aux_sym_10033
end aux_sym_4249
