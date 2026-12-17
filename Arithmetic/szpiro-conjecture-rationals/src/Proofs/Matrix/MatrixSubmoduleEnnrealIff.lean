module

public import Proofs.Matrix.MatrixSubmoduleLinearMapEq12
public import Proofs.Measure.MeasureMatrixFilterDefs7

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u
open AuxStruct26 AuxStruct26.Sub

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem AuxStruct26.Sub.aux_iff_lem_1335 {M : AuxStruct26.{u} R} {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.aux_decl_828 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr aux_sym_46 (iff_of_matrix_lem.trans ?_)
  rw [eq_of_matrix_lem_220 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact aux_sym_46

namespace AuxStruct26.aux_sym_223
variable {M : AuxStruct26.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : AuxStruct26.aux_sym_223 𝒲)
include c
theorem aux_lem_533 (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
theorem aux_lem_26 {U : M.Sub Unit} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [aux_lem_486]
  exact Finset.inf_induction (c.aux_lem_533 ι) c.inf fun _ _ => c.comap _ _ h
end AuxStruct26.aux_sym_223

namespace aux_sym_3844
variable {M : aux_sym_3844.{u} R} {𝒲 h_step_34459 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 h_step_34459) (c : AuxStruct26.aux_sym_223 𝒲) (c' : AuxStruct26.aux_sym_223 h_step_34459)
include h c c'
theorem aux_eq_lem_13622 {S S' : M.Sub ι} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_step_34459 Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (aux_eq_lem_8229 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).symm
  have h₁ := aux_eq_lem_14465 (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [← inf_inf_distrib_right, h.aux_eq_lem_4434 c c' hS hU, h.aux_eq_lem_4434 c c' hS' hU,
    h.aux_eq_lem_4434 c c' (c.inf _ hS _ hS') hU] at h₁
  rw [h.aux_eq_lem_4434 c c' (c.sup _ hS _ hS') hU, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (aux_eq_lem_14465 S S')]
  exact le_of_eq (by ring)
theorem eq_of_matrix_lem_610 (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_step_34459 Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (aux_eq_lem_8229 (le_inf (aux_lem_91 t inf_le_left) ((aux_lem_91 t inf_le_right).trans (le_of_matrix_lem_94 t U)))
    ?_).symm
  have h₁ := eq_of_matrix_lem_354 t (S ⊓ U.pow ι)
  rw [inf_right_comm, h.aux_eq_lem_4434 c c' hS hU,
    h.aux_eq_lem_4434 c c' (c.inf _ hS _ (c.comap t _ (c.bot κ))) hU, eq_of_matrix_lem_354 t S] at h₁
  rw [h.aux_eq_lem_4434 c c' (c.map t _ hS) hU]
  linarith
end Indep

theorem of_matrix_lem_324 (t : Matrix κ ι R) (B : M.Sub κ) : aux_sym_6360 (M := M) (B.aux_sym_254 t) =
    aux_sym_6360 (M := M) ((⊤ : M.Sub ι).map t ⊓ B) + (aux_sym_6360 (⊤ : M.Sub ι) - aux_sym_6360 (M := M) ((⊤ : M.Sub ι).map t)) := by
  rw [eq_of_matrix_lem_354 t (B.aux_sym_254 t), aux_eq_lem_36, inf_eq_right.2 (aux_lem_427 t bot_le), eq_of_matrix_lem_354 t ⊤, top_inf_eq]
  ring

namespace AuxNs3039
variable (C : M.AuxNs3039)

def auxDef_4916 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.aux_sym_8744.Sub ι) :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.aux_decl_89 S}
def auxDef_8098 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.aux_sym_8744.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.auxDef_13070 ι S}

variable {C}
theorem aux_mem_lem_614 (c : AuxStruct26.aux_sym_223 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) :
    C.aux_decl_164 j S ∈ 𝒲 ι := c.sup _ (c.inf _ hS _ (c.aux_lem_26 (hC _))) _ (c.aux_lem_26 (hC _))

theorem aux_lem_28929 (c : AuxStruct26.aux_sym_223 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : AuxStruct26.aux_sym_223 (C.auxDef_4916 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.aux_eq_lem_1344 fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (aux_mem_lem_614 c hC j (hS j)) _ (aux_mem_lem_614 c hC j (hS' j)), C.aux_eq_lem_147 S S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (aux_mem_lem_614 c hC j (hS j)) _ (aux_mem_lem_614 c hC j (hS' j)), C.aux_eq_lem_99 S S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.aux_lem_26 (hC _))), C.eq_of_matrix_lem_272 t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (aux_mem_lem_614 c hC j (hS j)), C.eq_of_matrix_lem_584 t S⟩

theorem aux_eq_lem_575 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.aux_decl_164 j S).aux_decl_828 (C.aux_decl_164 j T) = (C.aux_decl_164 j S).aux_decl_828 T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨h₁, h₂⟩ := aux_iff_lem_1335.1 hx
    choose y hy z hz e using fun i => aux_iff_lem_4.1 (h₂ i)
    refine aux_iff_lem_4.2 ⟨fun p => y p.1 p.2, aux_iff_lem_1335.2 ⟨fun k => ?_, fun i => (hy i).1⟩, fun p => z p.1 p.2,
      aux_lem_614.2 fun p => aux_lem_614.1 (hz p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have : (fun i => y i k) = (fun i => x (i, k)) - fun i => z i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    rw [this]
    exact Submodule.sub_mem _ (h₁ k) (C.aux_le_lem_6253 j S (aux_lem_614.2 fun i => aux_lem_614.1 (hz i) k))
  · obtain ⟨h₁, h₂⟩ := aux_iff_lem_1335.1 hx
    exact aux_iff_lem_1335.2 ⟨h₁, fun i => (le_sup_left : _ ≤ C.aux_decl_164 j T)
      ⟨h₂ i, aux_lem_614.2 fun k => aux_lem_614.1 (C.aux_le_lem_1368 j S (h₁ k)) i⟩⟩
  · exact aux_iff_lem_1335.2 ⟨fun k => C.aux_le_lem_6253 j S (aux_lem_614.2 fun i => aux_lem_614.1 hx (i, k)),
      fun i => C.aux_le_lem_6253 j T (aux_lem_614.2 fun k => aux_lem_614.1 hx (i, k))⟩

theorem aux_eq_lem_4880 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.aux_decl_164 j S).aux_decl_828 T ⊓ C.low (ι × κ) j = (C.low ι j).aux_decl_828 T := aux_eq_lem_16641 fun x => by
  simp only [aux_iff_lem_49, aux_iff_lem_1335]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun k => aux_lem_614.2 fun i => aux_lem_614.1 h₂ (i, k), h₁.2⟩, fun ⟨h₁, h₂⟩ =>
    ⟨⟨fun k => C.aux_le_lem_6253 j S (h₁ k), h₂⟩, aux_lem_614.2 fun p => aux_lem_614.1 (h₁ p.2) p.1⟩⟩

theorem aux_eq_lem_14616 (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.aux_decl_89 S).aux_decl_828 (C.auxDef_13070 κ T) = C.aux_decl_89 fun j => (C.aux_decl_164 j (S j)).aux_decl_828 T := C.aux_eq_lem_6442 fun x => by
  have e : ∀ j, C.aux_decl_164 j ((C.aux_decl_164 j (S j)).aux_decl_828 T) = (C.aux_decl_164 j (S j)).aux_decl_828 (C.aux_decl_164 j T) := fun j => by
    rw [aux_eq_lem_575, aux_decl_164, inf_eq_left.2]
    exact fun y hy => aux_lem_614.2 fun p => aux_lem_614.1 (C.aux_le_lem_1368 j _ ((aux_iff_lem_1335.1 hy).1 p.2)) p.1
  rw [aux_eq_lem_15185, aux_iff_lem_1335, aux_iff_lem_15]
  simp only [e, aux_iff_lem_1335, forall_and]
  refine and_congr ?_ ?_ <;> rw [forall_comm]
  · exact forall_congr' fun k => C.aux_iff_lem_15 (x := fun i => x (i, k))
  · exact forall_congr' fun i => C.aux_iff_lem_15 (x := fun k => x (i, k))

variable (h : M.Indep 𝒲 h_step_34459) (c : AuxStruct26.aux_sym_223 𝒲) (c' : AuxStruct26.aux_sym_223 h_step_34459) (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
theorem aux_lem_27640 : C.aux_sym_8744.Indep (C.auxDef_4916 𝒲) (C.auxDef_8098 h_step_34459) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [aux_eq_lem_14616, sum_eq_lem_644, sum_eq_lem_644, aux_eq_lem_10404, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [aux_eq_lem_9703, aux_eq_lem_4880, inf_eq_left.2, h _ (aux_mem_lem_614 c hC j (hS j)) _ hT, h _ (c.aux_lem_26 (hC _)) _ hT,
    sub_mul]
  exact fun y hy => aux_lem_614.2 fun p => aux_lem_614.1 (C.aux_le_lem_1368 j _ ((aux_iff_lem_1335.1 hy).1 p.2)) p.1

include c'
theorem aux_eq_lem_15339 {S S' : M.Sub ι} (hS : S ∈ h_step_34459 ι) (hS' : S' ∈ h_step_34459 ι) :
    C.auxDef_13070 ι (S ⊔ S') = C.auxDef_13070 ι S ⊔ C.auxDef_13070 ι S' := by
  rw [aux_eq_lem_15185, aux_eq_lem_15185, aux_eq_lem_15185, aux_eq_lem_99, ← aux_eq_lem_8813]
  congr 1
  funext j
  rw [aux_decl_164, aux_decl_164, aux_decl_164, Indep.aux_eq_lem_13622 h.symm c' c hS hS' (hC _), sup_sup_distrib_right]
theorem aux_eq_lem_3934 {S S' : M.Sub ι} (hS : S ∈ h_step_34459 ι) (hS' : S' ∈ h_step_34459 ι) :
    C.auxDef_13070 ι (S ⊓ S') = C.auxDef_13070 ι S ⊓ C.auxDef_13070 ι S' := by
  refine aux_eq_lem_8229 ((C.auxDef_13070 ι).monotone.map_inf_le S S') ?_
  have h₁ := aux_eq_lem_14465 (C.auxDef_13070 ι S) (C.auxDef_13070 ι S')
  rw [← aux_eq_lem_15339 h c c' hC hS hS', aux_eq_lem_10404, aux_eq_lem_10404, aux_eq_lem_10404, ← aux_eq_lem_14465 S S'] at h₁
  rw [aux_eq_lem_10404]
  linarith
theorem eq_of_matrix_lem_367 (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ h_step_34459 ι) :
    C.auxDef_13070 κ (S.map t) = (C.auxDef_13070 ι S).map t := by
  rw [aux_eq_lem_15185, aux_eq_lem_15185, eq_of_matrix_lem_272]
  refine C.aux_eq_lem_14095 fun j => ?_
  rw [← Indep.eq_of_matrix_lem_610 h.symm c' c t hS (hC _), aux_decl_164, aux_decl_164, inf_assoc, inf_idem]
theorem eq_of_matrix_lem_844 (t : Matrix κ ι R) {S : M.Sub κ} (hS : S ∈ h_step_34459 κ) :
    C.auxDef_13070 ι (S.aux_sym_254 t) = (C.auxDef_13070 κ S).aux_sym_254 t := by
  refine aux_eq_lem_8229 (C.auxDef_2984.le_comap t S) ?_
  rw [of_matrix_lem_324, aux_eq_lem_10404, of_matrix_lem_324, ← aux_eq_lem_10525, ← eq_of_matrix_lem_367 h c c' hC t (c'.aux_lem_533 ι),
    ← aux_eq_lem_3934 h c c' hC (c'.map t _ (c'.aux_lem_533 ι)) hS, aux_eq_lem_10404, aux_eq_lem_10404, aux_eq_lem_10404]

theorem aux_lem_24320 : AuxStruct26.aux_sym_223 (C.auxDef_8098 h_step_34459) where
  bot ι _ := ⟨⊥, c'.bot ι, C.aux_eq_lem_14544.symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.inf _ hS _ hS', (aux_eq_lem_3934 h c c' hC hS hS').symm⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.sup _ hS _ hS', (aux_eq_lem_15339 h c c' hC hS hS').symm⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.map t _ hS, (eq_of_matrix_lem_367 h c c' hC t hS).symm⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.comap t _ hS, (eq_of_matrix_lem_844 h c c' hC t hS).symm⟩

theorem aux_le_lem_5882 (j : Fin C.n) {U V : M.Sub Unit} (hU : U ∈ 𝒲 Unit) (hV : V ∈ h_step_34459 Unit) :
    C.aux_decl_164 j U ⊓ C.aux_decl_164 j V ≤ C.aux_decl_164 j (U ⊓ V) := by
  have h₁ : C.aux_decl_164 j U ⊓ C.aux_decl_164 j V ≤ C.aux_decl_164 j U ⊓ V ⊔ C.low Unit j := by
    refine (inf_le_inf_left _ (sup_le_sup_right inf_le_left _ : C.aux_decl_164 j V ≤ V ⊔ C.low Unit j)).trans ?_
    rw [inf_sup_assoc_of_le _ (C.aux_le_lem_6253 j U)]
  have h₂ := h.aux_eq_lem_13622 c c' (c.inf _ hU _ (c.aux_lem_26 (ι := Unit) (hC j.castSucc)))
    (c.aux_lem_26 (ι := Unit) (hC j.succ)) hV
  rw [aux_eq_lem_16223 V] at h₂
  refine h₁.trans (sup_le ?_ le_sup_right)
  rw [aux_decl_164, h₂]
  exact sup_le_sup (inf_right_comm _ _ _).le inf_le_left

end AuxNs3039
end aux_sym_3844
end aux_sym_4249
