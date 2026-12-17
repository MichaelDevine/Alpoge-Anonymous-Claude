module
public import Proofs.Matrix.MatrixSubmoduleLinearMapEq21
public import Proofs.Measure.MeasureMatrixSubmoduleDefs7

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u
open AuxStruct26 AuxStruct26.Sub

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem AuxStruct26.Sub.aux_iff_lem_1335 {M : AuxStruct26.{u} R} {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.aux_decl_828 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine Submodule.mem_inf.trans (and_congr aux_sym_46 ?_)
  refine iff_of_matrix_lem.trans (aux_sym_46.trans ?_)
  refine forall_congr' fun i => iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_))
  refine (aux_sym_9294 _ x (k, i)).trans ((Fintype.sum_eq_single (i, k) fun q hq => ?_).trans ?_)
  · have aux_sym_8036 : (k, i) ≠ q.swap := fun e => hq (by rw [← Prod.swap_swap q, ← e]; rfl)
    simp [aux_sym_8036]
  · simp
private theorem aux_le_lem_9364 {M : AuxStruct26.{u} R} {S : M.Sub ι} {T : M.Sub κ} {U : M.Sub Unit}
    (h : S ≤ U.pow ι) : S.aux_decl_828 T ≤ U.pow (ι × κ) := fun _ hx =>
  aux_lem_614.2 fun p => aux_lem_614.1 (h ((aux_iff_lem_1335.1 hx).1 p.2)) p.1

namespace AuxStruct26.aux_sym_223
variable {M : AuxStruct26.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : AuxStruct26.aux_sym_223 𝒲)
include c
theorem aux_lem_533 (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
theorem aux_lem_26 {U : M.Sub Unit} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [AuxStruct26.Sub.aux_lem_486]
  exact Finset.inf_induction (c.aux_lem_533 ι) (fun A hA B hB => c.inf A hA B hB) fun i _ => c.comap _ U
      h
end AuxStruct26.aux_sym_223

namespace aux_sym_3844
variable {M : aux_sym_3844.{u} R} {𝒲 h_step_34459 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 h_step_34459) (c : AuxStruct26.aux_sym_223 𝒲) (c' : AuxStruct26.aux_sym_223 h_step_34459)
include h c c'
theorem aux_eq_lem_13622 {S S' : M.Sub ι} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_step_34459 Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (aux_eq_lem_8229 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _
      le_sup_right)) ?_).symm
  have m := aux_eq_lem_14465 (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [inf_inf_inf_comm, inf_idem] at m
  linear_combination h.aux_eq_lem_4434 c c' (c.sup S hS S' hS') hU - m - h.aux_eq_lem_4434 c c' hS hU -
    h.aux_eq_lem_4434 c c' hS' hU + h.aux_eq_lem_4434 c c' (c.inf S hS S' hS') hU + aux_sym_6360 U * aux_eq_lem_14465 S S'
theorem eq_of_matrix_lem_610 (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_step_34459 Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (aux_eq_lem_8229 (le_inf (aux_lem_91 t inf_le_left)
    ((aux_lem_91 t inf_le_right).trans (le_of_matrix_lem_94 t U))) ?_).symm
  have hK : S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ ∈ 𝒲 ι := c.inf _ hS _ (c.comap t ⊥ (c.bot κ))
  have e := eq_of_matrix_lem_354 t (S ⊓ U.pow ι)
  rw [inf_right_comm] at e
  linear_combination h.aux_eq_lem_4434 c c' (c.map t S hS) hU + e - h.aux_eq_lem_4434 c c' hS hU +
    h.aux_eq_lem_4434 c c' hK hU - aux_sym_6360 U * eq_of_matrix_lem_354 t S
end Indep
theorem of_matrix_lem_324 (t : Matrix κ ι R) (B : M.Sub κ) : aux_sym_6360 (M := M) (B.aux_sym_254 t) =
    aux_sym_6360 (M := M) ((⊤ : M.Sub ι).map t ⊓ B) + (aux_sym_6360 (⊤ : M.Sub ι) - aux_sym_6360 (M := M) ((⊤ : M.Sub ι).map t))
             := by
  have e1 := eq_of_matrix_lem_354 t (B.aux_sym_254 t)
  have e2 := eq_of_matrix_lem_354 t (⊤ : M.Sub ι)
  rw [AuxStruct26.Sub.aux_eq_lem_36, inf_eq_right.2 (aux_lem_427 t bot_le)] at e1
  rw [top_inf_eq] at e2
  linarith

namespace AuxNs3039
variable (C : M.AuxNs3039)

def auxDef_4916 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.aux_sym_8744.Sub ι) :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.aux_decl_89 S}
def auxDef_8098 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.aux_sym_8744.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.auxDef_13070 ι S}

variable {C}
theorem aux_mem_lem_614 (c : AuxStruct26.aux_sym_223 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) :
    C.aux_decl_164 j S ∈ 𝒲 ι :=
  c.sup _ (c.inf _ hS _ (c.aux_lem_26 (hC _))) _ (c.aux_lem_26 (hC _))

theorem aux_lem_28929 (c : AuxStruct26.aux_sym_223 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : AuxStruct26.aux_sym_223 (C.auxDef_4916 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.aux_eq_lem_1344 fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (aux_mem_lem_614 c hC j (hS j)) _ (aux_mem_lem_614 c hC j (hS' j)), C.aux_eq_lem_147 S
        S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (aux_mem_lem_614 c hC j (hS j)) _ (aux_mem_lem_614 c hC j (hS' j)), C.aux_eq_lem_99 S
        S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.aux_lem_26 (hC _))), C.eq_of_matrix_lem_272 t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (aux_mem_lem_614 c hC j (hS j)), C.eq_of_matrix_lem_584 t S⟩
private theorem aux_eq_lem_14853 {j : Fin C.n} {Z : M.Sub ι} (h : Z ≤ C.up ι j) : C.aux_decl_164 j Z = Z ⊔ C.low ι j := by
  rw [aux_decl_164, inf_eq_left.2 h]
theorem aux_eq_lem_575 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.aux_decl_164 j S).aux_decl_828 (C.aux_decl_164 j T) = (C.aux_decl_164 j S).aux_decl_828 T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨hcol, aux_sym_10077⟩ := aux_iff_lem_1335.1 hx
    choose a ha b hb e using fun i => Submodule.mem_sup.1 (aux_sym_10077 i)
    refine Submodule.mem_sup.2 ⟨fun p => a p.1 p.2,
      aux_iff_lem_1335.2 ⟨fun k => ?_, fun i => (Submodule.mem_inf.1 (ha i)).1⟩, fun p => b p.1 p.2,
      aux_lem_614.2 fun p => aux_lem_614.1 (hb p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have hk : (fun i => a i k) = (fun i => x (i, k)) - fun i => b i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    exact hk ▸ sub_mem (hcol k) (C.aux_le_lem_6253 j S (aux_lem_614.2 fun i => aux_lem_614.1 (hb i) k))
  · obtain ⟨hcol, aux_sym_10077⟩ := aux_iff_lem_1335.1 hx
    have aux_sym_10764 : x ∈ (C.up (ι × κ) j).1 := aux_le_lem_9364 (C.aux_le_lem_1368 j S) hx
    exact aux_iff_lem_1335.2 ⟨hcol, fun i => (le_sup_left : T ⊓ C.up κ j ≤ C.aux_decl_164 j T)
      (Submodule.mem_inf.2 ⟨aux_sym_10077 i, aux_lem_614.2 fun k => aux_lem_614.1 aux_sym_10764 (i, k)⟩)⟩
  · exact aux_iff_lem_1335.2 ⟨fun k => C.aux_le_lem_6253 j S (aux_lem_614.2 fun i => aux_lem_614.1 hx (i, k)),
      fun i => C.aux_le_lem_6253 j T (aux_lem_614.2 fun k => aux_lem_614.1 hx (i, k))⟩
theorem aux_eq_lem_4880 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.aux_decl_164 j S).aux_decl_828 T ⊓ C.low (ι × κ) j = (C.low ι j).aux_decl_828 T := by
  refine le_antisymm (fun x hx => ?_) (le_inf (fun x hx => ?_) (aux_le_lem_9364 le_rfl))
  · obtain ⟨hx, hl⟩ := Submodule.mem_inf.1 hx
    exact aux_iff_lem_1335.2 ⟨fun k => aux_lem_614.2 fun i => aux_lem_614.1 hl (i, k), (aux_iff_lem_1335.1 hx).2⟩
  · obtain ⟨hcol, aux_sym_10077⟩ := aux_iff_lem_1335.1 hx
    exact aux_iff_lem_1335.2 ⟨fun k => C.aux_le_lem_6253 j S (hcol k), aux_sym_10077⟩
theorem aux_eq_lem_14616 (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.aux_decl_89 S).aux_decl_828 (C.auxDef_13070 κ T) = C.aux_decl_89 fun j => (C.aux_decl_164 j (S j)).aux_decl_828 T := by
  have key : ∀ j, C.aux_decl_164 j ((C.aux_decl_164 j (S j)).aux_decl_828 T) = (C.aux_decl_164 j (S j)).aux_decl_828 (C.aux_decl_164 j T) := fun j
      => by
    rw [aux_eq_lem_14853 (aux_le_lem_9364 (C.aux_le_lem_1368 j _)), aux_eq_lem_575]
  refine C.aux_eq_lem_6442 fun x => ?_
  rw [aux_iff_lem_15, aux_iff_lem_1335, aux_eq_lem_15185]
  simp only [key, aux_iff_lem_1335]
  refine ⟨fun ⟨hc, hr⟩ j => ⟨fun k => (C.aux_iff_lem_15 (x := fun i => x (i, k))).1 (hc k) j,
      fun i => (C.aux_iff_lem_15 (S := fun _ => T) (x := fun k => x (i, k))).1 (hr i) j⟩, fun hx => ?_⟩
  exact ⟨fun k => (C.aux_iff_lem_15 (x := fun i => x (i, k))).2 fun j => (hx j).1 k,
    fun i => (C.aux_iff_lem_15 (S := fun _ => T) (x := fun k => x (i, k))).2 fun j => (hx j).2 i⟩
variable (h : M.Indep 𝒲 h_step_34459) (c : AuxStruct26.aux_sym_223 𝒲) (c' : AuxStruct26.aux_sym_223 h_step_34459) (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
theorem aux_lem_27640 : C.aux_sym_8744.Indep (C.auxDef_4916 𝒲) (C.auxDef_8098 h_step_34459) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [aux_eq_lem_14616, sum_eq_lem_644, sum_eq_lem_644, C.aux_eq_lem_10404, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have m := aux_eq_lem_14465 ((C.aux_decl_164 j (S j)).aux_decl_828 T) (C.low (ι × κ) j)
  rw [aux_eq_lem_4880, h _ (aux_mem_lem_614 c hC j (hS j)) _ hT, h _ (c.aux_lem_26 (hC _)) _ hT] at m
  rw [aux_eq_lem_14853 (aux_le_lem_9364 (C.aux_le_lem_1368 j _)), sub_mul]
  linarith
include c'
theorem aux_eq_lem_15339 {S S' : M.Sub ι} (hS : S ∈ h_step_34459 ι) (hS' : S' ∈ h_step_34459 ι) :
    C.auxDef_13070 ι (S ⊔ S') = C.auxDef_13070 ι S ⊔ C.auxDef_13070 ι S' := by
  rw [aux_eq_lem_15185, aux_eq_lem_15185, aux_eq_lem_15185, aux_eq_lem_99]
  refine C.aux_eq_lem_14095 fun j => ?_
  rw [C.aux_eq_lem_4612 (le_sup_of_le_left (C.aux_le_lem_6253 j S)) (sup_le (C.aux_le_lem_1368 j S)
      (C.aux_le_lem_1368 j S')),
    aux_decl_164, aux_decl_164, aux_decl_164, Indep.aux_eq_lem_13622 h.symm c' c hS hS' (hC _), sup_sup_sup_comm, sup_idem]
theorem aux_eq_lem_3934 {S S' : M.Sub ι} (hS : S ∈ h_step_34459 ι) (hS' : S' ∈ h_step_34459 ι) :
    C.auxDef_13070 ι (S ⊓ S') = C.auxDef_13070 ι S ⊓ C.auxDef_13070 ι S' := by
  refine aux_eq_lem_8229 ((C.auxDef_13070 ι).monotone.map_inf_le S S') ?_
  have m1 := aux_eq_lem_14465 (C.auxDef_13070 ι S) (C.auxDef_13070 ι S')
  rw [← aux_eq_lem_15339 h c c' hC hS hS', C.aux_eq_lem_10404, C.aux_eq_lem_10404, C.aux_eq_lem_10404] at m1
  rw [C.aux_eq_lem_10404]
  linarith [aux_eq_lem_14465 S S']
theorem eq_of_matrix_lem_367 (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ h_step_34459 ι) :
    C.auxDef_13070 κ (S.map t) = (C.auxDef_13070 ι S).map t := by
  rw [aux_eq_lem_15185, aux_eq_lem_15185, eq_of_matrix_lem_272]
  refine C.aux_eq_lem_14095 fun j => ?_
  rw [aux_decl_164, aux_decl_164, ← Indep.eq_of_matrix_lem_610 h.symm c' c t hS (hC _), inf_assoc, inf_idem]
theorem eq_of_matrix_lem_844 (t : Matrix κ ι R) {S : M.Sub κ} (hS : S ∈ h_step_34459 κ) :
    C.auxDef_13070 ι (S.aux_sym_254 t) = (C.auxDef_13070 κ S).aux_sym_254 t := by
  refine aux_eq_lem_8229 (C.le_of_matrix_lem_34 t S) ?_
  have e2 : (⊤ : C.aux_sym_8744.Sub ι).map t = C.auxDef_13070 κ ((⊤ : M.Sub ι).map t) := by
    rw [eq_of_matrix_lem_367 h c c' hC t (c'.aux_lem_533 ι), C.aux_eq_lem_10525]
  have e1 : (⊤ : C.aux_sym_8744.Sub ι).map t ⊓ C.auxDef_13070 κ S = C.auxDef_13070 κ ((⊤ : M.Sub ι).map t ⊓ S) := by
    rw [e2, aux_eq_lem_3934 h c c' hC (c'.map t ⊤ (c'.aux_lem_533 ι)) hS]
  have a1 := of_matrix_lem_324 (M := C.aux_sym_8744) t (C.auxDef_13070 κ S)
  rw [e1, C.aux_eq_lem_10404, e2, C.aux_eq_lem_10404, ← C.aux_eq_lem_10525, C.aux_eq_lem_10404] at a1
  rw [C.aux_eq_lem_10404]
  linarith [of_matrix_lem_324 t S]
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
  have e := Indep.aux_eq_lem_13622 h c c' (c.inf _ hU _ (c.aux_lem_26 (hC j.castSucc))) (c.aux_lem_26 (hC
      j.succ)) hV
  rw [AuxStruct26.Sub.aux_eq_lem_16223 V] at e
  calc C.aux_decl_164 j U ⊓ C.aux_decl_164 j V ≤ C.aux_decl_164 j U ⊓ (V ⊔ C.low Unit j) :=
        inf_le_inf_left _ (sup_le_sup_right inf_le_left _)
    _ = C.aux_decl_164 j U ⊓ V ⊔ C.low Unit j := (inf_sup_assoc_of_le V (C.aux_le_lem_6253 j U)).symm
    _ = U ⊓ C.up Unit j ⊓ V ⊔ C.low Unit j ⊓ V ⊔ C.low Unit j := congrArg (· ⊔ C.low Unit j) e
    _ ≤ C.aux_decl_164 j (U ⊓ V) := sup_le (sup_le (le_sup_of_le_left (le_of_eq (inf_right_comm _ _ _)))
        (inf_le_left.trans (C.aux_le_lem_6253 j _))) (C.aux_le_lem_6253 j _)
end AuxNs3039
end aux_sym_3844
end aux_sym_4249
