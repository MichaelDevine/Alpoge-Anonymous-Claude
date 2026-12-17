module

public import Proofs.Measure.MeasureMatrixFinrankDefs

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6414
open aux_sym_3844 AuxStruct26

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {κ : Type} [Fintype κ]

structure AuxNs1544 (A : M.Sub κ) (c : ℝ) where
  N : aux_sym_3844.{0} K
  rep : N.toAuxStruct26.W →ₗ[K] (κ → M.toAuxStruct26.W)
  inj : Function.Injective rep
  rep_mem : ∀ y, rep y ∈ A.1
  lift : M.Sub Unit → N.Sub Unit
  mem_lift : ∀ S y, y ∈ (lift S).1 ↔ ∀ k, (fun _ : Unit => rep (y ()) k) ∈ S.1
  aux_sym_7344 : ∀ S, aux_sym_6360 (lift S) = c * aux_sym_6360 (S.pow κ ⊓ A)
  op : ∀ t : Matrix κ κ M.toAuxStruct26.subalgebraDef_25, A.matrixDef_198 t ≤ A → ∃ g : N.toAuxStruct26.subalgebraDef_25, ∀ y, rep (g.1 y) = matrixLinearMapSumDef_5 t (rep y)

section Construction
variable (A : M.Sub κ)

abbrev aux_sym_7449 : aux_sym_3844.{0} K := M.toAuxStruct328.aux_sym_273 A ⊥ bot_le (aux_ne_lem_71 _ _)

def aux_sym_8055 : (aux_sym_7449 A).toAuxStruct26.W →ₗ[K] (κ → M.toAuxStruct26.W) :=
  ((⊥ : M.Sub κ).1.comap A.1.subtype).liftQ A.1.subtype fun _ hx => hx

theorem aux_eq_lem_3309 (y : (aux_sym_7449 A).toAuxStruct26.W) : ∃ x : A.1, Submodule.Quotient.mk x = y :=
  Submodule.Quotient.mk_surjective _ y

theorem aux_injective_lem_205 : Function.Injective (aux_sym_8055 A) := fun y y' e => by
  obtain ⟨x, rfl⟩ := aux_eq_lem_3309 A y
  obtain ⟨x', rfl⟩ := aux_eq_lem_3309 A y'
  exact congrArg _ (Subtype.ext e)

def aux_sym_3519 (S : M.Sub Unit) : (aux_sym_7449 A).Sub Unit := AuxStruct328.aux_sym_81 bot_le (aux_ne_lem_71 _ _) ((S.pow κ).aux_sym_6674 Unit)

theorem aux_eq_lem_12515 (S : M.Sub Unit) : AuxStruct328.lift (aux_sym_3519 A S) = (S.pow κ ⊓ A).aux_sym_6674 Unit := by
  have bot : (⊥ : M.Sub κ).aux_sym_6674 Unit ≤ (S.pow κ).aux_sym_6674 Unit ⊓ A.aux_sym_6674 Unit := fun x hx =>
    ⟨Sub.aux_iff_lem_1206.2 fun i => (bot_le : ⊥ ≤ S.pow κ) (Sub.aux_iff_lem_1206.1 hx i),
      Sub.aux_iff_lem_1206.2 fun i => (bot_le : ⊥ ≤ A) (Sub.aux_iff_lem_1206.1 hx i)⟩
  rw [aux_sym_3519, AuxStruct328.aux_eq_lem_4415, sup_eq_left.2 bot]
  exact Sub.ext fun x => by simp only [Sub.aux_eq_lem_33, Submodule.mem_inf, Sub.aux_iff_lem_1206, forall_and]

theorem aux_iff_lem_848 (S : M.Sub Unit) (y : Unit → (aux_sym_7449 A).toAuxStruct26.W) :
    y ∈ (aux_sym_3519 A S).1 ↔ ∀ k, (fun _ : Unit => aux_sym_8055 A (y ()) k) ∈ S.1 := by
  obtain ⟨x, hx⟩ := aux_eq_lem_3309 A (y ())
  obtain rfl : (fun _ => Submodule.Quotient.mk x) = y := funext fun _ => hx
  have above : (fun _ => Submodule.Quotient.mk x) ∈ (aux_sym_3519 A S).1 ↔
      (fun q : Unit × κ => x.1 q.2) ∈ (AuxStruct328.lift (aux_sym_3519 A S)).1 := ⟨fun h => ⟨fun _ => x.2, h⟩, fun h => h.2⟩
  refine above.trans ?_
  rw [aux_eq_lem_12515, Sub.aux_iff_lem_1206]
  exact ⟨fun h => Sub.aux_lem_614.1 (h ()).1, fun h _ => ⟨Sub.aux_lem_614.2 h, x.2⟩⟩

theorem aux_eq_lem_8217 (S : M.Sub Unit) : aux_sym_6360 (aux_sym_3519 A S) = aux_sym_6360 (S.pow κ ⊓ A) := by
  rw [AuxStruct328.aux_eq_lem_4686, aux_eq_lem_12515, M.card_eq_lem_75, aux_sym_6360]
  simp

theorem eq_of_matrix_lem_792 (t : Matrix κ κ M.toAuxStruct26.subalgebraDef_25) (ht : A.matrixDef_198 t ≤ A) :
    ∃ g : (aux_sym_7449 A).toAuxStruct26.subalgebraDef_25, ∀ y, aux_sym_8055 A (g.1 y) = matrixLinearMapSumDef_5 t (aux_sym_8055 A y) := by
  have bot : (⊥ : M.Sub κ).matrixDef_198 t ≤ ⊥ := (Submodule.map_bot (matrixLinearMapSumDef_5 t)).le
  obtain ⟨g, hg⟩ := submodule_eq_of_matrix_lem bot_le t ht bot
  refine ⟨g, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := aux_eq_lem_3309 A y
  exact congrArg (aux_sym_8055 A) (hg x)

theorem aux_lem_31265 (c : ℝ≥0) (hc : c ≠ 0) : Nonempty (AuxNs1544 A c) :=
  ⟨{ N := (aux_sym_7449 A).aux_decl_337 c hc
     rep := aux_sym_8055 A
     inj := aux_injective_lem_205 A
     rep_mem y := by
       obtain ⟨x, rfl⟩ := aux_eq_lem_3309 A y
       exact x.2
     lift := aux_sym_3519 A
     mem_lift := aux_iff_lem_848 A
     aux_sym_7344 S := (eq_of_nnreal_lem_407 _ c hc _).trans (congrArg _ (aux_eq_lem_8217 A S))
     op := eq_of_matrix_lem_792 A }⟩
end Construction

namespace AuxNs1544
variable {A : M.Sub κ} {c : ℝ} (Z : AuxNs1544 A c)

theorem aux_lem_275 (S S' : M.Sub Unit) : Z.lift (S ⊓ S') = Z.lift S ⊓ Z.lift S' :=
  Sub.ext fun y => by simp only [Sub.aux_eq_lem_33, Submodule.mem_inf, Z.mem_lift, forall_and]

theorem aux_lem_232 : Z.lift ⊤ = ⊤ := top_unique fun y _ => (Z.mem_lift ⊤ y).2 fun _ => trivial

theorem aux_eq_lem_11411 {g g' : Z.N.toAuxStruct26.subalgebraDef_25} (h : ∀ y, Z.rep (g.1 y) = Z.rep (g'.1 y)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => Z.inj (h y))

theorem card_le_lem_236 (hc : 0 ≤ c) (S : M.Sub Unit) : aux_sym_6360 (Z.lift S) ≤ c * (Fintype.card κ * aux_sym_6360 S) := by
  rw [Z.aux_sym_7344, ← aux_lem_27474]
  exact mul_le_mul_of_nonneg_left (aux_sym_4351.monotone inf_le_left) hc

theorem aux_le_lem_4809 (hc : 0 ≤ c) {ι : Type} [Fintype ι] {f : ι → κ} (hf : Function.Injective f)
    (hA : ∀ x, (∀ k, k ∉ Set.range f → x k = 0) → x ∈ A.1) (S : M.Sub Unit) :
    c * (Fintype.card ι * aux_sym_6360 S) ≤ aux_sym_6360 (Z.lift S) := by
  have aux_sym_1139 : S.pow ι ≤ (S.pow κ ⊓ A).map (aux_sym_10991 K f) := fun x hx => by
    refine Sub.aux_iff_lem_1537.2 ⟨Function.extend f x 0, ⟨Sub.aux_lem_614.2 fun k => ?_, hA _ fun k hk => ?_⟩,
      Function.extend_comp hf x 0⟩
    · by_cases hk : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hk
        rw [hf.extend_apply]
        exact Sub.aux_lem_614.1 hx i
      · rw [Function.extend_apply' _ _ _ hk]
        exact S.1.zero_mem
    · exact Function.extend_apply' _ _ _ hk
  rw [Z.aux_sym_7344, ← aux_lem_27474]
  exact mul_le_mul_of_nonneg_left ((aux_sym_4351.monotone aux_sym_1139).trans (le_of_matrix_lem_64 _ _)) hc
end AuxNs1544

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6414
