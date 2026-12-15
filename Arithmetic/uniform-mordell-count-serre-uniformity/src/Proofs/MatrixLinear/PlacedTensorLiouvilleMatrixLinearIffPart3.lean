module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinear1256
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleClosed2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem CoreArithmeticNs170.Sub.matrix_linear_iff_lem_832 {M : CoreArithmeticNs170.{u} R} {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.convexMeasureDef_624 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr matrix_linear_iff_lem_6 (matrix_linear_iff_of_matrix_lem.trans ?_)
  rw [matrix_linear_eq_of_matrix_lem_370 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact matrix_linear_iff_lem_6

namespace CoreArithmeticNs170.Closed2
variable {M : CoreArithmeticNs170.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : CoreArithmeticNs170.Closed2 𝒲)
include c
theorem core_arithmetic_eq_of_zmod_lem (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
theorem witt_subspace_mem_of_witt_lem {U : M.Sub Unit} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [submodule_le_lem_2]
  exact Finset.inf_induction (c.core_arithmetic_eq_of_zmod_lem ι) c.inf fun _ _ => c.comap _ _ h
end CoreArithmeticNs170.Closed2

namespace ConvexMeasureNs826
variable {M : ConvexMeasureNs826.{u} R} {𝒲 h_step_hyp_38994 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 h_step_hyp_38994) (c : CoreArithmeticNs170.Closed2 𝒲) (c' : CoreArithmeticNs170.Closed2 h_step_hyp_38994)
include h c c'
theorem matrix_linear_eq_lem_11540 {S S' : M.Sub ι} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_step_hyp_38994 Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (core_arithmetic_le_lem_3452 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).symm
  have h₁ := convex_measure_eq_lem_6674 (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [← inf_inf_distrib_right, h.convex_measure_prop_lem_448 c c' hS hU, h.convex_measure_prop_lem_448 c c' hS' hU,
    h.convex_measure_prop_lem_448 c c' (c.inf _ hS _ hS') hU] at h₁
  rw [h.convex_measure_prop_lem_448 c c' (c.sup _ hS _ hS') hU, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (convex_measure_eq_lem_6674 S S')]
  exact le_of_eq (by ring)
theorem matrix_linear_eq_of_matrix_lem_908 (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_step_hyp_38994 Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (core_arithmetic_le_lem_3452 (le_inf (matrix_le_lem_6 t inf_le_left) ((matrix_le_lem_6 t inf_le_right).trans (sum_le_of_matrix_lem_28 t U)))
    ?_).symm
  have h₁ := convex_measure_eq_of_matrix_lem_64 t (S ⊓ U.pow ι)
  rw [inf_right_comm, h.convex_measure_prop_lem_448 c c' hS hU,
    h.convex_measure_prop_lem_448 c c' (c.inf _ hS _ (c.comap t _ (c.bot κ))) hU, convex_measure_eq_of_matrix_lem_64 t S] at h₁
  rw [h.convex_measure_prop_lem_448 c c' (c.map t _ hS) hU]
  linarith
end Indep

theorem matrix_linear_eq_of_matrix_lem_1190 (t : Matrix κ ι R) (B : M.Sub κ) : matrixLinearDef_900 (M := M) (B.tensorLiouvilleDef_10 t) =
    matrixLinearDef_900 (M := M) ((⊤ : M.Sub ι).map t ⊓ B) + (matrixLinearDef_900 (⊤ : M.Sub ι) - matrixLinearDef_900 (M := M) ((⊤ : M.Sub ι).map t)) := by
  rw [convex_measure_eq_of_matrix_lem_64 t (B.tensorLiouvilleDef_10 t), matrix_linear_eq_lem_28, inf_eq_right.2 (matrix_le_lem_8 t bot_le), convex_measure_eq_of_matrix_lem_64 t ⊤, top_inf_eq]
  ring

namespace ConvexMeasureClassesNs
variable (C : M.ConvexMeasureClassesNs)

def IsAbsExistsPred140 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.matrixLinearDef_1292.Sub ι) :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.card_le_lem_4 S}
def IsAbsExistsPred216 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.matrixLinearDef_1292.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.convexMeasureDef_832 ι S}

variable {C}
theorem matrix_linear_mem_lem_610 (c : CoreArithmeticNs170.Closed2 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) :
    C.abelianHeightsDef_4 j S ∈ 𝒲 ι := c.sup _ (c.inf _ hS _ (c.witt_subspace_mem_of_witt_lem (hC _))) _ (c.witt_subspace_mem_of_witt_lem (hC _))

theorem matrix_linear_prop_lem_2222 (c : CoreArithmeticNs170.Closed2 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : CoreArithmeticNs170.Closed2 (C.IsAbsExistsPred140 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.abs_lt_lem_46 fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (matrix_linear_mem_lem_610 c hC j (hS j)) _ (matrix_linear_mem_lem_610 c hC j (hS' j)), C.matrix_linear_eq_lem_132 S S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (matrix_linear_mem_lem_610 c hC j (hS j)) _ (matrix_linear_mem_lem_610 c hC j (hS' j)), C.matrix_linear_eq_lem_70 S S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.witt_subspace_mem_of_witt_lem (hC _))), C.matrix_linear_eq_of_matrix_lem_430 t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (matrix_linear_mem_lem_610 c hC j (hS j)), C.matrix_linear_eq_of_matrix_lem_880 t S⟩

theorem matrix_linear_eq_lem_456 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.abelianHeightsDef_4 j S).convexMeasureDef_624 (C.abelianHeightsDef_4 j T) = (C.abelianHeightsDef_4 j S).convexMeasureDef_624 T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨h₁, h₂⟩ := matrix_linear_iff_lem_832.1 hx
    choose y hy z hz e using fun i => submodule_matrix_iff_lem.1 (h₂ i)
    refine submodule_matrix_iff_lem.2 ⟨fun p => y p.1 p.2, matrix_linear_iff_lem_832.2 ⟨fun k => ?_, fun i => (hy i).1⟩, fun p => z p.1 p.2,
      submodule_iff_lem_6.2 fun p => submodule_iff_lem_6.1 (hz p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have : (fun i => y i k) = (fun i => x (i, k)) - fun i => z i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    rw [this]
    exact Submodule.sub_mem _ (h₁ k) (C.matrix_linear_le_lem_1452 j S (submodule_iff_lem_6.2 fun i => submodule_iff_lem_6.1 (hz i) k))
  · obtain ⟨h₁, h₂⟩ := matrix_linear_iff_lem_832.1 hx
    exact matrix_linear_iff_lem_832.2 ⟨h₁, fun i => (le_sup_left : _ ≤ C.abelianHeightsDef_4 j T)
      ⟨h₂ i, submodule_iff_lem_6.2 fun k => submodule_iff_lem_6.1 (C.matrix_linear_le_lem_328 j S (h₁ k)) i⟩⟩
  · exact matrix_linear_iff_lem_832.2 ⟨fun k => C.matrix_linear_le_lem_1452 j S (submodule_iff_lem_6.2 fun i => submodule_iff_lem_6.1 hx (i, k)),
      fun i => C.matrix_linear_le_lem_1452 j T (submodule_iff_lem_6.2 fun k => submodule_iff_lem_6.1 hx (i, k))⟩

theorem matrix_linear_eq_lem_4090 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.abelianHeightsDef_4 j S).convexMeasureDef_624 T ⊓ C.low (ι × κ) j = (C.low ι j).convexMeasureDef_624 T := submodule_iff_lem_212 fun x => by
  simp only [matrix_linear_iff_lem_16, matrix_linear_iff_lem_832]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun k => submodule_iff_lem_6.2 fun i => submodule_iff_lem_6.1 h₂ (i, k), h₁.2⟩, fun ⟨h₁, h₂⟩ =>
    ⟨⟨fun k => C.matrix_linear_le_lem_1452 j S (h₁ k), h₂⟩, submodule_iff_lem_6.2 fun p => submodule_iff_lem_6.1 (h₁ p.2) p.1⟩⟩

theorem matrix_linear_eq_lem_12390 (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.card_le_lem_4 S).convexMeasureDef_624 (C.convexMeasureDef_832 κ T) = C.card_le_lem_4 fun j => (C.abelianHeightsDef_4 j (S j)).convexMeasureDef_624 T := C.matrix_linear_exists_lem_588 fun x => by
  have e : ∀ j, C.abelianHeightsDef_4 j ((C.abelianHeightsDef_4 j (S j)).convexMeasureDef_624 T) = (C.abelianHeightsDef_4 j (S j)).convexMeasureDef_624 (C.abelianHeightsDef_4 j T) := fun j => by
    rw [matrix_linear_eq_lem_456, abelianHeightsDef_4, inf_eq_left.2]
    exact fun y hy => submodule_iff_lem_6.2 fun p => submodule_iff_lem_6.1 (C.matrix_linear_le_lem_328 j _ ((matrix_linear_iff_lem_832.1 hy).1 p.2)) p.1
  rw [matrix_linear_eq_lem_12830, matrix_linear_iff_lem_832, core_arithmetic_iff_lem]
  simp only [e, matrix_linear_iff_lem_832, forall_and]
  refine and_congr ?_ ?_ <;> rw [forall_comm]
  · exact forall_congr' fun k => C.core_arithmetic_iff_lem (x := fun i => x (i, k))
  · exact forall_congr' fun i => C.core_arithmetic_iff_lem (x := fun k => x (i, k))

variable (h : M.Indep 𝒲 h_step_hyp_38994) (c : CoreArithmeticNs170.Closed2 𝒲) (c' : CoreArithmeticNs170.Closed2 h_step_hyp_38994) (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
theorem matrix_linear_mem_lem_2344 : C.matrixLinearDef_1292.Indep (C.IsAbsExistsPred140 𝒲) (C.IsAbsExistsPred216 h_step_hyp_38994) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [matrix_linear_eq_lem_12390, matrix_linear_prop_lem_1754, matrix_linear_prop_lem_1754, matrix_linear_eq_lem_8872, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [convex_measure_eq_of_measurable_lem_96, matrix_linear_eq_lem_4090, inf_eq_left.2, h _ (matrix_linear_mem_lem_610 c hC j (hS j)) _ hT, h _ (c.witt_subspace_mem_of_witt_lem (hC _)) _ hT,
    sub_mul]
  exact fun y hy => submodule_iff_lem_6.2 fun p => submodule_iff_lem_6.1 (C.matrix_linear_le_lem_328 j _ ((matrix_linear_iff_lem_832.1 hy).1 p.2)) p.1

include c'
theorem matrix_linear_eq_lem_12968 {S S' : M.Sub ι} (hS : S ∈ h_step_hyp_38994 ι) (hS' : S' ∈ h_step_hyp_38994 ι) :
    C.convexMeasureDef_832 ι (S ⊔ S') = C.convexMeasureDef_832 ι S ⊔ C.convexMeasureDef_832 ι S' := by
  rw [matrix_linear_eq_lem_12830, matrix_linear_eq_lem_12830, matrix_linear_eq_lem_12830, matrix_linear_eq_lem_70, ← matrix_linear_le_lem_1310]
  congr 1
  funext j
  rw [abelianHeightsDef_4, abelianHeightsDef_4, abelianHeightsDef_4, Indep.matrix_linear_eq_lem_11540 h.symm c' c hS hS' (hC _), sup_sup_distrib_right]
theorem matrix_linear_eq_lem_3234 {S S' : M.Sub ι} (hS : S ∈ h_step_hyp_38994 ι) (hS' : S' ∈ h_step_hyp_38994 ι) :
    C.convexMeasureDef_832 ι (S ⊓ S') = C.convexMeasureDef_832 ι S ⊓ C.convexMeasureDef_832 ι S' := by
  refine core_arithmetic_le_lem_3452 ((C.convexMeasureDef_832 ι).monotone.map_inf_le S S') ?_
  have h₁ := convex_measure_eq_lem_6674 (C.convexMeasureDef_832 ι S) (C.convexMeasureDef_832 ι S')
  rw [← matrix_linear_eq_lem_12968 h c c' hC hS hS', matrix_linear_eq_lem_8872, matrix_linear_eq_lem_8872, matrix_linear_eq_lem_8872, ← convex_measure_eq_lem_6674 S S'] at h₁
  rw [matrix_linear_eq_lem_8872]
  linarith
theorem matrix_linear_eq_of_matrix_lem_574 (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ h_step_hyp_38994 ι) :
    C.convexMeasureDef_832 κ (S.map t) = (C.convexMeasureDef_832 ι S).map t := by
  rw [matrix_linear_eq_lem_12830, matrix_linear_eq_lem_12830, matrix_linear_eq_of_matrix_lem_430]
  refine C.matrix_linear_eq_lem_11930 fun j => ?_
  rw [← Indep.matrix_linear_eq_of_matrix_lem_908 h.symm c' c t hS (hC _), abelianHeightsDef_4, abelianHeightsDef_4, inf_assoc, inf_idem]
theorem matrix_linear_eq_of_matrix_lem_1280 (t : Matrix κ ι R) {S : M.Sub κ} (hS : S ∈ h_step_hyp_38994 κ) :
    C.convexMeasureDef_832 ι (S.tensorLiouvilleDef_10 t) = (C.convexMeasureDef_832 κ S).tensorLiouvilleDef_10 t := by
  refine core_arithmetic_le_lem_3452 (C.matrixLinearDef_344.le_comap t S) ?_
  rw [matrix_linear_eq_of_matrix_lem_1190, matrix_linear_eq_lem_8872, matrix_linear_eq_of_matrix_lem_1190, ← matrix_linear_eq_lem_8970, ← matrix_linear_eq_of_matrix_lem_574 h c c' hC t (c'.core_arithmetic_eq_of_zmod_lem ι),
    ← matrix_linear_eq_lem_3234 h c c' hC (c'.map t _ (c'.core_arithmetic_eq_of_zmod_lem ι)) hS, matrix_linear_eq_lem_8872, matrix_linear_eq_lem_8872, matrix_linear_eq_lem_8872]

theorem matrix_linear_prop_lem_1836 : CoreArithmeticNs170.Closed2 (C.IsAbsExistsPred216 h_step_hyp_38994) where
  bot ι _ := ⟨⊥, c'.bot ι, C.matrix_linear_eq_lem_12320.symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.inf _ hS _ hS', (matrix_linear_eq_lem_3234 h c c' hC hS hS').symm⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.sup _ hS _ hS', (matrix_linear_eq_lem_12968 h c c' hC hS hS').symm⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.map t _ hS, (matrix_linear_eq_of_matrix_lem_574 h c c' hC t hS).symm⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.comap t _ hS, (matrix_linear_eq_of_matrix_lem_1280 h c c' hC t hS).symm⟩

theorem matrix_linear_le_lem_1380 (j : Fin C.n) {U V : M.Sub Unit} (hU : U ∈ 𝒲 Unit) (hV : V ∈ h_step_hyp_38994 Unit) :
    C.abelianHeightsDef_4 j U ⊓ C.abelianHeightsDef_4 j V ≤ C.abelianHeightsDef_4 j (U ⊓ V) := by
  have h₁ : C.abelianHeightsDef_4 j U ⊓ C.abelianHeightsDef_4 j V ≤ C.abelianHeightsDef_4 j U ⊓ V ⊔ C.low Unit j := by
    refine (inf_le_inf_left _ (sup_le_sup_right inf_le_left _ : C.abelianHeightsDef_4 j V ≤ V ⊔ C.low Unit j)).trans ?_
    rw [inf_sup_assoc_of_le _ (C.matrix_linear_le_lem_1452 j U)]
  have h₂ := h.matrix_linear_eq_lem_11540 c c' (c.inf _ hU _ (c.witt_subspace_mem_of_witt_lem (ι := Unit) (hC j.castSucc)))
    (c.witt_subspace_mem_of_witt_lem (ι := Unit) (hC j.succ)) hV
  rw [matrix_mem_lem_262 V] at h₂
  refine h₁.trans (sup_le ?_ le_sup_right)
  rw [abelianHeightsDef_4, h₂]
  exact sup_le_sup (inf_right_comm _ _ _).le inf_le_left

end ConvexMeasureClassesNs
end ConvexMeasureNs826
end PlacedTensorLiouville
