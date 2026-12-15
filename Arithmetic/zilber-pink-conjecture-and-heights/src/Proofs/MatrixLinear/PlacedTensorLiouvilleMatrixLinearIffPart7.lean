module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinear1256Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleClosed2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem CoreArithmeticNs170.Sub.matrix_linear_iff_lem_832 {M : CoreArithmeticNs170.{u} R} {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.convexMeasureDef_624 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine Submodule.mem_inf.trans (and_congr matrix_linear_iff_lem_6 ?_)
  refine matrix_linear_iff_of_matrix_lem.trans (matrix_linear_iff_lem_6.trans ?_)
  refine forall_congr' fun i => iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_))
  refine (matrix_sum_iff_lem_12 _ x (k, i)).trans ((Fintype.sum_eq_single (i, k) fun q hq => ?_).trans ?_)
  · have coeff_ne_zero_of_val_lem : (k, i) ≠ q.swap := fun e => hq (by rw [← Prod.swap_swap q, ← e]; rfl)
    simp [coeff_ne_zero_of_val_lem]
  · simp
private theorem matrix_linear_le_lem_2188 {M : CoreArithmeticNs170.{u} R} {S : M.Sub ι} {T : M.Sub κ} {U : M.Sub Unit}
    (h : S ≤ U.pow ι) : S.convexMeasureDef_624 T ≤ U.pow (ι × κ) := fun _ hx =>
  submodule_iff_lem_6.2 fun p => submodule_iff_lem_6.1 (h ((matrix_linear_iff_lem_832.1 hx).1 p.2)) p.1

namespace CoreArithmeticNs170.Closed2
variable {M : CoreArithmeticNs170.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : CoreArithmeticNs170.Closed2 𝒲)
include c
theorem core_arithmetic_eq_of_zmod_lem (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
theorem witt_subspace_mem_of_witt_lem {U : M.Sub Unit} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [CoreArithmeticNs170.Sub.submodule_le_lem_2]
  exact Finset.inf_induction (c.core_arithmetic_eq_of_zmod_lem ι) (fun A hA B hB => c.inf A hA B hB) fun i _ => c.comap _ U
      h
end CoreArithmeticNs170.Closed2

namespace ConvexMeasureNs826
variable {M : ConvexMeasureNs826.{u} R} {𝒲 h_step_hyp_38994 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 h_step_hyp_38994) (c : CoreArithmeticNs170.Closed2 𝒲) (c' : CoreArithmeticNs170.Closed2 h_step_hyp_38994)
include h c c'
theorem matrix_linear_eq_lem_11540 {S S' : M.Sub ι} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_step_hyp_38994 Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (core_arithmetic_le_lem_3452 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _
      le_sup_right)) ?_).symm
  have m := convex_measure_eq_lem_6674 (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [inf_inf_inf_comm, inf_idem] at m
  linear_combination h.convex_measure_prop_lem_448 c c' (c.sup S hS S' hS') hU - m - h.convex_measure_prop_lem_448 c c' hS hU -
    h.convex_measure_prop_lem_448 c c' hS' hU + h.convex_measure_prop_lem_448 c c' (c.inf S hS S' hS') hU + matrixLinearDef_900 U * convex_measure_eq_lem_6674 S S'
theorem matrix_linear_eq_of_matrix_lem_908 (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_step_hyp_38994 Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (core_arithmetic_le_lem_3452 (le_inf (matrix_le_lem_6 t inf_le_left)
    ((matrix_le_lem_6 t inf_le_right).trans (sum_le_of_matrix_lem_28 t U))) ?_).symm
  have hK : S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ ∈ 𝒲 ι := c.inf _ hS _ (c.comap t ⊥ (c.bot κ))
  have e := convex_measure_eq_of_matrix_lem_64 t (S ⊓ U.pow ι)
  rw [inf_right_comm] at e
  linear_combination h.convex_measure_prop_lem_448 c c' (c.map t S hS) hU + e - h.convex_measure_prop_lem_448 c c' hS hU +
    h.convex_measure_prop_lem_448 c c' hK hU - matrixLinearDef_900 U * convex_measure_eq_of_matrix_lem_64 t S
end Indep
theorem matrix_linear_eq_of_matrix_lem_1190 (t : Matrix κ ι R) (B : M.Sub κ) : matrixLinearDef_900 (M := M) (B.tensorLiouvilleDef_10 t) =
    matrixLinearDef_900 (M := M) ((⊤ : M.Sub ι).map t ⊓ B) + (matrixLinearDef_900 (⊤ : M.Sub ι) - matrixLinearDef_900 (M := M) ((⊤ : M.Sub ι).map t))
             := by
  have e1 := convex_measure_eq_of_matrix_lem_64 t (B.tensorLiouvilleDef_10 t)
  have e2 := convex_measure_eq_of_matrix_lem_64 t (⊤ : M.Sub ι)
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, inf_eq_right.2 (matrix_le_lem_8 t bot_le)] at e1
  rw [top_inf_eq] at e2
  linarith

namespace ConvexMeasureClassesNs
variable (C : M.ConvexMeasureClassesNs)

def IsAbsExistsPred140 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.matrixLinearDef_1292.Sub ι) :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.card_le_lem_4 S}
def IsAbsExistsPred216 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.matrixLinearDef_1292.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.convexMeasureDef_832 ι S}

variable {C}
theorem matrix_linear_mem_lem_610 (c : CoreArithmeticNs170.Closed2 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) :
    C.abelianHeightsDef_4 j S ∈ 𝒲 ι :=
  c.sup _ (c.inf _ hS _ (c.witt_subspace_mem_of_witt_lem (hC _))) _ (c.witt_subspace_mem_of_witt_lem (hC _))

theorem matrix_linear_prop_lem_2222 (c : CoreArithmeticNs170.Closed2 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : CoreArithmeticNs170.Closed2 (C.IsAbsExistsPred140 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.abs_lt_lem_46 fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (matrix_linear_mem_lem_610 c hC j (hS j)) _ (matrix_linear_mem_lem_610 c hC j (hS' j)), C.matrix_linear_eq_lem_132 S
        S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (matrix_linear_mem_lem_610 c hC j (hS j)) _ (matrix_linear_mem_lem_610 c hC j (hS' j)), C.matrix_linear_eq_lem_70 S
        S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.witt_subspace_mem_of_witt_lem (hC _))), C.matrix_linear_eq_of_matrix_lem_430 t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (matrix_linear_mem_lem_610 c hC j (hS j)), C.matrix_linear_eq_of_matrix_lem_880 t S⟩
private theorem matrix_linear_eq_lem_12584 {j : Fin C.n} {Z : M.Sub ι} (h : Z ≤ C.up ι j) : C.abelianHeightsDef_4 j Z = Z ⊔ C.low ι j := by
  rw [abelianHeightsDef_4, inf_eq_left.2 h]
theorem matrix_linear_eq_lem_456 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.abelianHeightsDef_4 j S).convexMeasureDef_624 (C.abelianHeightsDef_4 j T) = (C.abelianHeightsDef_4 j S).convexMeasureDef_624 T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨hcol, artin_galois_le_lem_3434⟩ := matrix_linear_iff_lem_832.1 hx
    choose a ha b hb e using fun i => Submodule.mem_sup.1 (artin_galois_le_lem_3434 i)
    refine Submodule.mem_sup.2 ⟨fun p => a p.1 p.2,
      matrix_linear_iff_lem_832.2 ⟨fun k => ?_, fun i => (Submodule.mem_inf.1 (ha i)).1⟩, fun p => b p.1 p.2,
      submodule_iff_lem_6.2 fun p => submodule_iff_lem_6.1 (hb p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have hk : (fun i => a i k) = (fun i => x (i, k)) - fun i => b i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    exact hk ▸ sub_mem (hcol k) (C.matrix_linear_le_lem_1452 j S (submodule_iff_lem_6.2 fun i => submodule_iff_lem_6.1 (hb i) k))
  · obtain ⟨hcol, artin_galois_le_lem_3434⟩ := matrix_linear_iff_lem_832.1 hx
    have mvpoly_poly_ideal_exists_lem_42 : x ∈ (C.up (ι × κ) j).1 := matrix_linear_le_lem_2188 (C.matrix_linear_le_lem_328 j S) hx
    exact matrix_linear_iff_lem_832.2 ⟨hcol, fun i => (le_sup_left : T ⊓ C.up κ j ≤ C.abelianHeightsDef_4 j T)
      (Submodule.mem_inf.2 ⟨artin_galois_le_lem_3434 i, submodule_iff_lem_6.2 fun k => submodule_iff_lem_6.1 mvpoly_poly_ideal_exists_lem_42 (i, k)⟩)⟩
  · exact matrix_linear_iff_lem_832.2 ⟨fun k => C.matrix_linear_le_lem_1452 j S (submodule_iff_lem_6.2 fun i => submodule_iff_lem_6.1 hx (i, k)),
      fun i => C.matrix_linear_le_lem_1452 j T (submodule_iff_lem_6.2 fun k => submodule_iff_lem_6.1 hx (i, k))⟩
theorem matrix_linear_eq_lem_4090 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.abelianHeightsDef_4 j S).convexMeasureDef_624 T ⊓ C.low (ι × κ) j = (C.low ι j).convexMeasureDef_624 T := by
  refine le_antisymm (fun x hx => ?_) (le_inf (fun x hx => ?_) (matrix_linear_le_lem_2188 le_rfl))
  · obtain ⟨hx, hl⟩ := Submodule.mem_inf.1 hx
    exact matrix_linear_iff_lem_832.2 ⟨fun k => submodule_iff_lem_6.2 fun i => submodule_iff_lem_6.1 hl (i, k), (matrix_linear_iff_lem_832.1 hx).2⟩
  · obtain ⟨hcol, artin_galois_le_lem_3434⟩ := matrix_linear_iff_lem_832.1 hx
    exact matrix_linear_iff_lem_832.2 ⟨fun k => C.matrix_linear_le_lem_1452 j S (hcol k), artin_galois_le_lem_3434⟩
theorem matrix_linear_eq_lem_12390 (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.card_le_lem_4 S).convexMeasureDef_624 (C.convexMeasureDef_832 κ T) = C.card_le_lem_4 fun j => (C.abelianHeightsDef_4 j (S j)).convexMeasureDef_624 T := by
  have key : ∀ j, C.abelianHeightsDef_4 j ((C.abelianHeightsDef_4 j (S j)).convexMeasureDef_624 T) = (C.abelianHeightsDef_4 j (S j)).convexMeasureDef_624 (C.abelianHeightsDef_4 j T) := fun j
      => by
    rw [matrix_linear_eq_lem_12584 (matrix_linear_le_lem_2188 (C.matrix_linear_le_lem_328 j _)), matrix_linear_eq_lem_456]
  refine C.matrix_linear_exists_lem_588 fun x => ?_
  rw [core_arithmetic_iff_lem, matrix_linear_iff_lem_832, matrix_linear_eq_lem_12830]
  simp only [key, matrix_linear_iff_lem_832]
  refine ⟨fun ⟨hc, hr⟩ j => ⟨fun k => (C.core_arithmetic_iff_lem (x := fun i => x (i, k))).1 (hc k) j,
      fun i => (C.core_arithmetic_iff_lem (S := fun _ => T) (x := fun k => x (i, k))).1 (hr i) j⟩, fun hx => ?_⟩
  exact ⟨fun k => (C.core_arithmetic_iff_lem (x := fun i => x (i, k))).2 fun j => (hx j).1 k,
    fun i => (C.core_arithmetic_iff_lem (S := fun _ => T) (x := fun k => x (i, k))).2 fun j => (hx j).2 i⟩
variable (h : M.Indep 𝒲 h_step_hyp_38994) (c : CoreArithmeticNs170.Closed2 𝒲) (c' : CoreArithmeticNs170.Closed2 h_step_hyp_38994) (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
theorem matrix_linear_mem_lem_2344 : C.matrixLinearDef_1292.Indep (C.IsAbsExistsPred140 𝒲) (C.IsAbsExistsPred216 h_step_hyp_38994) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [matrix_linear_eq_lem_12390, matrix_linear_prop_lem_1754, matrix_linear_prop_lem_1754, C.matrix_linear_eq_lem_8872, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have m := convex_measure_eq_lem_6674 ((C.abelianHeightsDef_4 j (S j)).convexMeasureDef_624 T) (C.low (ι × κ) j)
  rw [matrix_linear_eq_lem_4090, h _ (matrix_linear_mem_lem_610 c hC j (hS j)) _ hT, h _ (c.witt_subspace_mem_of_witt_lem (hC _)) _ hT] at m
  rw [matrix_linear_eq_lem_12584 (matrix_linear_le_lem_2188 (C.matrix_linear_le_lem_328 j _)), sub_mul]
  linarith
include c'
theorem matrix_linear_eq_lem_12968 {S S' : M.Sub ι} (hS : S ∈ h_step_hyp_38994 ι) (hS' : S' ∈ h_step_hyp_38994 ι) :
    C.convexMeasureDef_832 ι (S ⊔ S') = C.convexMeasureDef_832 ι S ⊔ C.convexMeasureDef_832 ι S' := by
  rw [matrix_linear_eq_lem_12830, matrix_linear_eq_lem_12830, matrix_linear_eq_lem_12830, matrix_linear_eq_lem_70]
  refine C.matrix_linear_eq_lem_11930 fun j => ?_
  rw [C.matrix_linear_eq_lem_3848 (le_sup_of_le_left (C.matrix_linear_le_lem_1452 j S)) (sup_le (C.matrix_linear_le_lem_328 j S)
      (C.matrix_linear_le_lem_328 j S')),
    abelianHeightsDef_4, abelianHeightsDef_4, abelianHeightsDef_4, Indep.matrix_linear_eq_lem_11540 h.symm c' c hS hS' (hC _), sup_sup_sup_comm, sup_idem]
theorem matrix_linear_eq_lem_3234 {S S' : M.Sub ι} (hS : S ∈ h_step_hyp_38994 ι) (hS' : S' ∈ h_step_hyp_38994 ι) :
    C.convexMeasureDef_832 ι (S ⊓ S') = C.convexMeasureDef_832 ι S ⊓ C.convexMeasureDef_832 ι S' := by
  refine core_arithmetic_le_lem_3452 ((C.convexMeasureDef_832 ι).monotone.map_inf_le S S') ?_
  have m1 := convex_measure_eq_lem_6674 (C.convexMeasureDef_832 ι S) (C.convexMeasureDef_832 ι S')
  rw [← matrix_linear_eq_lem_12968 h c c' hC hS hS', C.matrix_linear_eq_lem_8872, C.matrix_linear_eq_lem_8872, C.matrix_linear_eq_lem_8872] at m1
  rw [C.matrix_linear_eq_lem_8872]
  linarith [convex_measure_eq_lem_6674 S S']
theorem matrix_linear_eq_of_matrix_lem_574 (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ h_step_hyp_38994 ι) :
    C.convexMeasureDef_832 κ (S.map t) = (C.convexMeasureDef_832 ι S).map t := by
  rw [matrix_linear_eq_lem_12830, matrix_linear_eq_lem_12830, matrix_linear_eq_of_matrix_lem_430]
  refine C.matrix_linear_eq_lem_11930 fun j => ?_
  rw [abelianHeightsDef_4, abelianHeightsDef_4, ← Indep.matrix_linear_eq_of_matrix_lem_908 h.symm c' c t hS (hC _), inf_assoc, inf_idem]
theorem matrix_linear_eq_of_matrix_lem_1280 (t : Matrix κ ι R) {S : M.Sub κ} (hS : S ∈ h_step_hyp_38994 κ) :
    C.convexMeasureDef_832 ι (S.tensorLiouvilleDef_10 t) = (C.convexMeasureDef_832 κ S).tensorLiouvilleDef_10 t := by
  refine core_arithmetic_le_lem_3452 (C.convex_measure_le_of_matrix_lem_4 t S) ?_
  have e2 : (⊤ : C.matrixLinearDef_1292.Sub ι).map t = C.convexMeasureDef_832 κ ((⊤ : M.Sub ι).map t) := by
    rw [matrix_linear_eq_of_matrix_lem_574 h c c' hC t (c'.core_arithmetic_eq_of_zmod_lem ι), C.matrix_linear_eq_lem_8970]
  have e1 : (⊤ : C.matrixLinearDef_1292.Sub ι).map t ⊓ C.convexMeasureDef_832 κ S = C.convexMeasureDef_832 κ ((⊤ : M.Sub ι).map t ⊓ S) := by
    rw [e2, matrix_linear_eq_lem_3234 h c c' hC (c'.map t ⊤ (c'.core_arithmetic_eq_of_zmod_lem ι)) hS]
  have a1 := matrix_linear_eq_of_matrix_lem_1190 (M := C.matrixLinearDef_1292) t (C.convexMeasureDef_832 κ S)
  rw [e1, C.matrix_linear_eq_lem_8872, e2, C.matrix_linear_eq_lem_8872, ← C.matrix_linear_eq_lem_8970, C.matrix_linear_eq_lem_8872] at a1
  rw [C.matrix_linear_eq_lem_8872]
  linarith [matrix_linear_eq_of_matrix_lem_1190 t S]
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
  have e := Indep.matrix_linear_eq_lem_11540 h c c' (c.inf _ hU _ (c.witt_subspace_mem_of_witt_lem (hC j.castSucc))) (c.witt_subspace_mem_of_witt_lem (hC
      j.succ)) hV
  rw [CoreArithmeticNs170.Sub.matrix_mem_lem_262 V] at e
  calc C.abelianHeightsDef_4 j U ⊓ C.abelianHeightsDef_4 j V ≤ C.abelianHeightsDef_4 j U ⊓ (V ⊔ C.low Unit j) :=
        inf_le_inf_left _ (sup_le_sup_right inf_le_left _)
    _ = C.abelianHeightsDef_4 j U ⊓ V ⊔ C.low Unit j := (inf_sup_assoc_of_le V (C.matrix_linear_le_lem_1452 j U)).symm
    _ = U ⊓ C.up Unit j ⊓ V ⊔ C.low Unit j ⊓ V ⊔ C.low Unit j := congrArg (· ⊔ C.low Unit j) e
    _ ≤ C.abelianHeightsDef_4 j (U ⊓ V) := sup_le (sup_le (le_sup_of_le_left (le_of_eq (inf_right_comm _ _ _)))
        (inf_le_left.trans (C.matrix_linear_le_lem_1452 j _))) (C.matrix_linear_le_lem_1452 j _)
end ConvexMeasureClassesNs
end ConvexMeasureNs826
end PlacedTensorLiouville
