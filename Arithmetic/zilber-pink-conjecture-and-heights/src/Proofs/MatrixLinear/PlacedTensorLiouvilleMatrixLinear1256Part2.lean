module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart5
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_prop_lem_1256 {J : Type} [Fintype J] (X : J → M.Sub ι) :
    matrixLinearDef_900 (M := M) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 X) = ∑ j, matrixLinearDef_900 (X j) := card_sum_eq_lem_26 X

theorem matrix_linear_eq_lem_10136 (e : κ ≃ ι) (X : M.Sub κ) : matrixLinearDef_900 (M := M) (X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e)) = matrixLinearDef_900 X := by
  have hm : (X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e)).map (IsCoreArithmeticExistsPred526 R e) = X := CoreArithmeticNs170.Sub.ext fun y => by
    rw [matrix_linear_iff_lem_948]
    have he : (y ∘ e.symm) ∘ e = y := funext fun k => congrArg y (e.symm_apply_apply k)
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ matrix_linear_iff_lem_450.1 hx, fun hy => ⟨_, matrix_linear_iff_lem_450.2
        (by rw [he]; exact hy), he⟩⟩
  have hk : (⊥ : M.Sub κ).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e) = ⊥ := CoreArithmeticNs170.Sub.ext fun x => by
    rw [matrix_linear_iff_lem_450, matrix_eq_lem_10, matrix_eq_lem_10, Submodule.mem_bot, Submodule.mem_bot]
    exact ⟨fun h => funext fun i => by simpa using congrFun h (e.symm i), fun h => by subst h; rfl⟩
  rw [convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 R e) (X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e)), hm, hk, inf_bot_eq, convex_measure_eq_zero_lem_754, add_zero]

namespace ConvexMeasureClassesNs
variable (C : M.ConvexMeasureClassesNs)

abbrev up (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := CoreArithmeticNs170.Sub.pow ι (C.c j.castSucc)
abbrev low (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := CoreArithmeticNs170.Sub.pow ι (C.c j.succ)
theorem matrix_linear_le_lem_908 (j : Fin C.n) : C.low ι j ≤ C.up ι j := matrix_linear_le_lem_1692 (C.anti j.castSucc_le_succ)

def abelianHeightsDef_4 (j : Fin C.n) (S : M.Sub ι) : M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
theorem matrix_linear_le_lem_1452 (j : Fin C.n) (S : M.Sub ι) : C.low ι j ≤ C.abelianHeightsDef_4 j S := le_sup_right
theorem matrix_linear_le_lem_328 (j : Fin C.n) (S : M.Sub ι) : C.abelianHeightsDef_4 j S ≤ C.up ι j := sup_le inf_le_right (C.matrix_linear_le_lem_908 j)
theorem convex_measure_le_of_measurable_lem_48 (j : Fin C.n) {S S' : M.Sub ι} (h : S ≤ S') : C.abelianHeightsDef_4 j S ≤ C.abelianHeightsDef_4 j S' := sup_le_sup_right (inf_le_inf_right _ h) _
theorem matrix_linear_eq_lem_3848 {j : Fin C.n} {S : M.Sub ι} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) : C.abelianHeightsDef_4 j S = S := by rw [abelianHeightsDef_4, inf_eq_left.2 h', sup_eq_left.2 h]
theorem matrix_linear_le_lem_278 (j : Fin C.n) (S : M.Sub ι) : C.abelianHeightsDef_4 j (C.abelianHeightsDef_4 j S) = C.abelianHeightsDef_4 j S := C.matrix_linear_eq_lem_3848 (C.matrix_linear_le_lem_1452 j S) (C.matrix_linear_le_lem_328 j S)
theorem matrix_linear_le_lem_2346 {j : Fin C.n} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.abelianHeightsDef_4 j S = C.up ι j := by rw [abelianHeightsDef_4, inf_eq_right.2 h, sup_eq_left.2 (C.matrix_linear_le_lem_908 j)]
theorem matrix_linear_eq_lem_4812 {j : Fin C.n} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.abelianHeightsDef_4 j S = C.low ι j := by rw [abelianHeightsDef_4, sup_eq_right.2 (inf_le_left.trans h)]
theorem convex_measure_eq_of_measurable_lem_96 (j : Fin C.n) (S : M.Sub ι) :
    matrixLinearDef_900 (C.abelianHeightsDef_4 j S) - matrixLinearDef_900 (C.low ι j) = matrixLinearDef_900 (S ⊓ C.up ι j) - matrixLinearDef_900 (S ⊓ C.low ι j) := by
  have := convex_measure_eq_lem_6674 (S ⊓ C.up ι j) (C.low ι j)
  rw [inf_assoc, inf_eq_right.2 (C.matrix_linear_le_lem_908 j)] at this
  rw [abelianHeightsDef_4]; linarith

abbrev witt_subspace_eq_lem_40 : Type u := (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : Fin C.n => C.c j.castSucc).1
def IsSubmoduleIffPred (ι : Type) : (ι → C.witt_subspace_eq_lem_40) →ₗ[R] (ι → C.matrixLinearDef_1292.W) :=
  LinearMap.compLeft ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : Fin C.n => C.c j.succ).1.comap (Submodule.subtype _)).mkQ ι
def core_arithmetic_eq_lem_17920 (ι : Type) (j : Fin C.n) : (ι → C.witt_subspace_eq_lem_40) →ₗ[R] (ι → M.W) where
  toFun x i := (x i).1 ((), j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem surj_eq_lem_48 : Function.Surjective (C.IsSubmoduleIffPred ι) := fun y => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (y i)
  exact ⟨x, funext hx⟩
theorem matrix_linear_exists_lem_428 (x : ι → C.witt_subspace_eq_lem_40) (j : Fin C.n) : C.core_arithmetic_eq_lem_17920 ι j x ∈ (C.up ι j).1 := submodule_iff_lem_6.2 fun i => matrix_linear_iff_lem_6.1 (x i).2 j
theorem core_arithmetic_ne_zero_lem_424 (y : Fin C.n → ι → M.W) (hy : ∀ j, y j ∈ (C.up ι j).1) : ∃ x, ∀ j, C.core_arithmetic_eq_lem_17920 ι j x = y j := ⟨fun i => ⟨fun p => y p.2 i, matrix_linear_iff_lem_6.2 fun j => submodule_iff_lem_6.1 (hy j) i⟩, fun _ => rfl⟩
theorem core_arithmetic_eq_lem_344 (x x' : ι → C.witt_subspace_eq_lem_40) :
    C.IsSubmoduleIffPred ι x = C.IsSubmoduleIffPred ι x' ↔ ∀ j, C.core_arithmetic_eq_lem_17920 ι j x - C.core_arithmetic_eq_lem_17920 ι j x' ∈ (C.low ι j).1 := by
  constructor
  · intro h j
    refine submodule_iff_lem_6.2 fun i => ?_
    have e : Submodule.Quotient.mk (p := (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : Fin C.n => C.c j.succ).1.comap
        (Submodule.subtype _))
      (x i) = Submodule.Quotient.mk (x' i) := congrFun h i
    have e' := (Submodule.Quotient.eq _).1 e
    exact matrix_linear_iff_lem_6.1 e' j
  · intro h
    funext i
    exact (Submodule.Quotient.eq _).2 (matrix_linear_iff_lem_6.2 fun j => submodule_iff_lem_6.1 (h j) i)
omit [Fintype κ] in
theorem submodule_matrix_eq_lem_12 (t : Matrix κ ι R) (x : ι → C.witt_subspace_eq_lem_40) : C.IsSubmoduleIffPred κ (arithmeticAction C.witt_subspace_eq_lem_40 t x) = arithmeticAction C.matrixLinearDef_1292.W t (C.IsSubmoduleIffPred ι x) := by
  funext k
  change Submodule.Quotient.mk (arithmeticAction C.witt_subspace_eq_lem_40 t x k) = ∑ i, t k i • Submodule.Quotient.mk (x i)
  rw [matrix_sum_iff_lem_12, ← Submodule.mkQ_apply, map_sum]
  simp only [map_smul, Submodule.mkQ_apply]
omit [Fintype κ] in
theorem matrix_linear_eq_of_matrix_lem_174 (t : Matrix κ ι R) (j : Fin C.n) (x : ι → C.witt_subspace_eq_lem_40) :
    C.core_arithmetic_eq_lem_17920 κ j (arithmeticAction C.witt_subspace_eq_lem_40 t x) = arithmeticAction M.W t (C.core_arithmetic_eq_lem_17920 ι j x) := by
  funext k; simp [core_arithmetic_eq_lem_17920, matrix_sum_iff_lem_12, Finset.sum_apply]

def IsSubmoduleIffPred20 (S : Fin C.n → M.Sub ι) : Submodule R (ι → C.matrixLinearDef_1292.W) :=
  (⨅ j, (C.abelianHeightsDef_4 j (S j)).1.comap (C.core_arithmetic_eq_lem_17920 ι j)).map (C.IsSubmoduleIffPred ι)
theorem matrix_linear_iff_lem_242 (S : Fin C.n → M.Sub ι) (x : ι → C.witt_subspace_eq_lem_40) :
    C.IsSubmoduleIffPred ι x ∈ C.IsSubmoduleIffPred20 S ↔ ∀ j, C.core_arithmetic_eq_lem_17920 ι j x ∈ (C.abelianHeightsDef_4 j (S j)).1 := by
  refine ⟨fun ⟨y, hy, e⟩ j => ?_, fun h => ⟨x, (Submodule.mem_iInf _).2 fun j =>
      Submodule.mem_comap.2 (h j), rfl⟩⟩
  have hy := Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 hy j)
  have := (C.abelianHeightsDef_4 j (S j)).1.sub_mem hy (C.matrix_linear_le_lem_1452 j (S j) ((C.core_arithmetic_eq_lem_344 y x).1 e j))
  simpa only [sub_sub_cancel] using this
def IsArtinGaloisLtPred2 (ι : Type) : ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
theorem matrix_linear_eq_lem_10526 (S : Fin C.n → M.Sub ι) : CoreArithmeticNs170.submoduleSubmoduleDef_12 _ _ (C.IsSubmoduleIffPred20 S) =
    ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => C.abelianHeightsDef_4 j (S j)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (C.IsArtinGaloisLtPred2 ι))).1 := by
  ext x
  rw [matrix_linear_iff_lem_450, matrix_linear_iff_lem_6]
  constructor
  · rintro ⟨h, hx⟩ j
    exact (C.matrix_linear_iff_lem_242 S fun i => ⟨_, h i⟩).1 hx j
  · intro h
    have hu : ∀ i, (fun k => x (i, k)) ∈ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : Fin C.n => C.c j.castSucc).1 := fun i =>
      matrix_linear_iff_lem_6.2 fun j => submodule_iff_lem_6.1 (C.matrix_linear_le_lem_328 j (S j) (h j)) i
    exact ⟨hu, (C.matrix_linear_iff_lem_242 S fun i => ⟨_, hu i⟩).2 h⟩
theorem matrix_linear_mem_lem_148 (S : Fin C.n → M.Sub ι) : C.IsSubmoduleIffPred20 S ∈ C.matrixLinearDef_1292.D ι := by
  have := ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => C.abelianHeightsDef_4 j (S j)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (C.IsArtinGaloisLtPred2 ι))).2
  rw [← C.matrix_linear_eq_lem_10526] at this
  exact this
def card_le_lem_4 (S : Fin C.n → M.Sub ι) : C.matrixLinearDef_1292.Sub ι := ⟨C.IsSubmoduleIffPred20 S, C.matrix_linear_mem_lem_148 S⟩
theorem core_arithmetic_iff_lem {S : Fin C.n → M.Sub ι} {x : ι → C.witt_subspace_eq_lem_40} :
    C.IsSubmoduleIffPred ι x ∈ (C.card_le_lem_4 S).1 ↔ ∀ j, C.core_arithmetic_eq_lem_17920 ι j x ∈ (C.abelianHeightsDef_4 j (S j)).1 := C.matrix_linear_iff_lem_242 S x
theorem matrix_linear_le_lem_836 {A B : C.matrixLinearDef_1292.Sub ι} (h : ∀ x, C.IsSubmoduleIffPred ι x ∈ A.1 → C.IsSubmoduleIffPred ι x ∈ B.1) : A ≤ B := fun y hy => by
  obtain ⟨x, rfl⟩ := C.surj_eq_lem_48 y
  exact h x hy
theorem matrix_linear_exists_lem_588 {A B : C.matrixLinearDef_1292.Sub ι} (h : ∀ x, C.IsSubmoduleIffPred ι x ∈ A.1 ↔ C.IsSubmoduleIffPred ι x ∈ B.1) : A = B := le_antisymm (C.matrix_linear_le_lem_836 fun x => (h x).1) (C.matrix_linear_le_lem_836 fun x => (h x).2)

theorem matrix_linear_le_lem_1014 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.abelianHeightsDef_4 j (S j) ≤ C.abelianHeightsDef_4 j (S' j)) :
    C.card_le_lem_4 S ≤ C.card_le_lem_4 S' := C.matrix_linear_le_lem_836 fun _ hx => C.core_arithmetic_iff_lem.2 fun j => h j (C.core_arithmetic_iff_lem.1 hx j)
theorem matrix_linear_eq_lem_11930 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.abelianHeightsDef_4 j (S j) = C.abelianHeightsDef_4 j (S' j)) :
    C.card_le_lem_4 S = C.card_le_lem_4 S' := le_antisymm (C.matrix_linear_le_lem_1014 fun j => (h j).le) (C.matrix_linear_le_lem_1014 fun j => (h j).ge)
theorem matrix_linear_le_lem_1310 (S : Fin C.n → M.Sub ι) : C.card_le_lem_4 (fun j => C.abelianHeightsDef_4 j (S j)) = C.card_le_lem_4 S := C.matrix_linear_eq_lem_11930 fun j => C.matrix_linear_le_lem_278 j (S j)
theorem matrix_linear_le_lem_1688 {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.card_le_lem_4 S = ⊤ := top_le_iff.1 <| C.matrix_linear_le_lem_836 fun x _ => C.core_arithmetic_iff_lem.2 fun j => by
  rw [C.matrix_linear_le_lem_2346 (h j)]; exact C.matrix_linear_exists_lem_428 x j
theorem abs_lt_lem_46 {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.card_le_lem_4 S = ⊥ := le_bot_iff.1 <| C.matrix_linear_le_lem_836 fun x hx => by
  have e := (C.core_arithmetic_eq_lem_344 x 0).2 fun j => by
    rw [map_zero, sub_zero, ← C.matrix_linear_eq_lem_4812 (h j)]; exact C.core_arithmetic_iff_lem.1 hx j
  show C.IsSubmoduleIffPred ι x ∈ (⊥ : Submodule R _)
  rw [e, map_zero]; exact zero_mem _

private theorem matrix_linear_eq_lem_4948 (S : Fin C.n → M.Sub ι) :
    CoreArithmeticNs3872.lift (C.card_le_lem_4 S) = (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => C.abelianHeightsDef_4 j (S j)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (C.IsArtinGaloisLtPred2 ι)) :=
  Subtype.ext (C.matrix_linear_eq_lem_10526 S)
private theorem matrix_linear_prop_lem_2212 (S : Fin C.n → M.Sub ι) :
    matrixLinearDef_900 (M := M) (CoreArithmeticNs3872.lift (C.card_le_lem_4 S)) = ∑ j, matrixLinearDef_900 (C.abelianHeightsDef_4 j (S j)) := by
  rw [C.matrix_linear_eq_lem_4948, matrix_linear_eq_lem_10136, matrix_linear_prop_lem_1256]

theorem matrix_linear_eq_lem_12830 (S : M.Sub ι) : C.convexMeasureDef_832 ι S = C.card_le_lem_4 fun _ => S := by
  refine CoreArithmeticNs3872.inj_eq_lem_8 ((CoreArithmeticNs170.Sub.ext fun x => ?_).trans (C.matrix_linear_eq_lem_4948 _).symm)
  rw [C.convex_measure_iff_lem_180, matrix_linear_iff_lem_450, matrix_linear_iff_lem_6]
  exact Iff.rfl

theorem matrix_linear_prop_lem_1754 (S : Fin C.n → M.Sub ι) :
    matrixLinearDef_900 (M := C.matrixLinearDef_1292) (C.card_le_lem_4 S) = ∑ j, (matrixLinearDef_900 (C.abelianHeightsDef_4 j (S j)) - matrixLinearDef_900 (C.low ι j)) := by
  have hl : ∀ j, C.abelianHeightsDef_4 j ⊥ = C.low ι j := fun j => C.matrix_linear_eq_lem_4812 bot_le
  have h0 : matrixLinearDef_900 (M := M) (CoreArithmeticNs3872.lift (⊥ : C.matrixLinearDef_1292.Sub ι)) = ∑ j, matrixLinearDef_900 (C.low ι j) := by
    rw [← C.abs_lt_lem_46 (S := fun _ => ⊥) fun _ => bot_le, C.matrix_linear_prop_lem_2212]; simp only [hl]
  have h1 : matrixLinearDef_900 (M := C.matrixLinearDef_1292) (C.card_le_lem_4 S) = (M.rel (CoreArithmeticNs3872.lift (C.card_le_lem_4 S)) (CoreArithmeticNs3872.lift (⊥ : C.matrixLinearDef_1292.Sub
      ι))).toReal := by
    exact (CoreArithmeticNs3872.convex_measure_eq_lem_2124 (C.card_le_lem_4 S)).trans
      (congrArg (fun X => (M.rel (CoreArithmeticNs3872.lift (C.card_le_lem_4 S)) X).toReal) CoreArithmeticNs3872.convex_measure_eq_lem_102.symm)
  have e : matrixLinearDef_900 (M := M) (CoreArithmeticNs3872.lift (C.card_le_lem_4 S)) =
      (M.rel (CoreArithmeticNs3872.lift (C.card_le_lem_4 S)) (CoreArithmeticNs3872.lift (⊥ : C.matrixLinearDef_1292.Sub ι))).toReal + matrixLinearDef_900 (M := M) (CoreArithmeticNs3872.lift (⊥
          : C.matrixLinearDef_1292.Sub ι)) := by
    rw [matrixLinearDef_900, matrixLinearDef_900, M.rel_add bot_le (CoreArithmeticNs3872.inj_iff_lem.2 (bot_le : ⊥ ≤ C.card_le_lem_4 S)),
      ENNReal.toReal_add (core_arithmetic_ne_of_matrix_lem _ _) (core_arithmetic_ne_of_matrix_lem _ _)]
  rw [Finset.sum_sub_distrib, ← C.matrix_linear_prop_lem_2212]; linarith

theorem matrix_linear_eq_lem_132 (S S' : Fin C.n → M.Sub ι) :
    C.card_le_lem_4 S ⊓ C.card_le_lem_4 S' = C.card_le_lem_4 fun j => C.abelianHeightsDef_4 j (S j) ⊓ C.abelianHeightsDef_4 j (S' j) := C.matrix_linear_exists_lem_588 fun x => by
  rw [matrix_linear_eq_lem_22, Submodule.mem_inf, C.core_arithmetic_iff_lem, C.core_arithmetic_iff_lem, C.core_arithmetic_iff_lem, ← forall_and]
  refine forall_congr' fun j => ?_
  rw [C.matrix_linear_eq_lem_3848 (le_inf (C.matrix_linear_le_lem_1452 j _) (C.matrix_linear_le_lem_1452 j _)) (inf_le_left.trans
      (C.matrix_linear_le_lem_328 j _)),
    matrix_linear_eq_lem_22, Submodule.mem_inf]

theorem matrix_linear_eq_lem_70 (S S' : Fin C.n → M.Sub ι) :
    C.card_le_lem_4 S ⊔ C.card_le_lem_4 S' = C.card_le_lem_4 fun j => C.abelianHeightsDef_4 j (S j) ⊔ C.abelianHeightsDef_4 j (S' j) := by
  have hc : ∀ j, C.abelianHeightsDef_4 j (C.abelianHeightsDef_4 j (S j) ⊔ C.abelianHeightsDef_4 j (S' j)) = C.abelianHeightsDef_4 j (S j) ⊔ C.abelianHeightsDef_4 j (S'
      j) := fun j =>
    C.matrix_linear_eq_lem_3848 (le_sup_of_le_left (C.matrix_linear_le_lem_1452 j _)) (sup_le (C.matrix_linear_le_lem_328 j _)
        (C.matrix_linear_le_lem_328 j _))
  refine le_antisymm (sup_le (C.matrix_linear_le_lem_1014 fun j => ?_) (C.matrix_linear_le_lem_1014 fun j => ?_)) (C.matrix_linear_le_lem_836
      fun x hx => ?_)
  · rw [hc]; exact le_sup_left
  · rw [hc]; exact le_sup_right
  have hx' : ∀ j, C.core_arithmetic_eq_lem_17920 ι j x ∈ (C.abelianHeightsDef_4 j (S j)).1 ⊔ (C.abelianHeightsDef_4 j (S' j)).1 := fun j => by
    rw [← matrix_linear_eq_lem_200, ← hc]; exact C.core_arithmetic_iff_lem.1 hx j
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (hx' j)
  obtain ⟨y, hy⟩ := C.core_arithmetic_ne_zero_lem_424 a fun j => C.matrix_linear_le_lem_328 j _ (ha j)
  obtain ⟨z, hz⟩ := C.core_arithmetic_ne_zero_lem_424 b fun j => C.matrix_linear_le_lem_328 j _ (hb j)
  have : C.IsSubmoduleIffPred ι x = C.IsSubmoduleIffPred ι (y + z) := (C.core_arithmetic_eq_lem_344 _ _).2 fun j => by
    rw [map_add, hy, hz, e, sub_self]; exact zero_mem _
  rw [this, map_add, matrix_linear_eq_lem_200]
  exact Submodule.add_mem_sup (C.core_arithmetic_iff_lem.2 fun j => by rw [hy]; exact ha j)
    (C.core_arithmetic_iff_lem.2 fun j => by rw [hz]; exact hb j)

theorem matrix_linear_eq_of_matrix_lem_430 (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.card_le_lem_4 S).map t = C.card_le_lem_4 fun j => (S j ⊓ C.up ι j).map t := by
  have hc : ∀ j, C.abelianHeightsDef_4 j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι
      j).map t ⊔ C.low κ j := fun j => by
    rw [abelianHeightsDef_4, inf_eq_left.2 ((matrix_le_lem_6 t inf_le_right).trans (sum_le_of_matrix_lem_28 t _))]
  refine C.matrix_linear_exists_lem_588 fun y => ⟨fun ⟨z, hz, e⟩ => ?_, fun hy => ?_⟩
  · obtain ⟨x, rfl⟩ := C.surj_eq_lem_48 z
    rw [← C.submodule_matrix_eq_lem_12, C.core_arithmetic_eq_lem_344] at e
    refine C.core_arithmetic_iff_lem.2 fun j => ?_
    rw [hc]
    have le : (C.abelianHeightsDef_4 j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [abelianHeightsDef_4, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2]; exact sup_le_sup_left (sum_le_of_matrix_lem_28 t _) _
    have h1 : C.core_arithmetic_eq_lem_17920 κ j (arithmeticAction C.witt_subspace_eq_lem_40 t x) ∈ ((S j ⊓ C.up ι j).map t ⊔ C.low κ j).1 := by
      rw [C.matrix_linear_eq_of_matrix_lem_174]; exact le ⟨_, C.core_arithmetic_iff_lem.1 hz j, rfl⟩
    have := Submodule.sub_mem _ h1 ((le_sup_right : C.low κ j ≤ _) (e j))
    simpa only [sub_sub_cancel] using this
  · have hy' : ∀ j, C.core_arithmetic_eq_lem_17920 κ j y ∈ ((S j ⊓ C.up ι j).map t).1 ⊔ (C.low κ j).1 := fun j => by
      rw [← matrix_linear_eq_lem_200, ← hc]; exact C.core_arithmetic_iff_lem.1 hy j
    choose a ha b hb e using fun j => Submodule.mem_sup.1 (hy' j)
    choose w hw primeSpectrumIdealPrimeSpectrumDef_10 using fun j => Submodule.mem_map.1 (ha j)
    obtain ⟨x, hx⟩ := C.core_arithmetic_ne_zero_lem_424 w fun j => (inf_le_right : S j ⊓ C.up ι j ≤ _) (hw j)
    refine ⟨C.IsSubmoduleIffPred ι x, C.core_arithmetic_iff_lem.2 fun j => ?_, ?_⟩
    · rw [hx]; exact (le_sup_left : S j ⊓ C.up ι j ≤ C.abelianHeightsDef_4 j (S j)) (hw j)
    · rw [← C.submodule_matrix_eq_lem_12, C.core_arithmetic_eq_lem_344]; intro j
      rw [C.matrix_linear_eq_of_matrix_lem_174, hx, primeSpectrumIdealPrimeSpectrumDef_10, ← e, sub_add_cancel_left]; exact neg_mem (hb j)

theorem matrix_linear_eq_of_matrix_lem_880 (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.card_le_lem_4 S).tensorLiouvilleDef_10 t = C.card_le_lem_4 fun j => (C.abelianHeightsDef_4 j (S j)).tensorLiouvilleDef_10 t := by
  have hc : ∀ j, C.abelianHeightsDef_4 j ((C.abelianHeightsDef_4 j (S j)).tensorLiouvilleDef_10 t) = (C.abelianHeightsDef_4 j (S
      j)).tensorLiouvilleDef_10 t ⊓ C.up ι j := fun j =>
    sup_eq_left.2 (le_inf (matrix_iff_lem_18.1 ((sum_le_of_matrix_lem_28 t _).trans (C.matrix_linear_le_lem_1452 j _))) (C.matrix_linear_le_lem_908
        j))
  refine C.matrix_linear_exists_lem_588 fun x => ?_
  rw [matrix_linear_iff_of_matrix_lem, ← C.submodule_matrix_eq_lem_12, C.core_arithmetic_iff_lem, C.core_arithmetic_iff_lem]
  refine forall_congr' fun j => ?_
  rw [hc, matrix_linear_eq_lem_22, Submodule.mem_inf, C.matrix_linear_eq_of_matrix_lem_174]
  exact ⟨fun h => ⟨h, C.matrix_linear_exists_lem_428 x j⟩, fun h => h.1⟩

theorem matrix_linear_eq_lem_14084 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    C.abelianHeightsDef_4 j (S.convex_measure_eq_lem_4092 T) = (C.abelianHeightsDef_4 j S).convex_measure_eq_lem_4092 (C.abelianHeightsDef_4 j T) := by
  simp only [abelianHeightsDef_4, up, low, CoreArithmeticNs170.Sub.matrix_eq_lem_128, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_5138, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_3912]

def matrixLinearDef_344 : ConvexMeasureNs2184 M C.matrixLinearDef_1292 where
  matrixLinearDef_1292 ι _ := C.convexMeasureDef_832 ι
  matrix_linear_eq_lem_8036 ι _ := (C.convex_measure_iff_lem_188 ι).choose_spec.1
  convex_measure_eq_lem_4392 ι _ := (C.convex_measure_iff_lem_188 ι).choose_spec.2.1
  map_le t A := by
    rw [matrix_linear_eq_lem_12830, matrix_linear_eq_lem_12830, matrix_linear_eq_of_matrix_lem_430]
    exact C.matrix_linear_le_lem_1014 fun j => C.convex_measure_le_of_measurable_lem_48 j (matrix_le_lem_6 t inf_le_left)
  le_comap t B := by
    rw [matrix_linear_eq_lem_12830, matrix_linear_eq_lem_12830, matrix_linear_eq_of_matrix_lem_880]
    refine C.matrix_linear_le_lem_1014 fun j => ?_
    refine sup_le (le_sup_of_le_left (le_inf (matrix_iff_lem_18.1 ?_) inf_le_right)) le_sup_right
    exact le_sup_of_le_left (le_inf ((matrix_le_lem_6 t inf_le_left).trans (matrix_le_lem_4 t B))
      ((matrix_le_lem_6 t inf_le_right).trans (sum_le_of_matrix_lem_28 t _)))
  matrix_linear_eq_lem_10316 A B := C.matrix_linear_exists_lem_588 fun x => by
    rw [matrix_linear_eq_lem_12830, matrix_linear_eq_lem_12830, matrix_linear_eq_lem_12830, matrix_linear_iff_lem_678, core_arithmetic_iff_lem]
    simp only [matrix_linear_eq_lem_14084, matrix_linear_iff_lem_678, forall_and]
    exact and_congr (C.core_arithmetic_iff_lem (x := fun i => x (.inl i))).symm (C.core_arithmetic_iff_lem (x := fun i => x
        (.inr i))).symm

theorem matrix_linear_eq_lem_8872 (S : M.Sub ι) : matrixLinearDef_900 (M := C.matrixLinearDef_1292) (C.convexMeasureDef_832 ι S) = matrixLinearDef_900 S := (C.convex_measure_iff_lem_188 ι).choose_spec.1 S
theorem matrix_linear_eq_lem_8970 : C.convexMeasureDef_832 ι ⊤ = ⊤ := (C.convex_measure_iff_lem_188 ι).choose_spec.2.1
theorem matrix_linear_eq_lem_12320 : C.convexMeasureDef_832 ι ⊥ = ⊥ := by rw [matrix_linear_eq_lem_12830]; exact C.abs_lt_lem_46 fun _ => bot_le
theorem matrix_linear_eq_lem_6294 : C.matrixLinearDef_1292.mass_2 = M.mass_2 := by
  show matrixLinearDef_900 (⊤ : C.matrixLinearDef_1292.Sub Unit) = matrixLinearDef_900 (⊤ : M.Sub Unit)
  rw [← C.matrix_linear_eq_lem_8970, C.matrix_linear_eq_lem_8872]

end ConvexMeasureClassesNs
end ConvexMeasureNs826
end PlacedTensorLiouville
