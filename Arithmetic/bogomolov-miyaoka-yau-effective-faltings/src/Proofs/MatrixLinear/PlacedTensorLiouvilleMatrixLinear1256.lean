module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLe

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_prop_lem_1256 {J : Type} [Fintype J] (X : J → M.Sub ι) :
    matrixLinearDef_900 (M := M) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 X) = ∑ j, matrixLinearDef_900 (X j) := by
  classical
  have key : ∀ s : Finset J, matrixLinearDef_900 (M := M) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => if j ∈ s then X j else ⊥) = ∑ j ∈ s, matrixLinearDef_900 (X j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [convex_measure_eq_zero_lem_754]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih, convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 R fun i => (i, j))]
      congr 2
      · refine submodule_iff_lem_212 fun y => ?_
        simp only [matrix_linear_iff_lem_948, matrix_linear_iff_lem_6]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa [Function.comp_def] using hx j
        · refine fun hy => ⟨fun p => if p.2 = j then y p.1 else 0, fun k => ?_, by funext i; simp⟩
          by_cases hk : k = j
          · simpa [hk] using hy
          · simp only [hk, ite_false]
            exact Submodule.zero_mem _
      · refine submodule_iff_lem_212 fun x => ?_
        simp only [matrix_linear_iff_lem_16, matrix_linear_iff_lem_6, matrix_linear_iff_lem_450, submodule_iff_lem_2]
        constructor
        · rintro ⟨hx, h0⟩ k
          by_cases hk : k = j
          · subst hk
            rw [show (fun i => x (i, k)) = 0 from h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
        · intro hx
          have h0 : (fun i => x (i, j)) = 0 := by simpa [hj, submodule_iff_lem_2] using hx j
          refine ⟨fun k => ?_, h0⟩
          by_cases hk : k = j
          · subst hk
            rw [h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
  simpa using key Finset.univ

theorem matrix_linear_eq_lem_10136 (e : κ ≃ ι) (X : M.Sub κ) : matrixLinearDef_900 (M := M) (X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e)) = matrixLinearDef_900 X := by
  rw [convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 R e)]
  have h₁ : (X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e)).map (IsCoreArithmeticExistsPred526 R e) = X := submodule_iff_lem_212 fun y => by
    simp only [matrix_linear_iff_lem_948, matrix_linear_iff_lem_450]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e) ⊥ = ⊥ := bot_unique fun x hx => submodule_iff_lem_2.2 <| by
    have : x ∘ e = 0 := submodule_iff_lem_2.1 (matrix_linear_iff_lem_450.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, convex_measure_eq_zero_lem_754, add_zero]

namespace ConvexMeasureClassesNs
variable (C : M.ConvexMeasureClassesNs)

abbrev up (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := CoreArithmeticNs170.Sub.pow ι (C.c j.castSucc)
abbrev low (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := CoreArithmeticNs170.Sub.pow ι (C.c j.succ)
theorem matrix_linear_le_lem_908 (j : Fin C.n) : C.low ι j ≤ C.up ι j := matrix_linear_le_lem_1692 (C.anti j.castSucc_lt_succ.le)

def abelianHeightsDef_4 (j : Fin C.n) (S : M.Sub ι) : M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
theorem matrix_linear_le_lem_1452 (j : Fin C.n) (S : M.Sub ι) : C.low ι j ≤ C.abelianHeightsDef_4 j S := le_sup_right
theorem matrix_linear_le_lem_328 (j : Fin C.n) (S : M.Sub ι) : C.abelianHeightsDef_4 j S ≤ C.up ι j := sup_le inf_le_right (C.matrix_linear_le_lem_908 j)
theorem convex_measure_le_of_measurable_lem_48 (j : Fin C.n) {S S' : M.Sub ι} (h : S ≤ S') : C.abelianHeightsDef_4 j S ≤ C.abelianHeightsDef_4 j S' :=
  sup_le_sup_right (inf_le_inf_right _ h) _
theorem matrix_linear_eq_lem_3848 {j : Fin C.n} {S : M.Sub ι} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) : C.abelianHeightsDef_4 j S = S := by
  rw [abelianHeightsDef_4, inf_eq_left.2 h', sup_eq_left.2 h]
theorem matrix_linear_le_lem_278 (j : Fin C.n) (S : M.Sub ι) : C.abelianHeightsDef_4 j (C.abelianHeightsDef_4 j S) = C.abelianHeightsDef_4 j S :=
  C.matrix_linear_eq_lem_3848 (C.matrix_linear_le_lem_1452 j S) (C.matrix_linear_le_lem_328 j S)
theorem matrix_linear_le_lem_2346 {j : Fin C.n} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.abelianHeightsDef_4 j S = C.up ι j := by
  rw [abelianHeightsDef_4, inf_eq_right.2 h, sup_eq_left.2 (C.matrix_linear_le_lem_908 j)]
theorem matrix_linear_eq_lem_4812 {j : Fin C.n} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.abelianHeightsDef_4 j S = C.low ι j :=
  sup_eq_right.2 (inf_le_left.trans h)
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
theorem surj_eq_lem_48 : Function.Surjective (C.IsSubmoduleIffPred ι) := fun z => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (z i)
  exact ⟨x, funext hx⟩
theorem matrix_linear_exists_lem_428 (x : ι → C.witt_subspace_eq_lem_40) (j : Fin C.n) : C.core_arithmetic_eq_lem_17920 ι j x ∈ (C.up ι j).1 :=
  submodule_iff_lem_6.2 fun i => matrix_linear_iff_lem_6.1 (x i).2 j
theorem core_arithmetic_ne_zero_lem_424 (y : Fin C.n → ι → M.W) (hy : ∀ j, y j ∈ (C.up ι j).1) : ∃ x, ∀ j, C.core_arithmetic_eq_lem_17920 ι j x = y j :=
  ⟨fun i => ⟨fun p => y p.2 i, matrix_linear_iff_lem_6.2 fun j => submodule_iff_lem_6.1 (hy j) i⟩, fun _ => rfl⟩
theorem core_arithmetic_eq_lem_344 (x x' : ι → C.witt_subspace_eq_lem_40) :
    C.IsSubmoduleIffPred ι x = C.IsSubmoduleIffPred ι x' ↔ ∀ j, C.core_arithmetic_eq_lem_17920 ι j x - C.core_arithmetic_eq_lem_17920 ι j x' ∈ (C.low ι j).1 := by
  simp only [funext_iff, submodule_iff_lem_6]
  rw [forall_comm]
  refine forall_congr' fun i => (Submodule.Quotient.eq _).trans ?_
  exact matrix_linear_iff_lem_6
omit [Fintype κ] in
theorem submodule_matrix_eq_lem_12 (t : Matrix κ ι R) (x : ι → C.witt_subspace_eq_lem_40) : C.IsSubmoduleIffPred κ (arithmeticAction C.witt_subspace_eq_lem_40 t x) = arithmeticAction C.matrixLinearDef_1292.W t (C.IsSubmoduleIffPred ι x) := by
  funext k
  simp only [matrix_sum_iff_lem_12]
  exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun i _ => map_smul (Submodule.mkQ _) _ _)
omit [Fintype κ] in
theorem matrix_linear_eq_of_matrix_lem_174 (t : Matrix κ ι R) (j : Fin C.n) (x : ι → C.witt_subspace_eq_lem_40) :
    C.core_arithmetic_eq_lem_17920 κ j (arithmeticAction C.witt_subspace_eq_lem_40 t x) = arithmeticAction M.W t (C.core_arithmetic_eq_lem_17920 ι j x) := by
  funext k
  simp [core_arithmetic_eq_lem_17920, matrix_sum_iff_lem_12]

def IsSubmoduleIffPred20 (S : Fin C.n → M.Sub ι) : Submodule R (ι → C.matrixLinearDef_1292.W) :=
  (⨅ j, (C.abelianHeightsDef_4 j (S j)).1.comap (C.core_arithmetic_eq_lem_17920 ι j)).map (C.IsSubmoduleIffPred ι)
theorem matrix_linear_iff_lem_242 (S : Fin C.n → M.Sub ι) (x : ι → C.witt_subspace_eq_lem_40) :
    C.IsSubmoduleIffPred ι x ∈ C.IsSubmoduleIffPred20 S ↔ ∀ j, C.core_arithmetic_eq_lem_17920 ι j x ∈ (C.abelianHeightsDef_4 j (S j)).1 := by
  simp only [IsSubmoduleIffPred20, Submodule.mem_map, Submodule.mem_iInf, Submodule.mem_comap]
  refine ⟨fun ⟨x', hx', e⟩ j => ?_, fun h => ⟨x, h, rfl⟩⟩
  simpa using Submodule.sub_mem _ (hx' j) (C.matrix_linear_le_lem_1452 j (S j) ((C.core_arithmetic_eq_lem_344 x' x).1 e j))
def IsArtinGaloisLtPred2 (ι : Type) : ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
theorem matrix_linear_eq_lem_10526 (S : Fin C.n → M.Sub ι) : CoreArithmeticNs170.submoduleSubmoduleDef_12 _ _ (C.IsSubmoduleIffPred20 S) =
    ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => C.abelianHeightsDef_4 j (S j)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (C.IsArtinGaloisLtPred2 ι))).1 := by
  ext x
  rw [matrix_linear_iff_lem_450, matrix_linear_iff_lem_6]
  constructor
  · rintro ⟨h, hx⟩
    exact (C.matrix_linear_iff_lem_242 S fun i => ⟨_, h i⟩).1 hx
  · intro hx
    have h : ∀ i, (fun k => x (i, k)) ∈ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : Fin C.n => C.c j.castSucc).1 := fun i =>
      matrix_linear_iff_lem_6.2 fun j => submodule_iff_lem_6.1 (C.matrix_linear_le_lem_328 j _ (hx j)) i
    exact ⟨h, (C.matrix_linear_iff_lem_242 S fun i => ⟨_, h i⟩).2 hx⟩
theorem matrix_linear_mem_lem_148 (S : Fin C.n → M.Sub ι) : C.IsSubmoduleIffPred20 S ∈ C.matrixLinearDef_1292.D ι := by
  change CoreArithmeticNs170.submoduleSubmoduleDef_12 _ _ (C.IsSubmoduleIffPred20 S) ∈ M.D _
  rw [matrix_linear_eq_lem_10526]
  exact Subtype.property _
def card_le_lem_4 (S : Fin C.n → M.Sub ι) : C.matrixLinearDef_1292.Sub ι := ⟨C.IsSubmoduleIffPred20 S, C.matrix_linear_mem_lem_148 S⟩
theorem core_arithmetic_iff_lem {S : Fin C.n → M.Sub ι} {x : ι → C.witt_subspace_eq_lem_40} :
    C.IsSubmoduleIffPred ι x ∈ (C.card_le_lem_4 S).1 ↔ ∀ j, C.core_arithmetic_eq_lem_17920 ι j x ∈ (C.abelianHeightsDef_4 j (S j)).1 := C.matrix_linear_iff_lem_242 S x
theorem matrix_linear_le_lem_836 {A B : C.matrixLinearDef_1292.Sub ι} (h : ∀ x, C.IsSubmoduleIffPred ι x ∈ A.1 → C.IsSubmoduleIffPred ι x ∈ B.1) : A ≤ B := fun z hz => by
  obtain ⟨x, rfl⟩ := C.surj_eq_lem_48 z
  exact h x hz
theorem matrix_linear_exists_lem_588 {A B : C.matrixLinearDef_1292.Sub ι} (h : ∀ x, C.IsSubmoduleIffPred ι x ∈ A.1 ↔ C.IsSubmoduleIffPred ι x ∈ B.1) : A = B :=
  le_antisymm (C.matrix_linear_le_lem_836 fun x => (h x).1) (C.matrix_linear_le_lem_836 fun x => (h x).2)

theorem matrix_linear_le_lem_1014 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.abelianHeightsDef_4 j (S j) ≤ C.abelianHeightsDef_4 j (S' j)) :
    C.card_le_lem_4 S ≤ C.card_le_lem_4 S' := C.matrix_linear_le_lem_836 fun _ hx => C.core_arithmetic_iff_lem.2 fun j => h j (C.core_arithmetic_iff_lem.1 hx j)
theorem matrix_linear_eq_lem_11930 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.abelianHeightsDef_4 j (S j) = C.abelianHeightsDef_4 j (S' j)) :
    C.card_le_lem_4 S = C.card_le_lem_4 S' := le_antisymm (C.matrix_linear_le_lem_1014 fun j => (h j).le) (C.matrix_linear_le_lem_1014 fun j => (h j).ge)
theorem matrix_linear_le_lem_1310 (S : Fin C.n → M.Sub ι) : C.card_le_lem_4 (fun j => C.abelianHeightsDef_4 j (S j)) = C.card_le_lem_4 S :=
  C.matrix_linear_eq_lem_11930 fun j => C.matrix_linear_le_lem_278 j _
theorem matrix_linear_le_lem_1688 {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.card_le_lem_4 S = ⊤ :=
  top_unique (C.matrix_linear_le_lem_836 fun x _ => C.core_arithmetic_iff_lem.2 fun j => C.matrix_linear_le_lem_2346 (h j) ▸ C.matrix_linear_exists_lem_428 x j)
theorem abs_lt_lem_46 {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.card_le_lem_4 S = ⊥ :=
  bot_unique (C.matrix_linear_le_lem_836 fun x hx => submodule_iff_lem_2.2 <| by
    rw [← (C.IsSubmoduleIffPred ι).map_zero, core_arithmetic_eq_lem_344]
    intro j
    simpa [C.matrix_linear_eq_lem_4812 (h j)] using C.core_arithmetic_iff_lem.1 hx j)

theorem matrix_linear_eq_lem_12830 (S : M.Sub ι) : C.convexMeasureDef_832 ι S = C.card_le_lem_4 fun _ => S := C.matrix_linear_exists_lem_588 fun x => by
  have h := (C.convex_measure_iff_lem_188 ι).choose_spec.2.2 S fun p => (x p.1).1 p.2
  rw [core_arithmetic_iff_lem]
  refine Iff.trans ?_ h
  exact ⟨fun hx => ⟨fun i => (x i).2, hx⟩, fun ⟨_, hx⟩ => hx⟩

theorem matrix_linear_prop_lem_1754 (S : Fin C.n → M.Sub ι) :
    matrixLinearDef_900 (M := C.matrixLinearDef_1292) (C.card_le_lem_4 S) = ∑ j, (matrixLinearDef_900 (C.abelianHeightsDef_4 j (S j)) - matrixLinearDef_900 (C.low ι j)) := by
  have e : ∀ T : Fin C.n → M.Sub ι, (⟨CoreArithmeticNs170.submoduleSubmoduleDef_12 _ _ (C.card_le_lem_4 T).1, (C.card_le_lem_4 T).2⟩ : M.Sub (ι × Unit × Fin C.n)) =
      (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => C.abelianHeightsDef_4 j (T j)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (C.IsArtinGaloisLtPred2 ι)) := fun T => Subtype.ext (C.matrix_linear_eq_lem_10526 T)
  rw [matrixLinearDef_900, ← C.abs_lt_lem_46 (S := C.low ι) fun _ => le_rfl]
  change (M.rel ⟨CoreArithmeticNs170.submoduleSubmoduleDef_12 _ _ (C.card_le_lem_4 S).1, (C.card_le_lem_4 S).2⟩
    ⟨CoreArithmeticNs170.submoduleSubmoduleDef_12 _ _ (C.card_le_lem_4 (C.low ι)).1, (C.card_le_lem_4 (C.low ι)).2⟩).toReal = _
  simp only [e, C.matrix_linear_eq_lem_4812 le_rfl]
  rw [core_arithmetic_le_lem_3296 (matrix_le_lem_8 _ (matrix_linear_le_lem_38 fun j => C.matrix_linear_le_lem_1452 j _)), matrix_linear_eq_lem_10136, matrix_linear_eq_lem_10136,
    matrix_linear_prop_lem_1256, matrix_linear_prop_lem_1256, Finset.sum_sub_distrib]

theorem matrix_linear_eq_lem_132 (S S' : Fin C.n → M.Sub ι) :
    C.card_le_lem_4 S ⊓ C.card_le_lem_4 S' = C.card_le_lem_4 fun j => C.abelianHeightsDef_4 j (S j) ⊓ C.abelianHeightsDef_4 j (S' j) := C.matrix_linear_exists_lem_588 fun x => by
  have e : ∀ j, C.abelianHeightsDef_4 j (C.abelianHeightsDef_4 j (S j) ⊓ C.abelianHeightsDef_4 j (S' j)) = C.abelianHeightsDef_4 j (S j) ⊓ C.abelianHeightsDef_4 j (S' j) := fun j =>
    C.matrix_linear_eq_lem_3848 (le_inf (C.matrix_linear_le_lem_1452 _ _) (C.matrix_linear_le_lem_1452 _ _)) (inf_le_left.trans (C.matrix_linear_le_lem_328 _ _))
  simp only [matrix_linear_iff_lem_16, core_arithmetic_iff_lem, e, forall_and]

theorem matrix_linear_eq_lem_70 (S S' : Fin C.n → M.Sub ι) :
    C.card_le_lem_4 S ⊔ C.card_le_lem_4 S' = C.card_le_lem_4 fun j => C.abelianHeightsDef_4 j (S j) ⊔ C.abelianHeightsDef_4 j (S' j) := by
  have e : ∀ j, C.abelianHeightsDef_4 j (C.abelianHeightsDef_4 j (S j) ⊔ C.abelianHeightsDef_4 j (S' j)) = C.abelianHeightsDef_4 j (S j) ⊔ C.abelianHeightsDef_4 j (S' j) := fun j =>
    C.matrix_linear_eq_lem_3848 ((C.matrix_linear_le_lem_1452 _ _).trans le_sup_left) (sup_le (C.matrix_linear_le_lem_328 _ _) (C.matrix_linear_le_lem_328 _ _))
  refine le_antisymm (sup_le (C.matrix_linear_le_lem_1014 fun j => (e j).symm ▸ le_sup_left)
    (C.matrix_linear_le_lem_1014 fun j => (e j).symm ▸ le_sup_right)) (C.matrix_linear_le_lem_836 fun x hx => ?_)
  simp only [core_arithmetic_iff_lem, e, submodule_matrix_iff_lem] at hx
  choose y hy z hz h using hx
  obtain ⟨y', hy'⟩ := C.core_arithmetic_ne_zero_lem_424 y fun j => C.matrix_linear_le_lem_328 j _ (hy j)
  refine submodule_matrix_iff_lem.2 ⟨C.IsSubmoduleIffPred ι y', C.core_arithmetic_iff_lem.2 fun j => hy' j ▸ hy j, C.IsSubmoduleIffPred ι (x - y'), C.core_arithmetic_iff_lem.2 fun j => ?_,
    by rw [← map_add, add_sub_cancel]⟩
  rw [map_sub, hy', ← h, add_sub_cancel_left]
  exact hz j

theorem matrix_linear_eq_of_matrix_lem_430 (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.card_le_lem_4 S).map t = C.card_le_lem_4 fun j => (S j ⊓ C.up ι j).map t := by
  have e : ∀ j, C.abelianHeightsDef_4 j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι j).map t ⊔ C.low κ j := fun j => by
    rw [abelianHeightsDef_4, inf_eq_left.2 ((matrix_le_lem_6 t inf_le_right).trans (sum_le_of_matrix_lem_28 t _))]
  refine le_antisymm (matrix_iff_lem_18.2 (C.matrix_linear_le_lem_836 fun x hx => ?_)) (C.matrix_linear_le_lem_836 fun x hx => ?_)
  · rw [matrix_linear_iff_of_matrix_lem, ← submodule_matrix_eq_lem_12, core_arithmetic_iff_lem]
    intro j
    have : (C.abelianHeightsDef_4 j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [abelianHeightsDef_4, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2]
      exact sup_le_sup_left (sum_le_of_matrix_lem_28 t _) _
    rw [matrix_linear_eq_of_matrix_lem_174, e]
    exact this ⟨_, C.core_arithmetic_iff_lem.1 hx j, rfl⟩
  · simp only [core_arithmetic_iff_lem, e, submodule_matrix_iff_lem, polynomial_rings_iff_lem_6] at hx
    choose y hy z hz h using hx
    choose w hw hy using hy
    obtain ⟨w', hw'⟩ := C.core_arithmetic_ne_zero_lem_424 w fun j => (hw j).2
    refine ⟨C.IsSubmoduleIffPred ι w', C.core_arithmetic_iff_lem.2 fun j => hw' j ▸ (le_sup_left : _ ≤ C.abelianHeightsDef_4 j (S j)) (hw j), ?_⟩
    rw [← submodule_matrix_eq_lem_12, eq_comm, core_arithmetic_eq_lem_344]
    intro j
    rw [matrix_linear_eq_of_matrix_lem_174, hw', hy, ← h, add_sub_cancel_left]
    exact hz j

theorem matrix_linear_eq_of_matrix_lem_880 (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.card_le_lem_4 S).tensorLiouvilleDef_10 t = C.card_le_lem_4 fun j => (C.abelianHeightsDef_4 j (S j)).tensorLiouvilleDef_10 t := C.matrix_linear_exists_lem_588 fun x => by
  rw [matrix_linear_iff_of_matrix_lem, ← submodule_matrix_eq_lem_12, core_arithmetic_iff_lem, core_arithmetic_iff_lem]
  refine forall_congr' fun j => ?_
  have low : C.low ι j ≤ (C.abelianHeightsDef_4 j (S j)).tensorLiouvilleDef_10 t := matrix_iff_lem_18.1 ((sum_le_of_matrix_lem_28 t _).trans (C.matrix_linear_le_lem_1452 j _))
  have e : C.abelianHeightsDef_4 j ((C.abelianHeightsDef_4 j (S j)).tensorLiouvilleDef_10 t) = (C.abelianHeightsDef_4 j (S j)).tensorLiouvilleDef_10 t ⊓ C.up ι j :=
    sup_eq_left.2 (le_inf low (C.matrix_linear_le_lem_908 j))
  rw [matrix_linear_eq_of_matrix_lem_174, e]
  exact ⟨fun h => ⟨h, C.matrix_linear_exists_lem_428 x j⟩, fun h => h.1⟩

theorem matrix_linear_eq_lem_14084 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    C.abelianHeightsDef_4 j (S.convex_measure_eq_lem_4092 T) = (C.abelianHeightsDef_4 j S).convex_measure_eq_lem_4092 (C.abelianHeightsDef_4 j T) := by
  simp only [abelianHeightsDef_4, up, low, matrix_eq_lem_128, matrix_linear_eq_lem_5138, matrix_linear_eq_lem_3912]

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
    exact and_congr (C.core_arithmetic_iff_lem (x := fun i => x (.inl i))).symm (C.core_arithmetic_iff_lem (x := fun i => x (.inr i))).symm

theorem matrix_linear_eq_lem_8872 (S : M.Sub ι) : matrixLinearDef_900 (M := C.matrixLinearDef_1292) (C.convexMeasureDef_832 ι S) = matrixLinearDef_900 S := (C.convex_measure_iff_lem_188 ι).choose_spec.1 S
theorem matrix_linear_eq_lem_8970 : C.convexMeasureDef_832 ι ⊤ = ⊤ := (C.convex_measure_iff_lem_188 ι).choose_spec.2.1
theorem matrix_linear_eq_lem_12320 : C.convexMeasureDef_832 ι ⊥ = ⊥ := by rw [matrix_linear_eq_lem_12830]; exact C.abs_lt_lem_46 fun _ => bot_le
theorem matrix_linear_eq_lem_6294 : C.matrixLinearDef_1292.mass_2 = M.mass_2 := by rw [mass_2, ← matrix_linear_eq_lem_8970, matrix_linear_eq_lem_8872, mass_2]

end ConvexMeasureClassesNs
end ConvexMeasureNs826
end PlacedTensorLiouville
