import Proofs.WittSubspace.AllDegreesFormLinIndepEqPart2
import Proofs.ArtinGalois.AllDegreesFormTowerMatrixLinearEq
import Proofs.CoreArithmetic.AllDegreesFormFlatMatrixEq444Part2
import Proofs.MatrixLinear.AllDegreesFormMatrixLinearIdealPart2
import Proofs.WittSubspace.AllDegreesFormWittSubspaceNePart3

namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville

theorem matrix_prop_of_prime_lem_4 (A : MatrixLinearNs110) (P : Nat.Primes) :
    ∃ r : MatrixLinearNs112 A.toConvexMeasureNs210 (A.primePrimeDef_18 P) (PrimeZmodPrimeStruct P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (PrimeZmodPrimeStruct P)) (S : A.M.Sub ι),
      ConvexMeasureNs826.matrixLinearDef_900 (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) =
          ConvexMeasureNs826.matrixLinearDef_900 (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := matrix_prop_lem_4 (K' := PrimeZmodPrimeStruct P)
      (matrixLinearDef_1594 (ZMod P) (primeDef_140 A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩

noncomputable def primeDef_184 (A : MatrixLinearNs110) (P : Nat.Primes) :
    MatrixLinearNs112 A.toConvexMeasureNs210 (A.primePrimeDef_18 P) (PrimeZmodPrimeStruct P) :=
  (matrix_prop_of_prime_lem_4 A P).choose

noncomputable def _root_.PlacedTensorLiouville.MatrixLinearNs110.coreArithmeticDef_2676 (A : MatrixLinearNs110) : MatrixLinearNs110 :=
  { A with
    res := fun P => (primeDef_184 A P).res
    red := fun P => (primeDef_184 A P).red
    convex_measure_eq_lem_6836 := fun P => (primeDef_184 A P).convex_measure_eq_lem_6836
    artin_galois_mem_lem_548 := fun P => (primeDef_184 A P).artin_galois_mem_lem_548
    convex_measure_eq_zero_lem_36 := fun P => (primeDef_184 A P).convex_measure_eq_zero_lem_36
    matrix_linear_eq_of_finrank_lem_2 := fun P => (primeDef_184 A P).matrix_linear_eq_of_finrank_lem_2
    convex_measure_le_of_matrix_lem_34 := fun P => (primeDef_184 A P).convex_measure_le_of_matrix_lem_34 }

theorem core_arithmetic_eq_lem_10430 (A : MatrixLinearNs110) : IsMatrixPrimeEqPred4 A.coreArithmeticDef_2676 :=
  fun P _ _ _ _ t S => (matrix_prop_of_prime_lem_4 A P).choose_spec t S

def _root_.PlacedTensorLiouville.ConvexMeasureNs62.coreArithmeticDef_2676 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) : ConvexMeasureNs62 A.coreArithmeticDef_2676 :=
  { d with }

theorem core_arithmetic_eq_lem_12924 : IsMatrixExistsPred256 :=
  fun ⟨A⟩ => ⟨A.coreArithmeticDef_2676, core_arithmetic_eq_lem_10430 A⟩

end Arithmetic2.AllDegreesForm

section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville CoreArithmeticNs170

section Closed
variable (T : Closed2) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

theorem Closed2.core_arithmetic_mem_lem_580 {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.matrix_linear_eq_of_matrix_lem_1352 (convex_measure_mem_lem_58 e) (by simpa using convex_measure_mem_lem_58 e.symm)]
  exact T.matrix_mem_fld_2 _ X hX

def coreArithmeticDef_2456 (ι : Type) [Fintype ι] : Sublattice ((T.toCoreArithmeticNs170.power_2 n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB

def IsCoreArithmeticIffPred94 (t : ℝ) {ι : Type} [Fintype ι] (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) : (T.toCoreArithmeticNs170.power_2 n).Sub ι :=
  flat.symm (T.tensorPower t (flat A))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_iff_lem_220 {A : (T.toCoreArithmeticNs170.power_2 n).Sub ι} : A ∈ coreArithmeticDef_2456 T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_eq_lem_6772 (t : ℝ) (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) : flat (IsCoreArithmeticIffPred94 T n t A) =
    T.tensorPower t (flat A) :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_eq_lem_17882 (t : ℝ) (ι : Type) [Fintype ι] :
    flat (IsCoreArithmeticIffPred94 T n t ((coreArithmeticDef_2718 n T.o).pow ι)) = T.tensorPower t (T.o.pow (ι × n)) := by
  rw [core_arithmetic_eq_lem_6772, core_arithmetic_mem_lem_1228]

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_le_lem_5384 (ι : Type) [Fintype ι] : coreArithmeticDef_140 T.toConvexMeasureNs1682 n ι ≤ coreArithmeticDef_2456 T n ι :=
  fun _ hA => T.prop_fld_1106 _ hA

omit [DecidableEq n] [Nonempty n] in
theorem matrix_mem_lem_66 (ι : Type) [Fintype ι] : ⊥ ∈ coreArithmeticDef_2456 T n ι := by
  rw [core_arithmetic_iff_lem_220, OrderIso.map_bot]
  exact T.bot_mem' _

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_mem_of_matrix_lem_4 (t : Matrix κ ι ℤ) (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_2456 T n ι) :
    A.map t ∈ coreArithmeticDef_2456 T n κ := by
  rw [core_arithmetic_iff_lem_220, matrix_linear_eq_of_matrix_lem_1364]
  exact T.matrix_mem_fld_2 _ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_mem_of_matrix_lem_62 (t : Matrix κ ι ℤ) (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_2456 T n ι)
    (B : (T.toCoreArithmeticNs170.power_2 n).Sub κ) (hB : B ∈ coreArithmeticDef_2456 T n κ) : A ⊓ B.tensorLiouvilleDef_10 t ∈ coreArithmeticDef_2456 T n ι := by
  rw [core_arithmetic_iff_lem_220, OrderIso.map_inf, matrix_linear_eq_of_matrix_lem_894]
  exact T.convex_measure_prop_of_matrix_lem_4 _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_mem_lem_224 (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_2456 T n ι)
    (B : (T.toCoreArithmeticNs170.power_2 n).Sub κ)
    (hB : B ∈ coreArithmeticDef_2456 T n κ) : A.convex_measure_eq_lem_4092 B ∈ coreArithmeticDef_2456 T n (ι ⊕ κ) := by
  rw [core_arithmetic_iff_lem_220, core_arithmetic_eq_lem_1484]
  exact Closed2.core_arithmetic_mem_lem_580 T _ (T.prop_fld_1370 _ hA _ hB)

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_mem_lem_694 (t : ℝ) (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_2456 T n ι) :
    IsCoreArithmeticIffPred94 T n t A ∈ coreArithmeticDef_2456 T n ι := by
  rw [core_arithmetic_iff_lem_220, core_arithmetic_eq_lem_6772]
  exact T.submodule_lt_lem_10 t _ hA

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_eq_lem_16800 (t : ℝ) (A : coreArithmeticDef_140 T.toConvexMeasureNs1682 n ι) :
    IsCoreArithmeticIffPred94 T n t A.1 = (coreArithmeticDef_2236 T.toConvexMeasureNs1682 n (-t) ι A).1 := flat.injective <| by
  rw [core_arithmetic_eq_lem_6772, core_arithmetic_eq_lem_12574]
  exact T.prop_fld_156 t ⟨flat A.1, A.2⟩

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_le_lem_3338 (t : ℝ) (ht : 0 ≤ t) (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_2456 T n ι) :
    IsCoreArithmeticIffPred94 T n t A ≤ A := by
  rw [← flat.le_iff_le, core_arithmetic_eq_lem_6772]
  exact T.polynomial_rings_le_lem_388 t ht _ hA

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_eq_lem_10808 (t φ : ℝ) (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_2456 T n ι) :
    IsCoreArithmeticIffPred94 T n t A ⊔ IsCoreArithmeticIffPred94 T n φ ((coreArithmeticDef_2718 n T.o).pow ι) =
      IsCoreArithmeticIffPred94 T n t (A ⊔ IsCoreArithmeticIffPred94 T n (φ - t) ((coreArithmeticDef_2718 n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, core_arithmetic_eq_lem_6772, core_arithmetic_eq_lem_17882, core_arithmetic_eq_lem_6772, OrderIso.map_sup,
      core_arithmetic_eq_lem_17882]
  exact T.core_arithmetic_eq_lem_20178 t φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_mem_lem_1184 (φ : ℝ) (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_2456 T n ι) :
    A ⊔ IsCoreArithmeticIffPred94 T n φ ((coreArithmeticDef_2718 n T.o).pow ι) ∈ coreArithmeticDef_140 T.toConvexMeasureNs1682 n ι := by
  rw [core_arithmetic_iff_lem_506, OrderIso.map_sup, core_arithmetic_eq_lem_17882]
  exact T.prop_fld_1992 φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_prop_lem_1668 (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_2456 T n ι)
    (B : (T.toCoreArithmeticNs170.power_2 n).Sub ι)
    (hB : B ∈ coreArithmeticDef_2456 T n ι) : cardDef_14 T.toCoreArithmeticNs3872 n A B = ⨆ φ : ℕ, cardDef_14 T.toCoreArithmeticNs3872 n
      (A ⊔ B ⊔ IsCoreArithmeticIffPred94 T n φ ((coreArithmeticDef_2718 n T.o).pow ι))
          (B ⊔ IsCoreArithmeticIffPred94 T n φ ((coreArithmeticDef_2718 n T.o).pow ι)) := by
  simp only [cardDef_14, OrderIso.map_sup, core_arithmetic_eq_lem_17882]
  rw [← ENNReal.iSup_div, T.card_eq_of_matrix_lem_10 _ hA _ hB]

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_eq_lem_488 (A : ℕ → (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : ∀ k, A k ∈ coreArithmeticDef_140 T.toConvexMeasureNs1682 n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ IsCoreArithmeticIffPred94 T n k ((coreArithmeticDef_2718 n T.o).pow ι)) :
    ∃ B ∈ coreArithmeticDef_2456 T n ι, ∀ k : ℕ, B ⊔ IsCoreArithmeticIffPred94 T n k ((coreArithmeticDef_2718 n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, core_arithmetic_eq_lem_17882]
  refine ⟨flat.symm B, by rw [core_arithmetic_iff_lem_220, OrderIso.apply_symm_apply]; exact hB, fun k =>
      flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, core_arithmetic_eq_lem_17882]
  exact hk k

omit [DecidableEq n] in
theorem tendsto_eq_lem_408 (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_140 T.toConvexMeasureNs1682 n ι) :
    Tendsto (fun φ : ℝ => cardDef_14 T.toCoreArithmeticNs3872 n A (IsCoreArithmeticIffPred94 T n (-φ) ((coreArithmeticDef_2718 n T.o).pow ι)) +
      cardDef_14 T.toCoreArithmeticNs3872 n (IsCoreArithmeticIffPred94 T n φ ((coreArithmeticDef_2718 n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [cardDef_14, core_arithmetic_eq_lem_17882, ← ENNReal.add_div]
  exact (tendsto_card_iff_lem_2 (n := n)).2 (T.tails _ hA)

def Closed2.power_2 : Closed2 where
  toConvexMeasureNs1682 := ConvexMeasureNs1682.power_2 T.toConvexMeasureNs1682 n
  C := coreArithmeticDef_2456 T n
  prop_fld_1106 := core_arithmetic_le_lem_5384 T n
  bot_mem' := matrix_mem_lem_66 T n
  matrix_mem_fld_2 := fun {_ _} [_] [_] t A hA => core_arithmetic_mem_of_matrix_lem_4 T n t A hA
  convex_measure_prop_of_matrix_lem_4 := fun {_ _} [_] [_] t A hA B hB => core_arithmetic_mem_of_matrix_lem_62 T n t A hA B hB
  prop_fld_1370 := fun {_ _} [_] [_] A hA B hB => core_arithmetic_mem_lem_224 T n A hA B hB
  tensorPower := IsCoreArithmeticIffPred94 T n
  submodule_lt_lem_10 := fun t {_} [_] A hA => core_arithmetic_mem_lem_694 T n t A hA
  prop_fld_156 := fun t {_} [_] A => core_arithmetic_eq_lem_16800 T n t A
  polynomial_rings_le_lem_388 := fun t ht {_} [_] A hA => core_arithmetic_le_lem_3338 T n t ht A hA
  core_arithmetic_eq_lem_20178 := fun t φ {_} [_] A hA => core_arithmetic_eq_lem_10808 T n t φ A hA
  prop_fld_1992 := fun φ {_} [_] A hA => core_arithmetic_mem_lem_1184 T n φ A hA
  card_eq_of_matrix_lem_10 := fun {_} [_] A hA B hB => core_arithmetic_prop_lem_1668 T n A hA B hB
  limit := fun {_} [_] A hA h => core_arithmetic_eq_lem_488 T n A hA h
  tails := fun {_} [_] A hA => tendsto_eq_lem_408 T n A hA

def Closed2.coreArithmeticDef_1342 : WittSubspaceNs156 T (Closed2.power_2 T n) n where
  e _ _ := flat
  map t S := by rw [matrix_eq_lem_444]; exact matrix_linear_eq_of_matrix_lem_1364 t S
  comap t S := by rw [matrix_eq_lem_444]; exact matrix_linear_eq_of_matrix_lem_894 t S
  rel S S' := tendsto_card_iff_lem _
  o ι _ := core_arithmetic_mem_lem_1228 ι
  mem _ := Iff.rfl
  tensorPower t _ _ S := core_arithmetic_eq_lem_6772 T n t S
end Closed

theorem core_arithmetic_eq_lem_12676 : IsWittSubspaceExistsPred208 := fun T n _ _ _ => ⟨Closed2.power_2 T n, ⟨Closed2.coreArithmeticDef_1342 T n⟩⟩

end Arithmetic2.AllDegreesForm

end

end

section

open PlacedTensorLiouville
open scoped ENNReal

namespace Arithmetic2.AllDegreesForm

private theorem matrix_lt_lem_130 {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    matrixMatrixDef_176 n (IsCoreArithmeticExistsPred526 ℤ f) = IsCoreArithmeticExistsPred526 ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i =
      f k <;> simp [matrixMatrixDef_176, IsCoreArithmeticExistsPred526, Prod.ext_iff, hj, hi, eq_comm]

private theorem matrix_linear_eq_lem_13730 {M : CoreArithmeticNs170 ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.tensorLiouvilleDef_10 (matrixMatrixDef_176 n (IsCoreArithmeticExistsPred526 ℤ Sum.inl)) ⊓ Y.tensorLiouvilleDef_10 (matrixMatrixDef_176 n (IsCoreArithmeticExistsPred526 ℤ Sum.inr)) =
      (X.convex_measure_eq_lem_4092 Y).map (IsCoreArithmeticExistsPred526 ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [matrix_lt_lem_130, matrix_lt_lem_130]
  ext y
  simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_948,
      CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

section Power
variable {T T' : Closed2} {n : Type} [Fintype n] [DecidableEq n] (h : WittSubspaceNs156 T T' n)
  (a : T.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16))

private def matrixLinearDef_1602 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))

private theorem matrix_linear_eq_lem_8376 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (matrixLinearDef_1602 h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _

private theorem matrix_linear_eq_lem_3066 {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.convex_measure_eq_lem_4092 B) = ((h.e ι S).convex_measure_eq_lem_4092 (h.e κ B)).map
        (IsCoreArithmeticExistsPred526 ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, OrderIso.map_inf, h.comap, h.comap, matrix_linear_eq_lem_13730]

end Power

theorem card_ne_zero_lem_34 : IsWittSubspaceExistsPred44 := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) :=
    fun hS => (h.mem _).1 hS
  refine ⟨{
    app := matrixLinearDef_1602 h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, convex_measure_prop_of_matrix_lem_4 := ?_,
    convex_measure_eq_lem_4092 := ?_, tensorPower := ?_ }, fun g ι _ S => matrix_linear_eq_lem_8376 h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [matrix_linear_eq_lem_8376]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [matrix_linear_eq_lem_8376, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [matrix_linear_eq_lem_8376]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (matrixLinearDef_1602 h a g S) (matrixLinearDef_1602 h a g S')
    rw [matrix_linear_eq_lem_8376, matrix_linear_eq_lem_8376, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [matrix_linear_eq_lem_8376, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [matrix_linear_eq_lem_8376, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [matrix_linear_eq_lem_8376, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [matrix_linear_eq_lem_8376, OrderIso.map_inf, h.comap]
    exact a.convex_measure_prop_of_matrix_lem_4 g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [matrix_linear_eq_lem_8376, matrix_linear_eq_lem_3066]
    rw [a.map g _ _ (T.prop_fld_1370 _ (hC hS) _ (hC hB)), a.convex_measure_eq_lem_4092 g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [matrix_linear_eq_lem_8376, h.tensorPower]
    exact a.tensorPower g t _ (hC hS)

end Arithmetic2.AllDegreesForm

end

namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

section
variable {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : WittSubspaceNs622 A.toConvexMeasureNs210 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

private theorem witt_subspace_eq_zero_of_prime_lem_4 (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (matrix_linear_eq_lem_7668 : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) :
        A.matrixMatrixPrimeDef p (matrixDef_444 ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := witt_subspace_eq_of_prime_lem_10 E S p hx hy0
  rw [← hy, padic_val_finrank_eq_of_prime_lem E S p hm, padicValInt.eq_zero_of_not_dvd matrix_linear_eq_lem_7668] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1

private theorem witt_subspace_eq_of_prime_lem_106 (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.matrixMatrixPrimeDef p (matrixDef_444 ω ι (x ^ k)) (E.st.e ι S) =
        k * A.matrixMatrixPrimeDef p (matrixDef_444 ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := padic_val_finrank_eq_of_prime_lem E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, witt_subspace_eq_of_prime_lem_10 E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end

theorem witt_subspace_eq_lem_1892 : IsWittSubspaceEqPred1268 := by
  intro char IsCombinatoricsGraphIffPred16 A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.matrixMatrixPrimeDef ℓ (matrixDef_444 ω ι a) (E.st.e ι S) = _
  have hw : A.ConvexMeasureNs104 (E.st.e ι S) := (IsCombinatoricsGraphIffPred16 A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have h_log_lt_hyp_50 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, h_mem_hyp_1648, hβ⟩ := matrix_linear_exists_of_prime_lem_2 (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have h_ne_zero_hyp_1696 : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := witt_subspace_eq_zero_of_prime_lem_4 E S ℓ h_ne_zero_hyp_1696 hm h_mem_hyp_1648 hβ
  have h_ne_zero_hyp_190 : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have h_dvd_hyp_226 : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.matrixMatrixPrimeDef p (matrixDef_444 ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine witt_subspace_eq_zero_of_prime_lem_4 E S p hα0 h_ne_zero_hyp_190 ?_ h_dvd_hyp_226
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have h_dvd_hyp_122 : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := h_dvd_hyp_226
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank,
      pow_mul]
  have h_finrank_dvd_hyp : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 h_dvd_hyp_122
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 h_finrank_dvd_hyp
  have h_padic_val_hyp : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have h_abs_hyp_72 : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have h_step_hyp_38832 : logNorm α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [logNorm, artinGaloisDef, h_abs_hyp_72, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)),
        Real.log_pow]
  have hτ := finrank_eq_lem_166 E S char hw hα0
  rw [MatrixLinearNs110.tau_2, tsum_eq_single ℓ (fun p
      hp => by rw [MatrixLinearNs110.matrix_ne_lem_22, tα p hp, ENNReal.toReal_zero, mul_zero]),
    MatrixLinearNs110.matrix_ne_lem_22, h_step_hyp_38832] at hτ
  have hα' : (A.matrixMatrixPrimeDef ℓ (matrixDef_444 ω ι α) (E.st.e ι S)).toReal = j * ConvexMeasureNs826.matrixLinearDef_900 S := by
    field_simp at hτ
    nlinarith [hτ]
  have deriv_coeff_nat_deg_le_lem_6 := witt_subspace_eq_of_prime_lem_106 E S ℓ ha h
  rw [hab, witt_subspace_eq_of_prime_lem_10 E S ℓ hα0 h_ne_zero_hyp_1696, tβ, add_zero] at deriv_coeff_nat_deg_le_lem_6
  have h_eq_hyp_6764 : (h : ℝ) * (A.matrixMatrixPrimeDef ℓ (matrixDef_444 ω ι a) (E.st.e ι S)).toReal = j * ConvexMeasureNs826.matrixLinearDef_900 S := by
    rw [← hα', deriv_coeff_nat_deg_le_lem_6, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have h_not_hyp_44 : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
          RingOfIntegers.rank]
    exact h_mem_hyp_1648 ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have h_ne_zero_hyp_90 : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have core_arithmetic_eq_lem_15176 : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 h_ne_zero_hyp_1696), h_padic_val_hyp,
      padicValInt.eq_zero_of_not_dvd h_not_hyp_44, add_zero, padicValInt, Int.natAbs_pow,
      padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.matrixMatrixPrimeDef ℓ (matrixDef_444 ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * ConvexMeasureNs826.matrixLinearDef_900 S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast core_arithmetic_eq_lem_15176
    apply mul_left_cancel₀ hh'.ne'
    rw [h_eq_hyp_6764, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (witt_subspace_ne_of_prime_lem_4 E S hw ℓ a)]

end Arithmetic2.AllDegreesForm
