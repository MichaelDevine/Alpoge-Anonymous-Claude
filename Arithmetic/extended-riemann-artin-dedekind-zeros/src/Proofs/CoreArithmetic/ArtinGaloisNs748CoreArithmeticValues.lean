module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart41
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart53
import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville

variable (T : Closed2)

def CoreArithmeticValuesNs (Λ : T.Sub Unit) : Prop := Λ ∈ T.L Unit ∧ ∃ φ, T.Bounded2 Λ φ

namespace Closed2

variable {T} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

theorem core_arithmetic_mem_lem_82 : T.o ∈ T.C Unit := by
  have h := T.prop_fld_1106 Unit (T.matrix_mem_lem_52 Unit)
  rwa [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] at h

theorem core_arithmetic_exists_lem_292 (h : CoreArithmeticValuesNs T Λ) : ∃ ψ, 0 ≤ ψ ∧ T.Bounded2 Λ ψ := by
  obtain ⟨φ, h1, h2⟩ := h.2
  refine ⟨max φ 0, le_max_right _ _, ?_, ?_⟩
  · exact (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (le_max_left φ 0) core_arithmetic_mem_lem_82).trans h1
  · exact h2.trans (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (neg_le_neg (le_max_left φ 0)) core_arithmetic_mem_lem_82)

theorem core_arithmetic_le_lem_3386 (hΛ : Λ ∈ T.L Unit) {ψ : ℝ} (hb : T.Bounded2 Λ ψ) (a : ℝ) :
    T.tensorPower (a + ψ) (T.o.pow ι) ≤ T.tensorPower a (Λ.pow ι) := by
  have h_mem_hyp_2918 : T.o.pow ι ∈ T.C ι := T.prop_fld_1106 ι (T.matrix_mem_lem_52 ι)
  have h_mem_hyp_3262 : Λ.pow ι ∈ T.C ι := T.prop_fld_1106 ι (ConvexMeasureNs1682.witt_subspace_mem_of_witt_lem hΛ)
  rw [PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 a ψ h_mem_hyp_2918]
  refine (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 a (T.submodule_lt_lem_10 ψ _ h_mem_hyp_2918) h_mem_hyp_3262).mpr ?_
  rw [PlacedTensorLiouville.Closed2.convex_measure_eq_lem_7308 ψ core_arithmetic_mem_lem_82]
  exact PlacedTensorLiouville.CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 hb.1

theorem core_arithmetic_le_lem_3356 (hΛ : Λ ∈ T.L Unit) {ψ : ℝ} (hb : T.Bounded2 Λ ψ) (a : ℝ) :
    T.tensorPower a (Λ.pow ι) ≤ T.tensorPower (a - ψ) (T.o.pow ι) := by
  have h_mem_hyp_2918 : T.o.pow ι ∈ T.C ι := T.prop_fld_1106 ι (T.matrix_mem_lem_52 ι)
  have h_mem_hyp_3262 : Λ.pow ι ∈ T.C ι := T.prop_fld_1106 ι (ConvexMeasureNs1682.witt_subspace_mem_of_witt_lem hΛ)
  rw [sub_eq_add_neg, PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 a (-ψ) h_mem_hyp_2918]
  refine (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 a h_mem_hyp_3262 (T.submodule_lt_lem_10 (-ψ) _ h_mem_hyp_2918)).mpr ?_
  rw [PlacedTensorLiouville.Closed2.convex_measure_eq_lem_7308 (-ψ) core_arithmetic_mem_lem_82]
  exact PlacedTensorLiouville.CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 hb.2

theorem convex_measure_mem_lem_88 (h : CoreArithmeticValuesNs T Λ) (ι : Type) [Fintype ι] : Λ.pow ι ∈ T.L ι :=
  ConvexMeasureNs1682.witt_subspace_mem_of_witt_lem h.1

theorem core_arithmetic_ne_lem_4 (h : CoreArithmeticValuesNs T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    T.rel A (Λ.pow ι) ≠ ∞ ∧ T.rel (Λ.pow ι) A ≠ ∞ :=
  ⟨ConvexMeasureNs1682.core_arithmetic_ne_of_matrix_lem ⟨A, hA⟩ ⟨_, convex_measure_mem_lem_88 h ι⟩, ConvexMeasureNs1682.core_arithmetic_ne_of_matrix_lem ⟨_, convex_measure_mem_lem_88 h ι⟩ ⟨A, hA⟩⟩

theorem card_le_lem_1194 (s : ℝ) {A : T.Sub ι} (hA : A ∈ T.L ι) : (T.shift s ι ⟨A, hA⟩).1 = T.tensorPower (-s) A := by
  rw [T.prop_fld_156 (-s) ⟨A, hA⟩, neg_neg]

theorem card_le_lem_312 (h : CoreArithmeticValuesNs T Λ) (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    Λ.pow ι ≤ (T.shift s ι ⟨_, convex_measure_mem_lem_88 h ι⟩).1 ∧
      T.rel (T.shift s ι ⟨_, convex_measure_mem_lem_88 h ι⟩).1 (Λ.pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  have hP := convex_measure_mem_lem_88 h ι
  have h_step_hyp_33864 : Λ.pow ι ∈ T.C ι := T.prop_fld_1106 ι hP
  have hle : Λ.pow ι ≤ (T.shift s ι ⟨_, hP⟩).1 := by
    rw [card_le_lem_1194 s hP]
    have e : T.tensorPower s (T.tensorPower (-s) (Λ.pow ι)) = Λ.pow ι := by
      rw [← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 s (-s) h_step_hyp_33864, add_neg_cancel, PlacedTensorLiouville.Closed2.convex_measure_mem_lem_46 h_step_hyp_33864]
    calc Λ.pow ι = T.tensorPower s (T.tensorPower (-s) (Λ.pow ι)) := e.symm
      _ ≤ T.tensorPower (-s) (Λ.pow ι) := T.polynomial_rings_le_lem_388 s hs _ (T.submodule_lt_lem_10 (-s) _ h_step_hyp_33864)
  refine ⟨hle, ?_⟩
  have h1 := ConvexMeasureNs1682.matrix_eq_zero_lem_186 (T.shift s ι ⟨_, hP⟩) ⟨_, hP⟩
  have h2 := ConvexMeasureNs1682.card_abs_eq_lem_18 (N := T.toConvexMeasureNs1682) (ι := ι) s ⟨_, hP⟩
  have h3 : T.rel (Λ.pow ι) (T.shift s ι ⟨_, hP⟩).1 = 0 := T.convex_measure_eq_zero_lem_766 hle
  have coeff_ne_zero_of_val_lem := ConvexMeasureNs1682.core_arithmetic_ne_of_matrix_lem (T.shift s ι ⟨_, hP⟩) ⟨_, hP⟩
  have h4 : (T.rel (T.shift s ι ⟨_, hP⟩).1 (Λ.pow ι)).toReal = s * Fintype.card ι := by
    have h_eq_hyp_8490 : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (T.shift s ι ⟨_, hP⟩).1 - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (Λ.pow ι) =
        (T.rel (T.shift s ι ⟨_, hP⟩).1 (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) (T.shift s ι ⟨_, hP⟩).1).toReal :=
      h1
    rw [h2, h3, ENNReal.toReal_zero] at h_eq_hyp_8490
    linarith
  rw [← h4, ENNReal.ofReal_toReal coeff_ne_zero_of_val_lem]

theorem core_arithmetic_eq_lem_23682 (h : CoreArithmeticValuesNs T Λ) (t φ : ℝ) {S : T.Sub ι} (hS : S ∈ T.C ι) :
    T.tensorPower t S ⊔ T.tensorPower φ (Λ.pow ι) = T.tensorPower t (S ⊔ T.tensorPower (φ - t) (Λ.pow ι)) := by
  have h_step_hyp_33864 : Λ.pow ι ∈ T.C ι := T.prop_fld_1106 ι (convex_measure_mem_lem_88 h ι)
  rw [PlacedTensorLiouville.Closed2.convex_measure_eq_lem_2176 t hS (T.submodule_lt_lem_10 _ _ h_step_hyp_33864), ← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 t (φ - t) h_step_hyp_33864,
    show t + (φ - t) = φ by ring]

theorem core_arithmetic_mem_lem_736 (h : CoreArithmeticValuesNs T Λ) (φ : ℝ) {S : T.Sub ι} (hS : S ∈ T.C ι) :
    S ⊔ T.tensorPower φ (Λ.pow ι) ∈ T.L ι := by
  obtain ⟨ψ, -, hb⟩ := core_arithmetic_exists_lem_292 h
  have hW := T.prop_fld_1992 (φ + ψ) S hS
  have h_eq_zero_hyp_102 : T.tensorPower φ (Λ.pow ι) ∈ T.L ι := PlacedTensorLiouville.Closed2.tendsto_mem_lem_8 φ (convex_measure_mem_lem_88 h ι)
  have heq : S ⊔ T.tensorPower φ (Λ.pow ι) = (S ⊔ T.tensorPower (φ + ψ) (T.o.pow ι)) ⊔ T.tensorPower φ (Λ.pow ι) := by
    rw [sup_assoc, sup_eq_right.mpr (core_arithmetic_le_lem_3386 h.1 hb φ)]
  rw [heq]
  exact Sublattice.sup_mem hW h_eq_zero_hyp_102

theorem core_arithmetic_le_lem_3292 (S S' : T.Sub ι) {A A' : T.Sub ι} (hA : A ≤ A') :
    T.rel (S ⊔ S' ⊔ A') (S' ⊔ A') ≤ T.rel (S ⊔ S' ⊔ A) (S' ⊔ A) := by
  have h := CoreArithmeticNs3730.convex_measure_le_lem_2880 _ (S ⊔ S' ⊔ A) (S' ⊔ A) A'
  rwa [sup_assoc (S ⊔ S') A A', sup_assoc S' A A', sup_eq_right.mpr hA] at h

theorem core_arithmetic_prop_lem_1728 (h : CoreArithmeticValuesNs T Λ) {S : T.Sub ι} (hS : S ∈ T.C ι) {S' : T.Sub ι}
    (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ φ : ℕ, T.rel (S ⊔ S' ⊔ T.tensorPower φ (Λ.pow ι)) (S' ⊔ T.tensorPower φ (Λ.pow ι)) := by
  obtain ⟨ψ, -, hb⟩ := core_arithmetic_exists_lem_292 h
  have h_mem_hyp_2918 : T.o.pow ι ∈ T.C ι := T.prop_fld_1106 ι (T.matrix_mem_lem_52 ι)
  rw [T.card_eq_of_matrix_lem_10 S hS S' hS']
  refine le_antisymm (iSup_le fun m => ?_) (iSup_le fun n => ?_)
  · refine le_iSup_of_le (m + ⌈ψ⌉₊) (core_arithmetic_le_lem_3292 S S' ?_)
    refine (core_arithmetic_le_lem_3356 h.1 hb _).trans (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 ?_ h_mem_hyp_2918)
    have := Nat.le_ceil ψ
    push_cast
    linarith
  · refine le_iSup_of_le ⌈(n : ℝ) + ψ⌉₊ (core_arithmetic_le_lem_3292 S S' ?_)
    exact (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (Nat.le_ceil _) h_mem_hyp_2918).trans (core_arithmetic_le_lem_3386 h.1 hb _)

theorem core_arithmetic_eq_lem_3324 (h : CoreArithmeticValuesNs T Λ) (S : ℕ → T.Sub ι) (hL : ∀ n, S n ∈ T.L ι)
    (hS : ∀ n, S n = S (n + 1) ⊔ T.tensorPower n (Λ.pow ι)) :
    ∃ A ∈ T.C ι, ∀ n : ℕ, A ⊔ T.tensorPower n (Λ.pow ι) = S n := by
  obtain ⟨ψ, -, hb⟩ := core_arithmetic_exists_lem_292 h
  have h_mem_hyp_2918 : T.o.pow ι ∈ T.C ι := T.prop_fld_1106 ι (T.matrix_mem_lem_52 ι)
  have h_step_hyp_33864 : Λ.pow ι ∈ T.C ι := T.prop_fld_1106 ι (convex_measure_mem_lem_88 h ι)
  set k := ⌈ψ⌉₊ with hk
  have h_step_hyp_23098 : ψ ≤ k := Nat.le_ceil ψ
  have key : ∀ m : ℕ, T.tensorPower ((m + k : ℕ) : ℝ) (Λ.pow ι) ≤ T.tensorPower (m : ℝ) (T.o.pow ι) := fun m =>
    (core_arithmetic_le_lem_3356 h.1 hb _).trans (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by push_cast; linarith) h_mem_hyp_2918)
  have low : ∀ n : ℕ, T.tensorPower ((n + k : ℕ) : ℝ) (T.o.pow ι) ≤ T.tensorPower (n : ℝ) (Λ.pow ι) := fun n =>
    (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by push_cast; linarith) h_mem_hyp_2918).trans (core_arithmetic_le_lem_3386 h.1 hb _)
  have hmem : ∀ m : ℕ, S (m + k) ⊔ T.tensorPower (m : ℝ) (T.o.pow ι) ∈ T.L ι := fun m =>
    Sublattice.sup_mem (hL _) (PlacedTensorLiouville.Closed2.tendsto_mem_lem_8 _ (T.matrix_mem_lem_52 ι))
  have core_arithmetic_exists_lem_630 : ∀ m : ℕ, S (m + k) ⊔ T.tensorPower (m : ℝ) (T.o.pow ι) =
      S (m + 1 + k) ⊔ T.tensorPower ((m + 1 : ℕ) : ℝ) (T.o.pow ι) ⊔ T.tensorPower (m : ℝ) (T.o.pow ι) := by
    intro m
    have hm1 : T.tensorPower ((m + 1 : ℕ) : ℝ) (T.o.pow ι) ≤ T.tensorPower (m : ℝ) (T.o.pow ι) :=
      PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by push_cast; linarith) h_mem_hyp_2918
    rw [show m + 1 + k = m + k + 1 by omega, hS (m + k),
      sup_assoc (S (m + k + 1)) (T.tensorPower ((m + k : ℕ) : ℝ) (Λ.pow ι)), sup_eq_right.mpr (key m),
      sup_assoc (S (m + k + 1)) (T.tensorPower ((m + 1 : ℕ) : ℝ) (T.o.pow ι)), sup_eq_right.mpr hm1]
  obtain ⟨A, hA, h_sum_mem_hyp_72⟩ := T.limit (fun m => S (m + k) ⊔ T.tensorPower (m : ℝ) (T.o.pow ι)) hmem core_arithmetic_exists_lem_630
  have h_le_hyp_9800 : ∀ n j : ℕ, S n = S (n + j) ⊔ T.tensorPower (n : ℝ) (Λ.pow ι) := by
    intro n j
    induction j with
    | zero =>
      rw [Nat.add_zero, eq_comm, sup_eq_left]
      rw [hS n]
      exact le_sup_right
    | succ j ih =>
      have hj : T.tensorPower ((n + j : ℕ) : ℝ) (Λ.pow ι) ≤ T.tensorPower (n : ℝ) (Λ.pow ι) :=
        PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by push_cast; linarith) h_step_hyp_33864
      rw [ih, hS (n + j), sup_assoc, sup_eq_right.mpr hj, Nat.add_assoc]
  refine ⟨A, hA, fun n => ?_⟩
  have hlo := low n
  calc A ⊔ T.tensorPower (n : ℝ) (Λ.pow ι)
      = A ⊔ (T.tensorPower ((n + k : ℕ) : ℝ) (T.o.pow ι) ⊔ T.tensorPower (n : ℝ) (Λ.pow ι)) := by
        rw [sup_eq_right.mpr hlo]
    _ = (A ⊔ T.tensorPower ((n + k : ℕ) : ℝ) (T.o.pow ι)) ⊔ T.tensorPower (n : ℝ) (Λ.pow ι) := (sup_assoc _ _ _).symm
    _ = (S (n + k + k) ⊔ T.tensorPower ((n + k : ℕ) : ℝ) (T.o.pow ι)) ⊔ T.tensorPower (n : ℝ) (Λ.pow ι) := by
        rw [h_sum_mem_hyp_72 (n + k)]
    _ = S (n + k + k) ⊔ T.tensorPower (n : ℝ) (Λ.pow ι) := by
        rw [sup_assoc, sup_eq_right.mpr hlo]
    _ = S n := by
        rw [show n + k + k = n + (k + k) by omega]
        exact (h_le_hyp_9800 n (k + k)).symm

theorem tendsto_eq_lem_366 (h : CoreArithmeticValuesNs T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.rel A (T.tensorPower (-φ) (Λ.pow ι)) + T.rel (T.tensorPower φ (Λ.pow ι)) A) atTop (𝓝 0) := by
  obtain ⟨ψ, -, hb⟩ := core_arithmetic_exists_lem_292 h
  have hg := (T.tails A hA).comp (tendsto_atTop_add_const_right atTop (-ψ) tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => zero_le) ?_
  intro φ
  simp only [Function.comp, id]
  refine add_le_add (MatrixLinearNs938.convex_measure_le_lem_3936 _ A ?_) (MatrixLinearNs938.convex_measure_le_lem_2076 _ ?_ A)
  · have e := core_arithmetic_le_lem_3386 (ι := ι) h.1 hb (-φ)
    rwa [show -φ + ψ = -(φ + -ψ) by ring] at e
  · have e := core_arithmetic_le_lem_3356 (ι := ι) h.1 hb φ
    rwa [sub_eq_add_neg] at e

end Closed2

def _root_.PlacedTensorLiouville.Closed2.core_arithmetic_prop_lem_1400 (T : Closed2) (Λ : T.Sub Unit) (h : CoreArithmeticValuesNs T Λ) : Closed2 :=
  { T with
    o := Λ
    matrix_mem_lem_52 := fun ι _ => Closed2.convex_measure_mem_lem_88 h ι
    fin := fun _ hA => Closed2.core_arithmetic_ne_lem_4 h hA
    prop_fld_1018 := fun s ι _ hs => Closed2.card_le_lem_312 h s ι hs
    core_arithmetic_eq_lem_20178 := fun t φ _ _ _ hS => Closed2.core_arithmetic_eq_lem_23682 h t φ hS
    prop_fld_1992 := fun φ _ _ _ hS => Closed2.core_arithmetic_mem_lem_736 h φ hS
    card_eq_of_matrix_lem_10 := fun _ hS _ hS' => Closed2.core_arithmetic_prop_lem_1728 h hS hS'
    limit := fun S hL hS => Closed2.core_arithmetic_eq_lem_3324 h S hL hS
    tails := fun _ hA => Closed2.tendsto_eq_lem_366 h hA }

namespace Closed2

variable {T} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

@[simp] theorem core_arithmetic_eq_lem_10508 (h : CoreArithmeticValuesNs T Λ) : (T.core_arithmetic_prop_lem_1400 Λ h).o = Λ := rfl

@[simp] theorem core_arithmetic_eq_lem_9738 (h : CoreArithmeticValuesNs T Λ) : (T.core_arithmetic_prop_lem_1400 Λ h).L ι = T.L ι := rfl

@[simp] theorem core_arithmetic_eq_lem_9088 (h : CoreArithmeticValuesNs T Λ) : (T.core_arithmetic_prop_lem_1400 Λ h).C ι = T.C ι := rfl

@[simp] theorem core_arithmetic_eq_lem_25040 (h : CoreArithmeticValuesNs T Λ) (t : ℝ) (S : T.Sub ι) : (T.core_arithmetic_prop_lem_1400 Λ h).tensorPower t S = T.tensorPower t S := rfl

@[simp] theorem card_eq_lem_466 (h : CoreArithmeticValuesNs T Λ) (S S' : T.Sub ι) : (T.core_arithmetic_prop_lem_1400 Λ h).rel S S' = T.rel S S' := rfl

theorem card_eq_lem_220 (U : T.Sub Unit) :
    T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (U.pow ι) = Fintype.card ι * T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 U := by
  simp only [ConvexMeasureNs1682.convex_measure_eq_lem_7024, PlacedTensorLiouville.Closed2.matrix_mem_lem_262]
  rw [CoreArithmeticNs3730.card_eq_lem_648, CoreArithmeticNs3730.card_eq_lem_648, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]
  ring

theorem card_eq_lem_20 (h : CoreArithmeticValuesNs T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    (T.core_arithmetic_prop_lem_1400 Λ h).toConvexMeasureNs1682.convex_measure_eq_lem_7024 A = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 A - Fintype.card ι * T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 Λ := by
  have h1 := ConvexMeasureNs1682.matrix_eq_zero_lem_186 (N := T.toConvexMeasureNs1682) ⟨A, hA⟩ ⟨_, convex_measure_mem_lem_88 h ι⟩
  have h2 := card_eq_lem_220 (T := T) (ι := ι) Λ
  show (T.rel A (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) A).toReal = _
  have h_eq_hyp_8490 : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 A - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (Λ.pow ι) =
      (T.rel A (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) A).toReal := h1
  linarith

end Closed2

end ArtinDedekindLSeries.ArtinGaloisNs748
