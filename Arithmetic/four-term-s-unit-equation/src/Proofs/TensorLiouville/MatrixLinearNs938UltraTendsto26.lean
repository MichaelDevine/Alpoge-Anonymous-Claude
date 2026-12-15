module

public import Proofs.CoreArithmetic.MatrixLinearNs938ExtendCongr

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs938
universe u
open CoreArithmeticNs170

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section Ultra
variable {I : Type} (𝒰 : Ultrafilter I)

def tendstoDef_26 (a : I → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map a).lim

theorem tendsto_eq_lem_214 (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (tendstoDef_26 𝒰 a)) := (𝒰.map a).le_nhds_lim

theorem tensor_liouville_eq_lem_642 (c : ℝ≥0∞) : tendstoDef_26 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendsto_eq_lem_214 𝒰 _) tendsto_const_nhds

theorem tensor_liouville_eq_lem_476 (a b : I → ℝ≥0∞) : tendstoDef_26 𝒰 (fun i => a i + b i) = tendstoDef_26 𝒰 a + tendstoDef_26 𝒰 b :=
  tendsto_nhds_unique (tendsto_eq_lem_214 𝒰 _) ((tendsto_eq_lem_214 𝒰 a).add (tendsto_eq_lem_214 𝒰 b))

variable (M : I → CoreArithmeticNs3730.{u} R)

def IsTensorLiouvilleEqPred60 {ι : Type} [Fintype ι] (X Y : (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Sub ι) : ℝ≥0∞ :=
  tendstoDef_26 𝒰 fun i => (M i).rel (matrixLinearDef_948 X i) (matrixLinearDef_948 Y i)

theorem tensor_liouville_eq_lem_184 (S T : ∀ i, (M i).toCoreArithmeticNs170.Sub ι) :
    IsTensorLiouvilleEqPred60 𝒰 M (IsSubmoduleIffPred52 S) (IsSubmoduleIffPred52 T) = tendstoDef_26 𝒰 fun i => (M i).rel (S i) (T i) := by
  rw [IsTensorLiouvilleEqPred60, matrix_linear_eq_lem_2384, matrix_linear_eq_lem_2384]

theorem sum_eq_lem_1024 : ConvexMeasureStruct74 (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170) (IsTensorLiouvilleEqPred60 𝒰 M) where
  convex_measure_eq_zero_lem_766 {_ _ X Y} h := by
    obtain ⟨S, rfl⟩ := bij_eq_lem_42.2 X
    obtain ⟨T, rfl⟩ := bij_eq_lem_42.2 Y
    simp only [tensor_liouville_eq_lem_184, fun i => (M i).convex_measure_eq_zero_lem_766 (matrix_linear_iff_lem_296.1 h i), tensor_liouville_eq_lem_642]
  prop_fld_2318 X Y := by
    obtain ⟨S, rfl⟩ := bij_eq_lem_42.2 X
    obtain ⟨T, rfl⟩ := bij_eq_lem_42.2 Y
    simp only [← matrix_linear_eq_lem_8580, tensor_liouville_eq_lem_184, Pi.inf_apply, CoreArithmeticNs3730.prop_fld_2318]
  rel_add {_ _ X Y Z} h h' := by
    obtain ⟨S, rfl⟩ := bij_eq_lem_42.2 X
    obtain ⟨T, rfl⟩ := bij_eq_lem_42.2 Y
    obtain ⟨U, rfl⟩ := bij_eq_lem_42.2 Z
    simp only [tensor_liouville_eq_lem_184, fun i => (M i).rel_add (matrix_linear_iff_lem_296.1 h i) (matrix_linear_iff_lem_296.1 h' i), tensor_liouville_eq_lem_476]
  rel_map t X Y := by
    obtain ⟨S, rfl⟩ := bij_eq_lem_42.2 X
    obtain ⟨T, rfl⟩ := bij_eq_lem_42.2 Y
    simp only [← matrix_eq_lem_1476, ← matrix_linear_eq_of_matrix_lem_1148, ← matrix_linear_eq_lem_7894, tensor_liouville_eq_lem_184, Pi.sup_apply, CoreArithmeticNs3730.rel_map]

def tensorLiouvilleDef_86 : CoreArithmeticNs3730.{u} R := .convexMeasureDef_16 _ (IsTensorLiouvilleEqPred60 𝒰 M) (sum_eq_lem_1024 𝒰 M)
end Ultra

section Closure
variable {M : CoreArithmeticNs170.{u} R} {Q : CoreArithmeticNs3730.{u} R} (φ : M.Hom Q.toCoreArithmeticNs170)

theorem tensor_liouville_eq_lem_846 : ConvexMeasureStruct74 M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) where
  convex_measure_eq_zero_lem_766 h := Q.convex_measure_eq_zero_lem_766 (φ.mono h)
  prop_fld_2318 A B := by rw [φ.matrix_linear_eq_lem_1646, Q.prop_fld_2318]
  rel_add h h' := Q.rel_add (φ.mono h) (φ.mono h')
  rel_map t A B := by rw [φ.matrix_linear_eq_lem_1716, φ.core_arithmetic_eq_lem_4674, φ.matrix_fld_26, Q.rel_map]

def TensorLiouvilleNs88 (X : Q.toCoreArithmeticNs170.Sub ι) : Prop := ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def IsSubmoduleAbsIffPred4 (ι : Type) : Set (Submodule R (ι → Q.W)) := {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], TensorLiouvilleNs88 φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem tensor_liouville_iff_lem_62 [i : Fintype ι] {X : Q.toCoreArithmeticNs170.Sub ι} : X.1 ∈ IsSubmoduleAbsIffPred4 φ ι ↔ TensorLiouvilleNs88 φ X :=
  ⟨fun h => h.2, fun h => ⟨X.2, fun {j} => by cases Subsingleton.elim i j; exact h⟩⟩

theorem tensor_liouville_eq_lem_112 (A : M.Sub ι) : TensorLiouvilleNs88 φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem tensor_liouville_prop_lem_134 : SubmoduleStruct54 R Q.W (IsSubmoduleAbsIffPred4 φ) where
  bot_mem ι _ := (tensor_liouville_iff_lem_62 (X := ⊥)).2 (by simpa using tensor_liouville_eq_lem_112 φ (⊥ : M.Sub ι))
  inf_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (tensor_liouville_iff_lem_62 (X := ⟨_, hX⟩ ⊓ ⟨_, hY⟩)).2 ⟨fun n => A n ⊓ B n, by simpa using tendsto_eq_lem_8 hA hB⟩
  sup_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (tensor_liouville_iff_lem_62 (X := ⟨_, hX⟩ ⊔ ⟨_, hY⟩)).2 ⟨fun n => A n ⊔ B n, by simpa using tendsto_eq_lem_4 hA hB⟩
  map_mem t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (tensor_liouville_iff_lem_62 (X := Sub.map t ⟨_, hX⟩)).2
      ⟨fun n => (A n).map t, by simpa only [φ.core_arithmetic_eq_lem_4674] using matrix_tendsto_eq_lem t hA⟩
  polynomial_rings_mem_lem_380 t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (tensor_liouville_iff_lem_62 (X := Sub.tensorLiouvilleDef_10 t ⟨_, hX⟩)).2
      ⟨fun n => (A n).tensorLiouvilleDef_10 t, by simpa only [φ.matrix_fld_26] using tendsto_eq_of_matrix_lem t hA⟩

def tensorLiouvilleDef_96 : CoreArithmeticNs170.{u} R := .convexMeasureDef_16 Q.W (IsSubmoduleAbsIffPred4 φ) (tensor_liouville_prop_lem_134 φ)

def tensorLiouvilleDef_50 : (tensorLiouvilleDef_96 φ).Hom Q.toCoreArithmeticNs170 where
  app _ _ :=
    { toFun X := ⟨X.1, X.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  core_arithmetic_eq_lem_4674 _ _ := rfl
  matrix_fld_26 _ _ := rfl

def tensorLiouvilleDef_72 : M.Hom (tensorLiouvilleDef_96 φ) where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, tensor_liouville_iff_lem_62.2 (tensor_liouville_eq_lem_112 φ A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.matrix_linear_eq_lem_1716 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.matrix_linear_eq_lem_1646 A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.matrix_linear_eq_lem_13016 (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.matrix_linear_eq_lem_9968 (ι := ι)) :) }
  core_arithmetic_eq_lem_4674 t A := Subtype.ext (congrArg Subtype.val (φ.core_arithmetic_eq_lem_4674 t A) :)
  matrix_fld_26 t A := Subtype.ext (congrArg Subtype.val (φ.matrix_fld_26 t A) :)

def IsTensorLiouvilleExistsPred36 : CoreArithmeticNs3730.{u} R := .convexMeasureDef_16 (tensorLiouvilleDef_96 φ) _ (tensor_liouville_eq_lem_846 (tensorLiouvilleDef_50 φ))

theorem polynomial_rings_prop_of_mvpoly_poly_lem_470 (X : (IsTensorLiouvilleExistsPred36 φ).toCoreArithmeticNs170.Sub ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A, edist (φ.app ι A) ((tensorLiouvilleDef_50 φ).app ι X) < ε := by
  obtain ⟨A, hA⟩ := (tensor_liouville_iff_lem_62 (X := (tensorLiouvilleDef_50 φ).app ι X)).1 X.2
  exact ((EMetric.tendsto_nhds.1 hA ε hε).exists).elim fun n hn => ⟨A n, hn⟩

theorem tensor_liouville_prop_of_tendsto_lem_2 {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans (h.comp tendsto_snd).uniformity_symm

theorem tensor_liouville_prop_of_tendsto_lem_14 (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (IsTensorLiouvilleExistsPred36 φ).CompleteVarieties :=
  core_arithmetic_prop_of_tendsto_lem_18 fun ι _ X hX => by
    choose A hA using fun n : ℕ => polynomial_rings_prop_of_mvpoly_poly_lem_470 φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    have sum_ne_zero_of_abs_lem : Tendsto (fun n => (φ.app ι (A n), (tensorLiouvilleDef_50 φ).app ι (X n))) atTop (uniformity _) :=
      uniformity_basis_edist.tendsto_right_iff.2 fun ε hε =>
        (ENNReal.tendsto_inv_nat_nhds_zero.eventually_lt_const hε).mono fun n hn => (hA n).trans hn
    have hX' : CauchySeq fun n => (tensorLiouvilleDef_50 φ).app ι (X n) := core_arithmetic_iff_lem_8.2 (core_arithmetic_iff_lem_8.1 hX :)
    obtain ⟨Y, hY⟩ := h ι A (tensor_liouville_prop_of_tendsto_lem_2 hX' sum_ne_zero_of_abs_lem)
    exact ⟨⟨Y.1, tensor_liouville_iff_lem_62.2 ⟨A, hY⟩⟩, tendsto_iff_lem_6.2 (tendsto_iff_lem_6.1 (hY.congr_uniformity sum_ne_zero_of_abs_lem) :)⟩
end Closure

def prod_eq_lem_8 (𝒰 : Ultrafilter ℕ) (M : CoreArithmeticNs3730.{u} R) : M.toCoreArithmeticNs170.Hom (tensorLiouvilleDef_86 𝒰 fun _ => M).toCoreArithmeticNs170 :=
  Hom.matrixLinearDef_1438 fun _ => Hom.polynomial_rings_eq_lem_6 M.toCoreArithmeticNs170

theorem tensor_liouville_eq_lem_872 (𝒰 : Ultrafilter ℕ) (M : CoreArithmeticNs3730.{u} R) (A B : M.toCoreArithmeticNs170.Sub ι) :
    (tensorLiouvilleDef_86 𝒰 fun _ => M).rel ((prod_eq_lem_8 𝒰 M).app ι A) ((prod_eq_lem_8 𝒰 M).app ι B) = M.rel A B :=
  (tensor_liouville_eq_lem_184 𝒰 (fun _ => M) _ _).trans (tensor_liouville_eq_lem_642 𝒰 _)

theorem tendsto_prop_lem_14 {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : CoreArithmeticNs3730.{u} R}
    {A : ℕ → M.toCoreArithmeticNs170.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (tensorLiouvilleDef_86 𝒰 fun _ => M).toCoreArithmeticNs170.Sub ι) (fun n => (prod_eq_lem_8 𝒰 M).app ι (A n)) atTop
      (𝓝 (IsSubmoduleIffPred52 A)) := by
  refine tendsto_iff_lem_6.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := EMetric.cauchySeq_iff.1 hA ε hε
  refine (eventually_ge_atTop k).mono fun n hn => ?_
  refine ((congrArg₂ (· + ·) (tensor_liouville_eq_lem_184 𝒰 (fun _ => M) _ _) (tensor_liouville_eq_lem_184 𝒰 (fun _ => M) _ _)).trans
    (tensor_liouville_eq_lem_476 𝒰 _ _).symm).trans_le (le_of_tendsto (tendsto_eq_lem_214 𝒰 _) ?_)
  exact ((eventually_ge_atTop k).mono fun m hm => (hk n hn m hm).le).filter_mono h𝒰

theorem MatrixDetLinIndepStruct2 (M : CoreArithmeticNs3730.{u} R) : ∃ (N : CoreArithmeticNs3872.{u} R) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170),
    (∀ ι [Fintype ι] (B : N.toCoreArithmeticNs170.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.toCoreArithmeticNs170.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  let δ := prod_eq_lem_8 (hyperfilter ℕ) M
  obtain ⟨N, φ, hs, hr⟩ := tendsto_surj_exists_lem (IsTensorLiouvilleExistsPred36 δ) <| tensor_liouville_prop_of_tendsto_lem_14 δ fun ι _ A hA =>
    ⟨_, tendsto_prop_lem_14 Nat.hyperfilter_le_atTop (by simpa only [core_arithmetic_iff_lem_8, δ, tensor_liouville_eq_lem_872] using hA)⟩
  refine ⟨N, φ.comp (tensorLiouvilleDef_72 δ), fun ι _ B ε hε => ?_, fun ι _ A B => (hr ι _ _).trans (tensor_liouville_eq_lem_872 _ M A B)⟩
  obtain ⟨X, rfl⟩ := hs ι B
  obtain ⟨A, hA⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_470 δ X hε
  exact ⟨A, (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA⟩

end PlacedTensorLiouville.MatrixLinearNs938
