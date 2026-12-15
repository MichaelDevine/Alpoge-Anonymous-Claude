module

public import Proofs.CoreArithmetic.MatrixLinearNs938ExtendCoreArithmeticLe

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

theorem tendsto_eq_lem_214 (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (tendstoDef_26 𝒰 a)) :=
  Ultrafilter.le_nhds_lim (𝒰.map a)

theorem tensor_liouville_eq_lem_642 (c : ℝ≥0∞) : tendstoDef_26 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendsto_eq_lem_214 𝒰 _) tendsto_const_nhds

theorem tensor_liouville_eq_lem_476 (a b : I → ℝ≥0∞) : tendstoDef_26 𝒰 (fun i => a i + b i) = tendstoDef_26 𝒰 a + tendstoDef_26 𝒰 b :=
  tendsto_nhds_unique (tendsto_eq_lem_214 𝒰 _) ((tendsto_eq_lem_214 𝒰 a).add (tendsto_eq_lem_214 𝒰 b))

variable (M : I → CoreArithmeticNs3730.{u} R)

def IsTensorLiouvilleEqPred60 {ι : Type} [Fintype ι] (X Y : (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Sub ι) : ℝ≥0∞ :=
  tendstoDef_26 𝒰 fun i => (M i).rel (matrixLinearDef_948 X i) (matrixLinearDef_948 Y i)

section Comp
variable {N : I → CoreArithmeticNs170.{u} R}

private theorem core_arithmetic_eq_of_matrix_lem_6 {A : (CoreArithmeticNs170.coreArithmeticDef_34 N).Sub ι} {S : ∀ i, (N i).Sub ι} (h : IsSubmoduleIffPred52 S = A) :
    matrixLinearDef_948 A = S := by
  subst h; exact matrix_linear_eq_lem_2384 S

private theorem sum_eq_lem_1878 {A B : (CoreArithmeticNs170.coreArithmeticDef_34 N).Sub ι} (h : A ≤ B) : matrixLinearDef_948 A ≤ matrixLinearDef_948 B :=
  matrix_linear_iff_lem_296.1 (by rwa [matrix_linear_eq_lem_6486, matrix_linear_eq_lem_6486])

private theorem matrix_eq_lem_566 (A B : (CoreArithmeticNs170.coreArithmeticDef_34 N).Sub ι) : matrixLinearDef_948 (A ⊓ B) = matrixLinearDef_948 A ⊓ matrixLinearDef_948 B :=
  core_arithmetic_eq_of_matrix_lem_6 (by rw [matrix_linear_eq_lem_8580, matrix_linear_eq_lem_6486, matrix_linear_eq_lem_6486])

private theorem tensor_liouville_eq_of_matrix_lem_8 (t : Matrix κ ι R) (A : (CoreArithmeticNs170.coreArithmeticDef_34 N).Sub ι) (B : (CoreArithmeticNs170.coreArithmeticDef_34 N).Sub κ) :
    matrixLinearDef_948 (A.map t ⊔ B) = fun i => (matrixLinearDef_948 A i).map t ⊔ matrixLinearDef_948 B i := by
  refine core_arithmetic_eq_of_matrix_lem_6 ?_
  change IsSubmoduleIffPred52 ((fun i => (matrixLinearDef_948 A i).map t) ⊔ matrixLinearDef_948 B) = _
  rw [matrix_linear_eq_lem_7894, matrix_eq_lem_1476, matrix_linear_eq_lem_6486, matrix_linear_eq_lem_6486]

private theorem tensor_liouville_eq_of_matrix_lem_14 (t : Matrix κ ι R) (B : (CoreArithmeticNs170.coreArithmeticDef_34 N).Sub κ) :
    matrixLinearDef_948 (B.tensorLiouvilleDef_10 t) = fun i => (matrixLinearDef_948 B i).tensorLiouvilleDef_10 t :=
  core_arithmetic_eq_of_matrix_lem_6 (by rw [matrix_linear_eq_of_matrix_lem_1148, matrix_linear_eq_lem_6486])
end Comp

theorem tensor_liouville_eq_lem_184 (S T : ∀ i, (M i).toCoreArithmeticNs170.Sub ι) :
    IsTensorLiouvilleEqPred60 𝒰 M (IsSubmoduleIffPred52 S) (IsSubmoduleIffPred52 T) = tendstoDef_26 𝒰 fun i => (M i).rel (S i) (T i) := by
  simp only [IsTensorLiouvilleEqPred60, matrix_linear_eq_lem_2384]

theorem sum_eq_lem_1024 : ConvexMeasureStruct74 (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170) (IsTensorLiouvilleEqPred60 𝒰 M) :=
  ⟨fun h => by simp only [IsTensorLiouvilleEqPred60, fun i => (M i).convex_measure_eq_zero_lem_766 (sum_eq_lem_1878 h i), tensor_liouville_eq_lem_642],
    fun _ _ => by simp only [IsTensorLiouvilleEqPred60, matrix_eq_lem_566, Pi.inf_apply, CoreArithmeticNs3730.prop_fld_2318],
    fun h h' => by
      simp only [IsTensorLiouvilleEqPred60, ← tensor_liouville_eq_lem_476, fun i => (M i).rel_add (sum_eq_lem_1878 h i) (sum_eq_lem_1878 h' i)],
    fun _ _ _ => by simp only [IsTensorLiouvilleEqPred60, tensor_liouville_eq_of_matrix_lem_8, tensor_liouville_eq_of_matrix_lem_14, CoreArithmeticNs3730.rel_map]⟩

def tensorLiouvilleDef_86 : CoreArithmeticNs3730.{u} R := .convexMeasureDef_16 _ (IsTensorLiouvilleEqPred60 𝒰 M) (sum_eq_lem_1024 𝒰 M)
end Ultra

section Closure
variable {M : CoreArithmeticNs170.{u} R} {Q : CoreArithmeticNs3730.{u} R} (φ : M.Hom Q.toCoreArithmeticNs170)

theorem tensor_liouville_eq_lem_846 : ConvexMeasureStruct74 M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) :=
  ⟨fun h => Q.convex_measure_eq_zero_lem_766 (φ.mono h), fun _ _ => by simp only [Hom.matrix_linear_eq_lem_1646, CoreArithmeticNs3730.prop_fld_2318],
    fun h h' => Q.rel_add (φ.mono h) (φ.mono h'),
    fun _ _ _ => by simp only [Hom.matrix_linear_eq_lem_1716, Hom.core_arithmetic_eq_lem_4674, Hom.matrix_fld_26, CoreArithmeticNs3730.rel_map]⟩

def TensorLiouvilleNs88 (X : Q.toCoreArithmeticNs170.Sub ι) : Prop :=
  ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def IsSubmoduleAbsIffPred4 (ι : Type) : Set (Submodule R (ι → Q.W)) :=
  {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], TensorLiouvilleNs88 φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem tensor_liouville_iff_lem_62 [i : Fintype ι] {X : Q.toCoreArithmeticNs170.Sub ι} : X.1 ∈ IsSubmoduleAbsIffPred4 φ ι ↔ TensorLiouvilleNs88 φ X := by
  exact ⟨fun h => h.2, fun hX => ⟨X.2, fun {j} => Subsingleton.elim i j ▸ hX⟩⟩

theorem tensor_liouville_eq_lem_112 (A : M.Sub ι) : TensorLiouvilleNs88 φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem tensor_liouville_prop_lem_134 : SubmoduleStruct54 R Q.W (IsSubmoduleAbsIffPred4 φ) := by
  constructor
  · intro ι _
    exact (tensor_liouville_iff_lem_62 (X := ⊥)).2 (φ.matrix_linear_eq_lem_9968 (ι := ι) ▸ tensor_liouville_eq_lem_112 φ ⊥)
  · intro ι _ A B hA hB
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact (tensor_liouville_iff_lem_62 (X := ⟨A, hA.1⟩ ⊓ ⟨B, hB.1⟩)).2
      ⟨fun n => a n ⊓ b n, (tendsto_eq_lem_8 ha hb).congr fun n => (φ.matrix_linear_eq_lem_1646 _ _).symm⟩
  · intro ι _ A B hA hB
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact (tensor_liouville_iff_lem_62 (X := ⟨A, hA.1⟩ ⊔ ⟨B, hB.1⟩)).2
      ⟨fun n => a n ⊔ b n, (tendsto_eq_lem_4 ha hb).congr fun n => (φ.matrix_linear_eq_lem_1716 _ _).symm⟩
  · intro ι κ _ _ t A hA
    obtain ⟨a, ha⟩ := hA.2
    exact (tensor_liouville_iff_lem_62 (X := Sub.map t ⟨A, hA.1⟩)).2
      ⟨fun n => (a n).map t, (matrix_tendsto_eq_lem t ha).congr fun n => (φ.core_arithmetic_eq_lem_4674 t _).symm⟩
  · intro ι κ _ _ t B hB
    obtain ⟨b, hb⟩ := hB.2
    exact (tensor_liouville_iff_lem_62 (X := Sub.tensorLiouvilleDef_10 t ⟨B, hB.1⟩)).2
      ⟨fun n => (b n).tensorLiouvilleDef_10 t, (tendsto_eq_of_matrix_lem t hb).congr fun n => (φ.matrix_fld_26 t _).symm⟩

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
  obtain ⟨A, hA⟩ := (tensor_liouville_iff_lem_62 (φ := φ) (X := (tensorLiouvilleDef_50 φ).app ι X)).1 X.2
  obtain ⟨n, hn⟩ := (hA.eventually (Metric.eball_mem_nhds _ hε)).exists
  exact ⟨A n, Metric.mem_eball.1 hn⟩

theorem tensor_liouville_prop_of_tendsto_lem_2 {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans
    (h.comp tendsto_snd).uniformity_symm

theorem tensor_liouville_prop_of_tendsto_lem_14 (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (IsTensorLiouvilleExistsPred36 φ).CompleteVarieties := by
  refine core_arithmetic_prop_of_tendsto_lem_18 fun ι _ X hX => ?_
  choose A hA using fun n : ℕ => polynomial_rings_prop_of_mvpoly_poly_lem_470 φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  have h_step_hyp_47996 : Tendsto (fun n => (φ.app ι (A n), (tensorLiouvilleDef_50 φ).app ι (X n))) atTop
      (uniformity _) := by
    refine uniformity_basis_edist.tendsto_right_iff.2 fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_inv_nat_nhds_zero.eventually (eventually_lt_nhds hε)]
      with n hn using (hA n).trans hn
  have h_card_eq_hyp_30 : CauchySeq fun n => (tensorLiouvilleDef_50 φ).app ι (X n) :=
    (core_arithmetic_iff_lem_8 (M := Q)).2 ((core_arithmetic_iff_lem_8 (M := IsTensorLiouvilleExistsPred36 φ)).1 hX)
  obtain ⟨Y, hY⟩ := h ι A (tensor_liouville_prop_of_tendsto_lem_2 h_card_eq_hyp_30 h_step_hyp_47996)
  exact ⟨⟨Y.1, (tensor_liouville_iff_lem_62 (X := Y)).2 ⟨A, hY⟩⟩,
    (tendsto_iff_lem_6 (M := IsTensorLiouvilleExistsPred36 φ)).2 ((tendsto_iff_lem_6 (M := Q)).1 (hY.congr_uniformity h_step_hyp_47996))⟩
end Closure

def prod_eq_lem_8 (𝒰 : Ultrafilter ℕ) (M : CoreArithmeticNs3730.{u} R) : M.toCoreArithmeticNs170.Hom (tensorLiouvilleDef_86 𝒰 fun _ => M).toCoreArithmeticNs170 :=
  Hom.matrixLinearDef_1438 fun _ => Hom.polynomial_rings_eq_lem_6 M.toCoreArithmeticNs170

private theorem tensor_liouville_eq_lem_902 (𝒰 : Ultrafilter ℕ) (M : CoreArithmeticNs3730.{u} R) (A : M.toCoreArithmeticNs170.Sub ι) :
    (prod_eq_lem_8 𝒰 M).app ι A = IsSubmoduleIffPred52 fun _ => A :=
  Hom.matrix_linear_exists_lem_1224 _ A

theorem tensor_liouville_eq_lem_872 (𝒰 : Ultrafilter ℕ) (M : CoreArithmeticNs3730.{u} R) (A B : M.toCoreArithmeticNs170.Sub ι) :
    (tensorLiouvilleDef_86 𝒰 fun _ => M).rel ((prod_eq_lem_8 𝒰 M).app ι A) ((prod_eq_lem_8 𝒰 M).app ι B) = M.rel A B := by
  change IsTensorLiouvilleEqPred60 𝒰 (fun _ => M) _ _ = _
  rw [tensor_liouville_eq_lem_902, tensor_liouville_eq_lem_902, tensor_liouville_eq_lem_184, tensor_liouville_eq_lem_642]

theorem tendsto_prop_lem_14 {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : CoreArithmeticNs3730.{u} R}
    {A : ℕ → M.toCoreArithmeticNs170.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (tensorLiouvilleDef_86 𝒰 fun _ => M).toCoreArithmeticNs170.Sub ι) (fun n => (prod_eq_lem_8 𝒰 M).app ι (A n)) atTop
      (𝓝 (IsSubmoduleIffPred52 A)) := by
  refine (tendsto_iff_lem_6 (M := tensorLiouvilleDef_86 𝒰 fun _ => M)).2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := core_arithmetic_iff_lem_8.1 hA (ε / 2) (ENNReal.half_pos hε.ne')
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ i in (𝒰 : Filter ℕ), k ≤ i := h𝒰 (eventually_ge_atTop k)
  filter_upwards [eventually_ge_atTop k] with n hn
  change IsTensorLiouvilleEqPred60 𝒰 (fun _ => M) _ _ + IsTensorLiouvilleEqPred60 𝒰 (fun _ => M) _ _ ≤ ε
  rw [tensor_liouville_eq_lem_902, tensor_liouville_eq_lem_184, tensor_liouville_eq_lem_184, ← ENNReal.add_halves ε]
  exact add_le_add (le_of_tendsto (tendsto_eq_lem_214 𝒰 _) (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun i hi => hk n hn i hi))
    (le_of_tendsto (tendsto_eq_lem_214 𝒰 _) (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun i hi => hk i hi n hn))

theorem MatrixDetLinIndepStruct2 (M : CoreArithmeticNs3730.{u} R) : ∃ (N : CoreArithmeticNs3872.{u} R) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170),
    (∀ ι [Fintype ι] (B : N.toCoreArithmeticNs170.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.toCoreArithmeticNs170.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  have hc : (IsTensorLiouvilleExistsPred36 (prod_eq_lem_8 𝒰 M)).CompleteVarieties := by
    refine tensor_liouville_prop_of_tendsto_lem_14 _ fun ι _ A hA => ⟨_, tendsto_prop_lem_14 h𝒰 ?_⟩
    rw [core_arithmetic_iff_lem_8] at hA ⊢
    simpa only [tensor_liouville_eq_lem_872] using hA
  obtain ⟨N, ψ, hs, hr⟩ := tendsto_surj_exists_lem _ hc
  refine ⟨N, ψ.comp (tensorLiouvilleDef_72 (prod_eq_lem_8 𝒰 M)), fun ι _ B ε hε => ?_, fun ι _ A B => ?_⟩
  · obtain ⟨X, rfl⟩ := hs ι B
    obtain ⟨A, hA⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_470 (prod_eq_lem_8 𝒰 M) X hε
    refine ⟨A, ?_⟩
    rw [core_arithmetic_le_lem_1270] at hA ⊢
    exact (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA
  · exact (hr ι _ _).trans (tensor_liouville_eq_lem_872 𝒰 M A B)

end PlacedTensorLiouville.MatrixLinearNs938
