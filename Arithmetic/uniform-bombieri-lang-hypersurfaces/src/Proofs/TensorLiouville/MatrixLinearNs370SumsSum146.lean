module

public import Proofs.TensorLiouville.MatrixLinearNs370CoreArithmeticNs236
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1212
public import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExtendCoreArithmeticLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

section Sums
variable {K : Type} [Field K] {M N P : ConvexMeasureNs826.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev sumDef_146 (t : Matrix κ ι K) (A : ι → M.Sub Unit) : M.Sub κ := ⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) (A i)

omit [Fintype ι] in
theorem tensor_liouville_le_of_matrix_lem (c : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    ConvexMeasureNs826.matrixLinearDef_900 (sumDef_146 t fun i => c.matrixLinearDef_1292 Unit (A i)) ≤ ConvexMeasureNs826.matrixLinearDef_900 (sumDef_146 t A) := by
  rw [← c.matrix_linear_eq_lem_8036 κ]
  exact ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (iSup_le fun i => (c.map_le _ _).trans ((c.matrixLinearDef_1292 κ).mono (le_iSup_of_le i le_rfl)))

omit [Fintype ι] in
theorem tensor_liouville_eq_of_matrix_lem_36 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (r : κ' ≃ κ) (s : ι' ≃ ι) (t : Matrix κ ι K)
    (A : ι → M.Sub Unit) : ConvexMeasureNs826.matrixLinearDef_900 (sumDef_146 (t.submatrix r s) (A ∘ s)) = ConvexMeasureNs826.matrixLinearDef_900 (sumDef_146 t A) := by
  classical
  have ker : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixDef_76 K r) (⊥ : M.Sub κ') = ⊥ :=
    CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_10 (s := matrixDef_76 K r.symm) (by ext i j; simp [core_arithmetic_eq_of_matrix_lem_92, matrixDef_76, Matrix.one_apply, eq_comm])
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixDef_76 K r) (sumDef_146 t A), ker, inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero]
  congr 1
  rw [sumDef_146, sumDef_146, ← s.iSup_comp, ← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup,
    Finset.apply_sup_eq_sup_comp (CoreArithmeticNs170.Sub.map (matrixDef_76 K r)) (CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 _) (CoreArithmeticNs170.Sub.matrix_eq_lem_58 _)]
  refine congrArg _ (funext fun i => ?_)
  rw [Function.comp_apply, Function.comp_apply, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1176]
  congr 1
  funext k
  simp [matrixDef_76, Matrix.mulVec, dotProduct]

theorem tensor_liouville_prop_lem_26 (c : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ ι [Fintype ι] (A : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app ι A) = ConvexMeasureNs826.matrixLinearDef_900 A) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U = c.matrixLinearDef_1292 Unit U) {A : M.Sub κ} (hA : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 κ A) : φ.app κ A = c.matrixLinearDef_1292 κ A := by
  have of_le : ∀ {ι} [Fintype ι] {A : M.Sub ι}, φ.app ι A ≤ c.matrixLinearDef_1292 ι A → φ.app ι A = c.matrixLinearDef_1292 ι A :=
    fun h => ConvexMeasureNs2062.convex_measure_le_lem_460 (L := N.Sub _) h ((c.matrix_linear_eq_lem_8036 _ _).trans (hφ _ _).symm).le
  have artin_galois_eq_lem_3832 : ∀ {ι} [Fintype ι] {A : M.Sub ι}, c.matrixLinearDef_1292 ι A ≤ φ.app ι A → φ.app ι A = c.matrixLinearDef_1292 ι A :=
    fun h => (ConvexMeasureNs2062.convex_measure_le_lem_460 (L := N.Sub _) h ((hφ _ _).trans (c.matrix_linear_eq_lem_8036 _ _).symm).le).symm
  induction hA with
  | gen hU => exact h _ hU
  | bot => exact of_le (by rw [φ.matrix_linear_eq_lem_9968]; exact bot_le)
  | inf _ _ x y => exact artin_galois_eq_lem_3832 (by rw [φ.matrix_linear_eq_lem_1646, x, y]; exact (c.matrixLinearDef_1292 _).mono.map_inf_le _ _)
  | sup _ _ x y => exact of_le (by rw [φ.matrix_linear_eq_lem_1716, x, y]; exact (c.matrixLinearDef_1292 _).mono.le_map_sup _ _)
  | map t _ x => exact of_le (by rw [φ.core_arithmetic_eq_lem_4674, x]; exact c.map_le t _)
  | comap t _ x => exact artin_galois_eq_lem_3832 (by rw [φ.matrix_fld_26, x]; exact c.le_comap t _)

theorem tensor_liouville_eq_of_matrix_lem_18 (c : ConvexMeasureNs826.ConvexMeasureNs2184 M N) {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.ConvexMeasureGenNs 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      ConvexMeasureNs826.matrixLinearDef_900 (sumDef_146 t fun i => c.matrixLinearDef_1292 Unit (A i)) = ConvexMeasureNs826.matrixLinearDef_900 (sumDef_146 t A)) :
    ∃ φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.matrixLinearDef_1292 κ A := by
  let U : Option 𝒰 → M.Sub Unit := fun x => x.elim ⊤ Subtype.val
  have hU : Set.range U = 𝒰 := Set.Subset.antisymm
    (Set.range_subset_iff.2 fun x => by cases x with | none => exact top | some x => exact x.2)
    fun A hA => ⟨some ⟨A, hA⟩, rfl⟩
  obtain ⟨φ, hφ, matrixLinearDef_900⟩ := ConvexMeasureNs826.artin_galois_eq_lem_14 M N U (fun x => c.matrixLinearDef_1292 Unit (U x)) rfl (c.convex_measure_eq_lem_4392 Unit)
    (by rw [hU]; exact hgen) fun {ι κ} _ _ x t => by
      rw [← tensor_liouville_eq_of_matrix_lem_36 (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t,
        ← tensor_liouville_eq_of_matrix_lem_36 (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t]
      exact (h _ _ _ _ fun i => hU ▸ Set.mem_range_self _).symm
  refine ⟨φ, fun κ _ => ConvexMeasureNs2062.core_arithmetic_eq_lem_12112 (L := M.Sub κ) (L' := N.Sub κ) (s := {A | CoreArithmeticNs170.ConvexMeasureNs104 𝒰 κ A})
    (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (ConvexMeasureNs826.convex_measure_prop_lem_620 φ (matrixLinearDef_900 κ) A B).le)
    (ConvexMeasureNs2062.core_arithmetic_le_of_matrix_lem_52 (c.matrixLinearDef_1292 κ).mono (c.matrix_linear_eq_lem_8036 κ)) fun A hA => tensor_liouville_prop_lem_26 c φ matrixLinearDef_900 (fun V hV => ?_) hA⟩
  exact hφ (some ⟨V, hV⟩)

abbrev MatrixStruct124 (M : ConvexMeasureNs826.{0} K) : Type := Σ m n : ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
def IsMatrixEqPred66 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (q : MatrixStruct124 M) : ℝ := ConvexMeasureNs826.matrixLinearDef_900 (sumDef_146 q.2.2.1 fun i => d.matrixLinearDef_1292 Unit (q.2.2.2 i))

variable {I : Type} {𝒰 : Ultrafilter I} {N' : I → ConvexMeasureNs826.{0} K} {Ω : ConvexMeasureNs826.{0} K} (U : TensorLiouvilleNs96 𝒰 N' Ω)
theorem TensorLiouvilleNs96.tensor_liouville_eq_of_matrix_lem_38 (t : Matrix κ ι K) (A : ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i => sumDef_146 t fun k => A k i) = sumDef_146 t fun k => U.cls Unit (A k) := by
  have bot : U.cls κ ⊥ = ⊥ := by
    have := U.matrix_eq_lem_580 (0 : Matrix κ κ K) ⊥
    simp only [CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54] at this
    exact this
  have := Finset.apply_sup_eq_sup_comp (s := Finset.univ) (f := fun k i => CoreArithmeticNs170.Sub.suppSumDef (fun l => t l k) (A k i))
    (U.cls κ) (U.convex_measure_eq_lem_4752 κ) bot
  rw [Finset.sup_univ_eq_iSup, Finset.sup_univ_eq_iSup] at this
  refine (congrArg _ (funext fun i => (iSup_apply ..).symm)).trans (this.trans ?_)
  exact iSup_congr fun k => U.matrix_eq_lem_580 _ _
end Sums

variable {K : Type} [Field K] {G : Type} [Group G]

theorem tendsto_exists_lem_40 (O : ConvexMeasureNs4 K G) {I : Type} (𝒰 : Ultrafilter I) (O' : I → ConvexMeasureNs4 K G)
    (d : ∀ i, ConvexMeasureNs552 O.a (O' i).a) : ∃ (Ω : ConvexMeasureNs4 K G) (D : ConvexMeasureNs552 O.a Ω.a),
      (∀ x x', (∀ i, FilteredRingGrading.ConvexMeasureShiftNs ((d i).convexMeasureDef_370 x) ((d i).convexMeasureDef_370 x')) → FilteredRingGrading.ConvexMeasureShiftNs (D.convexMeasureDef_370 x) (D.convexMeasureDef_370 x')) ∧
      ∀ q, Tendsto (fun i => IsMatrixEqPred66 (d i).toConvexMeasureNs2184 q) 𝒰 (𝓝 (IsMatrixEqPred66 D.toConvexMeasureNs2184 q)) := by
  have one := fun i => (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := tensor_liouville_exists_lem_40 𝒰 (fun i => (O' i).M) one
  obtain ⟨a, ha⟩ := U.convex_measure_eq_lem_5202 one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O' i).a.comp (Subgroup.subtype ⊤)
  obtain ⟨D, matrixLinearDef_1292, convexMeasureDef_370⟩ := U.tendsto_eq_lem_138 one Set.univ univ_mem fun i _ => (d i).toConvexMeasureNs2184
  have h_step_hyp_50778 : ∀ κ [Fintype κ] S, D.matrixLinearDef_1292 κ S = U.cls κ fun i => (d i).matrixLinearDef_1292 κ S := fun κ _ S => matrixLinearDef_1292 κ S _ fun _ _ => rfl
  refine ⟨⟨Ω, a, U.mass_2 one⟩, ⟨D, fun g κ _ S => ?_⟩, fun x x' matrix_linear_eq_lem_3368 => ?_, fun q => ?_⟩
  · rw [h_step_hyp_50778, h_step_hyp_50778]
    exact ha g κ _ _ (.of_forall fun i => ⟨trivial, (d i).zmod_eq_lem_226 g κ S⟩)
  · obtain ⟨core_arithmetic_eq_lem_9912, ex⟩ := convexMeasureDef_370 x (fun i => (d i).convexMeasureDef_370 x) fun _ _ => rfl
    obtain ⟨h_step_hyp_32134, ex'⟩ := convexMeasureDef_370 x' (fun i => (d i).convexMeasureDef_370 x') fun _ _ => rfl
    have zero := U.convex_measure_eq_of_tendsto_lem_12 one 0 core_arithmetic_eq_lem_9912
    simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] at zero
    change D.convexMeasureDef_370 x ⊞₂ D.convexMeasureDef_370 x' = 0
    rw [ex, ex', ← U.tensor_liouville_eq_lem_670 one core_arithmetic_eq_lem_9912 h_step_hyp_32134, ← zero]
    exact congrArg _ (funext matrix_linear_eq_lem_3368)
  · have e : IsMatrixEqPred66 D q = tendstoDef_26 𝒰 fun i => IsMatrixEqPred66 (d i).toConvexMeasureNs2184 q := by
      simp only [IsMatrixEqPred66, h_step_hyp_50778]
      rw [← U.tensor_liouville_eq_of_matrix_lem_38, U.surj_eq_lem_26]
    rw [e]
    refine tendsto_eq_lem_214 𝒰 (C := ConvexMeasureNs826.matrixLinearDef_900 (sumDef_146 q.2.2.1 q.2.2.2)) (.of_forall fun i => ?_)
    rw [abs_of_nonneg (show 0 ≤ IsMatrixEqPred66 (d i).toConvexMeasureNs2184 q from ENNReal.toReal_nonneg)]
    exact tensor_liouville_le_of_matrix_lem _ _ _

theorem tensor_liouville_exists_lem_2 (O : ConvexMeasureNs4 K G) {I : Type} [Nonempty I] (O' : I → ConvexMeasureNs4 K G) (d : ∀ i, ConvexMeasureNs552 O.a (O' i).a)
    (dir : Directed (· ≥ ·) fun i => IsMatrixEqPred66 (d i).toConvexMeasureNs2184) : ∃ (Ω : ConvexMeasureNs4 K G) (D : ConvexMeasureNs552 O.a Ω.a),
      (∀ x x', (∀ i, FilteredRingGrading.ConvexMeasureShiftNs ((d i).convexMeasureDef_370 x) ((d i).convexMeasureDef_370 x')) → FilteredRingGrading.ConvexMeasureShiftNs (D.convexMeasureDef_370 x) (D.convexMeasureDef_370 x')) ∧
      ∀ i, IsMatrixEqPred66 D.toConvexMeasureNs2184 ≤ IsMatrixEqPred66 (d i).toConvexMeasureNs2184 := by
  let _ : Preorder I := .lift fun i => IsMatrixEqPred66 (d i).toConvexMeasureNs2184
  have : IsCodirectedOrder I := ⟨dir⟩
  obtain ⟨Ω, D, matrix_linear_eq_lem_3368, lim⟩ := tendsto_exists_lem_40 O (Ultrafilter.of atBot) O' d
  refine ⟨Ω, D, matrix_linear_eq_lem_3368, fun i q => le_of_tendsto (lim q) ?_⟩
  exact ((eventually_le_atBot i).filter_mono (Ultrafilter.of_le _)).mono fun k hk => hk q

private theorem mvpoly_poly_deg_eq_zero_lem {α : Type*} [Preorder α] (s : Set α) (ne : s.Nonempty)
    (h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z) : ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y :=
  let ⟨m, _, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s h _ ne.some_mem
  ⟨m, hm.1, fun _ hy => hm.2 hy⟩

theorem tensor_liouville_exists_lem_42 (O : ConvexMeasureNs4 K G) {J : Type} (x x' : J → O.M.F) (h : ∀ j, FilteredRingGrading.ConvexMeasureShiftNs (x j) (x' j)) :
    ∃ (O₁ : ConvexMeasureNs4 K G) (d : ConvexMeasureNs552 O.a O₁.a), (∀ j, FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 (x j)) (d.convexMeasureDef_370 (x' j))) ∧
      ∀ (O₂ : ConvexMeasureNs4 K G) (c : ConvexMeasureNs552 O₁.a O₂.a), (∀ j, FilteredRingGrading.ConvexMeasureShiftNs (c.convexMeasureDef_370 (d.convexMeasureDef_370 (x j))) (c.convexMeasureDef_370 (d.convexMeasureDef_370 (x' j)))) →
        IsMatrixEqPred66 (d.trans c).toConvexMeasureNs2184 = IsMatrixEqPred66 d.toConvexMeasureNs2184 := by
  let s : Set (MatrixStruct124 O.M → ℝ) := {r | ∃ (O₁ : ConvexMeasureNs4 K G) (d : ConvexMeasureNs552 O.a O₁.a),
    (∀ j, FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 (x j)) (d.convexMeasureDef_370 (x' j))) ∧ IsMatrixEqPred66 d.toConvexMeasureNs2184 = r}
  have chain : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z := fun c hs hc y hy => by
    choose O' d hd e using fun i : c => hs i.2
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨Ω, D, matrix_linear_eq_lem_3368, le⟩ := tensor_liouville_exists_lem_2 O O' d (by simpa only [e] using hc.directedOn.directed_val)
    exact ⟨_, ⟨Ω, D, fun j => matrix_linear_eq_lem_3368 _ _ fun i => hd i j, rfl⟩, fun z hz => (le ⟨z, hz⟩).trans_eq (e _)⟩
  obtain ⟨_, ⟨O₁, d, hd, rfl⟩, min⟩ := mvpoly_poly_deg_eq_zero_lem s ⟨_, O, (ConvexMeasureNs142.core_arithmetic_eq_lem_114 O.a).core_arithmetic_le_of_poly_lem_2, h, rfl⟩ chain
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have le : IsMatrixEqPred66 (d.trans c).toConvexMeasureNs2184 ≤ IsMatrixEqPred66 d.toConvexMeasureNs2184 := fun q => tensor_liouville_le_of_matrix_lem c.toConvexMeasureNs2184 _ _
  exact le_antisymm le (min _ ⟨O₂, d.trans c, hc, rfl⟩ le)

end PlacedTensorLiouville.MatrixLinearNs370
