module

public import Proofs.TensorLiouville.MatrixLinearNs370CoreArithmeticNs236Part2
public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureNs1212
public import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExtendCoreArithmeticEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

section Sums
variable {K : Type} [Field K] {M N P : ConvexMeasureNs826.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev sumDef_146 (t : Matrix κ ι K) (A : ι → M.Sub Unit) : M.Sub κ :=
  ⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) (A i)

private theorem tensor_liouville_eq_lem_758 {μ : Type} [Fintype μ] {A B : M.Sub μ} (h : A ≤ B)
    (h' : ConvexMeasureNs826.matrixLinearDef_900 B = ConvexMeasureNs826.matrixLinearDef_900 A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (ConvexMeasureNs826.tendsto_mono_exists_lem_2 hlt).ne' h'

omit [Fintype ι] in
theorem tensor_liouville_le_of_matrix_lem (c : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    ConvexMeasureNs826.matrixLinearDef_900 (sumDef_146 t fun i => c.matrixLinearDef_1292 Unit (A i)) ≤ ConvexMeasureNs826.matrixLinearDef_900 (sumDef_146 t A) := by
  rw [← c.matrix_linear_eq_lem_8036 κ (sumDef_146 t A)]
  refine ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (iSup_le fun i => (c.map_le _ (A i)).trans ((c.matrixLinearDef_1292 κ).mono ?_))
  exact le_iSup (fun j => CoreArithmeticNs170.Sub.suppSumDef (fun k => t k j) (A j)) i

omit [Fintype ι] in
theorem tensor_liouville_eq_of_matrix_lem_36 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (r : κ' ≃ κ) (s : ι' ≃ ι)
    (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    ConvexMeasureNs826.matrixLinearDef_900 (sumDef_146 (t.submatrix r s) (A ∘ s)) = ConvexMeasureNs826.matrixLinearDef_900 (sumDef_146 t A) := by
  classical
  have hsum : sumDef_146 (t.submatrix r s) (A ∘ s) = (sumDef_146 t A).map (IsCoreArithmeticExistsPred526 K r) := by
    rw [sumDef_146, sumDef_146, ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12, ← s.surjective.iSup_comp]
    refine iSup_congr fun i => ?_
    rw [CoreArithmeticNs170.Sub.suppSumDef, CoreArithmeticNs170.Sub.suppSumDef, CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    congr 1
    ext k' u
    simp [IsCoreArithmeticExistsPred526, Matrix.mul_apply]
  have prop_fld_1984 : IsCoreArithmeticExistsPred526 K r.symm * IsCoreArithmeticExistsPred526 K r = 1 := by rw [matrix_eq_lem_2946, r.self_comp_symm, matrix_eq_lem_1206]
  rw [hsum, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 K r) (sumDef_146 t A), CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_10 prop_fld_1984, inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754,
    add_zero]

theorem tensor_liouville_prop_lem_26 (c : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ ι [Fintype ι] (A : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app ι A) = ConvexMeasureNs826.matrixLinearDef_900 A)
    {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = c.matrixLinearDef_1292 Unit U) {A : M.Sub κ}
    (hA : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 κ A) : φ.app κ A = c.matrixLinearDef_1292 κ A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot ι => rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968, ConvexMeasureNs826.ConvexMeasureNs2184.matrix_eq_lem_420]
  | inf _ _ hA hB =>
    refine (tensor_liouville_eq_lem_758 ?_ (by rw [hφ, c.matrix_linear_eq_lem_8036])).symm
    rw [φ.matrix_linear_eq_lem_1646, hA, hB]
    exact le_inf ((c.matrixLinearDef_1292 _).mono inf_le_left) ((c.matrixLinearDef_1292 _).mono inf_le_right)
  | sup _ _ hA hB =>
    refine tensor_liouville_eq_lem_758 ?_ (by rw [hφ, c.matrix_linear_eq_lem_8036])
    rw [φ.matrix_linear_eq_lem_1716, hA, hB]
    exact sup_le ((c.matrixLinearDef_1292 _).mono le_sup_left) ((c.matrixLinearDef_1292 _).mono le_sup_right)
  | map t _ hA =>
    exact tensor_liouville_eq_lem_758 (by rw [φ.core_arithmetic_eq_lem_4674, hA]; exact c.map_le t _) (by rw [hφ, c.matrix_linear_eq_lem_8036])
  | comap t _ hB =>
    exact (tensor_liouville_eq_lem_758 (by rw [φ.matrix_fld_26, hB]; exact c.le_comap t _) (by rw [hφ, c.matrix_linear_eq_lem_8036])).symm

theorem tensor_liouville_eq_of_matrix_lem_18 (c : ConvexMeasureNs826.ConvexMeasureNs2184 M N) {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.ConvexMeasureGenNs 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      ConvexMeasureNs826.matrixLinearDef_900 (sumDef_146 t fun i => c.matrixLinearDef_1292 Unit (A i)) = ConvexMeasureNs826.matrixLinearDef_900 (sumDef_146 t A)) :
    ∃ φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.matrixLinearDef_1292 κ A := by
  classical
  let V : Option 𝒰 → M.Sub Unit := fun o => o.elim ⊤ Subtype.val
  obtain ⟨φ, h_eq_hyp_3410, hφ⟩ := ConvexMeasureNs826.artin_galois_eq_lem_14 M N V (fun o => c.matrixLinearDef_1292 Unit (V o)) rfl (c.convex_measure_eq_lem_4392 Unit)
    (fun ι _ => Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (ConvexMeasureNs826.ConvexMeasureGenNs.mono fun u hu =>
      ConvexMeasureNs826.convex_measure_mem_lem_376 (.gen ⟨some ⟨u, hu⟩, rfl⟩))))
    fun {ι κ} _ _ a t => by
      let e := (Fintype.equivFin ι).symm
      let f := (Fintype.equivFin κ).symm
      have hl := h _ _ (t.submatrix f e) (fun i => V (a (e i))) fun i => by
        rcases a (e i) with _ | ⟨u, hu⟩; exacts [top, hu]
      exact (tensor_liouville_eq_of_matrix_lem_36 f e t fun i => V (a i)).symm.trans
        (hl.symm.trans (tensor_liouville_eq_of_matrix_lem_36 f e t fun i => c.matrixLinearDef_1292 Unit (V (a i))))
  refine ⟨φ, fun κ _ A => ConvexMeasureNs2062.core_arithmetic_eq_lem_12112 (s := {B | CoreArithmeticNs170.ConvexMeasureNs104 𝒰 κ B}) (f := φ.app κ)
    (g := c.matrixLinearDef_1292 κ) (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (ConvexMeasureNs826.convex_measure_prop_lem_620 φ (hφ κ) A B).le)
    (ConvexMeasureNs2062.core_arithmetic_le_of_mono_lem_8 (c.matrixLinearDef_1292 κ).monotone fun A B _ => by
      simp only [ConvexMeasureNs826.convex_measure_eq_lem_1920, c.matrix_linear_eq_lem_8036, le_refl])
    (fun B hB => tensor_liouville_prop_lem_26 c φ hφ (fun U hU => h_eq_hyp_3410 (some ⟨U, hU⟩)) hB) A⟩

abbrev MatrixStruct124 (M : ConvexMeasureNs826.{0} K) : Type := Σ m n : ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
def IsMatrixEqPred66 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (q : MatrixStruct124 M) : ℝ :=
  ConvexMeasureNs826.matrixLinearDef_900 (sumDef_146 q.2.2.1 fun i => d.matrixLinearDef_1292 Unit (q.2.2.2 i))

variable {I : Type} {𝒰 : Ultrafilter I} {N' : I → ConvexMeasureNs826.{0} K} {Ω : ConvexMeasureNs826.{0} K} (U : TensorLiouvilleNs96 𝒰 N' Ω)
theorem TensorLiouvilleNs96.tensor_liouville_eq_of_matrix_lem_38 (t : Matrix κ ι K) (A : ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i => sumDef_146 t fun k => A k i) = sumDef_146 t fun k => U.cls Unit (A k) := by
  classical
  have key : ∀ (B : ι → ∀ i, (N' i).Sub κ) (s : Finset ι),
      U.cls κ (fun i => s.sup fun k => B k i) = s.sup fun k => U.cls κ (B k) := by
    intro B s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using U.tensor_liouville_exists_lem_110 κ
    | insert k s _ ih => simp only [Finset.sup_insert]; rw [U.convex_measure_eq_lem_4752, ih]
  simp only [sumDef_146, ← Finset.sup_univ_eq_iSup]
  rw [key]
  exact congrArg _ (funext fun k => U.matrix_eq_lem_580 _ _)

end Sums

variable {K : Type} [Field K] {G : Type} [Group G]

theorem tendsto_exists_lem_40 (O : ConvexMeasureNs4 K G) {I : Type} (𝒰 : Ultrafilter I) (O' : I → ConvexMeasureNs4 K G)
    (d : ∀ i, ConvexMeasureNs552 O.a (O' i).a) : ∃ (Ω : ConvexMeasureNs4 K G) (D : ConvexMeasureNs552 O.a Ω.a),
      (∀ x x', (∀ i, FilteredRingGrading.ConvexMeasureShiftNs ((d i).convexMeasureDef_370 x) ((d i).convexMeasureDef_370 x')) → FilteredRingGrading.ConvexMeasureShiftNs (D.convexMeasureDef_370 x) (D.convexMeasureDef_370 x')) ∧
      ∀ q, Tendsto (fun i => IsMatrixEqPred66 (d i).toConvexMeasureNs2184 q) 𝒰 (𝓝 (IsMatrixEqPred66 D.toConvexMeasureNs2184 q)) := by
  have matrix_linear_le_lem_796 : ∀ i, (O' i).M.mass_2 = 1 := fun i => (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := tensor_liouville_exists_lem_40 𝒰 (fun i => (O' i).M) matrix_linear_le_lem_796
  obtain ⟨a, ha⟩ := U.convex_measure_eq_lem_5202 matrix_linear_le_lem_796 (fun _ => ⊤) (fun _ => .of_forall fun _ => Subgroup.mem_top _)
    fun i => (O' i).a.comp (⊤ : Subgroup G).subtype
  obtain ⟨D, hgr, h_eq_hyp_1016⟩ := U.tendsto_eq_lem_138 matrix_linear_le_lem_796 Set.univ Filter.univ_mem fun i _ => (d i).toConvexMeasureNs2184
  have hD : ∀ ι [Fintype ι] (S : O.M.Sub ι), D.matrixLinearDef_1292 ι S = U.cls ι fun i => (d i).matrixLinearDef_1292 ι S :=
    fun ι _ S => hgr ι S (fun i => (d i).matrixLinearDef_1292 ι S) fun _ _ => rfl
  refine ⟨⟨Ω, a, U.mass_2 matrix_linear_le_lem_796⟩, ⟨D, fun g ι _ S => ?_⟩, fun y y' hy => ?_, fun q => ?_⟩
  · rw [hD, hD]
    exact ha g ι _ _ (.of_forall fun i => ⟨Subgroup.mem_top g, (d i).zmod_eq_lem_226 g ι S⟩)
  · obtain ⟨ht, e⟩ := h_eq_hyp_1016 y _ fun _ _ => rfl
    obtain ⟨ht', e'⟩ := h_eq_hyp_1016 y' _ fun _ _ => rfl
    have hz := U.convex_measure_eq_of_tendsto_lem_12 matrix_linear_le_lem_796 0 ht
    simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] at hz
    show D.convexMeasureDef_370 y ⊞₂ D.convexMeasureDef_370 y' = 0
    rw [e, e', ← U.tensor_liouville_eq_lem_670 matrix_linear_le_lem_796 ht ht', ← hz]
    exact congrArg _ (funext hy)
  · obtain ⟨m, n, t, A⟩ := q
    simp only [IsMatrixEqPred66, hD Unit]
    rw [← U.tensor_liouville_eq_of_matrix_lem_38 t fun k i => (d i).matrixLinearDef_1292 Unit (A k), U.surj_eq_lem_26]
    refine tendsto_eq_lem_214 𝒰 (C := m) (.of_forall fun i => abs_le.2 ⟨(neg_nonpos.2 m.cast_nonneg).trans
      ENNReal.toReal_nonneg, (ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone le_top).trans_eq ?_⟩)
    rw [ConvexMeasureNs826.card_eq_lem_38, matrix_linear_le_lem_796]
    simp

theorem tensor_liouville_exists_lem_2 (O : ConvexMeasureNs4 K G) {I : Type} [Nonempty I] (O' : I → ConvexMeasureNs4 K G)
    (d : ∀ i, ConvexMeasureNs552 O.a (O' i).a) (dir : Directed (· ≥ ·) fun i => IsMatrixEqPred66 (d i).toConvexMeasureNs2184) :
    ∃ (Ω : ConvexMeasureNs4 K G) (D : ConvexMeasureNs552 O.a Ω.a),
      (∀ x x', (∀ i, FilteredRingGrading.ConvexMeasureShiftNs ((d i).convexMeasureDef_370 x) ((d i).convexMeasureDef_370 x')) → FilteredRingGrading.ConvexMeasureShiftNs (D.convexMeasureDef_370 x) (D.convexMeasureDef_370 x')) ∧
      ∀ i, IsMatrixEqPred66 D.toConvexMeasureNs2184 ≤ IsMatrixEqPred66 (d i).toConvexMeasureNs2184 := by
  let L := fun i => IsMatrixEqPred66 (d i).toConvexMeasureNs2184
  let F : Filter I := ⨅ i, 𝓟 {j | L j ≤ L i}
  have : F.NeBot := by
    refine iInf_neBot_of_directed' (fun i i' => ?_)
      fun i => principal_neBot_iff.2 ⟨i, le_refl (L i)⟩
    obtain ⟨k, hk, hk'⟩ := dir i i'
    exact ⟨k, principal_mono.2 fun j hj => le_trans hj hk,
      principal_mono.2 fun j hj => le_trans hj hk'⟩
  obtain ⟨Ω, D, h_eq_hyp_3362, hlim⟩ := tendsto_exists_lem_40 O (Ultrafilter.of F) O' d
  refine ⟨Ω, D, h_eq_hyp_3362, fun i q => le_of_tendsto (hlim q) ?_⟩
  exact mem_of_superset (Ultrafilter.of_le F (mem_iInf_of_mem i (mem_principal_self _)))
    fun j (hj : L j ≤ L i) => hj q

private theorem mvpoly_poly_deg_eq_zero_lem {α : Type*} [Preorder α] (s : Set α) (ne : s.Nonempty)
    (h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z) :
    ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s (fun c hc hch y hy => h c hc hch y hy) x hx
  exact ⟨m, hm.1, fun y hy h_step_hyp_56996 => hm.2 hy h_step_hyp_56996⟩

theorem tensor_liouville_exists_lem_42 (O : ConvexMeasureNs4 K G) {J : Type} (x x' : J → O.M.F)
    (h : ∀ j, FilteredRingGrading.ConvexMeasureShiftNs (x j) (x' j)) :
    ∃ (O₁ : ConvexMeasureNs4 K G) (d : ConvexMeasureNs552 O.a O₁.a), (∀ j, FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 (x j)) (d.convexMeasureDef_370 (x' j))) ∧
      ∀ (O₂ : ConvexMeasureNs4 K G) (c : ConvexMeasureNs552 O₁.a O₂.a),
        (∀ j, FilteredRingGrading.ConvexMeasureShiftNs (c.convexMeasureDef_370 (d.convexMeasureDef_370 (x j))) (c.convexMeasureDef_370 (d.convexMeasureDef_370 (x' j)))) →
        IsMatrixEqPred66 (d.trans c).toConvexMeasureNs2184 = IsMatrixEqPred66 d.toConvexMeasureNs2184 := by
  let S : Set (MatrixStruct124 O.M → ℝ) := {f | ∃ (O₁ : ConvexMeasureNs4 K G) (d : ConvexMeasureNs552 O.a O₁.a),
    (∀ j, FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 (x j)) (d.convexMeasureDef_370 (x' j))) ∧ IsMatrixEqPred66 d.toConvexMeasureNs2184 = f}
  obtain ⟨f, ⟨O₁, d, hd, rfl⟩, artin_galois_exists_of_submodule_matrix_lem⟩ := mvpoly_poly_deg_eq_zero_lem S ⟨_, O, (ConvexMeasureNs142.core_arithmetic_eq_lem_114 O.a).core_arithmetic_le_of_poly_lem_2, h, rfl⟩
    fun c hc hch y hy => by
    choose O' d hd e using fun z : c => hc z.2
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    have dir : Directed (· ≥ ·) fun z : c => IsMatrixEqPred66 (d z).toConvexMeasureNs2184 := by
      simp only [e]
      exact hch.directedOn.directed_val
    obtain ⟨Ω, D, h_eq_hyp_3362, hle⟩ := tensor_liouville_exists_lem_2 O O' d dir
    exact ⟨_, ⟨Ω, D, fun j => h_eq_hyp_3362 _ _ fun z => hd z j, rfl⟩,
      fun z hz => (hle ⟨z, hz⟩).trans_eq (e ⟨z, hz⟩)⟩
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have hle : IsMatrixEqPred66 (d.trans c).toConvexMeasureNs2184 ≤ IsMatrixEqPred66 d.toConvexMeasureNs2184 := fun q =>
    tensor_liouville_le_of_matrix_lem c.toConvexMeasureNs2184 q.2.2.1 fun i => d.matrixLinearDef_1292 Unit (q.2.2.2 i)
  exact le_antisymm hle (artin_galois_exists_of_submodule_matrix_lem _ ⟨O₂, d.trans c, hc, rfl⟩ hle)

end PlacedTensorLiouville.MatrixLinearNs370
