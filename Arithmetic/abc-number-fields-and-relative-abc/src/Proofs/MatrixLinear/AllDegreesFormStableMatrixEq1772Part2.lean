import Proofs.WittSubspace.AllDegreesFormLinIndepEqPart2
import Proofs.CoreArithmetic.CoreArithmeticBlocksNs2BlocksMatrixEq2208
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs226

section

open scoped NNReal ENNReal BigOperators Kronecker
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

section Stable
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : ConvexMeasureNs826.{0} ℚ} {N : ConvexMeasureNs826.{0} 𝔽}

private theorem matrix_eq_lem_1772 {ι : Type} [DecidableEq ι] (a : 𝔽) :
    lin_indep_eq_lem b (a • (1 : Matrix ι ι 𝔽)) = (1 : Matrix ι ι ℚ) ⊗ₖ Algebra.leftMulMatrix b a := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : k = i
  · subst h
    simp [lin_indep_eq_lem]
  · simp [lin_indep_eq_lem, h]

private theorem matrix_linear_eq_lem_3356 {ι κ : Type} (f : κ → ι) :
    lin_indep_eq_lem b (IsCoreArithmeticExistsPred526 𝔽 f) = IsCoreArithmeticExistsPred526 ℚ fun p : κ × n => (f p.1, p.2) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : l' = l
    · subst h'
      simp [lin_indep_eq_lem, IsCoreArithmeticExistsPred526]
    · simp [lin_indep_eq_lem, IsCoreArithmeticExistsPred526, h', Matrix.one_apply_ne (Ne.symm h')]
  · simp [lin_indep_eq_lem, IsCoreArithmeticExistsPred526, h]

private theorem matrix_linear_eq_of_matrix_lem_668 {ι : Type} [Fintype ι] [DecidableEq ι] (U : M.Sub ι) (a : 𝔽) :
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : n => U).map (lin_indep_eq_lem b (a • (1 : Matrix ι ι 𝔽))) ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ :
        n => U := by
  rw [matrix_eq_lem_1772]
  exact CoreArithmeticBlocksNs2.core_arithmetic_eq_of_matrix_lem_536 _ U

omit [Algebra ℚ 𝔽] in
private theorem matrix_le_lem_212 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    S.map (a • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]
  exact S.1.smul_mem a hx

omit [DecidableEq n] in
private theorem matrix_card_ne_zero_lem [Nonempty n] : (Fintype.card n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

namespace MatrixLinearStableNs
variable (st : MatrixLinearStableNs b M N) [Nonempty n]

omit [Nonempty n] in
private theorem matrix_le_lem_252 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    (st.e ι S).map (lin_indep_eq_lem b (a • (1 : Matrix ι ι 𝔽))) ≤ st.e ι S := by
  rw [← st.map]
  exact OrderHomClass.mono _ (matrix_le_lem_212 S a)

include st in
private theorem matrix_linear_iff_lem_976 {ι : Type} [Fintype ι] {S T : N.Sub ι} : st.e ι S ≤ st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono _ h⟩
  have l : ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ T) = ConvexMeasureNs826.matrixLinearDef_900 S := by
    have e := congrArg ConvexMeasureNs826.matrixLinearDef_900 (show st.e ι (S ⊓ T) = st.e ι S by rw [map_inf, inf_eq_left.2 h])
    rw [st.matrixLinearDef_900, st.matrixLinearDef_900] at e
    exact mul_left_cancel₀ (matrix_card_ne_zero_lem (n := n)) e
  rcases (inf_le_left : S ⊓ T ≤ S).lt_or_eq with lt | eq
  · exact absurd l (ConvexMeasureNs826.tendsto_mono_exists_lem_2 lt).ne
  · exact inf_eq_left.1 eq

private theorem inj_eq_lem_460 {ι : Type} [Fintype ι] : Function.Injective (st.e ι) := fun _ _ h =>
  le_antisymm (st.matrix_linear_iff_lem_976.1 h.le) (st.matrix_linear_iff_lem_976.1 h.ge)

open Classical in
private def lift {ι : Type} [Fintype ι] (S : M.Sub (ι × n)) : N.Sub ι :=
  if h : ∃ T, st.e ι T = S then h.choose else ⊥

omit [Nonempty n] in
private theorem mvpoly_poly_eq_lem_790 {ι : Type} [Fintype ι] {S : M.Sub (ι × n)} (h : ∃ T, st.e ι T = S) :
    st.e ι (st.lift S) = S := by
  simp only [lift, h, ↓reduceDIte]
  exact h.choose_spec

omit [Nonempty n] in
private theorem matrix_linear_exists_lem_444 {ι : Type} [Fintype ι] (U : M.Sub ι) : ∃ T, st.e ι T = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ :
    n => U := by
  classical exact st.combinatorics_graph_eq_lem_462 _ (matrix_linear_eq_of_matrix_lem_668 U)

omit [Nonempty n] in
private theorem artin_galois_eq_lem_14 (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    ∃ T, st.e ι T = φ.app _ (st.e ι S) := by
  classical
  refine st.combinatorics_graph_eq_lem_462 _ fun a => ?_
  rw [← φ.core_arithmetic_eq_lem_4674]
  exact φ.mono (st.matrix_le_lem_252 S a)

private def extend_2 (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι where
  toFun U := st.lift (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : n => U)
  monotone' U V h := st.matrix_linear_iff_lem_976.1 (by
    rw [st.mvpoly_poly_eq_lem_790 (st.matrix_linear_exists_lem_444 U), st.mvpoly_poly_eq_lem_790 (st.matrix_linear_exists_lem_444 V)]
    exact CoreArithmeticNs170.Sub.matrix_linear_le_lem_38 fun _ => h)

private theorem matrix_linear_eq_lem_2764 {ι : Type} [Fintype ι] (U : M.Sub ι) :
    st.e ι (st.extend_2 ι U) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : n => U :=
  st.mvpoly_poly_eq_lem_790 (st.matrix_linear_exists_lem_444 U)

private def matrixLinearDef_324 (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (ι : Type) [Fintype ι] (S : N.Sub ι) : N.Sub ι :=
  st.lift (φ.app _ (st.e ι S))

omit [Nonempty n] in
private theorem matrix_linear_eq_lem_6438 (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι (st.matrixLinearDef_324 φ ι S) = φ.app _ (st.e ι S) :=
  st.mvpoly_poly_eq_lem_790 (st.artin_galois_eq_lem_14 φ S)

private def convex_measure_le_lem_14 (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) : N.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170 where
  app ι _ :=
    { toFun := st.matrixLinearDef_324 φ ι
      map_sup' := fun S T => st.inj_eq_lem_460 (by simp only [map_sup, matrix_linear_eq_lem_6438])
      map_inf' := fun S T => st.inj_eq_lem_460 (by simp only [map_inf, matrix_linear_eq_lem_6438])
      map_top' := st.inj_eq_lem_460 (by simp only [map_top, matrix_linear_eq_lem_6438])
      map_bot' := st.inj_eq_lem_460 (by simp only [map_bot, matrix_linear_eq_lem_6438]) }
  core_arithmetic_eq_lem_4674 t S := st.inj_eq_lem_460 (by
    show st.e _ (st.matrixLinearDef_324 φ _ (S.map t)) = st.e _ ((st.matrixLinearDef_324 φ _ S).map t)
    simp only [st.map, matrix_linear_eq_lem_6438, φ.core_arithmetic_eq_lem_4674])
  matrix_fld_26 t S := st.inj_eq_lem_460 (by
    show st.e _ (st.matrixLinearDef_324 φ _ (S.tensorLiouvilleDef_10 t)) = st.e _ ((st.matrixLinearDef_324 φ _ S).tensorLiouvilleDef_10 t)
    simp only [st.comap, matrix_linear_eq_lem_6438, φ.matrix_fld_26])

private theorem matrix_linear_eq_lem_14114 (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι ((st.convex_measure_le_lem_14 φ).app ι S) = φ.app _ (st.e ι S) :=
  st.matrix_linear_eq_lem_6438 φ S

private def matrixLinearDef_30 {G : Type} [Group G] (a : CoreArithmeticNs170.ConvexMeasureNs1594 G M.toCoreArithmeticNs170)
    (hlg : ∀ g ι [Fintype ι] (S : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 ((a.hom g).app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S) :
        ConvexMeasureNs826.ConvexMeasureNs1594 G N where
  hom g := st.convex_measure_le_lem_14 (a.hom g)
  one ι _ S := st.inj_eq_lem_460 (by rw [matrix_linear_eq_lem_14114, a.one])
  mul g h ι _ S := st.inj_eq_lem_460 (by simp only [matrix_linear_eq_lem_14114, a.mul])
  matrixLinearDef_900 g ι _ S := mul_left_cancel₀ (matrix_card_ne_zero_lem (n := n))
      (by rw [← st.matrixLinearDef_900, ← st.matrixLinearDef_900, matrix_linear_eq_lem_14114, hlg])

private theorem matrix_linear_eq_lem_5992 {ι : Type} [Fintype ι] (U : M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (st.extend_2 ι U) =
    ConvexMeasureNs826.matrixLinearDef_900 U := by
  refine mul_left_cancel₀ (matrix_card_ne_zero_lem (n := n)) ?_
  rw [← st.matrixLinearDef_900, matrix_linear_eq_lem_2764, ConvexMeasureNs826.card_sum_eq_lem_26]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem matrix_linear_eq_lem_16 {ι : Type} [Fintype ι] : st.extend_2 ι ⊤ = ⊤ :=
  st.inj_eq_lem_460 (by rw [matrix_linear_eq_lem_2764, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_288, map_top])

private theorem matrix_linear_eq_lem_3118 {ι : Type} [Fintype ι] (U V : M.Sub ι) :
    st.extend_2 ι (U ⊓ V) = st.extend_2 ι U ⊓ st.extend_2 ι V :=
  st.inj_eq_lem_460 (by rw [map_inf (st.e ι), matrix_linear_eq_lem_2764, matrix_linear_eq_lem_2764, matrix_linear_eq_lem_2764]; exact CoreArithmeticNs170.Sub.submodule_eq_lem_58
                              (fun _ => U) fun _ => V)

private theorem matrix_linear_eq_lem_10300 {κ : Type} [Fintype κ] (U : κ → M.Sub Unit) :
    st.e (Unit × κ) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun i => st.extend_2 Unit (U i)) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : n =>
        CoreArithmeticNs170.Sub.coreArithmeticDef_34 U := by
  rw [CoreArithmeticNs170.Sub.submodule_eq_lem_2, map_finset_inf]
  simp only [Function.comp_def, st.comap, st.matrix_linear_eq_lem_2764, matrix_linear_eq_lem_3356]
  refine CoreArithmeticNs170.Sub.ext fun x => ?_
  simp only [CoreArithmeticNs170.Sub.matrix_eq_lem_854, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6, Function.comp_apply]
  exact forall_comm

private theorem card_eq_of_matrix_lem_24 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ 𝔽)
    (U : κ → M.Sub Unit) :
    (Fintype.card n : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) (st.extend_2 Unit (U i))) =
      ConvexMeasureNs826.matrixLinearDef_900 (⨆ p : κ × n, CoreArithmeticNs170.Sub.suppSumDef (fun r => lin_indep_eq_lem b v r p) (U p.1)) := by
  rw [ConvexMeasureNs826.matrix_eq_lem_654, ← st.matrixLinearDef_900, st.map, st.matrix_linear_eq_lem_10300]
  exact congrArg ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticBlocksNs2.matrix_eq_lem_2972 b v U)

private theorem matrix_linear_prop_lem_30 (A : ConvexMeasureNs210 ℚ) (st : MatrixLinearStableNs b A.M N) :
    A.ConvexMeasureNs68 N (st.extend_2 Unit) (st.matrixLinearDef_30 A.act A.prop_fld_1460) where
  matrixLinearDef_900 := st.matrix_linear_eq_lem_5992
  top := st.matrix_linear_eq_lem_16
  act g S := st.inj_eq_lem_460 (by
    show st.e _ ((st.convex_measure_le_lem_14 (A.act.hom g)).app Unit (st.extend_2 Unit S)) = _
    rw [matrix_linear_eq_lem_14114, matrix_linear_eq_lem_2764, matrix_linear_eq_lem_2764, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9818])
  pair _ _ _ _ a a' := by
    rw [← matrix_linear_eq_lem_3118, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920, matrix_linear_eq_lem_5992]
  power := fun {_} c {_ _} _ _ v x a hx => mul_left_cancel₀ (matrix_card_ne_zero_lem (n := n)) (by
    rw [st.card_eq_of_matrix_lem_24, st.card_eq_of_matrix_lem_24]
    exact A.power c (lin_indep_eq_lem b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j)

end MatrixLinearStableNs
end Stable

theorem finrank_eq_lem_230 : IsFinrankEqPred6 := by
  intro schemes_curves_eq_lem_248 A 𝔽 _ _ ω
  let b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽 := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) 𝔽 ω
  have : Nonempty (Fin (finrank ℚ 𝔽)) := b.index_nonempty
  obtain ⟨N, ⟨st⟩⟩ := schemes_curves_eq_lem_248 𝔽 _ b A.M
  exact ⟨{ b := b
           b_eq := fun j => Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) 𝔽 ω j
           B := (MatrixLinearStableNs.matrix_linear_prop_lem_30 A st).convexMeasureDef_26
           st := st
           act := fun g _ _ S => st.matrix_linear_eq_lem_14114 (A.act.hom g) S
           ext := st.extend_2
           matrix_linear_eq_lem_2918 := fun _ _ U => st.matrix_linear_eq_lem_2764 U
           step := fun _ _ => rfl }⟩

end Arithmetic2.AllDegreesForm

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module

universe u

section h_step_hyp_59396
variable {K G T : Type} [Field K] [CommRing G]

private theorem submodule_eq_lem_394 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) :
    Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a) = ⊤ := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 coeff_ne_zero_of_val_lem)
  have lin : LinearIndependent K (fun τ : s => ((χ τ : G →* K) : G → K)) :=
    (linearIndependent_monoidHom G K).comp (fun τ : s => (χ τ : G →* K)) fun τ τ' h =>
      Subtype.ext (hχ τ.2 τ'.2 (RingHom.ext fun a => DFunLike.congr_fun h a))
  have coef : ∀ τ : s, f (fun σ => if τ = σ then 1 else 0) = 0 := by
    refine Fintype.linearIndependent_iff.1 lin (fun τ => f (fun σ => if τ = σ then 1 else 0))
        (funext fun a => ?_)
    have h0 : f (fun τ : s => χ τ a) = 0 := hle (Submodule.subset_span ⟨a, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h0
    simpa [Finset.sum_apply, mul_comm] using h0
  exact hf (LinearMap.ext fun v => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [coef])

private def IsMatrixMatrixLePred10 {κ μ : Type} (s : Finset T) (R : T → Matrix κ μ K) : Matrix (κ × s) μ K :=
  Matrix.of fun p i => R p.2 p.1 i

variable {μ κ : Type} [Fintype μ] [Fintype κ] {M : ConvexMeasureNs826.{u} K}

private theorem matrix_linear_eq_of_matrix_lem_338 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s)
    (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z : M.Sub μ}
    (IsConvexMeasureExistsPred82 : ∀ a, Z.map (ρ a) ≤ Z) :
    Z.map (IsMatrixMatrixLePred10 s R) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun τ : s => Z.map (R τ) := by
  classical
  have row : ∀ (τ : s) (x : μ → M.W), arithmeticAction M.W (R τ) x = fun k => arithmeticAction M.W (IsMatrixMatrixLePred10 s R) x (k, τ) :=
    fun _ _ => rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun τ => ⟨x, hx, row τ x⟩
  · intro x hx
    choose z hz hzx using fun τ : s => CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 hx τ)
    have idem : ∀ σ : s, ∃ w ∈ Z.1, ∀ τ : s,
        arithmeticAction M.W (R τ) w = (if τ = σ then (1 : K) else 0) • arithmeticAction M.W (R τ) (z σ) := by
      intro σ
      have span : ∀ v ∈ Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a),
          ∃ w ∈ Z.1, ∀ τ : s, arithmeticAction M.W (R τ) w = v τ • arithmeticAction M.W (R τ) (z σ) := by
        intro v core_arithmetic_eq_lem_15176
        induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
        | mem v core_arithmetic_eq_lem_15176 =>
          obtain ⟨a, rfl⟩ := core_arithmetic_eq_lem_15176
          exact ⟨arithmeticAction M.W (ρ a) (z σ), IsConvexMeasureExistsPred82 a ⟨z σ, hz σ, rfl⟩,
              fun τ => by rw [← core_arithmetic_eq_lem_24950, hR, convex_measure_eq_lem_5700]⟩
        | zero => exact ⟨0, Z.1.zero_mem, fun τ => by simp⟩
        | add v v' _ _ core_arithmetic_eq_lem_15176 hv' =>
          obtain ⟨w, hw, e⟩ := core_arithmetic_eq_lem_15176
          obtain ⟨w', hw', e'⟩ := hv'
          exact ⟨w + w', Z.1.add_mem hw hw',
              fun τ => by rw [map_add, e, e', Pi.add_apply, add_smul]⟩
        | smul c v _ core_arithmetic_eq_lem_15176 =>
          obtain ⟨w, hw, e⟩ := core_arithmetic_eq_lem_15176
          exact ⟨c • w, Z.1.smul_mem c hw,
              fun τ => by rw [map_smul, e, Pi.smul_apply, smul_eq_mul, mul_smul]⟩
      exact span _ (by rw [submodule_eq_lem_394 s χ hχ]; trivial)
    choose w hw hwz using idem
    refine ⟨∑ σ, w σ, Z.1.sum_mem fun σ _ => hw σ, funext fun p => ?_⟩
    obtain ⟨k, τ⟩ := p
    have h := congrFun (row τ (∑ σ, w σ)) k
    rw [← h, map_sum, Finset.sum_apply]
    simp only [hwz, Pi.smul_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    exact congrFun (hzx τ) k

private theorem sum_le_of_matrix_lem_8 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s)
    (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z Z' : M.Sub μ}
    (IsConvexMeasureExistsPred82 : ∀ a, Z.map (ρ a) ≤ Z)
    (hZ' : ∀ a, Z'.map (ρ a) ≤ Z') :
    ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) ≤ M.rel Z' Z :=
  calc ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) = ∑ τ : s, M.rel (Z'.map (R τ)) (Z.map (R τ)) :=
        (Finset.sum_coe_sort s _).symm
    _ = M.rel (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun τ : s => Z'.map (R τ)) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun τ : s => Z.map (R τ)) :=
        (CoreArithmeticNs3730.sum_eq_lem_2270 _ _ _).symm
    _ = M.rel (Z'.map (IsMatrixMatrixLePred10 s R)) (Z.map (IsMatrixMatrixLePred10 s R)) := by
        rw [matrix_linear_eq_of_matrix_lem_338 s χ hχ R ρ hR hZ', matrix_linear_eq_of_matrix_lem_338 s χ hχ R ρ hR IsConvexMeasureExistsPred82]
    _ ≤ M.rel Z' Z := CoreArithmeticNs3730.convex_measure_le_of_mono_lem _ _ _ _

end h_step_hyp_59396

section Extension
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}

private theorem matrix_eq_lem_1584 {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype n]
    [DecidableEq n] [DecidableEq ι] (b : Basis n R S) (a : S) (k i : ι) (j j' : n) :
    lin_indep_eq_lem b (a • (1 : Matrix ι ι S)) (k, j) (i, j') = if k =
        i then Algebra.leftMulMatrix b a j j' else 0 := by
  by_cases h : k = i
  · subst h
    simp [lin_indep_eq_lem]
  · simp [lin_indep_eq_lem, h]

private theorem matrix_linear_eq_of_matrix_lem_346 (L : Type) [CommRing L] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matrixMatrixDef_262 L (s * t) = matrixMatrixDef_262 L s * matrixMatrixDef_262 L t :=
  Matrix.map_mul (f := Int.castRingHom L)

private theorem core_arithmetic_eq_of_matrix_lem_664 {n ι κ : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
    (t : Matrix κ ι ℤ) :
    lin_indep_eq_lem b (matrixMatrixDef_262 𝔽 t) = matrixMatrixDef_262 ℚ (matrixMatrixDef_176 n t) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [lin_indep_eq_lem, matrixMatrixDef_176, matrixMatrixDef_262, Matrix.of_apply, Matrix.map_apply]
  rw [map_intCast (Algebra.leftMulMatrix b), ← Matrix.diagonal_intCast]
  by_cases h : j = j'
  · subst h
    simp
  · simp [h]

private theorem matrix_linear_eq_lem_5256 {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (j : Fin (finrank ℚ 𝔽)) : b.repr (y : 𝔽) j = (ω.repr y j : ℚ) := by
  have e : (y : 𝔽) = ∑ i, ((ω.repr y i : ℤ) : ℚ) • b i := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem matrix_eq_of_finrank_lem {ι : Type} [DecidableEq ι] {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽}
    (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    lin_indep_eq_lem b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) =
        matrixMatrixDef_262 ℚ (lin_indep_eq_lem ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [matrix_eq_lem_1584, matrixMatrixDef_262, Matrix.map_apply]
  split_ifs
  · rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb, ← matrix_linear_eq_lem_5256 hb]
    push_cast
    rfl
  · simp

private theorem finrank_matrix_eq_lem_6 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (a : 𝓞 𝔽)
    (t : Matrix κ ι ℤ) :
    lin_indep_eq_lem ω (a • (1 : Matrix κ κ (𝓞 𝔽))) * matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t =
      matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t * lin_indep_eq_lem ω (a • (1 : Matrix ι ι (𝓞 𝔽))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matrix_eq_lem_1584, matrixMatrixDef_176, mul_comm]

private theorem matrix_linear_eq_of_finrank_matrix_lem (π : Pair 𝔽) {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 𝔽) :
    matrixZmodDef_6 ω π κ * matrixMatrixDef_262 (PrimeZmodPrimeStruct π.1) (lin_indep_eq_lem ω (a • (1 : Matrix κ κ (𝓞 𝔽)))) =
        π.tensor_liouville_le_lem_2 a • matrixZmodDef_6 ω π κ := by
  ext k ⟨i, j⟩
  have key : ∑ j', π.tensor_liouville_le_lem_2 (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : PrimeZmodPrimeStruct π.1) =
      π.tensor_liouville_le_lem_2 a * π.tensor_liouville_le_lem_2 (ω j) := by
    have h1 : ∀ j', π.tensor_liouville_le_lem_2 (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : PrimeZmodPrimeStruct π.1) =
        π.tensor_liouville_le_lem_2 ((Algebra.leftMulMatrix ω a j' j) • ω j') := fun j' => by
          rw [map_zsmul, zsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j' _ => h1 j', ← map_sum, ← map_mul]
    congr 1
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact ω.sum_repr (a * ω j)
  by_cases h : k = i
  · subst h
    simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixZmodDef_6, matrix_eq_lem_1584, matrixMatrixDef_262, key]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixZmodDef_6, matrix_eq_lem_1584, matrixMatrixDef_262, h]

private theorem finrank_eq_of_matrix_lem_14 (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) :
    matrixMatrixDef_262 (PrimeZmodPrimeStruct π.1) t * matrixZmodDef_6 ω π ι =
        matrixZmodDef_6 ω π κ * matrixMatrixDef_262 (PrimeZmodPrimeStruct π.1) (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t) := by
  classical
  ext k ⟨i, j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixZmodDef_6, matrixMatrixDef_176, matrixMatrixDef_262, mul_comm]

end Extension

section Stable
variable {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : WittSubspaceNs622 A.toConvexMeasureNs210 𝔽 ω)

private theorem matrix_le_lem_116 {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (E.st.e μ U).map (matrixMatrixDef_262 ℚ (lin_indep_eq_lem ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤ E.st.e μ U := by
  rw [← matrix_eq_of_finrank_lem E.b_eq, ← E.st.map]
  refine OrderHomClass.mono (E.st.e μ) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]
  exact U.1.smul_mem _ hx

private theorem matrix_le_of_prime_lem_4 (P : Nat.Primes) {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ)
    (a : 𝓞 𝔽) :
    (A.red P (E.st.e μ U)).map (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (lin_indep_eq_lem ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤
      A.red P (E.st.e μ U) :=
  (A.convex_measure_le_of_matrix_lem_34 P _ _).1.trans ((A.red P).monotone (matrix_le_lem_116 E U a))

end Stable

theorem finrank_eq_lem_282 : IsFinrankEqPred28 := by
  intro prime A 𝔽 _ _ ω E P s ι κ _ _ t S
  classical
  have hY : E.st.e κ (S.map (matrixMatrixDef_262 𝔽 t)) =
      (E.st.e ι S).map (matrixMatrixDef_262 ℚ (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t)) := by
    rw [E.st.map, core_arithmetic_eq_of_matrix_lem_664]
  refine le_trans ?_ (A.convex_measure_le_of_matrix_lem_34 P (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)).2
  have e1 : ∀ τ : 𝓞 𝔽 →+* WittSubspaceNs46 P, E.zmodZmodDef ⟨P, τ⟩ (S.map (matrixMatrixDef_262 𝔽 t)) =
      (A.red P ((E.st.e ι S).map (matrixMatrixDef_262 ℚ (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t)))).map
          (matrixZmodDef_6 ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [WittSubspaceNs622.zmodZmodDef, hY]
  have e2 : ∀ τ : 𝓞 𝔽 →+* WittSubspaceNs46 P, (E.zmodZmodDef ⟨P, τ⟩ S).map (matrixMatrixDef_262 _ t) =
      ((A.red P (E.st.e ι S)).map (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t))).map
          (matrixZmodDef_6 ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [WittSubspaceNs622.zmodZmodDef, CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_eq_lem_46, finrank_eq_of_matrix_lem_14]
  simp only [e1, e2]
  have hZ' : ∀ a : 𝓞 𝔽, (A.red P ((E.st.e ι S).map (matrixMatrixDef_262 ℚ (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t)))).map
      (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (lin_indep_eq_lem ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        A.red P ((E.st.e ι S).map (matrixMatrixDef_262 ℚ (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t))) := fun a => by
    rw [← hY]
    exact matrix_le_of_prime_lem_4 E P _ a
  have IsConvexMeasureExistsPred82 : ∀ a : 𝓞 𝔽, ((A.red P (E.st.e ι S)).map
      (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t))).map
      (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (lin_indep_eq_lem ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        (A.red P (E.st.e ι S)).map (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t)) := fun a => by
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_linear_eq_of_matrix_lem_346, finrank_matrix_eq_lem_6, matrix_linear_eq_of_matrix_lem_346, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (matrix_le_of_prime_lem_4 E P S a)
  refine sum_le_of_matrix_lem_8 s (fun τ => Pair.tensor_liouville_le_lem_2 ⟨P, τ⟩) ?_ (fun τ => matrixZmodDef_6 ω ⟨P, τ⟩ κ)
    (fun a => matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (lin_indep_eq_lem ω (a • (1 : Matrix κ κ (𝓞 𝔽)))))
        (fun τ a => matrix_linear_eq_of_finrank_matrix_lem ⟨P, τ⟩ a)
    IsConvexMeasureExistsPred82 hZ'
  intro τ _ τ' _ h
  exact (prime 𝔽 P).2 τ τ' fun a => DFunLike.congr_fun h a

end Arithmetic2.AllDegreesForm

end

end
