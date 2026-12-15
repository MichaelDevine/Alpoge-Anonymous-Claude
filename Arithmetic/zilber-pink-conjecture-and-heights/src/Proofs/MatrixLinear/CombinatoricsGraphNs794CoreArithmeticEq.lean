module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs512Part2
public import Proofs.MatrixLinear.CombinatoricsGraphNs794SubmoduleMatrixExistsPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs794SumExistsPred70Part2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
open CoreArithmeticNs3666 ConvexMeasureNs2026 CoreArithmeticNs170 ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_eq_lem_15414 {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') {S T : M.Sub Unit} (hS : S ∈ 𝒰) (hT : T ∈ 𝒰') :
    matrixLinearDef_900 (S ⊓ T) = matrixLinearDef_900 S * matrixLinearDef_900 T := by
  have e : S.convexMeasureDef_624 T = (S ⊓ T).map (Matrix.of fun (_ : Unit × Unit) (_ : Unit) => (1 : K)) := by
    refine CoreArithmeticNs170.Sub.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨h1, h2⟩ := hx
      refine ⟨fun _ => x ((), ()), ⟨CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 h1 (), ?_⟩, funext fun _ => by simp [matrix_sum_iff_lem_12]⟩
      simpa [arithmeticAction, Fintype.sum_prod_type] using CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 (CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 h2) ()
    · obtain ⟨y, ⟨h1, h2⟩, rfl⟩ := hx
      exact ⟨CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun _ => by simpa [matrix_sum_iff_lem_12] using h1,
        CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.2 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun _ => by simpa [arithmeticAction, Fintype.sum_prod_type] using h2)⟩
  rw [← h S T (.gen hS) (.gen hT), e, matrix_linear_eq_of_matrix_inj_lem_2]
  intro x hx
  funext u
  simpa [matrix_sum_iff_lem_12] using congrFun hx ((), ())

theorem convex_measure_iff_lem_88 (U : M.Sub Unit) : ConvexMeasureNs836 (FilteredRingGrading.propIndicator U : M.F) 1 := by
  refine ⟨fun a => ?_, by norm_num [FilteredRingGrading.convex_measure_le_lem_1502], by norm_num [FilteredRingGrading.convex_measure_le_lem_1502]⟩
  have key (n : ℤ) : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le
  simp only [FilteredRingGrading.convex_measure_le_lem_1502, Int.cast_nonpos, Int.ceil_le, Int.cast_zero, by simpa using key 1]

theorem core_arithmetic_eq_lem_13192 (v : OnePoint K) : ∃ c : K, c ≠ 0 ∧ ∀ y : Fin 2 → M.W,
    arithmeticAction M.W (matrixDef_770 (IsConvexMeasureExistsPred2 v) 2) (arithmeticAction M.W (matrixDef_736 (matrixDef_26 v) 2) y) = fun _ => c • y 0 := by
  induction v using OnePoint.rec <;> [refine ⟨-1, by simp, ?_⟩; refine ⟨1, one_ne_zero, ?_⟩] <;>
    exact fun y => funext fun _ => by
      simp [matrix_sum_iff_lem_12, matrixDef_770, matrixDef_736, matrixMatrixDef_274, matrixDef_26, IsConvexMeasureExistsPred2, Fin.sum_univ_two, Polynomial.coeff_X,
        Polynomial.coeff_one]

theorem core_arithmetic_le_lem_4848 {X : M.Sub (Fin 2)} {U : M.Sub Unit} {v : OnePoint K} (h : X.map (matrixDef_770 (IsConvexMeasureExistsPred2 v) 2) ≤ U) :
    X ≤ (sum_eq_of_has_deriv_lem fun j : Fin 2 => (FilteredRingGrading.propIndicator U).step ((1 : ℕ) - j)).map (matrixDef_736 (matrixDef_26 v) 2) := by
  obtain ⟨c, hc, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := core_arithmetic_eq_lem_13192 (M := M) v
  have hs : matrixDef_736 (matrixDef_26 v) 2 * (matrixDef_736 (matrixDef_26 v) 2)⁻¹ = 1 := by
    refine Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ?_)
    induction v using OnePoint.rec <;> simp [Matrix.det_fin_two, matrixDef_736, matrixMatrixDef_274, matrixDef_26,
        Polynomial.coeff_one]
  calc X = (X.map (matrixDef_736 (matrixDef_26 v) 2)⁻¹).map (matrixDef_736 (matrixDef_26 v) 2) := by
        rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, hs, CoreArithmeticNs170.Sub.matrix_eq_lem]
    _ ≤ _ := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (le_iInf fun j => ?_)
  refine CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 ?_
  fin_cases j
  · intro y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
    have key : arithmeticAction M.W (matrixDef_736 (matrixDef_26 v) 2)⁻¹ x 0 = c⁻¹ • arithmeticAction M.W (matrixDef_770 (IsConvexMeasureExistsPred2 v) 2) x () := by
      have e := congrFun (matrix_linear_eq_of_mvpoly_poly_lem_12 (arithmeticAction M.W (matrixDef_736 (matrixDef_26 v) 2)⁻¹ x)) ()
      rw [core_arithmetic_eq_lem_6568 (matrixDef_736 (matrixDef_26 v) 2), hs, core_arithmetic_eq_lem_248] at e
      rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]
    convert U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩) using 1
    · norm_num [FilteredRingGrading.convex_measure_le_lem_1502]
    · funext u
      simpa [arithmeticAction, Fin.sum_univ_two] using key
  · simp [FilteredRingGrading.convex_measure_le_lem_1502]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

theorem card_le_lem_634 (N : Finset (OnePoint K)) (Λ : OnePoint K → M.Sub Unit) {X : M.Sub (Fin 2)}
    (h : ∀ v ∈ N, X.map (matrixDef_770 (IsConvexMeasureExistsPred2 v) 2) ≤ Λ v) (s : OnePoint K) :
    X.map (matrixDef_770 (IsConvexMeasureExistsPred2 s) 2) ≤ (convexMeasureDef_844 p N (fun v => FilteredRingGrading.propIndicator (Λ v)) s).step (N.card - 1) := by
  let D : Data2 M N.card :=
    { g := fun i => matrixDef_26 (N.equivFin.symm i).1
      det := fun i => by induction (N.equivFin.symm i).1 using OnePoint.rec <;> simp [matrixDef_26,
          Matrix.det_fin_two_of]
      IsMatrixLePred24 := core_arithmetic_ne_lem_110 N
      z := fun i => FilteredRingGrading.propIndicator (Λ (N.equivFin.symm i).1)
      R := fun _ => 1
      int := fun _ => convex_measure_iff_lem_88 _ }
  have hN : ∀ v, v ∈ N ↔ v ∈ Set.range fun i => (N.equivFin.symm i).1 := fun v =>
    ⟨fun core_arithmetic_eq_lem_15176 => ⟨N.equivFin ⟨v, core_arithmetic_eq_lem_15176⟩, by simp⟩, fun ⟨i, e⟩ => e ▸ (N.equivFin.symm i).2⟩
  have hg : ∀ i, D.matrix_linear_prop_of_mvpoly_poly_lem_16 i (IsConvexMeasureExistsPred2 (N.equivFin.symm i).1) = 0 := fun i => by
    simp only [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, D]
    induction (N.equivFin.symm i).1 using OnePoint.rec <;> simp [matrixDef_26, IsConvexMeasureExistsPred2]
  have hidx : D.IsArtinGaloisLtPred2 (N.card - 1) = 2 := by
    simp [Data2.IsArtinGaloisLtPred2, Data2.PolynomialRingsNs1248, D]
  have hs : IsConvexMeasureExistsPred2 s ≠ 0 := by induction s using OnePoint.rec <;> simp [IsConvexMeasureExistsPred2, Prod.ext_iff]
  rw [convex_measure_eq_lem_7620 p N _ s D _ hN hg (fun _ => rfl), Data2.convex_measure_eq_lem_4358, hidx, Data2.matrix_linear_eq_lem_7538 D 2 hs]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (le_trans (le_iInf fun i => core_arithmetic_le_lem_4848 (h _ (N.equivFin.symm i).2)) (D.matrix_linear_ne_zero_lem_210 le_rfl))

omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]

def coreArithmeticDef_2184 (M : ConvexMeasureNs826.{0} K) : (CombinatoricsGraphNs350 M).Sub (Fin 2) :=
  (flat (M := M.toCoreArithmeticNs170)).symm (Sub.suppSumDef (fun q : Fin 2 × Fin 2 => if q.1 = q.2 then 1 else 0) ⊤)

def poly_eq_lem_2 (M : ConvexMeasureNs826.{0} K) (s : OnePoint K) : (CombinatoricsGraphNs350 M).Sub Unit := (coreArithmeticDef_2184 M).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) 2)

def suppCoeffDef (s : OnePoint K) : Fin 2 → K := ![(IsConvexMeasureExistsPred2 s).2, (IsConvexMeasureExistsPred2 s).1]

private theorem matrix_linear_eq_lem_8822 (s : OnePoint K) : flat (poly_eq_lem_2 M s : (M.toCoreArithmeticNs170.power_2 (Fin 2)).Sub Unit) =
    (⊤ : M.Sub Unit).suppSumDef fun q : Unit × Fin 2 => suppCoeffDef s q.2 := by
  refine (CoreArithmeticNs170.matrix_linear_eq_of_matrix_lem_1364 (M := M.toCoreArithmeticNs170) (matrixDef_770 (IsConvexMeasureExistsPred2 s) 2) (coreArithmeticDef_2184 M)).trans ?_
  rw [coreArithmeticDef_2184, flat.apply_symm_apply, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1176]
  congr 1
  funext ⟨u, k⟩
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, submoduleMatrixMatrixDef_6, matrixDef_770, suppCoeffDef, Fintype.sum_prod_type]

theorem core_arithmetic_eq_lem_21926 {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (poly_eq_lem_2 M s).1 ↔ ∃ w : M.W, x = fun _ k => suppCoeffDef s k • w := by
  show (fun p : Unit × Fin 2 => x p.1 p.2) ∈ (flat (poly_eq_lem_2 M s : (M.toCoreArithmeticNs170.power_2 (Fin 2)).Sub Unit)).1 ↔ _
  rw [matrix_linear_eq_lem_8822, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240]
  simp [funext_iff]

theorem core_arithmetic_ne_zero_lem_140 {s s' : OnePoint K} (h : s ≠ s') : suppCoeffDef s 0 * suppCoeffDef s' 1 - suppCoeffDef s 1 * suppCoeffDef s' 0 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec <;> simp_all [suppCoeffDef, IsConvexMeasureExistsPred2,
      sub_eq_zero, eq_comm]

theorem core_arithmetic_eq_lem_2884 {s s' : OnePoint K} (h : s ≠ s') : poly_eq_lem_2 M s ⊓ poly_eq_lem_2 M s' = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨w, rfl⟩ := core_arithmetic_eq_lem_21926.1 hx.1
  obtain ⟨w', hw'⟩ := core_arithmetic_eq_lem_21926.1 hx.2
  have e0 := congrFun (congrFun hw' ()) 0
  have e1 := congrFun (congrFun hw' ()) 1
  have hw : (suppCoeffDef s 0 * suppCoeffDef s' 1 - suppCoeffDef s 1 * suppCoeffDef s' 0) • w = 0 := by
    rw [sub_smul, mul_smul, mul_smul, smul_comm (suppCoeffDef s 0), smul_comm (suppCoeffDef s 1), e0, e1,
      smul_comm (suppCoeffDef s' 1), sub_self]
  rw [smul_eq_zero_iff_right (core_arithmetic_ne_zero_lem_140 h)] at hw
  exact CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 (by simp [hw]; rfl)

theorem core_arithmetic_eq_lem_7882 (hM : M.mass_2 = 1) (s : OnePoint K) : matrixLinearDef_900 (poly_eq_lem_2 M s) = 1 / 2 := by
  obtain ⟨k, hk⟩ : ∃ k, suppCoeffDef s k = 1 := by
    induction s using OnePoint.rec <;> simp [suppCoeffDef, IsConvexMeasureExistsPred2, Fin.exists_fin_two]
  rw [show matrixLinearDef_900 (M := CombinatoricsGraphNs350 M) (poly_eq_lem_2 M s) = matrixLinearDef_900 (M := M) (flat (poly_eq_lem_2 M s : (M.toCoreArithmeticNs170.power_2 (Fin 2)).Sub Unit)) / 2
    from matrix_linear_eq_lem_12844 _, matrix_linear_eq_lem_8822, CoreArithmeticNs170.Sub.suppSumDef, matrix_linear_eq_of_matrix_inj_lem_2, ConvexMeasureNs826.card_eq_lem_38, hM]
  · norm_num
  · intro x hx
    funext u
    simpa [matrix_sum_iff_lem_12, hk] using congrFun hx ((), k)

theorem core_arithmetic_eq_lem_16452 (hM : M.mass_2 = 1) : (CombinatoricsGraphNs350 M).mass_2 = 1 := by
  rw [ConvexMeasureNs826.mass_2, show matrixLinearDef_900 (M := CombinatoricsGraphNs350 M) (⊤ : (CombinatoricsGraphNs350 M).Sub Unit) =
    matrixLinearDef_900 (M := M) (flat (⊤ : (M.toCoreArithmeticNs170.power_2 (Fin 2)).Sub Unit)) / 2 from matrix_linear_eq_lem_12844 _, OrderIso.map_top, ConvexMeasureNs826.card_eq_lem_38, hM]
  norm_num

theorem core_arithmetic_eq_lem_4968 (f : Module.End K M.W) (s : OnePoint K) : (poly_eq_lem_2 M s).CoreArithmeticNs50 (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := core_arithmetic_eq_lem_21926.1 hx
  exact core_arithmetic_eq_lem_21926.2 ⟨f w, funext fun _ => funext fun k => map_smul f (suppCoeffDef s k) w⟩
end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
