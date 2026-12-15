module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisStruct138
public import Proofs.CoreArithmetic.ArtinGaloisNs560CoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs560AbsAbs
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1242
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def artinGaloisDef_1516 {D : Type} {n n' : ℕ} (h : n = n') (X : towerBound → convexMeasureDef_696 D n) : towerBound → convexMeasureDef_696 D n' :=
  fun ω => cast (congrArg (convexMeasureDef_696 D) h) (X ω)

theorem artin_galois_eq_lem_2752 (E : SchemesCurvesNs564 L) {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (a : ConvexMeasureNs884 L)
    (X : towerBound → convexMeasureDef_696 E.w.D n) : E.ℛ.matrix_linear_exists_lem_470 a n X = E.ℛ.matrix_linear_exists_lem_470 a n' (artinGaloisDef_1516 h X) := by
  subst h
  rfl

theorem artin_galois_eq_lem_9942 (E : SchemesCurvesNs564 L) {n n' : ℕ} (h : n = n') (X : towerBound → convexMeasureDef_696 E.w.D n) :
    E.S.CoreArithmeticNs2796 X = E.S.CoreArithmeticNs2796 (artinGaloisDef_1516 h X) := by
  subst h
  rfl

theorem artin_galois_eq_lem_6306 (E : SchemesCurvesNs564 L) {n n' k k' : ℕ} (h : n = n') (h' : k = k') (X : towerBound → convexMeasureDef_696 E.w.D n)
    (Y : towerBound → convexMeasureDef_696 E.w.D k) : E.mvpoly_poly_deriv_exists_lem_52 (artinGaloisDef_1516 h X) (artinGaloisDef_1516 h' Y) = artinGaloisDef_1516 h (E.mvpoly_poly_deriv_exists_lem_52 X Y) := by
  subst h
  subst h'
  rfl

theorem artin_galois_eq_lem_8448 (E : SchemesCurvesNs564 L) {q q' : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (Y : towerBound → convexMeasureDef_696 E.w.D q') :
    E.w.zmodDef_188 1 X (fun o => (1 : 𝓞 L) * E.w.artinGaloisDef_1058 1 Y o) = E.mvpoly_poly_deriv_exists_lem_52 X Y := by
  funext o j
  simp only [AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.zmodDef_188, AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, SchemesCurvesNs564.mvpoly_poly_deriv_exists_lem_52, coreArithmeticDef_818, zmodDef_370, AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, one_mul,
    Pi.add_apply]
  congr 1
  rw [Module.Basis.repr_sum_self]
  simp

def IsZmodZmodPropPred10 {ι : Type} [DecidableEq ι] {x y : ι} (hxy : x ≠ y) : Option (Option (ArtinGaloisStruct138 x y)) ≃ ι where
  toFun o := match o with
    | none => x
    | some none => y
    | some (some z) => z.1
  invFun i := if h : i = x then none else if h' : i = y then some none else some (some ⟨i, h, h'⟩)
  left_inv o := by
    rcases o with _ | _ | z
    · simp
    · simp [hxy.symm]
    · simp [z.2.1, z.2.2]
  right_inv i := by
    by_cases h : i = x
    · subst h
      simp
    · by_cases h' : i = y
      · subst h'
        simp [h]
      · simp [h, h']

def wittSubspaceDef_102 (D : Type) {ι : Type} [DecidableEq ι] (q : ι → ℕ) {x y : ι} (hxy : x ≠ y) {n₁ n₂ : ℕ}
    (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) :
    (∀ i, convexMeasureDef_696 D (q i)) ≃ convexMeasureDef_696 D n₁ × convexMeasureDef_696 D n₂ × (ArtinGaloisStruct138 x y → convexMeasureDef_696 D n₂) where
  toFun c := (cast (congrArg (convexMeasureDef_696 D) hx) (c x), cast (congrArg (convexMeasureDef_696 D) (hz y hxy.symm)) (c y),
    fun z => cast (congrArg (convexMeasureDef_696 D) (hz z.1 z.2.1)) (c z.1))
  invFun p i := if h : i = x then cast (congrArg (convexMeasureDef_696 D) ((congrArg q h).trans hx)).symm p.1
    else if h' : i = y then cast (congrArg (convexMeasureDef_696 D) (hz i h)).symm p.2.1
    else cast (congrArg (convexMeasureDef_696 D) (hz i h)).symm (p.2.2 ⟨i, h, h'⟩)
  left_inv c := by
    funext i
    by_cases h : i = x
    · subst h
      simp
    · by_cases h' : i = y
      · subst h'
        simp [h]
      · simp [h, h']
  right_inv p := by
    obtain ⟨a, b, f⟩ := p
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp [hxy.symm]
    · funext z
      simp [z.2.1, z.2.2]

theorem convex_measure_eq_lem_2132 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y) (q : ι → ℕ)
    [∀ z, NeZero (q z)] {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)) (hx : q x = n₁)
    (hz : ∀ z, z ≠ x → q z = n₂) (matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 X) :
    MatrixLinearNs1134 fun ω => (artinGaloisDef_1516 hx (X x) ω, artinGaloisDef_1516 (hz y hxy.symm) (X y) ω,
      fun z : ArtinGaloisStruct138 x y => artinGaloisDef_1516 (hz z.1 z.2.1) (X z.1) ω) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 matrix_eq_zero_lem_168 (wittSubspaceDef_102 E.w.D q hxy hx hz)

theorem artin_galois_eq_lem_8162 (E : SchemesCurvesNs564 L) {ν : Type} [Fintype ν] [DecidableEq ν] {n n' : ℕ} [NeZero n] [NeZero n']
    (X : towerBound → convexMeasureDef_696 E.w.D n) (Y : towerBound → convexMeasureDef_696 E.w.D n') (T : ν → towerBound → convexMeasureDef_696 E.w.D n')
    (h : MatrixLinearNs1134 fun ω => (X ω, Y ω, fun z => T z ω)) : MatrixLinearNs1134 fun ω => (E.mvpoly_poly_deriv_exists_lem_52 X Y ω, Y ω, fun z => T z ω) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h
    { toFun := fun p => (fun j => p.1 j + (((p.2.1 j).val : ℕ) : ZMod n), p.2.1, p.2.2)
      invFun := fun p => (fun j => p.1 j - (((p.2.1 j).val : ℕ) : ZMod n), p.2.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

theorem mono_eventually_lem_4 (E : SchemesCurvesNs564 L) {f f' : SchemesCurvesNs564.ArtinGaloisNs950 L} (h : ∀ τ j, f τ j ≤ f' τ j) (τ : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.IsSubmoduleIffPred f τ k μ ≤ E.IsSubmoduleIffPred f' τ k μ := by
  unfold SchemesCurvesNs564.IsSubmoduleIffPred
  apply Finset.sum_le_sum
  intro j _
  have := h τ j
  split_ifs <;> first | exact le_rfl | positivity | (exfalso; omega)

theorem artin_galois_ne_lem_48 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y)
    (a : ι → ConvexMeasureNs884 L) (m : ℕ) {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X X' : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)) (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) (matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 X)
    (hF : ∀ z, E.ArtinGaloisNs1154 m (a z) (q z)) (h_step_hyp_34964 : X' x = E.mvpoly_poly_deriv_exists_lem_52 (X x) (X y)) (h_ne_hyp_188 : ∀ z, z ≠ x → X' z = X z) :
    E.artinGaloisDef_332 a q X' = E.ℛ.matrix_linear_exists_lem_470 (a x) n₁ (E.mvpoly_poly_deriv_exists_lem_52 (artinGaloisDef_1516 hx (X x)) (artinGaloisDef_1516 (hz y hxy.symm) (X y))) ⊞₂
      E.ℛ.matrix_linear_exists_lem_470 (a y) n₂ (artinGaloisDef_1516 (hz y hxy.symm) (X y)) ⊞₂
      E.artinGaloisDef_332 (fun z : ArtinGaloisStruct138 x y => a z.1) (fun _ => n₂) (fun z => artinGaloisDef_1516 (hz z.1 z.2.1) (X z.1)) := by
  let U := E.mvpoly_poly_deriv_exists_lem_52 (artinGaloisDef_1516 hx (X x)) (artinGaloisDef_1516 (hz y hxy.symm) (X y))
  let Y₀ := artinGaloisDef_1516 (hz y hxy.symm) (X y)
  let T₀ : ArtinGaloisStruct138 x y → towerBound → convexMeasureDef_696 E.w.D n₂ := fun z => artinGaloisDef_1516 (hz z.1 z.2.1) (X z.1)
  let a' : Option (Option (ArtinGaloisStruct138 x y)) → ConvexMeasureNs884 L := fun o => match o with
    | none => a x
    | some none => a y
    | some (some z) => a z.1
  let qq := ArtinGaloisNs560.absAbsDef (ι := ArtinGaloisStruct138 x y) n₁ n₂ n₂
  let matrixDef_688 : ∀ o, towerBound → convexMeasureDef_696 E.w.D (qq o) := ArtinGaloisNs560.absDef_176 U Y₀ T₀
  have val_fld_5744 : MatrixLinearNs1134 fun ω => (U ω, Y₀ ω, fun z => T₀ z ω) := artin_galois_eq_lem_8162 E _ _ _ (convex_measure_eq_lem_2132 E hxy q X hx hz matrix_eq_zero_lem_168)
  have hJX : E.IsArtinGaloisPropPred54 matrixDef_688 := ArtinGaloisNs560.artin_galois_eq_lem_7410 _ _ _ val_fld_5744
  have h_eq_hyp_5914 : ∀ o, E.ArtinGaloisNs1154 m (a' o) (qq o) := by
    intro o
    rcases o with _ | _ | z
    · show E.ArtinGaloisNs1154 m (a x) n₁
      rw [← hx]
      exact hF x
    · show E.ArtinGaloisNs1154 m (a y) n₂
      rw [← hz y hxy.symm]
      exact hF y
    · show E.ArtinGaloisNs1154 m (a z.1) n₂
      rw [← hz z.1 z.2.1]
      exact hF z.1
  have hX' := convex_measure_iff_lem_316.1 hJX
  have hxo : ∀ o, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 (a' o) (qq o) (matrixDef_688 o)) ∧ ConvexMeasureConeNs2 (matrixDef_688 o) (E.ℛ.matrix_linear_exists_lem_470 (a' o) (qq o) (matrixDef_688 o)) := by
    intro o
    have hT : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (a' o) :=
      ⟨(h_eq_hyp_5914 o).1, (h_eq_hyp_5914 o).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (h_eq_hyp_5914 o).2.2.2.1⟩
    exact ⟨E.ℛ.coreArithmeticDef_824 (matrixDef_688 o) hT (h_eq_hyp_5914 o).2.2.2.2 (hX'.1 o), E.ℛ.fix (matrixDef_688 o) hT (h_eq_hyp_5914 o).2.2.2.2 (hX'.1 o)⟩
  have hD : E.w.W.IsDense := E.w.toConvexMeasureReductionNs.artin_galois_eq_lem_1964
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 hX'.2 hxo
  let e : Option (Option (ArtinGaloisStruct138 x y)) ≃ ι := IsZmodZmodPropPred10 hxy
  have matrix_linear_exists_lem_288 : ∀ o, E.ℛ.matrix_linear_exists_lem_470 (a (e o)) (q (e o)) (X' (e o)) = E.ℛ.matrix_linear_exists_lem_470 (a' o) (qq o) (matrixDef_688 o) := by
    intro o
    rcases o with _ | _ | z
    · show E.ℛ.matrix_linear_exists_lem_470 (a x) (q x) (X' x) = E.ℛ.matrix_linear_exists_lem_470 (a x) n₁ (E.mvpoly_poly_deriv_exists_lem_52 (artinGaloisDef_1516 hx (X x)) (artinGaloisDef_1516 (hz y hxy.symm) (X y)))
      rw [h_step_hyp_34964, artin_galois_eq_lem_6306]
      exact artin_galois_eq_lem_2752 E hx (a x) _
    · show E.ℛ.matrix_linear_exists_lem_470 (a y) (q y) (X' y) = E.ℛ.matrix_linear_exists_lem_470 (a y) n₂ Y₀
      rw [h_ne_hyp_188 y hxy.symm]
      exact artin_galois_eq_lem_2752 E _ (a y) _
    · show E.ℛ.matrix_linear_exists_lem_470 (a z.1) (q z.1) (X' z.1) = E.ℛ.matrix_linear_exists_lem_470 (a z.1) n₂ (T₀ z)
      rw [h_ne_hyp_188 z.1 z.2.1]
      exact artin_galois_eq_lem_2752 E _ (a z.1) _
  calc E.artinGaloisDef_332 a q X' = core_arithmetic_prop_lem_1546 Finset.univ (fun i => E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X' i)) := rfl
    _ = core_arithmetic_prop_lem_1546 (Finset.univ.map e.toEmbedding) (fun i => E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X' i)) := by
      rw [Finset.map_univ_equiv]
    _ = core_arithmetic_prop_lem_1546 Finset.univ (fun o => E.ℛ.matrix_linear_exists_lem_470 (a (e o)) (q (e o)) (X' (e o))) :=
      CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 h_step_hyp_13302 e.toEmbedding (fun o _ => by
        show E.ℛ.matrix_linear_exists_lem_470 (a (e o)) (q (e o)) (X' (e o)) ∈ 𝒦
        rw [matrix_linear_exists_lem_288 o]
        exact hmem o)
    _ = core_arithmetic_prop_lem_1546 Finset.univ (fun o => E.ℛ.matrix_linear_exists_lem_470 (a' o) (qq o) (matrixDef_688 o)) := by
      congr 1
      funext o
      exact matrix_linear_exists_lem_288 o
    _ = _ := ArtinGaloisNs560.core_arithmetic_eq_lem_22348 h_step_hyp_13302 _ hmem

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1242

end
