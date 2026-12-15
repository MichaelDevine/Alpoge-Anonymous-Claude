module
public import Proofs.ArtinGalois.ArtinGaloisNs1242ArtinGalois1516

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1766
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1242

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_2178 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y)
    (a : ι → ConvexMeasureNs884 L) (m : ℕ) {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)) (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) (matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 X)
    (hF : ∀ z, E.ArtinGaloisNs1154 m (a z) (q z)) :
    E.artinGaloisDef_332 a q X = E.ℛ.matrix_linear_exists_lem_470 (a x) n₁ (artinGaloisDef_1516 hx (X x)) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 (a y) n₂ (artinGaloisDef_1516 (hz y hxy.symm) (X y)) ⊞₂
      E.artinGaloisDef_332 (fun z : ArtinGaloisStruct138 x y => a z.1) (fun _ => n₂) (fun z => artinGaloisDef_1516 (hz z.1 z.2.1) (X z.1)) := by
  let U := artinGaloisDef_1516 hx (X x)
  let Y₀ := artinGaloisDef_1516 (hz y hxy.symm) (X y)
  let T₀ : ArtinGaloisStruct138 x y → towerBound → convexMeasureDef_696 E.w.D n₂ := fun z => artinGaloisDef_1516 (hz z.1 z.2.1) (X z.1)
  let a' : Option (Option (ArtinGaloisStruct138 x y)) → ConvexMeasureNs884 L := fun o => match o with
    | none => a x
    | some none => a y
    | some (some z) => a z.1
  let qq := ArtinGaloisNs560.absAbsDef (ι := ArtinGaloisStruct138 x y) n₁ n₂ n₂
  let matrixDef_688 : ∀ o, towerBound → convexMeasureDef_696 E.w.D (qq o) := ArtinGaloisNs560.absDef_176 U Y₀ T₀
  have val_fld_5744 : MatrixLinearNs1134 fun ω => (U ω, Y₀ ω, fun z => T₀ z ω) := convex_measure_eq_lem_2132 E hxy q X hx hz matrix_eq_zero_lem_168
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
  have matrix_linear_exists_lem_288 : ∀ o, E.ℛ.matrix_linear_exists_lem_470 (a (e o)) (q (e o)) (X (e o)) = E.ℛ.matrix_linear_exists_lem_470 (a' o) (qq o) (matrixDef_688 o) := by
    intro o
    rcases o with _ | _ | z
    · show E.ℛ.matrix_linear_exists_lem_470 (a x) (q x) (X x) = E.ℛ.matrix_linear_exists_lem_470 (a x) n₁ (artinGaloisDef_1516 hx (X x))
      exact artin_galois_eq_lem_2752 E hx (a x) _
    · show E.ℛ.matrix_linear_exists_lem_470 (a y) (q y) (X y) = E.ℛ.matrix_linear_exists_lem_470 (a y) n₂ Y₀
      exact artin_galois_eq_lem_2752 E _ (a y) _
    · show E.ℛ.matrix_linear_exists_lem_470 (a z.1) (q z.1) (X z.1) = E.ℛ.matrix_linear_exists_lem_470 (a z.1) n₂ (T₀ z)
      exact artin_galois_eq_lem_2752 E _ (a z.1) _
  calc E.artinGaloisDef_332 a q X = core_arithmetic_prop_lem_1546 Finset.univ (fun i => E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) := rfl
    _ = core_arithmetic_prop_lem_1546 (Finset.univ.map e.toEmbedding) (fun i => E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) := by
      rw [Finset.map_univ_equiv]
    _ = core_arithmetic_prop_lem_1546 Finset.univ (fun o => E.ℛ.matrix_linear_exists_lem_470 (a (e o)) (q (e o)) (X (e o))) :=
      CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 h_step_hyp_13302 e.toEmbedding (fun o _ => by
        show E.ℛ.matrix_linear_exists_lem_470 (a (e o)) (q (e o)) (X (e o)) ∈ 𝒦
        rw [matrix_linear_exists_lem_288 o]
        exact hmem o)
    _ = core_arithmetic_prop_lem_1546 Finset.univ (fun o => E.ℛ.matrix_linear_exists_lem_470 (a' o) (qq o) (matrixDef_688 o)) := by
      congr 1
      funext o
      exact matrix_linear_exists_lem_288 o
    _ = _ := ArtinGaloisNs560.core_arithmetic_eq_lem_22348 h_step_hyp_13302 _ hmem

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1766

end
