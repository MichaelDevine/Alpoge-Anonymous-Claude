module
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.CoreArithmetic.FieldZmodEqInj
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs724
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_5218 (E : SchemesCurvesNs564 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r))
    (H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) (h : MatrixLinearNs1134 fun ω => (Ê ω, H ω)) :
    MatrixLinearNs1134 (fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) E.top (E.w.artinGaloisDef_1058 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 H ω)) ∧
      ∀ ω, E.w.artinGaloisDef_1058 1 (fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) E.top
          (E.w.artinGaloisDef_1058 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 H ω)) ω =
        E.w.artinGaloisDef_1058 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 H ω := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hm : E.P ^ r * E.artinGaloisDef_740 r = E.top := by
    simp only [SchemesCurvesNs564.artinGaloisDef_740, SchemesCurvesNs564.top, ← pow_add, Nat.add_sub_cancel' hr]
  have hrep : ∀ ω j, (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (H ω)) j =
      (((Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ℤ) := by
    intro ω j
    rw [map_add, Finsupp.add_apply, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, artin_galois_eq_lem_6138, artin_galois_eq_lem_6138]
    push_cast
    simp [nsmul_eq_mul]
  have h_eq_hyp_322 : ∀ ω, zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) E.top (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (H ω)) =
      CoreArithmeticNs1058.coreArithmeticDef_788 (E.P ^ r) (E.artinGaloisDef_740 r) E.top hm (Ê ω, H ω) := by
    intro ω
    funext j
    rw [CoreArithmeticNs1058.zmod_eq_lem_994]
    simp only [zmodDef_370, hrep ω j, Int.cast_natCast]
  refine ⟨?_, fun ω => ?_⟩
  · have hU := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (CoreArithmeticNs1058.coreArithmeticDef_788 (E.P ^ r) (E.artinGaloisDef_740 r) E.top hm)
    convert hU using 1
    funext ω
    exact h_eq_hyp_322 ω
  · show core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) E.top (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Ê ω) +
        ((E.P ^ r : ℕ) : 𝓞 L) * core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (H ω))) =
      core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (H ω)
    apply (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr.injective
    ext j
    rw [artin_galois_eq_lem_6138]
    simp only [zmodDef_370]
    rw [hrep ω j, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt]
    have h1 := ZMod.val_lt (Ê ω j)
    have h2 := ZMod.val_lt (H ω j)
    rw [← hm]
    calc (Ê ω j).val + E.P ^ r * (H ω j).val < E.P ^ r + E.P ^ r * (H ω j).val := Nat.add_lt_add_right h1 _
      _ = E.P ^ r * ((H ω j).val + 1) := by ring
      _ ≤ E.P ^ r * E.artinGaloisDef_740 r := Nat.mul_le_mul_left _ h2

end ArtinDedekindLSeries.ArtinGaloisNs724

end
