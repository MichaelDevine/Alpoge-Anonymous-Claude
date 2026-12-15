module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois1584
public import Proofs.ArtinGalois.ArtinGaloisNs1206AbsZmodPred2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2074.ArtinGaloisNs154

theorem zmod_eq_lem_466 {n m : ℕ} [NeZero n] (h : m ∣ n) (a : ZMod n) :
    ((a.val : ℕ) : ZMod m) = ZMod.castHom h (ZMod m) a := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem artin_galois_le_lem_1232 (E : SchemesCurvesNs564 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.P ^ r ∣ E.top :=
  pow_dvd_pow _ hr

theorem matrix_le_lem_168 (E : SchemesCurvesNs564 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.top = E.P ^ r * E.artinGaloisDef_740 r := by
  unfold SchemesCurvesNs564.top SchemesCurvesNs564.artinGaloisDef_740
  rw [← pow_add, Nat.add_sub_cancel' hr]

theorem artin_galois_eq_of_matrix_lem_16 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 : ι → ℕ} [∀ i, NeZero (mvpoly_poly_tot_deg_eq_lem_10 i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i)) (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i))
    (H : ι → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hX : ∀ i, E.P ^ r ∣ mvpoly_poly_tot_deg_eq_lem_10 i) (i : ι) :
    E.tensor_liouville_le_lem_2 r (matrixDef_486 E G (matrixDef_102 E G r D H) (fun l => computable_eq_lem_108 (X l) (D l)) i) = E.matrixDef_884 G r X i := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  funext o j
  rw [ArtinGaloisNs1206.zmod_eq_lem_760, zmod_eq_lem_466 (artin_galois_le_lem_1232 E hr)]
  simp only [matrixDef_486, matrixDef_102, computable_eq_lem_108, map_add, map_sum, map_mul, map_intCast, Nat.cast_add, Nat.cast_mul]
  simp only [map_natCast, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  have hx : ∀ l, ((((X l o j - (((D l o j).val : ℕ) : ZMod (mvpoly_poly_tot_deg_eq_lem_10 l))).val : ℕ) : ZMod (E.P ^ r))) =
      E.tensor_liouville_le_lem_2 r (X l) o j - E.tensor_liouville_le_lem_2 r (D l) o j := by
    intro l
    rw [zmod_eq_lem_466 (hX l), map_sub, map_natCast, ArtinGaloisNs1206.zmod_eq_lem_760, ArtinGaloisNs1206.zmod_eq_lem_760,
      zmod_eq_lem_466 (hX l)]
  simp only [hx, SchemesCurvesNs564.matrixDef_884, Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end ArtinGaloisNs2074.ArtinGaloisNs154

end ArtinDedekindLSeries.SchemesCurvesNs564

end
