module

public import Proofs.CombinatoricsGraph.FieldSumExists184

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3072.ArtinGaloisNs2254
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem artin_galois_eq_lem_6138 (b : Module.Basis D ℤ O) {n : ℕ} (x : convexMeasureDef_696 D n) (j : D) :
    b.repr (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 b x) j = ((x j).val : ℤ) := by
  unfold AnalyticZeroFree.Field.core_arithmetic_iff_lem_206
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem zmod_eq_lem_198 (b : Module.Basis D ℤ O) {n : ℕ} (a : ℕ) (x : convexMeasureDef_696 D n) :
    zmodDef_370 b a (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 b x) = fun k => (((x k).val : ℕ) : ZMod a) := by
  funext k
  simp only [zmodDef_370, artin_galois_eq_lem_6138]
  push_cast
  rfl

theorem zmod_le_lem_8 (b : Module.Basis D ℤ O) {s : ℕ} [NeZero s] (x : convexMeasureDef_696 D s) : coreArithmeticDef_548 b (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 b x) ≤ s := by
  unfold coreArithmeticDef_548
  refine Finset.sup_le fun k _ => ?_
  rw [artin_galois_eq_lem_6138, Int.natAbs_natCast]
  exact (ZMod.val_lt (x k)).le

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3072.ArtinGaloisNs2254

end
