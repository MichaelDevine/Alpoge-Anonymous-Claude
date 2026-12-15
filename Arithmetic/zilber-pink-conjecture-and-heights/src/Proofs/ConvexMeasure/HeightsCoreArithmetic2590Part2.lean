module
public import Proofs.ConvexMeasure.HeightsConvexMeasureExistsPart7
import Proofs.CoreArithmetic.CoreArithmeticNs240AbsLe1368
import Proofs.CoreArithmetic.CoreArithmeticNs240TensorLiouville24Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666 CoreArithmeticNs240
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)

section CoreArithmeticNs2200
variable (u : ℕ → ℕ)

private abbrev core_arithmetic_prop_lem_2590 (i : ℕ) : MatrixLinearNs1402 S.A := log_exp_le_of_norm_lem_12 S.A (u i)

variable {S u}

private def ConvexMeasureNs240 (q : ∀ i, CoreArithmeticNs1816 S.A (u i)) (n : S.PolynomialRingsNs1702) : Prop := ∀ i ℓ, (q i).artinGaloisDef_50 ℓ = n i ℓ.1

private theorem abs_eq_lem_1110 {q q' : ∀ i, CoreArithmeticNs1816 S.A (u i)} {n n' : S.PolynomialRingsNs1702} (h : ConvexMeasureNs240 q n) (h' : ConvexMeasureNs240 q' n')
    (i : ℕ) : S.logSumDef_10 u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [logSumDef_10, mul_pow, sq_abs, CoreArithmeticNs1816.integral_eq_lem_174, ← Finset.sum_coe_sort, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [h i ℓ, h' i ℓ, tensorLiouvilleDef_24]; ring

private theorem core_arithmetic_eq_zero_lem_728 {q : ∀ i, CoreArithmeticNs1816 S.A (u i)} {n : S.PolynomialRingsNs1702} (h : ConvexMeasureNs240 q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ coreArithmeticDef_100 (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      CoreArithmeticNs1816.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [CoreArithmeticNs1816.b, ← Finset.sum_coe_sort, div_mul_eq_div_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [h i ℓ, tensorLiouvilleDef_24]; ring

private theorem convex_measure_eq_zero_lem_190 : ConvexMeasureNs240 (S := S) (u := u) (fun _ => .ArtinGaloisStruct12) fun _ _ => Chain2.o := fun _ _ => rfl

private theorem convex_measure_eq_of_zmod_lem_86 (q : ∀ i, CoreArithmeticNs1816 S.A (u i)) :
    ∃ n : S.PolynomialRingsNs1702, ConvexMeasureNs240 q n ∧ ∀ i ℓ, (S.A.pl ℓ).convex_measure_eq_lem_7024 (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ coreArithmeticDef_100 (u i) then (q i).artinGaloisDef_50 ⟨ℓ, h⟩ else Chain2.o,
    fun i ℓ => by simp [ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [CoreArithmeticNs1816.prime_abs_eq_zero_lem (q i) ⟨ℓ, h⟩, (S.A.pl ℓ).convex_measure_eq_zero_lem_570]

private theorem convex_measure_prop_lem_1468 {q : CoreArithmeticNs228 S (S.core_arithmetic_prop_lem_2590 u)} {n : S.PolynomialRingsNs1702} (h : ConvexMeasureNs240 q.val n)
    (convex_measure_eq_lem_7024 : ∀ i ℓ, (S.A.pl ℓ).convex_measure_eq_lem_7024 (n i ℓ) = 0) : S.ConvexMeasureNs1742 u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨convex_measure_eq_lem_7024, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [abs_eq_lem_1110 h convex_measure_eq_zero_lem_190]
  exact pow_le_pow_left₀ (by positivity) hi 2

private def ConvexMeasureNs1742.pre {n : S.PolynomialRingsNs1702} (h : S.ConvexMeasureNs1742 u n) : CoreArithmeticNs228 S (S.core_arithmetic_prop_lem_2590 u) where
  val i := CoreArithmeticNs1816.mk (fun ℓ => n i ℓ.1) fun ℓ => h.1 i ℓ.1
  bdd := by
    obtain ⟨C, hC⟩ := h.2
    refine ⟨√C, hC.mono fun i hi => ?_⟩
    rw [abs_eq_lem_1110 (q := fun i => CoreArithmeticNs1816.mk (fun ℓ => n i ℓ.1) fun ℓ => h.1 i ℓ.1) (fun _ _ => rfl)
      convex_measure_eq_zero_lem_190] at hi
    exact (le_abs_self _).trans (Real.abs_le_sqrt hi)

open Classical in
private def convexMeasureDef_738 (n : S.PolynomialRingsNs1702) : MatrixLinearNs2860 S (S.core_arithmetic_prop_lem_2590 u) :=
  if h : S.ConvexMeasureNs1742 u n then TensorLiouvilleNs162.mk h.pre else TensorLiouvilleNs162.mk CoreArithmeticNs228.ArtinGaloisStruct12

private theorem convex_measure_eq_lem_6870 {q : CoreArithmeticNs228 S (S.core_arithmetic_prop_lem_2590 u)} {n : S.PolynomialRingsNs1702} (h : ConvexMeasureNs240 q.val n) (hn : S.ConvexMeasureNs1742 u n) :
    convexMeasureDef_738 n = TensorLiouvilleNs162.mk q := by
  simp only [convexMeasureDef_738, hn, ↓reduceDIte]
  exact TensorLiouvilleNs162.abs_eventually_lem (.of_forall fun i => CoreArithmeticNs1816.ext fun ℓ => (h i ℓ).symm)

private theorem convex_measure_prop_lem_546 (H : ∀ᶠ i in (R.U : Filter ℕ), (S.core_arithmetic_prop_lem_2590 u i).CoreArithmeticNs134) :
    TendstoStruct6 u (coreArithmeticDef_2848 H) convexMeasureDef_738 where
  surj p := by
    obtain ⟨q, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem p
    obtain ⟨n, hq, convex_measure_eq_lem_7024⟩ := convex_measure_eq_of_zmod_lem_86 q.val
    exact ⟨n, convex_measure_prop_lem_1468 hq convex_measure_eq_lem_7024, convex_measure_eq_lem_6870 hq (convex_measure_prop_lem_1468 hq convex_measure_eq_lem_7024)⟩
  tensor_liouville_eq_lem_822 n n' hn hn' := by
    rw [convex_measure_eq_lem_6870 (q := hn.pre) (fun _ _ => rfl) hn, convex_measure_eq_lem_6870 (q := hn'.pre) (fun _ _ => rfl) hn']
    exact ((TensorLiouvilleNs162.tendsto_eq_lem_554 hn.pre hn'.pre).pow 2).congr fun i =>
      (abs_eq_lem_1110 (q := hn.pre.val) (q' := hn'.pre.val) (fun _ _ => rfl) (fun _ _ => rfl) i).symm
  matrix_linear_exists_lem_1284 g n hn := by
    have hc : ConvexMeasureNs240 (hn.pre.matrix_linear_eq_lem_120 g).val fun i ℓ => g i • n i ℓ := fun _ _ => rfl
    have hg := convex_measure_prop_lem_1468 hc fun i ℓ => (S.A.witt_subspace_eq_lem_2598 ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hg, ?_⟩
    change g • convexMeasureDef_738 n = convexMeasureDef_738 _
    rw [convex_measure_eq_lem_6870 (q := hn.pre) (fun _ _ => rfl) hn, convex_measure_eq_lem_6870 hc hg]
    exact core_arithmetic_eq_lem_208 g _
  prop_fld_658 x y hy := by
    obtain ⟨-, hb, hx⟩ := hy
    have hc : ConvexMeasureNs240 (coreArithmeticDef_2630 H ⟨y, hb⟩).val
        fun i ℓ => (S.A.pl ℓ).nu_2 (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := convex_measure_prop_lem_1468 hc fun i ℓ => ((S.A.pl ℓ).abs_eq_zero_lem_218 _ 0).2.1
    refine ⟨hn, ?_⟩
    change IsAbsEventuallyPred10 H x.1 = _
    rw [hx, convex_measure_eq_lem_6870 hc hn]
    exact core_arithmetic_eq_lem_5394 H _
  tendsto_eq_fld_4 x y n hy hn := by
    obtain ⟨-, hb, hx⟩ := hy
    change Tendsto _ _ (𝓝 (IsAbsLePred148 x.1 (convexMeasureDef_738 n)))
    rw [hx, convex_measure_eq_lem_6870 (q := hn.pre) (fun _ _ => rfl) hn]
    exact (tendsto_eq_lem_364 H ⟨y, hb⟩ hn.pre).congr fun i =>
      (core_arithmetic_eq_zero_lem_728 (q := hn.pre.val) (fun _ _ => rfl) (y i) i).symm

end CoreArithmeticNs2200

theorem convex_measure_prop_lem_576 (u : ℕ → ℕ) :
    ∃ v : S.ConvexMeasureNs1254, ∃ pt : S.PolynomialRingsNs1702 → v.B, (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R → v.CoreArithmeticNs134 ∧ TendstoStruct6 u v pt := by
  by_cases ok : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.core_arithmetic_prop_lem_2590 u i).CoreArithmeticNs134 :=
      ok.1.mono fun i hi => core_arithmetic_prop_lem_3214 S.A hi
    exact ⟨coreArithmeticDef_2848 H, convexMeasureDef_738, fun _ => ⟨core_arithmetic_prop_lem_760 H, convex_measure_prop_lem_546 H⟩⟩
  · exact ⟨coreArithmeticDef_2848 (T := fun _ => log_exp_le_of_norm_lem_12 S.A 2) (.of_forall fun _ => core_arithmetic_prop_lem_3214 S.A le_rfl),
      fun _ => TensorLiouvilleNs162.mk CoreArithmeticNs228.ArtinGaloisStruct12, fun h => absurd h ok⟩
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
