module

public import Proofs.ConvexMeasure.HeightsAbsExists286
import Proofs.CoreArithmetic.CoreArithmeticNs240TendstoEq554
import Proofs.CoreArithmetic.CoreArithmeticNs240TensorLiouville24
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44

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

private theorem ConvexMeasureNs240.abs_eq_lem_1110 {q q' : ∀ i, CoreArithmeticNs1816 S.A (u i)} {n n' : S.PolynomialRingsNs1702} (h : ConvexMeasureNs240 q n) (h' : ConvexMeasureNs240 q' n')
    (i : ℕ) : S.logSumDef_10 u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [CoreArithmeticNs1618.abs_eq_lem_392, div_pow, CoreArithmeticNs1816.integral_eq_lem_174, logSumDef_10, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, h', tensorLiouvilleDef_24]
  ring

private theorem ConvexMeasureNs240.core_arithmetic_eq_zero_lem_728 {q : ∀ i, CoreArithmeticNs1816 S.A (u i)} {n : S.PolynomialRingsNs1702} (h : ConvexMeasureNs240 q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ coreArithmeticDef_100 (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      CoreArithmeticNs1816.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [CoreArithmeticNs1816.b, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, tensorLiouvilleDef_24]
  ring

private theorem convex_measure_eq_zero_lem_190 : ConvexMeasureNs240 (S := S) (u := u) (fun _ => .ArtinGaloisStruct12) fun _ _ => Chain2.o := fun _ _ => rfl

private theorem ConvexMeasureNs240.convex_measure_prop_lem_1422 {q : CoreArithmeticNs228 S (S.core_arithmetic_prop_lem_2590 u)} {n : S.PolynomialRingsNs1702} (h : ConvexMeasureNs240 q.val n)
    (convex_measure_eq_lem_7024 : ∀ i ℓ, (S.A.pl ℓ).convex_measure_eq_lem_7024 (n i ℓ) = 0) : S.ConvexMeasureNs1742 u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨convex_measure_eq_lem_7024, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [h.abs_eq_lem_1110 convex_measure_eq_zero_lem_190]
  exact pow_le_pow_left₀ (by positivity) hi 2

private theorem ConvexMeasureNs1742.core_arithmetic_eq_lem_9844 {n : S.PolynomialRingsNs1702} (h : S.ConvexMeasureNs1742 u n) : ∃ q : CoreArithmeticNs228 S (S.core_arithmetic_prop_lem_2590 u), ConvexMeasureNs240 q.val n := by
  obtain ⟨convex_measure_eq_lem_7024, C, hC⟩ := h
  have coords : ConvexMeasureNs240 (u := u) (fun i => .mk (fun ℓ => n i ℓ.1) fun ℓ => convex_measure_eq_lem_7024 i ℓ.1) n := fun _ _ => rfl
  refine ⟨⟨_, √C, hC.mono fun i hi => ?_⟩, coords⟩
  rw [coords.abs_eq_lem_1110 convex_measure_eq_zero_lem_190] at hi
  exact Real.le_sqrt_of_sq_le hi

open Classical in
private def convexMeasureDef_738 (n : S.PolynomialRingsNs1702) : MatrixLinearNs2860 S (S.core_arithmetic_prop_lem_2590 u) :=
  if h : S.ConvexMeasureNs1742 u n then TensorLiouvilleNs162.mk h.core_arithmetic_eq_lem_9844.choose else TensorLiouvilleNs162.mk CoreArithmeticNs228.ArtinGaloisStruct12

private theorem ConvexMeasureNs240.convex_measure_eq_lem_6870 {q : CoreArithmeticNs228 S (S.core_arithmetic_prop_lem_2590 u)} {n : S.PolynomialRingsNs1702} (h : ConvexMeasureNs240 q.val n) (hn : S.ConvexMeasureNs1742 u n) :
    convexMeasureDef_738 n = TensorLiouvilleNs162.mk q := by
  rw [convexMeasureDef_738, dite_eq_left hn]
  exact TensorLiouvilleNs162.abs_eventually_lem (.of_forall fun i => CoreArithmeticNs1816.ext fun ℓ => (hn.core_arithmetic_eq_lem_9844.choose_spec i ℓ).trans (h i ℓ).symm)

private theorem convex_measure_eq_of_zmod_lem_86 (q : ∀ i, CoreArithmeticNs1816 S.A (u i)) :
    ∃ n : S.PolynomialRingsNs1702, ConvexMeasureNs240 q n ∧ ∀ i ℓ, (S.A.pl ℓ).convex_measure_eq_lem_7024 (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ coreArithmeticDef_100 (u i) then (q i).artinGaloisDef_50 ⟨ℓ, h⟩ else Chain2.o,
    fun i ℓ => by simp only [dite_eq_left ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [(q i).prime_abs_eq_zero_lem ⟨ℓ, h⟩, (S.A.pl ℓ).convex_measure_eq_zero_lem_570]

private theorem convex_measure_prop_lem_546 (H : ∀ᶠ i in (R.U : Filter ℕ), (S.core_arithmetic_prop_lem_2590 u i).CoreArithmeticNs134) :
    TendstoStruct6 u (coreArithmeticDef_2848 H) convexMeasureDef_738 where
  surj p := by
    obtain ⟨q, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem p
    obtain ⟨n, h, convex_measure_eq_lem_7024⟩ := convex_measure_eq_of_zmod_lem_86 q.val
    exact ⟨n, h.convex_measure_prop_lem_1422 convex_measure_eq_lem_7024, h.convex_measure_eq_lem_6870 (h.convex_measure_prop_lem_1422 convex_measure_eq_lem_7024)⟩
  tensor_liouville_eq_lem_822 n n' hn hn' := by
    obtain ⟨q, h⟩ := hn.core_arithmetic_eq_lem_9844
    obtain ⟨q', h'⟩ := hn'.core_arithmetic_eq_lem_9844
    rw [h.convex_measure_eq_lem_6870 hn, h'.convex_measure_eq_lem_6870 hn']
    exact ((TensorLiouvilleNs162.tendsto_eq_lem_554 q q').pow 2).congr fun i => (h.abs_eq_lem_1110 h' i).symm
  matrix_linear_exists_lem_1284 g n hn := by
    obtain ⟨q, h⟩ := hn.core_arithmetic_eq_lem_9844
    have h' : ConvexMeasureNs240 (q.matrix_linear_eq_lem_120 g).val fun i ℓ => g i • n i ℓ := fun i ℓ => congrArg (g i • ·) (h i ℓ)
    have hn' := h'.convex_measure_prop_lem_1422 fun i ℓ => (S.A.witt_subspace_eq_lem_2598 ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hn', ?_⟩
    rw [h.convex_measure_eq_lem_6870 hn, h'.convex_measure_eq_lem_6870 hn']
    exact core_arithmetic_eq_lem_208 g q
  prop_fld_658 x y rep := by
    obtain ⟨-, b, e⟩ := rep
    have h : ConvexMeasureNs240 (coreArithmeticDef_2630 H ⟨y, b⟩).val fun i ℓ => (S.A.pl ℓ).nu_2 (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := h.convex_measure_prop_lem_1422 fun i ℓ => ((S.A.pl ℓ).abs_eq_zero_lem_218 _ 0).2.1
    refine ⟨hn, ?_⟩
    rw [h.convex_measure_eq_lem_6870 hn]
    exact (congrArg (IsAbsEventuallyPred10 H) e).trans (core_arithmetic_eq_lem_5394 H ⟨y, b⟩)
  tendsto_eq_fld_4 x y n rep hn := by
    obtain ⟨-, b, e⟩ := rep
    obtain ⟨q, h⟩ := hn.core_arithmetic_eq_lem_9844
    rw [h.convex_measure_eq_lem_6870 hn]
    change Tendsto _ _ (𝓝 (IsAbsLePred148 x.1 (TensorLiouvilleNs162.mk q)))
    rw [e]
    exact (tendsto_eq_lem_364 H ⟨y, b⟩ q).congr fun i => (h.core_arithmetic_eq_zero_lem_728 (y i) i).symm
end CoreArithmeticNs2200

theorem convex_measure_prop_lem_576 (u : ℕ → ℕ) :
    ∃ v : S.ConvexMeasureNs1254, ∃ pt : S.PolynomialRingsNs1702 → v.B, (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R → v.CoreArithmeticNs134 ∧ TendstoStruct6 u v pt := by
  by_cases h : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.core_arithmetic_prop_lem_2590 u i).CoreArithmeticNs134 := h.1.mono fun i hi => core_arithmetic_prop_lem_3214 S.A hi
    exact ⟨coreArithmeticDef_2848 H, convexMeasureDef_738, fun _ => ⟨core_arithmetic_prop_lem_760 H, convex_measure_prop_lem_546 H⟩⟩
  · let : CoreArithmeticNs176 PUnit := { prop_fld_756 := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjectiveVarieties PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, convexMeasureDef_398 := fun _ _ => 0 }, fun _ => ⟨⟩, fun h' => absurd h' h⟩
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
