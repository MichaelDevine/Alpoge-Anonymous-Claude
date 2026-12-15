module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ConvexMeasure.ConvexMeasureNs914SqrtEqZeroPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2278
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

namespace ConvexMeasureNs2228

theorem sum_integral_mem_lem_20 {M : Type*} [CoreArithmeticExtendNs4 M] {x z : FilteredRingGrading M} {R : ℕ}
    (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ)) (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ))
    (hxW : x.ConvexMeasureNs78 R) (h_le_hyp_14420 : z.ConvexMeasureNs78 R) :
    ∫ a, ConvexMeasureNs2062.convexMeasureDef_34 (x.step a) (z.step a) =
      ∑ j ∈ Finset.range (2 * R), ConvexMeasureNs2062.convexMeasureDef_34 (x.step (R - j)) (z.step (R - j)) := by
  set f : ℝ → ℝ := fun a => ConvexMeasureNs2062.convexMeasureDef_34 (x.step a) (z.step a) with hf
  have hint : Integrable f := ConvexMeasureNs914.integrable_eq_lem_142 x z
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((R : ℝ) - j - 1) (R - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * R)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    simp only [hs, Set.mem_Ioc] at ha hb
    rcases Nat.lt_or_gt_of_ne hij with hl | hl
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hl
      linarith
  have zmodDef_48 : ∀ j, ∫ a in s j, f a = f (R - j) := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => f (R - j)) (fun a ha => ?_)]
    · simp [Real.volume_real_Ioc]
    · have hc : ⌈a⌉ = (R : ℤ) - j := by
        rw [Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith [ha.1, ha.2]
      simp only [hf]
      rw [hx a, hz a, hc]
      push_cast
      rfl
  have hout : ∀ a ∉ ⋃ j ∈ Finset.range (2 * R), s j, f a = 0 := by
    intro a ha
    by_cases h1 : a ≤ -(R : ℝ)
    · simp only [hf]
      rw [hxW.low a h1, h_le_hyp_14420.low a h1, ConvexMeasureNs2062.convex_measure_eq_zero_lem_548]
    by_cases h2 : (R : ℝ) < a
    · simp only [hf]
      rw [hxW.high a h2, h_le_hyp_14420.high a h2, ConvexMeasureNs2062.convex_measure_eq_zero_lem_548]
    exfalso
    apply ha
    rw [not_le] at h1
    rw [not_lt] at h2
    have hc1 : -(R : ℤ) < ⌈a⌉ := by
      have h3 : ((-(R : ℤ) : ℤ) : ℝ) < (⌈a⌉ : ℝ) := by
        push_cast
        exact lt_of_lt_of_le h1 (Int.le_ceil a)
      exact_mod_cast h3
    have norm_le_lem_26 : ⌈a⌉ ≤ (R : ℤ) := Int.ceil_le.2 (by exact_mod_cast h2)
    have hn : ((((R : ℤ) - ⌈a⌉).toNat : ℕ) : ℤ) = (R : ℤ) - ⌈a⌉ := Int.toNat_of_nonneg (by omega)
    have ht : ((((R : ℤ) - ⌈a⌉).toNat : ℕ) : ℝ) = (R : ℝ) - (⌈a⌉ : ℝ) := by
      have := congrArg (fun t : ℤ => (t : ℝ)) hn
      push_cast at this
      exact this
    refine Set.mem_iUnion₂.2 ⟨((R : ℤ) - ⌈a⌉).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · simp only [hs, Set.mem_Ioc, ht]
      constructor
      · linarith [Int.ceil_lt_add_one a]
      · linarith [Int.le_ceil a]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn]
  exact Finset.sum_congr rfl fun j _ => zmodDef_48 j

end ConvexMeasureNs2228

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem sum_le_lem_1304 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (p : 𝓞 L × 𝓞 L) (q : CoreArithmeticNs226 L)
    (E' : ConvexMeasureNs2026.Data2 (h.A.res q.1.P).M k) (hE : E.ArtinGaloisNs1788 q E') (hq : (q.1.ι p.1, q.1.ι p.2) ≠ 0) :
    dist (h.primeDef_126 q (E.matrixLinearDef_38.convex_measure_eq_lem_120 ((p.1 : L), (p.2 : L)))) (E'.matrixLinearDef_38.convex_measure_eq_lem_120 (q.1.ι p.1, q.1.ι p.2)) ^ 2 ≤
      4 * E.PolynomialRingsNs1248 * ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248),
        ConvexMeasureNs2062.convexMeasureDef_34 ((h.res q).red ((E.matrixLinearDef_38.convex_measure_eq_lem_120 ((p.1 : L), (p.2 : L))).step (E.PolynomialRingsNs1248 - j)))
          ((E'.matrixLinearDef_38.convex_measure_eq_lem_120 (q.1.ι p.1, q.1.ι p.2)).step (E.PolynomialRingsNs1248 - j)) := by
  classical
  have : Infinite L := CharZero.infinite L
  set y := E.matrixLinearDef_38.convex_measure_eq_lem_120 ((p.1 : L), (p.2 : L)) with hy
  set z := E'.matrixLinearDef_38.convex_measure_eq_lem_120 (q.1.ι p.1, q.1.ι p.2) with hz
  have hp0 : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hq
    have e1 : p.1 = 0 := by simpa using congrArg Prod.fst h0
    have e2 : p.2 = 0 := by simpa using congrArg Prod.snd h0
    simp [e1, e2]
  have h_eq_hyp_1778 : E'.PolynomialRingsNs1248 = E.PolynomialRingsNs1248 := by
    simp only [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, hE.2.2]
  have hyI : ConvexMeasureNs2026.ConvexMeasureNs836 y E.PolynomialRingsNs1248 := ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 E.toData2 hp0
  have hzI : ConvexMeasureNs2026.ConvexMeasureNs836 z E.PolynomialRingsNs1248 := by
    rw [← h_eq_hyp_1778]
    exact ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 E' hq
  have hxs : ∀ a, (h.primeDef_126 q y).step a = (h.res q).red (y.step a) := fun a => by
    simp only [ConvexMeasureReductionNs.primeDef_126, Field.CoreArithmeticNs2216.primeDef_126, FilteredRingGrading.convex_measure_eq_lem_466]
  have hbot : (h.res q).red (⊥ : h.W.M.Sub Unit) = ⊥ := by
    refine (ConvexMeasureNs2062.convex_measure_eq_lem_270 ?_).symm
    rw [ConvexMeasureNs2062.convex_measure_eq_lem_1834 bot_le]
    rw [sub_eq_zero]
    have e := (h.res q).convex_measure_eq_lem_6836 (⊥ : h.W.M.Sub Unit)
    rw [← ConvexMeasureNs826.convex_measure_eq_lem_1920, ← ConvexMeasureNs826.convex_measure_eq_lem_1920] at e
    rw [e]
    simp only [ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  have h_step_hyp_4652 := hyI.computable_exists_lem_38
  have h_le_hyp_14420 := hzI.computable_exists_lem_38
  have hxW : (h.primeDef_126 q y).ConvexMeasureNs78 E.PolynomialRingsNs1248 :=
    ⟨fun a ha => by rw [hxs, h_step_hyp_4652.low a ha, (h.res q).witt_subspace_eq_lem_2762],
      fun a ha => by rw [hxs, h_step_hyp_4652.high a ha, hbot]⟩
  have hx' : ∀ a, (h.primeDef_126 q y).step a = (h.primeDef_126 q y).step (⌈a⌉ : ℤ) := fun a => by
    rw [hxs, hxs, ← hyI.1 a]
  obtain ⟨h1, -⟩ := FilteredRingGrading.abs_integral_le_lem_4 hxW h_le_hyp_14420
  rw [← ConvexMeasureNs914.measurable_abs_integral_le_lem, ConvexMeasureNs2228.sum_integral_mem_lem_20 hx' hzI.1 hxW h_le_hyp_14420] at h1
  simp only [hxs] at h1
  have hS : 0 ≤ ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248),
      ConvexMeasureNs2062.convexMeasureDef_34 ((h.res q).red (y.step (E.PolynomialRingsNs1248 - j))) (z.step (E.PolynomialRingsNs1248 - j)) :=
    Finset.sum_nonneg fun j _ => ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _
  have h_step_hyp_14068 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  calc _ ≤ _ := h1
    _ ≤ _ := by nlinarith

end AnalyticZeroFree.Field.ArtinGaloisNs2278
