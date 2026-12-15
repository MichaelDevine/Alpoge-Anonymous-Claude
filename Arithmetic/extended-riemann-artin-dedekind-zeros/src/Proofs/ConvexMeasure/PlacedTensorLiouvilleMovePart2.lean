module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLatticeConvexMeasureLtPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMetricCombinatoricsGraphMetric

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs118
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (ν : A.ConvexMeasureNs) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y z : A.M.F}

def move (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : A.ConvexMeasureNs :=
  ⟨ν.supp, fun ℓ => g • ν.n ℓ, fun ℓ => (A.witt_subspace_eq_lem_2598 ℓ g _).1.trans (ν.convex_measure_eq_lem_7024 ℓ)⟩
def poly_tot_deg_mem_of_mvpoly_lem (s : Finset (Fin B)) : A.ConvexMeasureNs := ⟨ν.supp.filter fun ℓ => c ℓ ∈ s, ν.n, ν.convex_measure_eq_lem_7024⟩
def size (i : Fin B) : ℝ := ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) Chain2.o * Real.log ℓ

theorem log_le_of_prime_lem_32 (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ := Real.log_natCast_nonneg _

theorem convex_measure_le_lem_356 (i : Fin B) : 0 ≤ size ν c i :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (log_le_of_prime_lem_32 ℓ)

theorem convex_measure_eq_lem_2826 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (i : Fin B) : size (move ν g) c i = size ν c i := by
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  show dist (g • ν.n ℓ) Chain2.o * _ = _
  conv_lhs => rw [← (A.witt_subspace_eq_lem_2598 ℓ g (ν.n ℓ)).2]
  rw [_root_.dist_smul]

theorem matrix_lt_lem_66 : poly_tot_deg_mem_of_mvpoly_lem ν c .univ = ν := by
  cases ν
  simp [poly_tot_deg_mem_of_mvpoly_lem]

theorem convex_measure_mem_lem_360 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (hy : A.ConvexMeasureReductionNs2 y) : d.logSumDef_14 (move ν g) (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) = d.logSumDef_14 ν y := by
  simp only [ConvexMeasureNs62.logSumDef_14, move, d.convex_measure_eq_lem_2552 g hy, (A.convex_measure_eq_lem_3856 _ g y y _).2]

theorem convex_measure_eq_lem_5606 {g : SchemesCurvesNs400 CombinatoricsGraphNs16} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy : A.ConvexMeasureReductionNs2 y) :
    d.logSumDef_14 ν (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) = d.logSumDef_14 ν y := by
  simp only [ConvexMeasureNs62.logSumDef_14, d.convex_measure_eq_lem_2552 g hy]
  refine congrArg (d.D y - ·) (Finset.sum_congr rfl fun ℓ hℓ => ?_)
  conv_lhs => rw [← h ℓ hℓ]
  rw [(A.convex_measure_eq_lem_3856 ℓ g y y _).2]

theorem convex_measure_eq_lem_1128 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {δ R : ℝ} (h : ConvexMeasureNs1194 y δ R) : ConvexMeasureNs1194 (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [A.toConvexMeasureNs210.convex_measure_eq_lem_2926, A.toConvexMeasureNs210.convex_measure_eq_lem_2926, h1 a]
  · rw [A.toConvexMeasureNs210.convex_measure_eq_lem_2926, h2]
    exact CoreArithmeticNs170.Hom.matrix_linear_eq_lem_13016 _
  · rw [A.toConvexMeasureNs210.convex_measure_eq_lem_2926, h3 a ha]
    exact CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968 _

theorem convex_measure_eq_lem_3866 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : A.M.F) : (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).matrix_linear_eq_lem_3254 = A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y.matrix_linear_eq_lem_3254 := by
  show (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).convex_measure_eq_lem_126 (-(A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).integrable_integral_eq_of_tendsto_lem) = _
  rw [A.toConvexMeasureNs210.convex_measure_eq_lem_6816, ← A.toConvexMeasureNs210.convex_measure_eq_lem_1200]
  rfl

theorem combinatorics_graph_eq_lem_1390 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : A.M.F) : norm_integral_eq_of_measurable_lem (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  rw [convex_measure_eq_lem_3866]
  show dist _ 0 = dist _ 0
  conv_lhs => rw [← A.toConvexMeasureNs210.convex_measure_eq_zero_lem_490 g]
  exact (A.toConvexMeasureNs210.convex_measure_eq_lem_2734 g).dist_eq _ _

theorem convex_measure_le_of_prime_lem (ℓ : Nat.Primes) (y z : A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b z (ν.n ℓ) ≤ dist y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 * dist (ν.n ℓ) Chain2.o := by
  have h := ((A.pl ℓ).abs_eq_zero_lem_218 y z).2.2.2.2 (ν.n ℓ) Chain2.o (ν.convex_measure_eq_lem_7024 ℓ) (A.pl ℓ).convex_measure_eq_zero_lem_570
  rw [(A.pl ℓ).convex_measure_eq_zero_lem_268, (A.pl ℓ).convex_measure_eq_zero_lem_268, sub_self, sub_zero] at h
  exact le_of_abs_le h

theorem convex_measure_le_lem_2126 (ha : ∀ i, size ν c i ≤ a) (s : Finset (Fin B)) (hy : A.ConvexMeasureReductionNs2 y) :
    -d.logSumDef_14 (poly_tot_deg_mem_of_mvpoly_lem ν c s) y ≤ B * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  have tot : ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) Chain2.o * Real.log ℓ ≤ B * a := by
    rw [← Finset.sum_fiberwise ν.supp c]
    exact (Finset.sum_le_sum fun i _ => (ha i : size ν c i ≤ a)).trans (by simp)
  have artin_galois_eq_lem_548 : ∀ ℓ ∈ (poly_tot_deg_mem_of_mvpoly_lem ν c s).supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * (dist (ν.n ℓ) Chain2.o * Real.log ℓ) := fun ℓ _ => by
    nlinarith [le_of_abs_le ((A.pl ℓ).abs_le_lem_1136 y (ν.n ℓ)), log_le_of_prime_lem_32 ℓ]
  have sub : ∑ ℓ ∈ (poly_tot_deg_mem_of_mvpoly_lem ν c s).supp, dist (ν.n ℓ) Chain2.o * Real.log ℓ ≤ B * a :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun ℓ _ _ => mul_nonneg dist_nonneg (log_le_of_prime_lem_32 ℓ)).trans tot
  have := Finset.sum_le_sum artin_galois_eq_lem_548
  rw [← Finset.mul_sum] at this
  simp only [ConvexMeasureNs62.logSumDef_14, poly_tot_deg_mem_of_mvpoly_lem] at *
  nlinarith [d.convex_measure_eq_zero_lem_348 hy, convex_measure_eq_zero_lem_728 y.matrix_linear_eq_lem_3254]

theorem log_sum_mem_lem_22 (Λ : ℝ) (i : Fin B) (y : A.M.F) :
    IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c .univ) Λ y - IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c (Finset.univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  simp only [IsSuppAbsLePred, ConvexMeasureNs62.logSumDef_14, poly_tot_deg_mem_of_mvpoly_lem, Finset.mem_univ, Finset.filter_true_of_mem fun _ _ => trivial,
    Finset.mem_erase, and_true]
  rw [← Finset.sum_filter_add_sum_filter_not ν.supp (fun ℓ => c ℓ = i)]
  ring

theorem convex_measure_le_lem_2890 (ha : ∀ i, size ν c i ≤ a) (Λ : ℝ) (i : Fin B) (y z : A.M.F) :
    (IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c .univ) Λ y - IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c (Finset.univ.erase i)) Λ y) -
      (IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c .univ) Λ z - IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c (Finset.univ.erase i)) Λ z) ≤ a * dist y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 := by
  rw [log_sum_mem_lem_22, log_sum_mem_lem_22, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ ℓ ∈ ν.supp with c ℓ = i, dist y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 * (dist (ν.n ℓ) Chain2.o * Real.log ℓ) :=
        Finset.sum_le_sum fun ℓ _ => by
          have := mul_le_mul_of_nonneg_left (convex_measure_le_of_prime_lem ν ℓ y z) (log_le_of_prime_lem_32 ℓ)
          linarith
    _ = size ν c i * dist y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 := by rw [size, ← Finset.mul_sum, mul_comm]
    _ ≤ a * dist y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 := mul_le_mul_of_nonneg_right (ha i) dist_nonneg

theorem convex_measure_le_lem_1242 {I J : Finset CombinatoricsGraphNs16} (h : I ⊆ J) : artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 J) ≤ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 I) :=
  fun _ hg ω => funext fun n => congrFun (hg ω) ⟨n.1, h n.2⟩

theorem convex_measure_eq_lem_612 {I : Fin B → Finset CombinatoricsGraphNs16} (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (Λ : ℝ) (s : Finset (Fin B)) {g : SchemesCurvesNs400 CombinatoricsGraphNs16} (hg : g ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (s.biUnion I))) (hy : A.ConvexMeasureReductionNs2 y) :
    IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c s) Λ (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) = IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c s) Λ y := by
  have fix : ∀ ℓ ∈ (poly_tot_deg_mem_of_mvpoly_lem ν c s).supp, g • (poly_tot_deg_mem_of_mvpoly_lem ν c s).n ℓ = (poly_tot_deg_mem_of_mvpoly_lem ν c s).n ℓ := fun ℓ hℓ => by
    obtain ⟨hℓ, hs⟩ := Finset.mem_filter.1 hℓ
    exact fixed ℓ hℓ g (convex_measure_le_lem_1242 (Finset.subset_biUnion_of_mem I hs) hg)
  simp only [IsSuppAbsLePred, convex_measure_eq_lem_5606 d _ fix hy, combinatorics_graph_eq_lem_1390]

theorem witt_subspace_exists_lem_6 [NeZero B] {I : Fin B → Finset CombinatoricsGraphNs16} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.IsLogLePred24 C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ CoreArithmeticNs2422 A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.logSumDef_14 ν z ≤ Λ / 2 * norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 ^ 2 + ε + B * a * t := by
  have ha0 : 0 ≤ a := (convex_measure_le_lem_356 ν c 0).trans (ha 0)
  have up : ∀ s, ∀ y ∈ CoreArithmeticNs2422 A δ (r * δ), IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c s) Λ y ≤ B * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := fun s y
      hy => by
    have := convex_measure_le_lem_2126 d ν c ha s hy.1
    simp only [IsSuppAbsLePred]
    nlinarith [convex_measure_eq_zero_lem_728 y.matrix_linear_eq_lem_3254]
  obtain ⟨y, hy, hmax, q, hq, hdist⟩ := combinatorics_graph_prop_of_disjoint_lem_4 (X := A.M.F)
    ⟨0, fun g => (A.toConvexMeasureNs210.convex_measure_eq_lem_14 g 0).trans (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_490 g)⟩ hI ⟨z, hz⟩
    (π := FilteredRingGrading.matrix_linear_eq_lem_3254) (fun g y hy => by
      rw [A.toConvexMeasureNs210.convex_measure_eq_lem_14]
      exact ⟨hy.1.matrix_linear_eq_lem_120 g, convex_measure_eq_lem_1128 g hy.2⟩)
    (fun g y => by rw [A.toConvexMeasureNs210.convex_measure_eq_lem_14, A.toConvexMeasureNs210.convex_measure_eq_lem_14, convex_measure_eq_lem_3866]) hΛ hε ha0
    (Ψ := fun s => IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c s) Λ)
    (fun s => ⟨⟨B * a * (r * δ), by
        rintro _ ⟨y, hy, rfl⟩
        exact (up s y hy).trans (mul_le_mul_of_nonneg_left
          (convex_measure_le_lem_1234 (convex_measure_eq_lem_1214 A) (hδ.le.trans hr) hy.2) (by positivity))⟩,
      fun y hy w hw => by
        obtain ⟨u, hu, hle⟩ := log_exists_lem_64 d (poly_tot_deg_mem_of_mvpoly_lem ν c s) hC hδ hΛ.le hr hy hw
        exact ⟨u, hu, by linarith⟩⟩)
    (fun s g hg y hy => by rw [A.toConvexMeasureNs210.convex_measure_eq_lem_14]; exact convex_measure_eq_lem_612 d ν c fixed Λ s hg hy.1)
    (fun i y _ w _ => convex_measure_le_lem_2890 d ν c ha Λ i y w)
  have q0 : q.matrix_linear_eq_lem_3254 = 0 := A.prime_eq_zero_lem_10 q fun g => (A.toConvexMeasureNs210.convex_measure_eq_lem_14 g q).symm.trans (hq g)
  have h_eq_hyp_6448 : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ dist y.matrix_linear_eq_lem_3254 q := by
    have := FilteredRingGrading.abs_le_lem_1176 (convex_measure_eq_lem_1214 A) y.matrix_linear_eq_lem_3254 q
    rwa [FilteredRingGrading.convex_measure_eq_zero_lem_670 (convex_measure_eq_lem_1214 A), q0] at this
  refine ⟨norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254, ?_, ?_⟩
  · rw [← Fintype.card_fin B]
    exact (pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h_eq_hyp_6448 2).trans hdist
  · have h1 := hmax z hz
    have h2 := up .univ y hy
    simp only [IsSuppAbsLePred, matrix_lt_lem_66] at h1 h2
    nlinarith [convex_measure_eq_zero_lem_728 y.matrix_linear_eq_lem_3254]

end ConvexMeasureNs118
end PlacedTensorLiouville
