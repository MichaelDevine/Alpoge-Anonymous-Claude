module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLatticeConvexMeasureLt
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleMetricCombinatoricsGraphMetric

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

theorem convex_measure_eq_lem_2826 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (i : Fin B) : size (move ν g) c i = size ν c i :=
  Finset.sum_congr rfl fun ℓ _ => by
    rw [← dist_smul g (ν.n ℓ), (A.witt_subspace_eq_lem_2598 ℓ g (ν.n ℓ)).2]; rfl

theorem matrix_lt_lem_66 : poly_tot_deg_mem_of_mvpoly_lem ν c .univ = ν := by simp [poly_tot_deg_mem_of_mvpoly_lem]

theorem convex_measure_mem_lem_360 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (hy : A.ConvexMeasureReductionNs2 y) : d.logSumDef_14 (move ν g) (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) = d.logSumDef_14 ν y := by
  rw [ConvexMeasureNs62.logSumDef_14, ConvexMeasureNs62.logSumDef_14, d.convex_measure_eq_lem_2552 g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.convex_measure_eq_lem_3856 ℓ g y y _).2)

theorem convex_measure_eq_lem_5606 {g : SchemesCurvesNs400 CombinatoricsGraphNs16} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy : A.ConvexMeasureReductionNs2 y) :
    d.logSumDef_14 ν (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) = d.logSumDef_14 ν y := by
  rw [← convex_measure_mem_lem_360 d ν g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ hℓ => congrArg _ (congrArg _ (h ℓ hℓ).symm))

theorem convex_measure_eq_lem_1128 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {δ R : ℝ} (h : ConvexMeasureNs1194 y δ R) : ConvexMeasureNs1194 (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) δ R :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a),
    (congrArg ((A.act.hom g).app Unit) h.2.1).trans (map_top _),
    fun a ha => (congrArg ((A.act.hom g).app Unit) (h.2.2 a ha)).trans (map_bot _)⟩

theorem convex_measure_eq_lem_3866 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : A.M.F) : (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).matrix_linear_eq_lem_3254 = A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y.matrix_linear_eq_lem_3254 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, A.toConvexMeasureNs210.convex_measure_eq_lem_6816]; rfl

theorem combinatorics_graph_eq_lem_1390 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : A.M.F) : norm_integral_eq_of_measurable_lem (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  rw [convex_measure_eq_lem_3866, norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← (A.toConvexMeasureNs210.convex_measure_eq_lem_2734 g).dist_eq y.matrix_linear_eq_lem_3254 0, A.toConvexMeasureNs210.convex_measure_eq_zero_lem_490]

theorem convex_measure_le_of_prime_lem (ℓ : Nat.Primes) (y z : A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b z (ν.n ℓ) ≤ dist y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 * dist (ν.n ℓ) Chain2.o := by
  have := ((A.pl ℓ).abs_eq_zero_lem_218 y z).2.2.2.2 _ _ (ν.convex_measure_eq_lem_7024 ℓ) (A.pl ℓ).convex_measure_eq_zero_lem_570
  rw [(A.pl ℓ).convex_measure_eq_zero_lem_268, (A.pl ℓ).convex_measure_eq_zero_lem_268, sub_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem convex_measure_le_lem_2126 (ha : ∀ i, size ν c i ≤ a) (s : Finset (Fin B)) (hy : A.ConvexMeasureReductionNs2 y) :
    -d.logSumDef_14 (poly_tot_deg_mem_of_mvpoly_lem ν c s) y ≤ B * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  have total : ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) Chain2.o * Real.log ℓ ≤ B * a := by
    rw [← Finset.sum_fiberwise ν.supp c]
    exact (Finset.sum_le_card_nsmul .univ (size ν c) a fun i _ => ha i).trans_eq (by simp)
  have sum_eq_lem_2612 : ∑ ℓ ∈ ν.supp with c ℓ ∈ s, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      (∑ ℓ ∈ ν.supp, dist (ν.n ℓ) Chain2.o * Real.log ℓ) * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun ℓ _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun ℓ _ _ =>
        mul_nonneg (mul_nonneg dist_nonneg (log_le_of_prime_lem_32 ℓ)) (convex_measure_eq_zero_lem_728 _))
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((A.pl ℓ).abs_le_lem_1136 y (ν.n ℓ))) (log_le_of_prime_lem_32 ℓ)
    linarith
  have := mul_le_mul_of_nonneg_right total (convex_measure_eq_zero_lem_728 y.matrix_linear_eq_lem_3254)
  rw [ConvexMeasureNs62.logSumDef_14]
  simp only [poly_tot_deg_mem_of_mvpoly_lem]
  linarith [d.convex_measure_eq_zero_lem_348 hy]

theorem log_sum_mem_lem_22 (Λ : ℝ) (i : Fin B) (y : A.M.F) :
    IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c .univ) Λ y - IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c (Finset.univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  have := Finset.sum_filter_add_sum_filter_not ν.supp (fun ℓ => c ℓ = i)
    fun ℓ => Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
  simp only [IsSuppAbsLePred, ConvexMeasureNs62.logSumDef_14, poly_tot_deg_mem_of_mvpoly_lem, Finset.mem_univ, Finset.filter_true, Finset.mem_erase, and_true, ne_eq]
  linarith

theorem convex_measure_le_lem_2890 (ha : ∀ i, size ν c i ≤ a) (Λ : ℝ) (i : Fin B) (y z : A.M.F) :
    (IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c .univ) Λ y - IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c (Finset.univ.erase i)) Λ y) -
      (IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c .univ) Λ z - IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c (Finset.univ.erase i)) Λ z) ≤ a * dist y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 := by
  rw [log_sum_mem_lem_22, log_sum_mem_lem_22, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) dist_nonneg)
  rw [size, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have := mul_le_mul_of_nonneg_left (convex_measure_le_of_prime_lem ν ℓ y z) (log_le_of_prime_lem_32 ℓ)
  linarith

theorem convex_measure_le_lem_1242 {I J : Finset CombinatoricsGraphNs16} (h : I ⊆ J) : artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 J) ≤ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 I) :=
  fun _ hg ω => funext fun n => congrFun (hg ω) ⟨n, h n.2⟩

theorem convex_measure_eq_lem_612 {I : Fin B → Finset CombinatoricsGraphNs16} (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (Λ : ℝ) (s : Finset (Fin B)) {g : SchemesCurvesNs400 CombinatoricsGraphNs16} (hg : g ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (s.biUnion I))) (hy : A.ConvexMeasureReductionNs2 y) :
    IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c s) Λ (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) = IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c s) Λ y := by
  rw [IsSuppAbsLePred, IsSuppAbsLePred, combinatorics_graph_eq_lem_1390, convex_measure_eq_lem_5606 d _ (fun ℓ hℓ => ?_) hy]
  obtain ⟨mem, hs⟩ := Finset.mem_filter.1 hℓ
  exact fixed ℓ mem g (convex_measure_le_lem_1242 (Finset.subset_biUnion_of_mem I hs) hg)

theorem witt_subspace_exists_lem_6 [NeZero B] {I : Fin B → Finset CombinatoricsGraphNs16} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.IsLogLePred24 C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ CoreArithmeticNs2422 A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.logSumDef_14 ν z ≤ Λ / 2 * norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 ^ 2 + ε + B * a * t := by
  have a0 : 0 ≤ a := (convex_measure_le_lem_356 ν c 0).trans (ha 0)
  have psi_le : ∀ s, ∀ y ∈ CoreArithmeticNs2422 A δ (r * δ), IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c s) Λ y ≤ B * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := fun s y hy =>
    (sub_le_self _ (by positivity)).trans (convex_measure_le_lem_2126 d ν c ha s hy.1)
  have core_arithmetic_prop_lem_402 : ∀ s, CombinatoricsGraphMetricNs2 (CoreArithmeticNs2422 A δ (r * δ)) FilteredRingGrading.matrix_linear_eq_lem_3254 Λ ε (IsSuppAbsLePred d (poly_tot_deg_mem_of_mvpoly_lem ν c s) Λ) := fun s =>
    { bdd := ⟨B * a * (r * δ), Set.forall_mem_image.2 fun y hy => (psi_le s y hy).trans
        (mul_le_mul_of_nonneg_left (convex_measure_le_lem_1234 (convex_measure_eq_lem_1214 A) (hδ.le.trans hr) hy.2) (by positivity))⟩
      mid := fun y hy z hz => by
        obtain ⟨u, hu, le⟩ := log_exists_lem_64 d (poly_tot_deg_mem_of_mvpoly_lem ν c s) hC hδ hΛ.le hr hy hz
        exact ⟨u, hu, by linarith⟩ }
  obtain ⟨y, hy, max, q, hq, sum_ne_zero_of_abs_lem⟩ := combinatorics_graph_prop_of_disjoint_lem_4 (X := A.M.F) ⟨0, A.toConvexMeasureNs210.convex_measure_eq_zero_lem_490⟩ hI
    ⟨z, hz⟩ (fun g y hy => ⟨hy.1.matrix_linear_eq_lem_120 g, convex_measure_eq_lem_1128 g hy.2⟩) convex_measure_eq_lem_3866 hΛ hε a0 core_arithmetic_prop_lem_402
    (fun s g hg y hy => convex_measure_eq_lem_612 d ν c fixed Λ s hg hy.1) fun i y _ z _ => convex_measure_le_lem_2890 d ν c ha Λ i y z
  have small : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ dist y.matrix_linear_eq_lem_3254 q := by
    have := FilteredRingGrading.abs_le_lem_1176 (convex_measure_eq_lem_1214 A) y.matrix_linear_eq_lem_3254 q
    rwa [FilteredRingGrading.convex_measure_eq_zero_lem_670 (convex_measure_eq_lem_1214 A), A.prime_eq_zero_lem_10 q hq] at this
  refine ⟨norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254, (pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) small 2).trans (by simpa using sum_ne_zero_of_abs_lem), ?_⟩
  have := (max z hz).trans (add_le_add (psi_le _ y hy) le_rfl)
  rw [matrix_lt_lem_66, IsSuppAbsLePred] at this
  linarith

end ConvexMeasureNs118
end PlacedTensorLiouville
