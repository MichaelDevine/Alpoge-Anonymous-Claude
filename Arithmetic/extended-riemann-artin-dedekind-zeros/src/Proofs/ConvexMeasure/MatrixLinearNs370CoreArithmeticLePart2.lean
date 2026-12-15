module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIndepPart2
import Proofs.CoreArithmetic.CoreArithmeticConeNs2ConeTendstoEq538Part2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 CoreArithmeticConeNs2
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → CoreArithmeticNs2402 M) (s : OnePoint K)

omit [Infinite K] in
private theorem core_arithmetic_le_lem_4584 (f : ℕ) : (0 : ℝ) < ((p : ℝ≥0) ^ f : ℝ≥0) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 (tendsto_prime_ne_zero_lem p f))

omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] in
private theorem convex_measure_eq_lem_622 (f : ℕ) (x : CoreArithmeticNs2402 M) :
    (p : ℝ≥0) ^ (f + f) • x = ((p ^ f : ℕ) : ℝ≥0) • ((p : ℝ≥0) ^ f • x) := by
  rw [smul_smul]
  congr 1
  push_cast
  ring

theorem convex_measure_le_lem_4202 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (s') :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N (fun v => d.convexMeasureDef_370 (z v)) s') := by
  have key : ∀ f, norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N (fun v => convexMeasureDef_462 p f (z v)) s) ≤
      norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N (fun v => d.convexMeasureDef_370 (convexMeasureDef_462 p f (z v))) s') := by
    intro f
    obtain ⟨D, hD⟩ := tendsto_exists_lem_16 p N f z
    obtain ⟨D', hD'⟩ := core_arithmetic_exists_lem_1176 p N f (y := fun v => d.convexMeasureDef_370 (convexMeasureDef_462 p f (z v))) fun v _ =>
      ⟨p ^ f * f, by rw [← d.core_arithmetic_eq_lem_14476]; exact CoreArithmeticConeNs2.core_arithmetic_prop_lem_1526 d (core_arithmetic_le_lem_2986 p f (z v))⟩
    have h := convex_measure_le_lem_3352 d D D' (hD'.g.trans hD.g.symm)
        (fun v => by rw [hD'.z, hD.z, d.core_arithmetic_eq_lem_14476])
      _ _ (convex_measure_ne_zero_lem_80 (matrix_linear_exists_of_poly_lem p f s)) (convex_measure_ne_zero_lem_80 (matrix_linear_exists_of_poly_lem p f s'))
    rw [hD.fib, hD'.fib, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884] at h
    exact le_of_mul_le_mul_left h (core_arithmetic_le_lem_4584 p f)
  have cn : Continuous (norm_integral_eq_of_measurable_lem : CoreArithmeticNs2402 M → ℝ) := continuous_id.dist continuous_const
  have h_cont_hyp_104 : Continuous (norm_integral_eq_of_measurable_lem : CoreArithmeticNs2402 M' → ℝ) := continuous_id.dist continuous_const
  have lo := (cn.tendsto _).comp (tendsto_eq_lem_438 p N z s)
  have hi := (h_cont_hyp_104.tendsto _).comp (tendsto_eq_lem_78 p N (y := fun f v => d.convexMeasureDef_370 (convexMeasureDef_462 p f (z v)))
    (fun v _ => (d.convex_measure_le_lem_844.continuous.tendsto _).comp (tendsto_eq_lem_188 p (z v))) s')
  exact le_of_tendsto_of_tendsto' lo hi key

theorem convex_measure_prop_lem_498 {n n' : CoreArithmeticNs2402 M} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) :
    FilteredRingGrading.WittSubspacePointsNs4 n n' (convexMeasureDef_844 p N z s) := fun a =>
  core_arithmetic_mem_of_card_lem p N (𝒟 := {S | FilteredRingGrading.ConvexMeasureShiftNs2 n n' S}) hn.abs_subset_lem_22.2.1 hn.abs_subset_lem_22.1
    hn.abs_subset_lem_22.2.2.2.2 (fun D hD q hq b =>
        convex_measure_prop_lem_228 n n' hn D (fun v => hD v) q hq b) hk s a

omit [Infinite K] in
private theorem convex_measure_eq_lem_3126 {φ : ℝ → ℝ} (h : FilteredRingGrading.ConvexMeasureNs412 φ) (x : CoreArithmeticNs2402 M) {a c : ℝ}
    (hc : ∀ b, a ≤ φ b ↔ c ≤ b) :
    (FilteredRingGrading.comp φ h x).step a = x.step c := by
  rw [FilteredRingGrading.abs_le_lem_2240]
  exact le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb))
      (le_iSup₂_of_le c ((hc c).2 le_rfl) le_rfl)

private theorem convex_measure_eq_lem_6784 {φ : ℝ → ℝ} (h : FilteredRingGrading.ConvexMeasureNs412 φ) : FilteredRingGrading.ConvexMeasureNs412 fun a => -φ (-a) :=
  ⟨fun _ _ hab => neg_le_neg (h.mono (neg_le_neg hab)), h.abelian_heights_le_lem_190.imp fun _ hC a =>
      by simpa using hC (-a)⟩

private theorem convex_measure_eq_lem_2886 : FilteredRingGrading.ConvexMeasureNs412 fun a : ℝ => ((⌊a⌋ : ℤ) : ℝ) :=
  ⟨fun _ _ h => Int.cast_le.2 (Int.floor_mono h), 1, fun a => abs_le.2
    ⟨by linarith [Int.lt_floor_add_one a, neg_abs_le a], by linarith [Int.floor_le a, le_abs_self a]⟩⟩

private theorem convex_measure_eq_lem_5734 (t : ℝ≥0) : FilteredRingGrading.ConvexMeasureNs412 fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg a]) t.2⟩

private theorem convex_measure_le_lem_2480 (A : ℝ≥0) : FilteredRingGrading.ConvexMeasureNs412 fun a => max (-(A : ℝ)) (min A a) :=
  ⟨fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h), A, fun a =>
    (abs_le.2 ⟨le_max_left _ _, max_le (by linarith [A.2]) (min_le_left _ _)⟩).trans
      (le_mul_of_one_le_right A.2 (by linarith [abs_nonneg a]))⟩

omit [Infinite K] in
private theorem convex_measure_eq_lem_1216 (x : CoreArithmeticNs2402 M) : x.convex_measure_prop_lem 1 0 one_pos = FilteredRingGrading.comp _ convex_measure_eq_lem_2886 x :=
  FilteredRingGrading.ext (funext fun a => by
    rw [FilteredRingGrading.convex_measure_eq_lem_5548, convex_measure_eq_lem_3126 _ x fun b => Int.ceil_le.symm.trans Int.le_floor]
    simp)

omit [CharP K p] [PerfectRing K p] in
private theorem convex_measure_eq_lem_7290 (f : ℕ) (x : ℝ≥0) :
    (p : ℝ≥0) ^ (f + f) * (x / (p : ℝ≥0) ^ f) = x * (p : ℝ≥0) ^ f := by
  have := tendsto_prime_ne_zero_lem p f
  rw [pow_add]
  field_simp

private theorem sum_mem_lem_1306 {n n' : CoreArithmeticNs2402 M} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n')
    (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) (f : ℕ)
    (m : OnePoint K → ℕ) :
    convexMeasureDef_844 p N (fun v => convexMeasureDef_462 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • convexMeasureDef_462 p f n) s =
      convexMeasureDef_844 p N (fun v => convexMeasureDef_462 p f (z v)) s ⊞₂ (∑ v ∈ N, m v / p ^ f : ℝ≥0) • convexMeasureDef_462 p f n := by
  have l₁ := convex_measure_eq_lem_5734 ((p : ℝ≥0) ^ f)
  have l₂ := convex_measure_le_lem_2480 ((p ^ f * f : ℕ) : ℝ≥0)
  have e : (p : ℝ≥0) ^ f • convexMeasureDef_462 p f n = FilteredRingGrading.comp _ convex_measure_eq_lem_2886 (FilteredRingGrading.comp _ l₂ (FilteredRingGrading.comp _ l₁ n)) := by
    rw [convex_measure_le_lem_3772, convex_measure_eq_lem_3002, convex_measure_eq_lem_1216, FilteredRingGrading.convex_measure_eq_lem_6086 _ l₂, FilteredRingGrading.convex_measure_eq_lem_1244 _ l₁]
  have o₁ := hn.comp _ l₁ (convex_measure_eq_lem_6784 l₁)
  have o₂ := o₁.comp _ l₂ (convex_measure_eq_lem_6784 l₂)
  have matrix_linear_eq_lem_3368 := o₂.comp _ convex_measure_eq_lem_2886 (convex_measure_eq_lem_6784 convex_measure_eq_lem_2886)
  rw [← e] at matrix_linear_eq_lem_3368
  let c : ConvexMeasureNs20 M := ⟨_, _, p ^ f * f, matrix_linear_eq_lem_3368, core_arithmetic_le_lem_2986 p f n⟩
  have sub : ∀ S, FilteredRingGrading.ConvexMeasureShiftNs2 n n' S → FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' S := fun S hS => by
    show FilteredRingGrading.ConvexMeasureShiftNs2 ((p : ℝ≥0) ^ f • convexMeasureDef_462 p f n) _ S
    rw [e]
    exact o₂.convex_measure_prop_lem_1284 _ _ (convex_measure_eq_lem_6784 convex_measure_eq_lem_2886)
      (o₁.convex_measure_prop_lem_1284 _ _ (convex_measure_eq_lem_6784 l₂) (hn.convex_measure_prop_lem_1284 _ _ (convex_measure_eq_lem_6784 l₁) hS))
  have matrix_le_lem_204 : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (convexMeasureDef_462 p f (z v)) := fun v core_arithmetic_eq_lem_15176 a =>
    core_arithmetic_mem_lem_1242 p (𝒟 := {S | FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' S}) matrix_linear_eq_lem_3368.abs_subset_lem_22.2.1
        matrix_linear_eq_lem_3368.abs_subset_lem_22.1
      (fun b => sub _ (hk v core_arithmetic_eq_lem_15176 b)) f a
  have mvpolyPolyMvpolyDef_202 : ∀ v, (p : ℝ≥0) ^ (f + f) • (convexMeasureDef_462 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • convexMeasureDef_462 p f n) =
      (p : ℝ≥0) ^ (f + f) • convexMeasureDef_462 p f (z v) ⊞₂ (m v : ℝ≥0) • c.z := fun v => by
    show _ = _ ⊞₂ (m v : ℝ≥0) • ((p : ℝ≥0) ^ f • convexMeasureDef_462 p f n)
    rw [convex_measure_eq_lem_5054, smul_smul, smul_smul, convex_measure_eq_lem_7290]
  obtain ⟨D, hD⟩ := core_arithmetic_exists_lem_1176 p N (f + f) (y := fun v => convexMeasureDef_462 p f (z v)) fun v _ =>
    ⟨_, by rw [convex_measure_eq_lem_622]; exact (core_arithmetic_le_lem_2986 p f (z v)).smul _⟩
  obtain ⟨D', hD'⟩ := core_arithmetic_exists_lem_1176 p N (f + f)
    (y := fun v => convexMeasureDef_462 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • convexMeasureDef_462 p f n) fun v _ =>
    ⟨_, by rw [mvpolyPolyMvpolyDef_202, convex_measure_eq_lem_622]; exact ((core_arithmetic_le_lem_2986 p f (z v)).smul
        _).box ((core_arithmetic_le_lem_2986 p f n).smul _)⟩
  have box := sum_eq_lem_310 c D D' (hD'.g.trans hD.g.symm)
    (fun v => by rw [hD.z v]; exact c.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 (matrix_le_lem_204 _ (core_arithmetic_exists_of_card_lem_6 N v)) _)
    (fun v => m (coreArithmeticDef_22 N v)) (fun v => by rw [hD'.z v, hD.z v]; exact mvpolyPolyMvpolyDef_202 _) _
        (convex_measure_ne_zero_lem_80 (matrix_linear_exists_of_poly_lem p (f + f) s))
  rw [hD'.fib, hD.fib] at box
  refine tendsto_eq_lem_538 (tendsto_prime_ne_zero_lem p (f + f)) ?_
  rw [box, convex_measure_eq_lem_5054]
  congr 1
  have hs : ∑ v, ((m (coreArithmeticDef_22 N v) : ℕ) : ℝ≥0) = ∑ w ∈ N, (m w : ℝ≥0) := sum_mem_lem_1292 N fun w =>
      (m w : ℝ≥0)
  show _ • ((p : ℝ≥0) ^ f • convexMeasureDef_462 p f n) = _
  rw [smul_smul, smul_smul, Nat.cast_sum, hs, ← Finset.sum_div, convex_measure_eq_lem_7290]

theorem sum_mem_lem_820 {n n' : CoreArithmeticNs2402 M} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v))
    (a : OnePoint K → ℝ≥0) :
    convexMeasureDef_844 p N (fun v => z v ⊞₂ a v • n) s = convexMeasureDef_844 p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  have lhs := tendsto_eq_lem_78 p N (y := fun f v => convexMeasureDef_462 p f (z v) ⊞₂
      (⌊(a v : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0) • convexMeasureDef_462 p f n) (fun v _ => CoreArithmeticConeNs2.tendsto_eq_lem_238
    (tendsto_eq_lem_188 p (z v)) (CoreArithmeticConeNs2.tendsto_eq_lem_180 (tendsto_eq_of_prime_lem_4 p (a v)) (tendsto_eq_lem_188 p n))) s
  have rhs := CoreArithmeticConeNs2.tendsto_eq_lem_238 (tendsto_eq_lem_438 p N z s) (CoreArithmeticConeNs2.tendsto_eq_lem_180
    (tendsto_finsetSum N fun v _ => tendsto_eq_of_prime_lem_4 p (a v)) (tendsto_eq_lem_188 p n))
  exact tendsto_nhds_unique lhs (rhs.congr fun f =>
    (sum_mem_lem_1306 p N z s hn hk f fun v => ⌊(a v : ℝ) * p ^ f⌋₊).symm)

private theorem convex_measure_prop_of_card_lem_14 {𝒱 : Set (AbelianHeightsNs22 M)} {y : OnePoint K → CoreArithmeticNs2402 M}
    (hy : ∀ v ∈ N, ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 𝒱 Unit ((y v).step a)) {f : ℕ} {D : Data2 M N.card}
        (hD : CombinatoricsGraphNs372 p N f (fun v => convexMeasureDef_462 p f (y v)) D) (v : Fin N.card) (a : ℝ) :
    CoreArithmeticNs170.ConvexMeasureNs104 𝒱 Unit ((D.z v).step a) := by
  rw [hD.z v, FilteredRingGrading.convex_measure_eq_lem_7182 (tendsto_prime_ne_zero_lem p f)]
  exact core_arithmetic_mem_lem_1242 p (𝒟 := {S | CoreArithmeticNs170.ConvexMeasureNs104 𝒱 Unit S}) (CoreArithmeticNs170.ConvexMeasureNs104.top Unit) (CoreArithmeticNs170.ConvexMeasureNs104.bot Unit)
    (hy _ (core_arithmetic_exists_of_card_lem_6 N v)) f _

theorem convex_measure_eq_lem_1072 {𝒰 𝒰' : Set (AbelianHeightsNs22 M)} (h : Indep 𝒰 𝒰')
    (hz : ∀ v ∈ N, ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 Unit ((z v).step a))
    (hz' : ∀ v ∈ N, ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 𝒰' Unit ((z' v).step a)) :
    convexMeasureDef_844 p N (fun v => z v ⊞₂ z' v) s = convexMeasureDef_844 p N z s ⊞₂ convexMeasureDef_844 p N z' s := by
  have key : ∀ f, convexMeasureDef_844 p N (fun v => convexMeasureDef_462 p f (z v) ⊞₂ convexMeasureDef_462 p f (z' v)) s =
      convexMeasureDef_844 p N (fun v => convexMeasureDef_462 p f (z v)) s ⊞₂ convexMeasureDef_844 p N (fun v => convexMeasureDef_462 p f (z' v)) s := by
    intro f
    obtain ⟨E, hE⟩ := tendsto_exists_lem_16 p N f z
    obtain ⟨E', h_exp_le_hyp_114⟩ := tendsto_exists_lem_16 p N f z'
    obtain ⟨E'', h_step_hyp_398⟩ := core_arithmetic_exists_lem_1176 p N f
        (y := fun v => convexMeasureDef_462 p f (z v) ⊞₂ convexMeasureDef_462 p f (z' v)) fun v _ =>
      ⟨_, by rw [convex_measure_eq_lem_5054]; exact (core_arithmetic_le_lem_2986 p f (z v)).box (core_arithmetic_le_lem_2986 p f (z' v))⟩
    have sum := ConvexMeasureNs2026.add h E E' E'' (convex_measure_prop_of_card_lem_14 p N hz hE) (convex_measure_prop_of_card_lem_14 p N hz' h_exp_le_hyp_114)
      ⟨h_exp_le_hyp_114.g.trans hE.g.symm, h_step_hyp_398.g.trans hE.g.symm⟩
          (fun v => by rw [h_step_hyp_398.z, hE.z, h_exp_le_hyp_114.z, convex_measure_eq_lem_5054])
      _ (convex_measure_ne_zero_lem_80 (matrix_linear_exists_of_poly_lem p f s))
    rw [h_step_hyp_398.fib, hE.fib, h_exp_le_hyp_114.fib, ← convex_measure_eq_lem_5054] at sum
    exact tendsto_eq_lem_538 (tendsto_prime_ne_zero_lem p f) sum
  exact tendsto_nhds_unique (tendsto_eq_lem_78 p N
      (fun v _ => CoreArithmeticConeNs2.tendsto_eq_lem_238 (tendsto_eq_lem_188 p (z v))
      (tendsto_eq_lem_188 p (z' v))) s)
    ((CoreArithmeticConeNs2.tendsto_eq_lem_238 (tendsto_eq_lem_438 p N z s) (tendsto_eq_lem_438 p N z' s)).congr
        fun f => (key f).symm)

end PlacedTensorLiouville.MatrixLinearNs370
