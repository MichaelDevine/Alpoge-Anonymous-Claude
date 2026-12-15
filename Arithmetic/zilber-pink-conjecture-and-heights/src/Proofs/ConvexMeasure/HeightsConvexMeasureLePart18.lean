module
public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart14
import Proofs.CoreArithmetic.HeightsLogPrimeIffPart2
import Proofs.MatrixLinear.HeightsCardProdNe
import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)

private theorem convex_measure_le_lem_1882 (τ : S.matrixLinearDef_14.ConvexMeasureNs) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (ConvexMeasureNs2052.ConvexMeasureNs88.tendsto_log_le_lem_10 (τ.ok ⟨0, hm⟩).2.1).2 dist_nonneg).trans (τ.prop_fld_466 ⟨0, hm⟩)

private theorem disjoint_abs_exists_lem_2 (τ : S.matrixLinearDef_14.ConvexMeasureNs) : 0 ≤ τ.bound := by
  rcases Nat.eq_zero_or_pos τ.m with hm | hm
  · simp [ConvexMeasureNs1562.ConvexMeasureNs.bound, hm]
  · exact mul_nonneg (by positivity) (convex_measure_le_lem_1882 S τ hm)

private theorem disjoint_exists_lem_52 (τ : S.matrixLinearDef_14.ConvexMeasureNs) :
    ∃ (g : ProjectiveVarieties) (I : Fin τ.m → ℕ → Finset CombinatoricsGraphNs16) (n : Fin τ.m → S.PolynomialRingsNs1702),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.ConvexMeasureNs1742 (τ.u k) (n k) ∧
        S.IsConvexMeasureExistsPred2 (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ coreArithmeticDef_100 (τ.u k i), ∀ h ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  let Γ : Fin τ.m → ℕ → Subgroup SchemesCurvesNs400 := fun k i =>
    (artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I k i))).map (MulAut.conj (g i)).toMonoidHom
  choose n IsMvpolyPolyCardExistsPred10 matrix_linear_exists_lem_288 hn using fun k => S.core_arithmetic_exists_lem_412 (τ.ok k) (Γ k) (τ.pt k) fun h hh => by
    refine fix k h ?_
    rw [hH k]
    intro i ω m hm
    obtain ⟨x, hx, e⟩ := Subgroup.mem_map.1 (hh i)
    have : (g i)⁻¹ * h i * g i = x := by
      rw [← e]
      simp [mul_assoc]
    rw [this]
    exact CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 (hx ω) m hm
  exact ⟨g, I, n, hI, fun k => ⟨IsMvpolyPolyCardExistsPred10 k, matrix_linear_exists_lem_288 k,
    fun i ℓ hℓ h hh => hn k i ℓ hℓ _ (Subgroup.mem_map.2 ⟨h, hh, rfl⟩)⟩⟩

private theorem convex_measure_eq_lem_7514 {a c : ℕ → ℕ} (hc : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 c)) (h : ∀ i, a i ≤ c i) :
    R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 a) := by
  obtain ⟨C, hC⟩ := hc
  exact ⟨C, hC.mono fun i hi => le_trans (by simpa using h i) hi⟩

private theorem convex_measure_le_lem_3642 (e : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ r : ℝ, r ≤ e * S.lam i → r ≤ R.J i ^ (1 / 2 : ℝ) := by
  filter_upwards [S.core_arithmetic_eventually_lem_84, R.core_arithmetic_eventually_lem_122 (|e| + 1) (show (1 / 20 : ℝ) < 1 / 2 by norm_num) one_pos]
    with i hs hr r h
  have matrix_eq_zero_lem_168 : 0 ≤ R.J i ^ (1 / 20 : ℝ) := Real.rpow_nonneg (by linarith [hs.2.1]) _
  have := mul_le_mul_of_nonneg_left hs.2.2 (abs_nonneg e)
  nlinarith [le_abs_self e, hs.1]

theorem tendsto_eventually_lem_30 (τ : S.matrixLinearDef_14.ConvexMeasureNs) : ∃ ν : ℕ → MatrixLinearNs110.ConvexMeasureNs S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.CoreArithmeticNs42 y x.1 → Tendsto (fun i => S.d.logSumDef_14 (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.wittSubspaceDef_534 x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (y i) ∧
      ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y i).matrix_linear_eq_lem_3254 ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.logSumDef_14 (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  classical
  obtain ⟨g, I, n, hI, hn⟩ := disjoint_exists_lem_52 S τ
  rcases Nat.eq_zero_or_pos τ.m with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstance
    have e : ∀ y, S.d.logSumDef_14 (MatrixLinearNs110.ConvexMeasureNs.triv S.A) y = S.d.D y := fun y => by
      simp [ConvexMeasureNs62.logSumDef_14, MatrixLinearNs110.ConvexMeasureNs.triv]
    have h_step_hyp_58866 : ∀ x, τ.wittSubspaceDef_534 x = 0 := fun x => by simp [ConvexMeasureNs1562.ConvexMeasureNs.wittSubspaceDef_534]
    have h_step_hyp_56304 : τ.bound = 0 := by simp [ConvexMeasureNs1562.ConvexMeasureNs.bound, hm]
    refine ⟨fun _ => MatrixLinearNs110.ConvexMeasureNs.triv S.A, fun i ℓ hℓ => absurd hℓ (Finset.notMem_empty _),
      fun x y rep => ?_, fun y ρ c ε hε h => ?_⟩
    · simpa [e, h_step_hyp_58866] using (ConvexMeasureNs1540.tendsto_le_lem_56 rep.1).1
    · filter_upwards [S.convex_measure_eventually_lem_100, h] with i hs hi
      rw [e, h_step_hyp_56304, zero_mul, zero_add]
      nlinarith [S.d.convex_measure_eq_zero_lem_348 hi.1]
  choose ν IsCoreArithmeticLtPred24 hsupp h_le_hyp_6976 hsum using fun i =>
    prime_coprime_sum_exists_lem hm (fun k => τ.u k i) (fun k => n k i) fun k ℓ => (hn k).1.1 i ℓ
  have core_arithmetic_eq_of_prime_lem_4 : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
    have artin_galois_eq_lem_548 : ∀ k k' : Fin τ.m, ∀ᶠ i in (R.U : Filter ℕ), k ≠ k' →
        Nat.Coprime (τ.u k i) (τ.u k' i) := fun k k' => by
        by_cases e : k = k'
        · exact .of_forall fun _ h' => absurd e h'
        · exact (show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (τ.u k' i) from τ.lin_indep_submodule_disjoint_exists_lem e).mono
            fun _ hi _ => hi
    filter_upwards [Filter.eventually_all.2 fun k => Filter.eventually_all.2 (artin_galois_eq_lem_548 k)]
      with i hi k k' e
    exact hi k k' e
  refine ⟨ν, fun i ℓ hℓ => ⟨IsCoreArithmeticLtPred24 i ℓ, Nat.dvd_of_mem_primeFactors (log_prime_iff_lem.1 (hsupp i ℓ hℓ))⟩,
    fun x y rep => ?_, fun y ρ c ε hε h => ?_⟩
  ·
    have artin_galois_eq_lem_548 : ∀ k, Tendsto
        (fun i => (∑ ℓ ∈ coreArithmeticDef_100 (τ.u k i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n k i ℓ)) /
          ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
        (𝓝 ((CoreArithmeticNs226.fin (τ.u k)).depth R * S.matrixLinearDef_14.convexMeasureDef_398 _ x (τ.pt k))) := fun k => by
      rw [← (hn k).2.1]
      exact S.tendsto_log_sum_mem_lem (τ.ok k) rep (hn k).1
    have lim := (ConvexMeasureNs1540.tendsto_le_lem_56 rep.1).1.sub (tendsto_finsetSum Finset.univ fun k _ => artin_galois_eq_lem_548 k)
    unfold ConvexMeasureNs1562.ConvexMeasureNs.wittSubspaceDef_534
    refine lim.congr' (core_arithmetic_eq_of_prime_lem_4.mono fun i hi => ?_)
    have split := hsum i hi (fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p)
    dsimp only
    unfold ConvexMeasureNs62.logSumDef_14
    rw [split, sub_div, Finset.sum_div]
  ·
    have prop_fld_466 := convex_measure_le_lem_1882 S τ hm
    have hK : 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| := by positivity
    obtain ⟨η, hη, h_le_hyp_11104⟩ : ∃ η : ℝ, 0 < η ∧ η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c|) ≤ ε / 2 := by
      refine ⟨ε / 2 / (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1), by positivity, ?_⟩
      have := div_mul_cancel₀ (ε / 2) (show 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1 ≠ 0 by linarith)
      nlinarith [show 0 < ε / 2 / (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1) by positivity]
    have sizes : ∀ᶠ i in (R.U : Filter ℕ), ∀ k,
        ∑ ℓ ∈ coreArithmeticDef_100 (τ.u k i), dist (n k i ℓ) Chain2.o * Real.log ℓ ≤
          (τ.𝔞 + η) * (S.lam i * R.J i) :=
      Filter.eventually_all.2 fun k => S.log_sum_eventually_lem (τ.ok k) (hn k).1
        (by rw [(hn k).2.1]; exact lt_of_le_of_lt (τ.prop_fld_466 k) (by linarith))
    filter_upwards [sizes, h, S.core_arithmetic_eventually_lem_84, S.convex_measure_eventually_lem_100,
      S.log_le_lem_544 (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m) (a := τ.𝔞 + η) (ε := ε / 2)
        (mul_nonneg S.hA.nonneg (by positivity)) (by positivity) (by linarith) (by linarith)]
      with i log_height_finrank_log_le_lem_8 hi mvpoly_poly_supp_mem_lem_114 hs h_sum_hyp_8
    have fix : ∀ ℓ ∈ (ν i).supp, ∀ h ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I (IsCoreArithmeticLtPred24 i ℓ) i)),
        (g i * h * (g i)⁻¹) • (ν i).n ℓ = (ν i).n ℓ := fun ℓ hℓ h hh => by
      rw [h_le_hyp_6976 i ℓ]
      exact (hn _).2.2 i ℓ (hsupp i ℓ hℓ) h hh
    have size : ∀ k, ∑ ℓ ∈ (ν i).supp with IsCoreArithmeticLtPred24 i ℓ = k, dist ((ν i).n ℓ) Chain2.o * Real.log ℓ ≤
        (τ.𝔞 + η) * (S.lam i * R.J i) := fun k => by
      calc _ = ∑ ℓ ∈ (ν i).supp with IsCoreArithmeticLtPred24 i ℓ = k, dist (n k i ℓ) Chain2.o * Real.log ℓ :=
            Finset.sum_congr rfl fun ℓ hℓ => by rw [h_le_hyp_6976 i ℓ, (Finset.mem_filter.1 hℓ).2]
        _ ≤ ∑ ℓ ∈ coreArithmeticDef_100 (τ.u k i), dist (n k i ℓ) Chain2.o * Real.log ℓ :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun ℓ hℓ => (Finset.mem_filter.1 hℓ).2 ▸ hsupp i ℓ (Finset.mem_filter.1 hℓ).1)
              fun ℓ _ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
        _ ≤ _ := log_height_finrank_log_le_lem_8 k
    have law := S.hA.val_fld_6558 τ.m (fun k => I k i) (g i) (ν i) (IsCoreArithmeticLtPred24 i)
      ((τ.𝔞 + η) * (S.lam i * R.J i)) (hI i) fix size (y i) (ρ i) hi.1 hi.2.1
    have err := h_sum_hyp_8 (ρ i) (Nat.cast_nonneg _) hi.2.2.1
    have h_le_hyp_4776 : 0 ≤ (S.lam i : ℝ) * R.J i := mul_nonneg (Nat.cast_nonneg _) (by linarith [mvpoly_poly_supp_mem_lem_114.2.1])
    have t1 := mul_le_mul_of_nonneg_left hi.2.2.2
      (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * ((τ.𝔞 + η) * (S.lam i * R.J i)) by positivity)
    have t2 : η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * c) ≤ ε / 2 :=
      le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)) hη.le) h_le_hyp_11104
    have matrix_linear_le_lem_2088 := mul_le_mul_of_nonneg_right t2 hs.le
    have matrix_linear_lt_lem_352 : 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * ((τ.𝔞 + η) * (S.lam i * R.J i)) * (c * S.lam i) =
        τ.bound * c * ((S.lam i : ℝ) ^ 2 * R.J i) +
          η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * c) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
      simp only [ConvexMeasureNs1562.ConvexMeasureNs.bound]
      ring
    nlinarith

theorem matrixLinearDef_1370 (τ : S.matrixLinearDef_14.ConvexMeasureNs) (x : S.X) : -S.D x + τ.wittSubspaceDef_534 x ≤ τ.bound * norm_integral_eq_of_measurable_lem x := by
  obtain ⟨ν, -, lim, le⟩ := S.tendsto_eventually_lem_30 τ
  have hb := disjoint_abs_exists_lem_2 S τ
  have bdd : ∀ (A : ℝ≥0) (x : S.X), x ∈ S.core_arithmetic_eq_lem_244 A → -S.D x + τ.wittSubspaceDef_534 x ≤ τ.bound * norm_integral_eq_of_measurable_lem x := by
    intro A x hx
    obtain ⟨y, rep, ht, convexMeasureDef_462⟩ := S.convex_measure_exists_lem_448 hx
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hδ : 0 < η / (τ.bound + 1) := by positivity
    have hc : norm_integral_eq_of_measurable_lem x < norm_integral_eq_of_measurable_lem x + η / (τ.bound + 1) := lt_add_of_pos_right _ hδ
    have ev := le y (fun i => ⌈(A : ℝ) * S.lam i⌉₊) (norm_integral_eq_of_measurable_lem x + η / (τ.bound + 1))
      (η / (τ.bound + 1)) hδ (by
      filter_upwards [S.convex_measure_le_lem_3642 (A + 1), S.core_arithmetic_eventually_of_tendsto_lem_4 (CoreArithmeticNs42.tendsto_eq_lem_524 rep).2.1 hc, S.core_arithmetic_eventually_lem_84]
        with i hr hn hs
      refine ⟨rep.1.fin i, convexMeasureDef_462 i, hr _ ?_, hn⟩
      have := Nat.ceil_lt_add_one (show 0 ≤ (A : ℝ) * S.lam i by positivity)
      nlinarith [hs.1])
    have lim' := le_of_tendsto (lim x y rep).neg (by
      filter_upwards [ev, S.convex_measure_eventually_lem_100] with i hi hs
      rw [← neg_div, div_le_iff₀ hs]
      exact hi)
    have e : τ.bound * (η / (τ.bound + 1)) + η / (τ.bound + 1) = η := by
      field_simp
    rw [ht] at lim'
    nlinarith
  have cont : Continuous τ.wittSubspaceDef_534 := by
    unfold ConvexMeasureNs1562.ConvexMeasureNs.wittSubspaceDef_534
    refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
    have L := S.witt_subspace_eq_of_mvpoly_poly_lem_350 (τ.ok a)
    refine (LipschitzWith.of_dist_le' (K := dist (τ.pt a) ((S.norm_iff_lem _).ν 0))
      fun x z => ?_).continuous
    have h1 := L.core_arithmetic_le_lem_1526 x z (τ.pt a) ((S.norm_iff_lem _).ν 0)
    have h2 := L.core_arithmetic_le_lem_1526 z x (τ.pt a) ((S.norm_iff_lem _).ν 0)
    rw [L.core_arithmetic_eq_zero_lem_512, L.core_arithmetic_eq_zero_lem_512] at h1 h2
    change dist ((S.norm_iff_lem (CoreArithmeticNs226.fin (τ.u a))).convexMeasureDef_398 x (τ.pt a))
      ((S.norm_iff_lem (CoreArithmeticNs226.fin (τ.u a))).convexMeasureDef_398 z (τ.pt a)) ≤ _
    rw [Real.dist_eq, abs_le]
    rw [dist_comm z x] at h2
    constructor <;> linarith
  have key : ∀ a : ℝ≥0, -S.D x + τ.wittSubspaceDef_534 x ≤
      τ.bound * norm_integral_eq_of_measurable_lem x + (τ.wittSubspaceDef_534 x - τ.wittSubspaceDef_534 (S.convex_measure_le_lem_8 a x)) := fun a => by
    have := bdd _ _ (show S.convex_measure_le_lem_8 a x ∈ S.core_arithmetic_eq_lem_244 (2 * a) from S.convex_measure_mem_lem_234 a x.1 x.2)
    nlinarith [S.convex_measure_le_lem_470 a x, mul_le_mul_of_nonneg_left (S.convex_measure_le_lem_1958 a x) hb]
  have artin_galois_eq_lem_8862 : Tendsto (fun a : ℝ≥0 => τ.bound * norm_integral_eq_of_measurable_lem x + (τ.wittSubspaceDef_534 x - τ.wittSubspaceDef_534 (S.convex_measure_le_lem_8 a x))) atTop
      (𝓝 (τ.bound * norm_integral_eq_of_measurable_lem x)) := by
    have := (tendsto_const_nhds (x := τ.bound * norm_integral_eq_of_measurable_lem x)).add
      ((tendsto_const_nhds (x := τ.wittSubspaceDef_534 x)).sub ((cont.tendsto x).comp (S.tendsto_eq_lem_298 x)))
    rw [sub_self, add_zero] at this
    exact this
  exact ge_of_tendsto artin_galois_eq_lem_8862 (.of_forall key)

theorem coprime_eventually_lem {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 c)) : ∀ (τ : S.matrixLinearDef_14.ConvexMeasureNs) (A₀ A₁ : ℝ≥0) (z₀ z₁ core_arithmetic_eq_of_matrix_lem_184 y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.core_arithmetic_eq_lem_244 A₀ → z₁ ∈ S.core_arithmetic_eq_lem_244 A₀ → core_arithmetic_eq_of_matrix_lem_184 ∈ S.core_arithmetic_eq_lem_244 A₀ → y ∈ S.core_arithmetic_eq_lem_244 A₁ →
    -S.D y + τ.wittSubspaceDef_534 y + S.convexMeasureDef_136 a y z₀ + S.convexMeasureDef_136 b y z₁ + S.convexMeasureDef_136 c y core_arithmetic_eq_of_matrix_lem_184 + S.logDef_82 a c y z₀ ≤
      (CoreArithmeticNs226.fin c).depth R * (norm_integral_eq_of_measurable_lem y * (S.CoreArithmeticNs3092 z₀ z₁ core_arithmetic_eq_of_matrix_lem_184 + norm_integral_eq_of_measurable_lem y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.wittSubspaceDef_534 z₀) + (S.D z₁ - τ.wittSubspaceDef_534 z₁) + (S.D core_arithmetic_eq_of_matrix_lem_184 - τ.wittSubspaceDef_534 core_arithmetic_eq_of_matrix_lem_184)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ core_arithmetic_eq_of_matrix_lem_184 y hcop h₀ h₁ hi hy
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have ha : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 a) := convex_measure_eq_lem_7514 hc fun i => (hac i).2
  have hb : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 b) := convex_measure_eq_lem_7514 hc fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  have supp_coeff_le_of_mvpoly_poly_lem_80 := disjoint_abs_exists_lem_2 S τ
  obtain ⟨ν, hsupp, lim, le⟩ := S.tendsto_eventually_lem_30 τ
  obtain ⟨w₀, r₀, e₀, l₀⟩ := S.convex_measure_exists_lem_448 h₀
  obtain ⟨w₁, r₁, e₁, l₁⟩ := S.convex_measure_exists_lem_448 h₁
  obtain ⟨wi, sum_le_lem_556, matrixLinearDef_166, li⟩ := S.convex_measure_exists_lem_448 hi
  obtain ⟨v, IsMatrixDetNeZeroPred8, ev, lv⟩ := S.convex_measure_exists_lem_448 hy
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  choose h' core_arithmetic_le_lem_5908 IsCombinatoricsGraphLtPred34 h_step_hyp_51302 bound using fun i =>
    matrix_linear_le_of_coprime_lem_14 S.hA.val_fld_4254 (h i) (le_max_left 1 _) (le_max_left 1 _)
      (z₀ := w₀ i) (z₁ := w₁ i) (core_arithmetic_eq_of_matrix_lem_184 := wi i) (y := v i) (ρ₀ := ρ₀ i) (ρ₁ := ρ₁ i)
      (fun k => by fin_cases k; exacts [r₀.1.fin i, r₁.1.fin i, sum_le_lem_556.1.fin i, IsMatrixDetNeZeroPred8.1.fin i])
      (fun k => by
        fin_cases k
        exacts [ConvexMeasureNs2026.ConvexMeasureNs836.mono (l₀ i) (le_max_right _ _),
          ConvexMeasureNs2026.ConvexMeasureNs836.mono (l₁ i) (le_max_right _ _),
          ConvexMeasureNs2026.ConvexMeasureNs836.mono (li i) (le_max_right _ _), ConvexMeasureNs2026.ConvexMeasureNs836.mono (lv i) (le_max_right _ _)]) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp,
      ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [Filter.eventually_all.2 hcop] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := hsupp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hk (hi k)) hd)
  have hρ : ∀ᶠ i in (R.U : Filter ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 (v i) (ρ₁ i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (w₀ i) (ρ₀ i) ∧
      (ρ₁ i : ℝ) ≤ (A₀ + A₁ + 1 : ℝ) * S.lam i ∧ (ρ₀ i : ℝ) ≤ (A₀ + A₁ + 1 : ℝ) * S.lam i := by
    filter_upwards [S.core_arithmetic_eventually_of_tendsto_lem_4 (S.tendsto_eq_lem_392 A₁)
        (show (A₁ : ℝ) < A₀ + A₁ + 1 by linarith [A₀.coe_nonneg]),
      S.core_arithmetic_eventually_of_tendsto_lem_4 (S.tendsto_eq_lem_392 A₀) (show (A₀ : ℝ) < A₀ + A₁ + 1 by linarith [A₁.coe_nonneg])]
      with i h1 h2
    exact ⟨ConvexMeasureNs2026.ConvexMeasureNs836.mono (lv i) (le_max_right _ _), ConvexMeasureNs2026.ConvexMeasureNs836.mono (l₀ i) (le_max_right _ _),
      h1, h2⟩
  have sF : Tendsto (fun i => (-S.d.logSumDef_14 (ν i) (v i) + S.A.wittSubspaceDef_534 (a i) (v i) (w₀ i) +
      S.A.wittSubspaceDef_534 (b i) (v i) (w₁ i) + S.A.wittSubspaceDef_534 (c i) (v i) (wi i) +
      S.d.logAbsSumDef_2 (v i) (w₀ i) (ρ₁ i) (ρ₀ i) (c i / a i)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (-(S.ht v - τ.wittSubspaceDef_534 y) + S.convexMeasureDef_136 a y z₀ + S.convexMeasureDef_136 b y z₁ +
        S.convexMeasureDef_136 c y core_arithmetic_eq_of_matrix_lem_184 + S.logDef_82 a c y z₀)) :=
    (((((lim y v IsMatrixDetNeZeroPred8).neg.add (S.tendsto_eq_lem_308 ha IsMatrixDetNeZeroPred8 r₀)).add (S.tendsto_eq_lem_308 hb IsMatrixDetNeZeroPred8 r₁)).add
      (S.tendsto_eq_lem_308 hc IsMatrixDetNeZeroPred8 sum_le_lem_556)).add (S.tendsto_eq_lem_396 hac hc IsMatrixDetNeZeroPred8 r₀ hρ)).congr fun i => by ring
  have inner : Tendsto (fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (v i).matrix_linear_eq_lem_3254 / S.lam i *
      (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.det_eq_lem_342 (w₀ i) (w₁ i) (wi i)) / S.lam i + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (v i) / S.lam i) +
      9 * ((ρ₁ i : ℝ) / S.lam i) ^ 2) (R.U : Filter ℕ)
      (𝓝 (norm_integral_eq_of_measurable_lem y * (S.CoreArithmeticNs3092 z₀ z₁ core_arithmetic_eq_of_matrix_lem_184 + norm_integral_eq_of_measurable_lem y) + 9 * (A₁ : ℝ) ^ 2)) :=
    ((CoreArithmeticNs42.tendsto_eq_lem_524 IsMatrixDetNeZeroPred8).2.1.mul ((S.tendsto_eq_lem_454 r₀ r₁ sum_le_lem_556).add (CoreArithmeticNs42.tendsto_eq_lem_524 IsMatrixDetNeZeroPred8).1)).add
      (((S.tendsto_eq_lem_392 A₁).pow 2).const_mul 9)
  have coreArithmeticDef_1832 : Tendsto (fun i => (Real.log (c i) * (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (v i).matrix_linear_eq_lem_3254 *
      (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.det_eq_lem_342 (w₀ i) (w₁ i) (wi i)) + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (v i)) + 9 * (ρ₁ i : ℝ) ^ 2) +
      (S.d.logSumDef_14 (ν i) (w₀ i) + S.d.logSumDef_14 (ν i) (w₁ i) + S.d.logSumDef_14 (ν i) (wi i))) /
      ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((CoreArithmeticNs226.fin c).depth R * (norm_integral_eq_of_measurable_lem y * (S.CoreArithmeticNs3092 z₀ z₁ core_arithmetic_eq_of_matrix_lem_184 + norm_integral_eq_of_measurable_lem y) + 9 * (A₁ : ℝ) ^ 2) +
        ((S.ht w₀ - τ.wittSubspaceDef_534 z₀) + (S.ht w₁ - τ.wittSubspaceDef_534 z₁) + (S.ht wi - τ.wittSubspaceDef_534 core_arithmetic_eq_of_matrix_lem_184)))) := by
    refine (((ConvexMeasureNs2052.ConvexMeasureNs88.tendsto_log_le_lem_10 hc).1.mul inner).add
      (((lim z₀ w₀ r₀).add (lim z₁ w₁ r₁)).add (lim core_arithmetic_eq_of_matrix_lem_184 wi sum_le_lem_556))).congr' ?_
    filter_upwards [S.core_arithmetic_eventually_lem_84] with i hs
    have : (S.lam i : ℝ) ≠ 0 := by linarith [hs.1]
    have : R.J i ≠ 0 := by linarith [hs.2.1]
    field_simp
  refine le_of_forall_pos_le_add fun η hη => ?_
  set K := 3 * (A₀ : ℝ) + A₁
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨δ, hδ, h_step_hyp_39244⟩ : ∃ δ : ℝ, 0 < δ ∧ τ.bound * δ ≤ η / 4 := by
    refine ⟨η / 4 / (τ.bound + 1), by positivity, ?_⟩
    have := div_mul_cancel₀ (η / 4) (show τ.bound + 1 ≠ 0 by linarith)
    nlinarith [show 0 < η / 4 / (τ.bound + 1) by positivity]
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) ≤ (K + δ) * S.lam i :=
    S.core_arithmetic_eventually_of_tendsto_lem_4 ((((S.tendsto_eq_lem_392 A₀).const_mul 3).add (S.tendsto_eq_lem_392 A₁)).congr fun i => by
      simp only [ρ₀, ρ₁]
      push_cast
      ring) (by linarith)
  have h_mvpoly_poly_hyp_118 := le h' (fun i => 3 * ρ₀ i + ρ₁ i) (K + δ) (η / 4) (by positivity) (by
    filter_upwards [range, S.convex_measure_le_lem_3642 (K + δ)] with i hr matrix_eq_zero_lem_168
    exact ⟨core_arithmetic_le_lem_5908 i, IsCombinatoricsGraphLtPred34 i, matrix_eq_zero_lem_168 _ hr, (h_step_hyp_51302 i).trans hr⟩)
  have lim' := le_of_tendsto_of_tendsto sF
      ((coreArithmeticDef_1832.add_const (τ.bound * (K + δ) + η / 4)).add_const (η / 4)) (by
    filter_upwards [off, h_mvpoly_poly_hyp_118, S.log_le_lem_1068 (C := S.c₀) (e := K + δ) S.hA.nonneg
        (show 0 < η / 4 by positivity), range, S.convex_measure_eventually_lem_100]
      with i ho he hE hr hs
    have key := bound i ho
    have err := hE _ (Nat.cast_nonneg _) hr
    rw [div_le_iff₀ hs, add_mul, add_mul, div_mul_cancel₀ _ hs.ne']
    refine le_trans key ?_
    unfold ConvexMeasureNs30.det_eq_lem_342
    linarith)
  rw [ev, e₀, e₁, matrixLinearDef_166] at lim'
  nlinarith [mul_nonneg supp_coeff_le_of_mvpoly_poly_lem_80 hK0]

end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
