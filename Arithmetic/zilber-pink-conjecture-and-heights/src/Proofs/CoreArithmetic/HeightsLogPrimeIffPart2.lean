module
public import Proofs.CoreArithmetic.HeightsTendstoEventually8Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleSumEq1912

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R) {u : ℕ → ℕ}

theorem log_prime_iff_lem {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ coreArithmeticDef_100 m ↔ (ℓ : ℕ) ∈ m.primeFactors := by
  unfold coreArithmeticDef_100
  exact Finset.mem_subtype

private theorem supp_lt_lem_16 {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ coreArithmeticDef_100 m) :
    (0 : ℝ) < m.factorization ℓ := by
  obtain ⟨hp, hd, hm⟩ := Nat.mem_primeFactors.1 (log_prime_iff_lem.1 h)
  exact_mod_cast hp.factorization_pos_of_dvd hm hd

theorem log_lt_of_prime_lem {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ coreArithmeticDef_100 m) : 0 < Real.log ℓ / m.factorization ℓ :=
  div_pos (Real.log_pos (by exact_mod_cast ℓ.2.one_lt)) (supp_lt_lem_16 h)

theorem log_supp_sum_le_lem (m : ℕ) : ∑ ℓ ∈ coreArithmeticDef_100 m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  unfold coreArithmeticDef_100
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp

private theorem witt_subspace_le_lem (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ / m.factorization ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private theorem log_le_lem_572 (i : ℕ) : 0 ≤ Real.log (u i) * (S.lam i : ℝ) ^ 2 :=
  mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)

theorem log_le_lem_560 (n n' : S.PolynomialRingsNs1702) (i : ℕ) : 0 ≤ S.logSumDef_10 u n n' i :=
  div_nonneg (Finset.sum_nonneg fun ℓ _ => mul_nonneg (witt_subspace_le_lem _ ℓ) (sq_nonneg _))
    (S.log_le_lem_572 i)

theorem log_le_lem_950 (n n' n'' : S.PolynomialRingsNs1702) (i : ℕ) : S.logSumDef_10 u n n'' i ≤ 2 * S.logSumDef_10 u n n' i + 2 * S.logSumDef_10 u n' n'' i := by
  unfold logSumDef_10
  rw [mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ _ => ?_) (S.log_le_lem_572 i)
  have hw := witt_subspace_le_lem (u i) ℓ
  have ht := dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)
  have h₀ := dist_nonneg (x := n i ℓ) (y := n'' i ℓ)
  have h2 : dist (n i ℓ) (n'' i ℓ) ^ 2 ≤
      2 * dist (n i ℓ) (n' i ℓ) ^ 2 + 2 * dist (n' i ℓ) (n'' i ℓ) ^ 2 := by
    nlinarith [sq_nonneg (dist (n i ℓ) (n' i ℓ) - dist (n' i ℓ) (n'' i ℓ))]
  nlinarith [mul_le_mul_of_nonneg_left h2 hw]

theorem log_sum_le_lem_136 (n n' : S.PolynomialRingsNs1702) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ coreArithmeticDef_100 (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.logSumDef_10 u n n' i := by
  have diff_on_diff_exists_lem_8 : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  have hcs := Finset.sq_sum_div_le_sum_sq_div (coreArithmeticDef_100 (u i))
    (fun ℓ => dist (n i ℓ) (n' i ℓ) * Real.log ℓ)
    (g := fun ℓ : Nat.Primes => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    fun ℓ hℓ => mul_pos (supp_lt_lem_16 hℓ) (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))
  rw [log_supp_sum_le_lem, div_le_iff₀ diff_on_diff_exists_lem_8] at hcs
  refine hcs.trans (le_of_eq ?_)
  have hsum : ∑ ℓ ∈ coreArithmeticDef_100 (u i), (dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 /
      (((u i).factorization ℓ : ℝ) * Real.log ℓ) =
      ∑ ℓ ∈ coreArithmeticDef_100 (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2 := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hl : Real.log ℓ ≠ 0 := (Real.log_pos (by exact_mod_cast ℓ.2.one_lt)).ne'
    have core_arithmetic_eq_lem_15176 := (supp_lt_lem_16 hℓ).ne'
    field_simp
  unfold logSumDef_10
  rw [hsum]
  field_simp

private theorem core_arithmetic_not_of_prime_coprime_lem {a b : ℕ} (h : Nat.Coprime a b) {ℓ : Nat.Primes} (ha : ℓ ∈ coreArithmeticDef_100 a)
    (hb : ℓ ∈ coreArithmeticDef_100 b) : False :=
  ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes h (Nat.dvd_of_mem_primeFactors (log_prime_iff_lem.1 ha))
    (Nat.dvd_of_mem_primeFactors (log_prime_iff_lem.1 hb)))

theorem _root_.PlacedTensorLiouville.Heights.prime_coprime_sum_exists_lem {A : MatrixLinearNs110} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).convex_measure_eq_lem_7024 (n k ℓ) = 0) :
    ∃ (ν : MatrixLinearNs110.ConvexMeasureNs A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ coreArithmeticDef_100 (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ coreArithmeticDef_100 (v k), f ℓ (n k ℓ)) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : Nat.Primes → Fin m, ∀ ℓ k, ℓ ∈ coreArithmeticDef_100 (v k) → ℓ ∈ coreArithmeticDef_100 (v (c ℓ)) :=
    ⟨fun ℓ => if h : ∃ k, ℓ ∈ coreArithmeticDef_100 (v k) then h.choose else ⟨0, hm⟩, fun ℓ k hk => by
      have h : ∃ k, ℓ ∈ coreArithmeticDef_100 (v k) := ⟨k, hk⟩
      simpa only [h, ↓reduceDIte] using h.choose_spec⟩
  refine ⟨⟨Finset.univ.biUnion fun k => coreArithmeticDef_100 (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c,
    fun ℓ hℓ => ?_, fun _ => rfl, fun core_arithmetic_eq_lem_15176 f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have key : ∀ k, ∀ ℓ ∈ coreArithmeticDef_100 (v k), c ℓ = k := fun k ℓ hℓ => by
      by_contra coeff_ne_zero_of_val_lem
      exact core_arithmetic_not_of_prime_coprime_lem (core_arithmetic_eq_lem_15176 coeff_ne_zero_of_val_lem) (hc ℓ k hℓ) hℓ
    rw [Finset.sum_biUnion fun k _ k' _ hkk' =>
      Finset.disjoint_left.2 fun ℓ h h' => core_arithmetic_not_of_prime_coprime_lem (core_arithmetic_eq_lem_15176 hkk') h h']
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => by
      dsimp only
      rw [key k ℓ hℓ]

variable (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R)
include hu

theorem tendsto_log_eq_lem_6 :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((CoreArithmeticNs226.fin u).depth R)) :=
  (ConvexMeasureNs2052.ConvexMeasureNs88.tendsto_log_le_lem_10 hu.2.1).1

theorem core_arithmetic_exists_lem_538 : S.ConvexMeasureNs1742 u (fun _ _ => Chain2.o) ∧ (S.norm_iff_lem (.fin u)).ν 0 = S.IsConvexMeasureExistsPred2 u fun _ _ => Chain2.o := by
  refine ⟨⟨fun _ ℓ => Place.convex_measure_eq_zero_lem_570 _, 0, .of_forall fun i => by simp [logSumDef_10]⟩, ?_⟩
  have h := ((S.convex_measure_eq_lem_6150 hu).prop_fld_658 0 _ S.combinatorics_graph_eventually_lem_28).2
  simpa [Place.convex_measure_mem_lem_26] using h

theorem core_arithmetic_exists_lem_412 (Γ : ℕ → Subgroup SchemesCurvesNs400) (p : (S.norm_iff_lem (.fin u)).B)
    (hp : ∀ h : ProjectiveVarieties, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.ConvexMeasureNs1742 u n ∧ S.IsConvexMeasureExistsPred2 u n = p ∧ ∀ i, ∀ ℓ ∈ coreArithmeticDef_100 (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  obtain ⟨n₀, hn₀, rfl⟩ := (S.convex_measure_eq_lem_6150 hu).surj p
  have step : ∀ i, ∃ (q : ∀ ℓ, S.A.X ℓ) (g₀ : Γ i), (∀ ℓ, (S.A.pl ℓ).convex_measure_eq_lem_7024 (q ℓ) = 0) ∧
      (∀ ℓ ∈ coreArithmeticDef_100 (u i), ∀ h ∈ Γ i, h • q ℓ = q ℓ) ∧
      ∑ ℓ ∈ coreArithmeticDef_100 (u i), Real.log ℓ / (u i).factorization ℓ * dist (q ℓ) (n₀ i ℓ) ^ 2 ≤
        2 * ∑ ℓ ∈ coreArithmeticDef_100 (u i),
          Real.log ℓ / (u i).factorization ℓ * dist ((g₀ : SchemesCurvesNs400) • n₀ i ℓ) (n₀ i ℓ) ^ 2 := by
    intro i
    have : ∀ ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun ℓ =>
      ⟨fun g => isometry_smul (S.A.X ℓ) (g : SchemesCurvesNs400)⟩
    obtain ⟨q, g₀, hK, hfix, hle⟩ := CoreArithmeticNs176.sum_exists_lem_332 (G := Γ i) (coreArithmeticDef_100 (u i))
      (w := fun ℓ => Real.log ℓ / (u i).factorization ℓ) (fun ℓ hℓ => log_lt_of_prime_lem hℓ)
      (K := fun ℓ => {n | n ∈ (S.A.pl ℓ).B ∧ (S.A.pl ℓ).convex_measure_eq_lem_7024 n = 0}) (fun ℓ => Place.abs_eq_zero_lem_220 _)
      (fun _ => Chain2.o) (fun g ℓ => (S.A.witt_subspace_eq_lem_2598 ℓ g Chain2.o).2) (n₀ i)
      (fun g ℓ => ⟨by rw [S.A.prop_fld_412]; trivial, (S.A.witt_subspace_eq_lem_2598 ℓ g _).1.trans (hn₀.1 i ℓ)⟩)
    exact ⟨q, g₀, fun ℓ => (hK ℓ).2, fun ℓ hℓ h hh => hfix ⟨h, hh⟩ ℓ hℓ, hle⟩
  choose q g₀ hq hfix hle using step
  let h : ProjectiveVarieties := fun i => (g₀ i : SchemesCurvesNs400)
  obtain ⟨h_le_hyp_6706, matrix_linear_exists_lem_288⟩ := (S.convex_measure_eq_lem_6150 hu).matrix_linear_exists_lem_1284 h n₀ hn₀
  rw [hp h fun i => (g₀ i).2] at matrix_linear_exists_lem_288
  have matrix_linear_mem_of_ideal_lem_42 := (S.convex_measure_eq_lem_6150 hu).tensor_liouville_eq_lem_822 _ _ h_le_hyp_6706 hn₀
  rw [← matrix_linear_exists_lem_288, dist_self, sq, zero_mul] at matrix_linear_mem_of_ideal_lem_42
  have h_eq_hyp_3334 : Tendsto (S.logSumDef_10 u q n₀) (R.U : Filter ℕ) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using matrix_linear_mem_of_ideal_lem_42.const_mul 2) (fun i => S.log_le_lem_560 _ _ i) fun i => ?_
    unfold logSumDef_10
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (hle i) (S.log_le_lem_572 i)
  have hq' : S.ConvexMeasureNs1742 u q := by
    obtain ⟨C, hC⟩ := hn₀.2
    refine ⟨hq, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, h_eq_hyp_3334.eventually (ge_mem_nhds one_pos)] with i hi hi'
    exact (S.log_le_lem_950 q n₀ _ i).trans (by linarith)
  refine ⟨q, hq', ?_, hfix⟩
  have hd := (S.convex_measure_eq_lem_6150 hu).tensor_liouville_eq_lem_822 q n₀ hq' hn₀
  have h0 := tendsto_nhds_unique hd h_eq_hyp_3334
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)

theorem tendsto_log_sum_mem_lem {x : S.X} {y} {n : S.PolynomialRingsNs1702} (hy : S.CoreArithmeticNs42 y x.1) (hn : S.ConvexMeasureNs1742 u n) :
    Tendsto (fun i => (∑ ℓ ∈ coreArithmeticDef_100 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((CoreArithmeticNs226.fin u).depth R * (S.norm_iff_lem (.fin u)).convexMeasureDef_398 x (S.IsConvexMeasureExistsPred2 u n))) := by
  refine ((tendsto_log_eq_lem_6 hu).mul ((S.convex_measure_eq_lem_6150 hu).tendsto_eq_fld_4 x y n hy hn)).congr' ?_
  filter_upwards [hu.1, S.convex_measure_eventually_lem_100] with i hi hs
  have hL : Real.log (u i) ≠ 0 := (Real.log_pos (by exact_mod_cast hi)).ne'
  obtain ⟨hl, matrix_eq_zero_lem_168⟩ := mul_ne_zero_iff.1 hs.ne'
  field_simp

theorem log_sum_eventually_lem {n : S.PolynomialRingsNs1702} (hn : S.ConvexMeasureNs1742 u n) {a : ℝ}
    (ha : (CoreArithmeticNs226.fin u).depth R * dist (S.IsConvexMeasureExistsPred2 u n) ((S.norm_iff_lem (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ coreArithmeticDef_100 (u i), dist (n i ℓ) Chain2.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  obtain ⟨ho, hν⟩ := S.core_arithmetic_exists_lem_538 hu
  have hw := (S.convex_measure_eq_lem_6150 hu).tensor_liouville_eq_lem_822 n _ hn ho
  rw [← hν] at hw
  have hlim := (tendsto_log_eq_lem_6 hu).mul (hw.sqrt)
  rw [Real.sqrt_sq dist_nonneg] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds ha), hu.1, S.convex_measure_eventually_lem_100] with i hi h2 hs
  obtain ⟨hl, matrix_eq_zero_lem_168⟩ := mul_ne_zero_iff.1 hs.ne'
  have val_fld_4140 : 0 < (S.lam i : ℝ) :=
    (Nat.cast_nonneg _).lt_of_ne' (pow_ne_zero_iff two_ne_zero |>.1 hl)
  have hJ' : 0 < R.J i := by
    have := hs
    rw [mul_comm] at this
    exact pos_of_mul_pos_left this (sq_nonneg _)
  have hcs := S.log_sum_le_lem_136 n (fun _ _ => Chain2.o) h2 val_fld_4140
  have hX : 0 ≤ Real.log (u i) * S.lam i := mul_nonneg (Real.log_natCast_nonneg _) val_fld_4140.le
  have hle : ∑ ℓ ∈ coreArithmeticDef_100 (u i), dist (n i ℓ) Chain2.o * Real.log ℓ ≤
      Real.log (u i) * S.lam i * √(S.logSumDef_10 u n (fun _ _ => Chain2.o) i) := by
    rw [← Real.sqrt_sq hX, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  refine hle.trans ?_
  have : Real.log (u i) * S.lam i * √(S.logSumDef_10 u n (fun _ _ => Chain2.o) i) =
      Real.log (u i) / R.J i * √(S.logSumDef_10 u n (fun _ _ => Chain2.o) i) * (S.lam i * R.J i) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right hi.le (by positivity)

end ConvexMeasureNs30
end PlacedTensorLiouville.Heights
