module

public import Proofs.CoreArithmetic.HeightsTendstoEventually8
import Proofs.CoreArithmetic.PlacedTensorLiouvilleSumLe718

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R) {u : ℕ → ℕ}

theorem log_prime_iff_lem {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ coreArithmeticDef_100 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem log_lt_of_prime_lem {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ coreArithmeticDef_100 m) : 0 < Real.log ℓ / m.factorization ℓ := by
  obtain ⟨hp, hd, h0⟩ := Nat.mem_primeFactors.1 (log_prime_iff_lem.1 h)
  exact div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) (by exact_mod_cast hp.factorization_pos_of_dvd h0 hd)

theorem log_supp_sum_le_lem (m : ℕ) : ∑ ℓ ∈ coreArithmeticDef_100 m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp

theorem log_le_lem_560 (n n' : S.PolynomialRingsNs1702) (i : ℕ) : 0 ≤ S.logSumDef_10 u n n' i :=
  div_nonneg (Finset.sum_nonneg fun _ h => mul_nonneg (log_lt_of_prime_lem h).le (sq_nonneg _))
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))

theorem log_le_lem_950 (n n' n'' : S.PolynomialRingsNs1702) (i : ℕ) : S.logSumDef_10 u n n'' i ≤ 2 * S.logSumDef_10 u n n' i + 2 * S.logSumDef_10 u n' n'' i := by
  simp only [logSumDef_10, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ h => ?_)
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have det_eq_lem_342 := pow_le_pow_left₀ dist_nonneg (dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)) 2
  have sq := det_eq_lem_342.trans (add_sq_le (a := dist (n i ℓ) (n' i ℓ)) (b := dist (n' i ℓ) (n'' i ℓ)))
  linarith [mul_le_mul_of_nonneg_left sq (log_lt_of_prime_lem h).le]

theorem log_sum_le_lem_136 (n n' : S.PolynomialRingsNs1702) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ coreArithmeticDef_100 (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.logSumDef_10 u n n' i := by
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (coreArithmeticDef_100 (u i))
    (f := fun ℓ => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    (g := fun ℓ => Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2)
    (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (fun ℓ h => mul_nonneg (log_lt_of_prime_lem h).le (sq_nonneg _)) fun ℓ h => le_of_eq ?_).trans_eq ?_
  · have : ((u i).factorization ℓ : ℝ) ≠ 0 := fun e => by simpa [e] using log_lt_of_prime_lem h
    field_simp
  · rw [log_supp_sum_le_lem, logSumDef_10]
    field_simp

theorem _root_.PlacedTensorLiouville.Heights.prime_coprime_sum_exists_lem {A : MatrixLinearNs110} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).convex_measure_eq_lem_7024 (n k ℓ) = 0) :
    ∃ (ν : MatrixLinearNs110.ConvexMeasureNs A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ coreArithmeticDef_100 (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ coreArithmeticDef_100 (v k), f ℓ (n k ℓ)) := by
  classical
  have block : ∀ ℓ : Nat.Primes, ∃ k, ∀ k', ℓ ∈ coreArithmeticDef_100 (v k') → ℓ ∈ coreArithmeticDef_100 (v k) := fun ℓ => by
    by_cases h : ∃ k, ℓ ∈ coreArithmeticDef_100 (v k)
    exacts [h.imp fun _ hk _ _ => hk, ⟨⟨0, hm⟩, fun k hk => absurd ⟨k, hk⟩ h⟩]
  choose c hc using block
  refine ⟨⟨Finset.univ.biUnion fun k => coreArithmeticDef_100 (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c, fun ℓ hℓ => ?_,
    fun _ => rfl, fun core_arithmetic_eq_of_prime_lem_4 f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have lin_indep_submodule_disjoint_exists_lem : Pairwise fun k k' => Disjoint (coreArithmeticDef_100 (v k)) (coreArithmeticDef_100 (v k')) := fun k k' h =>
      Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
        Finset.disjoint_left.1 (core_arithmetic_eq_of_prime_lem_4 h).disjoint_primeFactors (log_prime_iff_lem.1 h₁) (log_prime_iff_lem.1 h₂)
    rw [Finset.sum_biUnion fun k _ k' _ h => lin_indep_submodule_disjoint_exists_lem h]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => ?_
    have e : c ℓ = k := by_contra fun h => Finset.disjoint_left.1 (lin_indep_submodule_disjoint_exists_lem h) (hc ℓ k hℓ) hℓ
    rw [← e]

variable (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R)
include hu

theorem tendsto_log_eq_lem_6 :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((CoreArithmeticNs226.fin u).depth R)) :=
  hu.2.1.tendsto_log_le_lem_10.1

theorem core_arithmetic_exists_lem_538 : S.ConvexMeasureNs1742 u (fun _ _ => Chain2.o) ∧ (S.norm_iff_lem (.fin u)).ν 0 = S.IsConvexMeasureExistsPred2 u fun _ _ => Chain2.o := by
  simpa only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, Place.convex_measure_mem_lem_26] using (S.convex_measure_eq_lem_6150 hu).prop_fld_658 0 _ combinatorics_graph_eventually_lem_28

theorem core_arithmetic_exists_lem_412 (Γ : ℕ → Subgroup SchemesCurvesNs400) (p : (S.norm_iff_lem (.fin u)).B)
    (hp : ∀ h : ProjectiveVarieties, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.ConvexMeasureNs1742 u n ∧ S.IsConvexMeasureExistsPred2 u n = p ∧ ∀ i, ∀ ℓ ∈ coreArithmeticDef_100 (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  have link := S.convex_measure_eq_lem_6150 hu
  obtain ⟨n, IsMvpolyPolyCardExistsPred10, rfl⟩ := link.surj p
  have : ∀ i ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun i ℓ => ⟨fun g => isometry_smul (S.A.X ℓ) g.1⟩
  have one := fun i => CoreArithmeticNs176.sum_exists_lem_332 (G := Γ i) (X := S.A.X) (coreArithmeticDef_100 (u i)) (fun _ => log_lt_of_prime_lem)
    (fun ℓ => (S.A.pl ℓ).abs_eq_zero_lem_220) (fun _ => Chain2.o) (fun g ℓ => (S.A.witt_subspace_eq_lem_2598 ℓ g.1 Chain2.o).2) (n i)
    fun g ℓ => ⟨S.A.prop_fld_412 ℓ ▸ Set.mem_univ _, (S.A.witt_subspace_eq_lem_2598 ℓ g.1 _).1.trans (IsMvpolyPolyCardExistsPred10.1 i ℓ)⟩
  choose n' h mem fix sum_ne_zero_of_abs_lem using one
  obtain ⟨det_abs_iff_lem, artin_galois_eq_lem_8148⟩ := link.matrix_linear_exists_lem_1284 (fun i => h i) n IsMvpolyPolyCardExistsPred10
  have IsSumEqZeroPred6 := link.tensor_liouville_eq_lem_822 _ _ det_abs_iff_lem IsMvpolyPolyCardExistsPred10
  rw [← artin_galois_eq_lem_8148, hp _ fun i => (h i).2, dist_self, zero_pow two_ne_zero] at IsSumEqZeroPred6
  have close : Tendsto (S.logSumDef_10 u n' n) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (S.log_le_lem_560 _ _) (fun i => ?_) (by simpa using IsSumEqZeroPred6.const_mul 2)
    rw [logSumDef_10, logSumDef_10, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (sum_ne_zero_of_abs_lem i) (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have norm_sum_le_of_compact_lem_2 : S.ConvexMeasureNs1742 u n' := by
    obtain ⟨C, hC⟩ := IsMvpolyPolyCardExistsPred10.2
    refine ⟨fun i ℓ => (mem i ℓ).2, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, close.eventually_le_const one_pos] with i h₁ h₂
    linarith [S.log_le_lem_950 (u := u) n' n (fun _ _ => Chain2.o) i]
  refine ⟨n', norm_sum_le_of_compact_lem_2, ?_, fun i ℓ hℓ g hg => fix i ⟨g, hg⟩ ℓ hℓ⟩
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique (link.tensor_liouville_eq_lem_822 _ _ norm_sum_le_of_compact_lem_2 IsMvpolyPolyCardExistsPred10) close))

theorem tendsto_log_sum_mem_lem {x : S.X} {y} {n : S.PolynomialRingsNs1702} (hy : S.CoreArithmeticNs42 y x.1) (hn : S.ConvexMeasureNs1742 u n) :
    Tendsto (fun i => (∑ ℓ ∈ coreArithmeticDef_100 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((CoreArithmeticNs226.fin u).depth R * (S.norm_iff_lem (.fin u)).convexMeasureDef_398 x (S.IsConvexMeasureExistsPred2 u n))) := by
  refine ((tendsto_log_eq_lem_6 hu).mul ((S.convex_measure_eq_lem_6150 hu).tendsto_eq_fld_4 x y n hy hn)).congr' ?_
  filter_upwards [hu.1] with i hi
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hi)
  field_simp

theorem log_sum_eventually_lem {n : S.PolynomialRingsNs1702} (hn : S.ConvexMeasureNs1742 u n) {a : ℝ}
    (ha : (CoreArithmeticNs226.fin u).depth R * dist (S.IsConvexMeasureExistsPred2 u n) ((S.norm_iff_lem (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ coreArithmeticDef_100 (u i), dist (n i ℓ) Chain2.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  have h0 : 0 ≤ (CoreArithmeticNs226.fin u).depth R * dist (S.IsConvexMeasureExistsPred2 u n) ((S.norm_iff_lem (.fin u)).ν 0) :=
    mul_nonneg hu.2.1.tendsto_log_le_lem_10.2 dist_nonneg
  have lim := ((tendsto_log_eq_lem_6 hu).pow 2).mul ((S.convex_measure_eq_lem_6150 hu).tensor_liouville_eq_lem_822 _ _ hn (S.core_arithmetic_exists_lem_538 hu).1)
  rw [← (S.core_arithmetic_exists_lem_538 hu).2, ← mul_pow] at lim
  filter_upwards [lim.eventually_le_const (pow_lt_pow_left₀ ha h0 two_ne_zero), hu.1, S.core_arithmetic_eventually_lem_84]
    with i hi h2 ⟨hl, matrix_eq_zero_lem_168, _⟩
  have a0 : 0 ≤ a := h0.trans ha.le
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _))
    (by positivity) two_ne_zero).1 ((S.log_sum_le_lem_136 (u := u) n (fun _ _ => Chain2.o) h2 (by positivity)).trans ?_)
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right hi (sq_nonneg (S.lam i * R.J i))).trans_eq (by ring))
  field_simp

end ConvexMeasureNs30
end PlacedTensorLiouville.Heights
