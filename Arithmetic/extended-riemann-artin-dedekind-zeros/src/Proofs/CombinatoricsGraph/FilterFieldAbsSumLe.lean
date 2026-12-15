module
public import Proofs.ConvexMeasure.MatrixLinearNs370RealTendstoZmodEventuallyPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs570CoreArithmeticEqPart2

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570

namespace CombinatoricsGraphFieldNs

theorem abs_sum_le_lem_130 (a b : ℤ) : min a (2 * b - a) ≤ b := by
  rcases le_total a b with h | h
  · exact min_le_of_left_le h
  · exact min_le_of_right_le (by linarith)

section Field

variable {k : Type} [Field k]

theorem sum_le_lem_130 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    convexMeasureDef_200 a N f g ≤ ∑ v ∈ N, (a v : ℤ) - 2 * (natDegDef_16 f g : ℤ) := by
  have h : ∑ v ∈ N, convex_measure_eq_lem_1400 (a v) v v f g ≤ ∑ v ∈ N, (a v : ℤ) :=
    Finset.sum_le_sum fun v _ => coprime_card_eq_zero_lem (a v) v v f g
  show ∑ v ∈ N, convex_measure_eq_lem_1400 (a v) (id v) (id v) f g - 2 * (natDegDef_16 f g : ℤ) ≤ _
  exact sub_le_sub_right h _

theorem combinatorics_graph_prop_lem_1236 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) :
    ∃ f g : k[X], IsCoprimeLePred18 a N f g := by
  classical
  obtain ⟨m, ⟨f, g, hfg, rfl⟩, hm⟩ :=
    Int.exists_greatest_of_bdd (P := fun z => ∃ f g : k[X], IsCoprime f g ∧ convexMeasureDef_200 a N f g = z)
      ⟨∑ v ∈ N, (a v : ℤ), by
        rintro z ⟨f, g, -, rfl⟩
        have h1 := sum_le_lem_130 a N f g
        have h2 : (0 : ℤ) ≤ (natDegDef_16 f g : ℤ) := by positivity
        linarith⟩
      ⟨_, 1, 0, isCoprime_one_left, rfl⟩
  exact ⟨f, g, hfg, fun f' g' h' => hm _ ⟨f', g', h', rfl⟩⟩

theorem sum_exists_of_coprime_lem (a : OnePoint k → ℕ) {N : Finset (OnePoint k)} (hN : N.Nonempty)
    {f g : k[X]} (h : IsCoprime f g) (hD : natDegDef_16 f g = 0) :
    ∃ v ∈ N, convexMeasureDef_200 a N f g ≤ 2 * (a v : ℤ) - ∑ u ∈ N, (a u : ℤ) := by
  classical
  have coeff_ne_zero_of_val_lem : ∀ u, convexMeasureDef_430 u f g ≠ 0 → convex_measure_eq_lem_1400 (a u) u u f g ≤ -(a u : ℤ) := by
    intro u hu
    rw [combinatorics_graph_eq_lem_4130 _ _ _ hu]
    have h1 := combinatorics_graph_ne_zero_of_nat_deg_lem hu (poly_coprime_nat_deg_le_lem u f g) u
    have h2 : (valPrimeSpectrumDef_6 u (natDegDef_16 f g) (convexMeasureDef_430 u f g) : ℤ) ≤ 0 := by
      have : valPrimeSpectrumDef_6 u (natDegDef_16 f g) (convexMeasureDef_430 u f g) = 0 := by omega
      rw [this]; rfl
    exact min_le_of_right_le (by linarith)
  have val_fld_2332 : convexMeasureDef_200 a N f g = ∑ u ∈ N, convex_measure_eq_lem_1400 (a u) u u f g := by
    show ∑ u ∈ N, convex_measure_eq_lem_1400 (a u) (id u) (id u) f g - 2 * (natDegDef_16 f g : ℤ) = _
    rw [hD]; simp
  by_cases hz : ∃ v ∈ N, convexMeasureDef_430 v f g = 0
  · obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246⟩ := hz
    refine ⟨v, core_arithmetic_eq_lem_15176, ?_⟩
    rw [val_fld_2332]
    have hs : ∑ u ∈ N, convex_measure_eq_lem_1400 (a u) u u f g ≤
        ∑ u ∈ N, ((if u = v then 2 * (a u : ℤ) else 0) - (a u : ℤ)) := by
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs with huv
      · have := coprime_card_eq_zero_lem (a u) u u f g
        linarith
      · have := coeff_ne_zero_of_val_lem u fun h0 => huv (combinatorics_graph_eq_of_coprime_lem_12 h h0 abs_sum_le_lem_246)
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos core_arithmetic_eq_lem_15176] at hs
    exact hs
  · push_neg at hz
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hN
    refine ⟨v, core_arithmetic_eq_lem_15176, ?_⟩
    rw [val_fld_2332]
    have hs : ∑ u ∈ N, convex_measure_eq_lem_1400 (a u) u u f g ≤ ∑ u ∈ N, -(a u : ℤ) :=
      Finset.sum_le_sum fun u hu => coeff_ne_zero_of_val_lem u (hz u hu)
    rw [Finset.sum_neg_distrib] at hs
    have : (0 : ℤ) ≤ a v := Int.natCast_nonneg _
    linarith

end Field

variable {p : ℕ} [Fact p.Prime]

theorem sum_le_of_coprime_card_lem (a : OnePoint (ZMod p) → ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3)
    {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : natDegDef_16 f g ≠ 0) :
    ∃ i : ℕ, convexMeasureDef_200 a N f g ≤ (p : ℤ) ^ i ∧ convexMeasureDef_200 a N f g ≤ ∑ v ∈ N, (a v : ℤ) - 2 * (p : ℤ) ^ i := by
  classical
  have hl : ∀ v, convexMeasureDef_430 v f g ≠ 0 := fun v h0 => hD (combinatorics_graph_eq_zero_of_coprime_lem h h0)
  have val_fld_2332 : convexMeasureDef_200 a N f g = ∑ v ∈ N, min (a v : ℤ) (2 * (valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) : ℤ) - a v) -
      2 * (natDegDef_16 f g : ℤ) := by
    show ∑ v ∈ N, convex_measure_eq_lem_1400 (a v) (id v) (id v) f g - 2 * (natDegDef_16 f g : ℤ) = _
    congr 1
    exact Finset.sum_congr rfl fun v _ => combinatorics_graph_eq_lem_4130 _ _ _ (hl v)
  rw [val_fld_2332]
  obtain ⟨i, f₀, g₀, rfl, rfl, hc, hW⟩ := poly_eq_zero_of_mvpoly_lem_4 h hD
  have h_eq_hyp_3386 : natDegDef_16 f₀ g₀ ≠ 0 := by
    intro h0; apply hD; rw [coprime_nat_deg_eq_zero_lem, h0, mul_zero]
  refine ⟨i, ?_⟩
  simp_rw [combinatorics_graph_eq_of_coprime_zmod_lem hc h_eq_hyp_3386 i, coprime_nat_deg_eq_zero_lem]
  have h_step_hyp_3308 := card_sum_le_lem_130 hW N
  rw [h3] at h_step_hyp_3308
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  simp only [Finset.sum_insert (show x ∉ ({y, z} : Finset _) by simp [hxy, hxz]),
    Finset.sum_insert (show y ∉ ({z} : Finset _) by simp [hyz]), Finset.sum_singleton] at h_step_hyp_3308 ⊢
  push_cast
  have polynomial_rings_eq_lem_1442 : (0 : ℤ) ≤ (p : ℤ) ^ i := by positivity
  generalize valPrimeSpectrumDef_6 x (natDegDef_16 f₀ g₀) (convexMeasureDef_430 x f₀ g₀) = o₁ at h_step_hyp_3308 ⊢
  generalize valPrimeSpectrumDef_6 y (natDegDef_16 f₀ g₀) (convexMeasureDef_430 y f₀ g₀) = o₂ at h_step_hyp_3308 ⊢
  generalize valPrimeSpectrumDef_6 z (natDegDef_16 f₀ g₀) (convexMeasureDef_430 z f₀ g₀) = artinGaloisDef_346 at h_step_hyp_3308 ⊢
  generalize natDegDef_16 f₀ g₀ = D at h_step_hyp_3308 h_eq_hyp_3386 ⊢
  generalize (p : ℤ) ^ i = q at polynomial_rings_eq_lem_1442 ⊢
  have hs : (o₁ : ℤ) + o₂ + artinGaloisDef_346 ≤ 2 * D + 1 := by omega
  have hD1 : (1 : ℤ) ≤ D := by omega
  have hqs := mul_le_mul_of_nonneg_left hs polynomial_rings_eq_lem_1442
  have h_le_hyp_12776 := mul_le_mul_of_nonneg_left hD1 polynomial_rings_eq_lem_1442
  have m₁ := abs_sum_le_lem_130 (a x : ℤ) (q * o₁)
  have m₂ := abs_sum_le_lem_130 (a y : ℤ) (q * o₂)
  have m₃ := abs_sum_le_lem_130 (a z : ℤ) (q * artinGaloisDef_346)
  have n₁ := min_le_left (a x : ℤ) (2 * (q * o₁) - a x)
  have n₂ := min_le_left (a y : ℤ) (2 * (q * o₂) - a y)
  have n₃ := min_le_left (a z : ℤ) (2 * (q * artinGaloisDef_346) - a z)
  constructor <;> nlinarith

theorem combinatorics_graph_le_of_coprime_card_lem_6 {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) {ω : OnePoint (ZMod p) → ℝ≥0}
    (hsum : ∑ v ∈ N, ω v ≤ 1) (h_eq_hyp_6180 : ∀ v ∈ N, 2 * ω v ≤ ∑ u ∈ N, ω u) (e : ℕ) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) : (convexMeasureDef_200 (wt p ω e) N f g : ℝ) ≤ 1 / p * (p : ℝ) ^ e + 6 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp0 e
  have polynomial_rings_eq_lem_496 : 0 ≤ 1 / (p : ℝ) * (p : ℝ) ^ e := by positivity
  have h_sum_mem_hyp_98 : ∑ v ∈ N, (ω v : ℝ) ≤ 1 := by exact_mod_cast hsum
  have mvpoly_poly_ideal_exists_lem_42 : ∑ v ∈ N, (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => core_arithmetic_le_lem_6248 p (ω v) e
  have hlo : (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) + 6 := by
    have hs : ∑ v ∈ N, (p : ℝ) ^ e * (ω v : ℝ) ≤ ∑ v ∈ N, ((wt p ω e v : ℝ) + 2) :=
      Finset.sum_le_sum fun v _ => (core_arithmetic_lt_lem_662 p (ω v) e).le
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hN] at hs
    norm_num at hs
    linarith
  by_cases hD : natDegDef_16 f g = 0
  · obtain ⟨v, core_arithmetic_eq_lem_15176, hle⟩ :=
      sum_exists_of_coprime_lem (wt p ω e) (Finset.card_pos.mp (by rw [hN]; norm_num)) h hD
    have h_le_hyp_16 : (convexMeasureDef_200 (wt p ω e) N f g : ℝ) ≤ 2 * (wt p ω e v : ℝ) - ∑ u ∈ N, (wt p ω e u : ℝ) := by
      exact_mod_cast hle
    have hv1 : (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ω v := core_arithmetic_le_lem_6248 p (ω v) e
    have ht : 2 * (ω v : ℝ) ≤ ∑ u ∈ N, (ω u : ℝ) := by exact_mod_cast h_eq_hyp_6180 v core_arithmetic_eq_lem_15176
    have ht' := mul_le_mul_of_nonneg_left ht hpe.le
    linarith
  · obtain ⟨i, h1, h2⟩ := sum_le_of_coprime_card_lem (wt p ω e) hN h hD
    have h_le_hyp_15392 : (convexMeasureDef_200 (wt p ω e) N f g : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast h1
    have h_le_hyp_2010 : (convexMeasureDef_200 (wt p ω e) N f g : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) - 2 * (p : ℝ) ^ i := by
      exact_mod_cast h2
    rcases lt_or_ge i e with hi | hi
    · have hpi : (p : ℝ) ^ i * p ≤ (p : ℝ) ^ e := by
        rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
      have h3 : (p : ℝ) ^ i ≤ 1 / p * (p : ℝ) ^ e := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp0]; linarith
      linarith
    · have hpi : (p : ℝ) ^ e ≤ (p : ℝ) ^ i := pow_le_pow_right₀ hp1 hi
      have h3 := mul_le_mul_of_nonneg_left h_sum_mem_hyp_98 hpe.le
      linarith

end CombinatoricsGraphFieldNs

open CombinatoricsGraphFieldNs

variable {p : ℕ} [Fact p.Prime]

theorem combinatorics_graph_le_of_card_sum_lem (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    {ω : OnePoint (ZMod p) → ℝ≥0} (hsum : ∑ v ∈ N, ω v ≤ 1) (h_eq_hyp_6180 : ∀ v ∈ N, 2 * ω v ≤ ∑ u ∈ N, ω u) :
    (zmodZmodDef_106 N ω : ℝ) ≤ 1 / p := by
  have h_step_hyp_7160 : ∀ e, ∃ f g : (ZMod p)[X], IsCoprimeLePred18 (wt p ω e) N f g := fun e => combinatorics_graph_prop_lem_1236 _ N
  choose f g hfg using h_step_hyp_7160
  have hlim := (tendsto_eventually_of_zmod_lem N ω f g hfg).1
  have hR : Tendsto (fun e : ℕ => 1 / (p : ℝ) + 6 / (p : ℝ) ^ e) atTop (𝓝 (1 / (p : ℝ))) := by
    have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => 1 / (p : ℝ)) atTop (𝓝 (1 / (p : ℝ)))).add
      (tendsto_prime_eq_lem_8 (p := p) 6)
    rwa [add_zero] at this
  refine le_of_tendsto_of_tendsto' hlim hR fun e => ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp0 e
  have hb := combinatorics_graph_le_of_coprime_card_lem_6 hN hsum h_eq_hyp_6180 e (hfg e).1
  rw [div_le_iff₀ hpe, add_mul, div_mul_cancel₀ (6 : ℝ) hpe.ne']
  linarith

end ArtinDedekindLSeries.Filter
