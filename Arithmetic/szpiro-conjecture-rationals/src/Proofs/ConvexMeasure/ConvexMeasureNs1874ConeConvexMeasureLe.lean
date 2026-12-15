module

public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodZmod176

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1874
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

section Cone
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {x y z : X} {n : ℝ}
theorem convex_measure_le_lem_374 (hx : norm_integral_eq_of_measurable_lem x ^ 2 = n) (hxy : tensorLiouvilleDef_126 x y = 0) : n ≤ tensorLiouvilleDef_126 x (x ⊞₂ y) := by
  have := convex_measure_le_lem_3684 x x y
  rwa [convex_measure_eq_zero_lem_266, hx, hxy, add_zero] at this
theorem core_arithmetic_le_lem_3554 (hx : norm_integral_eq_of_measurable_lem x ^ 2 = n) (hy : norm_integral_eq_of_measurable_lem y ^ 2 = n) (hxy : tensorLiouvilleDef_126 x y = 0) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 = 2 * n := by rw [convex_measure_le_lem_3988, hx, hy, hxy]; ring
theorem convex_measure_eq_lem_2052 (hx : norm_integral_eq_of_measurable_lem x ^ 2 = n) (hy : norm_integral_eq_of_measurable_lem y ^ 2 = n) (hz : norm_integral_eq_of_measurable_lem z ^ 2 = n) (hxy : tensorLiouvilleDef_126 x y = 0)
    (hxz : tensorLiouvilleDef_126 x z = 0) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) = norm_integral_eq_of_measurable_lem (x ⊞₂ z) :=
  (sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 (by rw [core_arithmetic_le_lem_3554 hx hy hxy, core_arithmetic_le_lem_3554 hx hz hxz])
theorem convex_measure_le_lem_2504 (hx : norm_integral_eq_of_measurable_lem x ^ 2 = n) (hy : norm_integral_eq_of_measurable_lem y ^ 2 = n) (hz : norm_integral_eq_of_measurable_lem z ^ 2 = n) (hxy : tensorLiouvilleDef_126 x y = 0)
    (hxz : tensorLiouvilleDef_126 x z = 0) : tensorLiouvilleDef_126 (x ⊞₂ y) z ≤ n := by
  have h₁ := convex_measure_le_lem_3684 (x ⊞₂ y) x z
  have h₂ := (le_abs_self _).trans (abs_le_lem_606 (x ⊞₂ y) (x ⊞₂ z))
  rw [← convex_measure_eq_lem_2052 hx hy hz hxy hxz, ← pow_two, core_arithmetic_le_lem_3554 hx hy hxy] at h₂
  have h₃ := convex_measure_le_lem_374 hx hxy
  rw [convex_measure_eq_lem_500] at h₃
  linarith
theorem convex_measure_eq_lem_4862 (hx : norm_integral_eq_of_measurable_lem x ^ 2 = n) (hy : norm_integral_eq_of_measurable_lem y ^ 2 = n) (hz : norm_integral_eq_of_measurable_lem z ^ 2 = n) (hxy : tensorLiouvilleDef_126 x y = 0)
    (hxz : tensorLiouvilleDef_126 x z = 0) (h : n ≤ tensorLiouvilleDef_126 (x ⊞₂ y) z) : x ⊞₂ y = x ⊞₂ z := by
  refine convex_measure_eq_lem_7478 (convex_measure_eq_lem_2052 hx hy hz hxy hxz).le ?_
  have h₃ := convex_measure_le_lem_374 hx hxy
  rw [convex_measure_eq_lem_500] at h₃
  rw [core_arithmetic_le_lem_3554 hx hz hxz]
  linarith
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K}
theorem card_zmod_eq_lem_24 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])

theorem log_eventually_lem_42 (z : OnePoint (ZMod p) → M.F) : ∃ h : CurveReduction p M, h.ConvexMeasureNs310 ∧ norm_integral_eq_of_measurable_lem h = zmodDef_400 z ∧
    zmodDef_400 z ^ 2 = ∑ s, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (z s) h - h.matrix_linear_le_lem_12 := by
  classical
  have H := convex_measure_eq_lem_3984 p (Finset.univ.map (linear_recurrence_le_lem (K := K) p)) fun v => z (Function.invFun (linear_recurrence_le_lem p) v)
  refine ⟨_, H.fin, convex_measure_ne_lem_92 p _ _ OnePoint.infty, ?_⟩
  rw [zmodDef_400, zmodZmodDef_176, ← convex_measure_ne_lem_92, ← H.eq, ConvexMeasureNs1422.PolynomialRingsLemmasNs, Finset.sum_map]
  simp only [Function.leftInverse_invFun (linear_recurrence_le_lem (K := K) p).injective _]

theorem sum_le_of_zmod_lem_56 [DecidableEq (OnePoint (ZMod p))] (z : OnePoint (ZMod p) → M.F) {a b : OnePoint (ZMod p)}
    (hab : a ≠ b) {c : ℝ≥0} (hc : (c : ℝ) = p - 1) : ∑ s ∈ (Finset.univ.erase a).erase b,
      (zmodDef_400 z ^ 2 - zmodDef_400 z * norm_integral_eq_of_measurable_lem ((z a ⊞₂ z b) ⊞₂ c • z s)) ≤ 0 := by
  obtain ⟨h, hfin, hn, IsPolyCoeffNatDegLePred6⟩ := log_eventually_lem_42 z
  set T := (Finset.univ.erase a).erase b with hT
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  have hcard : (T.card : ℝ) = c := by
    have : T.card + 1 + 1 = p + 1 := by
      rw [hT, Finset.card_erase_add_one hb, Finset.card_erase_add_one (Finset.mem_univ a), Finset.card_univ,
        card_zmod_eq_lem_24]
    have : (T.card : ℝ) + 1 + 1 = p + 1 := by exact_mod_cast this
    linarith
  have two := convex_measure_le_lem_668 p ((linear_recurrence_le_lem (K := K) p).injective.ne hab) (z a) (z b) hfin
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb, ← hT] at IsPolyCoeffNatDegLePred6
  have node : ∀ s, tensorLiouvilleDef_126 h (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (z a ⊞₂ z b)) + c * ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (z s) h ≤
      zmodDef_400 z * norm_integral_eq_of_measurable_lem ((z a ⊞₂ z b) ⊞₂ c • z s) := fun s => by
    have h₁ := ConvexMeasureNs1422.convex_measure_le_lem_186 h (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (z a ⊞₂ z b)) (linear_recurrence_le_lem p s)
    have h₂ := mul_le_mul_of_nonneg_left (ConvexMeasureNs1422.convex_measure_le_lem_3826 h (linear_recurrence_le_lem p s) (z s)) c.coe_nonneg
    have h₃ := convex_measure_le_lem_3684 (h.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s)) (z a ⊞₂ z b) (c • z s)
    have h₄ := (le_abs_self _).trans (abs_le_lem_606 (h.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s)) ((z a ⊞₂ z b) ⊞₂ c • z s))
    rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472] at h₁
    rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500 _ (z s)] at h₃
    rw [ConvexMeasureNs1422.convex_measure_eq_lem_4080, hn] at h₄
    linarith
  have sum := Finset.sum_le_sum fun s (_ : s ∈ T) => node s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard] at sum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have := mul_le_mul_of_nonneg_left two c.coe_nonneg
  rw [IsPolyCoeffNatDegLePred6]
  linarith

theorem convex_measure_eq_of_zmod_lem_470 (z : OnePoint (ZMod p) → M.F) {n : ℝ} (hn : ∀ s, norm_integral_eq_of_measurable_lem (z s) ^ 2 = n)
    (h0 : ∀ s s', s ≠ s' → tensorLiouvilleDef_126 (z s) (z s') = 0) (hS : (p ^ 2 + 1) * n ≤ zmodDef_400 z ^ 2) {a b s : OnePoint (ZMod p)}
    (hab : a ≠ b) (convex_measure_prop_lem_1812 : a ≠ s) (hbs : b ≠ s) : z a ⊞₂ z b = z a ⊞₂ z s := by
  classical
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = p - 1 := ⟨⟨p - 1, by linarith⟩, rfl⟩
  have hS0 : 0 ≤ zmodDef_400 z := convex_measure_eq_zero_lem_728 _
  have sq : ∀ t, norm_integral_eq_of_measurable_lem ((z a ⊞₂ z b) ⊞₂ c • z t) ^ 2 = (2 + (p - 1) ^ 2) * n + 2 * (p - 1) * tensorLiouvilleDef_126 (z a ⊞₂ z b) (z t) :=
    fun t => by
      rw [convex_measure_le_lem_3988, core_arithmetic_le_lem_3554 (hn a) (hn b) (h0 a b hab), convex_measure_eq_lem_6884, mul_pow, hn, convex_measure_eq_lem_5064, hc]
      ring
  have le : ∀ t ∈ (Finset.univ.erase a).erase b, 0 ≤ zmodDef_400 z ^ 2 - zmodDef_400 z * norm_integral_eq_of_measurable_lem ((z a ⊞₂ z b) ⊞₂ c • z t) := by
    intro t ht
    have hat : a ≠ t := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)).symm
    have h₁ := convex_measure_le_lem_2504 (hn a) (hn b) (hn t) (h0 a b hab) (h0 a t hat)
    have h₂ : norm_integral_eq_of_measurable_lem ((z a ⊞₂ z b) ⊞₂ c • z t) ≤ zmodDef_400 z := by
      refine (sq_le_sq₀ (convex_measure_eq_zero_lem_728 _) hS0).1 ?_
      rw [sq t]
      nlinarith
    nlinarith
  have hs : s ∈ (Finset.univ.erase a).erase b := by simp [convex_measure_prop_lem_1812.symm, hbs.symm]
  have h₁ := (Finset.single_le_sum le hs).trans (sum_le_of_zmod_lem_56 z hab hc)
  have h₂ : zmodDef_400 z ^ 2 ≤ norm_integral_eq_of_measurable_lem ((z a ⊞₂ z b) ⊞₂ c • z s) ^ 2 := by
    nlinarith [sq_nonneg (zmodDef_400 z - norm_integral_eq_of_measurable_lem ((z a ⊞₂ z b) ⊞₂ c • z s))]
  refine convex_measure_eq_lem_4862 (hn a) (hn b) (hn s) (h0 a b hab) (h0 a s convex_measure_prop_lem_1812) ?_
  rw [sq s] at h₂
  nlinarith

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1874
