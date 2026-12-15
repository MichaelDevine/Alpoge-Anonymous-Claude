module

public import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart10
public import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open CoreArithmeticNs3666

variable {K : Type} [Field K] [Infinite K]

section Sums
variable {M : ConvexMeasureNs826.{0} K} {hM : M.mass_2 = 1} {L : ConvexMeasureNs832 M hM} {u : ℕ → FilteredRingGrading L.S} {R D : ℝ}

theorem convex_measure_le_lem_2760 {S : Type*} [CoreArithmeticExtendNs4 S] : ConvexMeasureExactNs (0 : FilteredRingGrading S) 0 :=
  ⟨by simp [FilteredRingGrading.convex_measure_ne_zero_lem_168], fun _ ha => by simp [FilteredRingGrading.convex_measure_ne_zero_lem_168, not_le.2 ha]⟩

theorem convex_measure_eq_zero_lem_604 (L : ConvexMeasureNs832 M hM) (s : K) : L.artin_galois_eventually_lem_124 s 0 = 0 := by
  simpa only [zero_smul'] using L.abs_eq_lem_912 s 0 0

theorem convex_measure_eq_zero_lem_650 (L : ConvexMeasureNs832 M hM) : L.integralDef_50 0 = 0 := by
  simpa only [zero_smul', ENNReal.coe_zero, zero_mul] using L.abs_ne_zero_lem_36 0 0

theorem convex_measure_ne_lem_12 (hR : 0 ≤ R)
    (hu : ∀ l, ConvexMeasureExactNs (u l) R ∧ L.integralDef_50 (u l) ≠ ∞ ∧ (L.integralDef_50 (u l)).toReal ≤ D) (k : ℕ) :
    ConvexMeasureExactNs (abs_eq_zero_lem_246 u k) (k * R) ∧ L.integralDef_50 (abs_eq_zero_lem_246 u k) ≠ ∞ ∧
      (L.integralDef_50 (abs_eq_zero_lem_246 u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [abs_eq_zero_lem_246, convex_measure_eq_zero_lem_650] using convex_measure_le_lem_2760
  | succ k ih =>
    obtain ⟨r, f, d⟩ := hu k
    have le : (k : ℝ) * R ≤ (k + 1 : ℕ) * R := by gcongr; simp
    have sum := convex_measure_ne_lem_132 (ih.1.mono le)
      (r.mono (show R ≤ (k + 1 : ℕ) * R by push_cast; nlinarith)) ih.2.1 f
    simp only [abs_eq_zero_lem_246]
    refine ⟨by simpa [add_mul] using ih.1.box r, sum.1, ?_⟩
    push_cast; linarith [sum.2, ih.2.2]

variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}

theorem convex_measure_le_lem_206 (hν : CoreArithmeticNs48 ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, ConvexMeasureExactNs (u l) R ∧ L.integralDef_50 (u l) ≠ ∞ ∧ (L.integralDef_50 (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    IsConvexMeasureLePred54 (fun i => dist (L.artin_galois_eventually_lem_124 (ν i) (abs_eq_zero_lem_246 u k)) (abs_eq_zero_lem_246 (fun l => L.artin_galois_eventually_lem_124 (ν i) (u l)) k)) ≤
      k * ε := by
  induction k with
  | zero => simp [abs_eq_zero_lem_246, convex_measure_eq_zero_lem_604, sqrt_le_lem_88]
  | succ k ih =>
    obtain ⟨r, f, d⟩ := hu k
    obtain ⟨r', f', d'⟩ := convex_measure_ne_lem_12 hR hu k
    have hN : (k + 1 : ℝ) ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans d
    have s : (L.integralDef_50 (abs_eq_zero_lem_246 u k)).toReal + (L.integralDef_50 (u k)).toReal ≤ N * D := by nlinarith
    have one := convex_measure_le_lem_3436 (R := N * R) hν (by positivity) (r'.mono (by nlinarith))
      (r.mono (by nlinarith)) f' f hε₀ <| by
        nlinarith [mul_le_mul_of_nonneg_left s (by positivity : (0 : ℝ) ≤ 4 * π * N * R)]
    refine (convex_measure_le_lem_4290 le_rfl (fun _ => dist_nonneg) fun i => ?_).trans
      ((add_le_add (ih (by omega)) (add_le_add le_rfl one)).trans (by push_cast; linarith))
    have := convex_measure_eq_lem_7224 (L.artin_galois_eventually_lem_124 (ν i) (abs_eq_zero_lem_246 u k)) (L.artin_galois_eventually_lem_124 (ν i) (u k))
      (abs_eq_zero_lem_246 (fun l => L.artin_galois_eventually_lem_124 (ν i) (u l)) k) (L.artin_galois_eventually_lem_124 (ν i) (u k))
    rw [dist_self, add_zero] at this
    simp only [abs_eq_zero_lem_246]
    linarith [dist_triangle (L.artin_galois_eventually_lem_124 (ν i) (abs_eq_zero_lem_246 u k ⊞₂ u k))
      (L.artin_galois_eventually_lem_124 (ν i) (abs_eq_zero_lem_246 u k) ⊞₂ L.artin_galois_eventually_lem_124 (ν i) (u k))
      (abs_eq_zero_lem_246 (fun l => L.artin_galois_eventually_lem_124 (ν i) (u l)) k ⊞₂ L.artin_galois_eventually_lem_124 (ν i) (u k))]

theorem convex_measure_ne_lem_122 (hν : CoreArithmeticNs48 ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, ConvexMeasureExactNs (u l) R ∧ L.integralDef_50 (u l) ≠ ∞ ∧ (L.integralDef_50 (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N)
    (hε₀ : 0 ≤ ε) (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) :
    L.integralDef_50 (convexMeasureDef_132 u N) ≠ ∞ ∧ (L.integralDef_50 (convexMeasureDef_132 u N)).toReal ≤ D ∧
    IsConvexMeasureLePred54 (fun i => dist (L.artin_galois_eventually_lem_124 (ν i) (convexMeasureDef_132 u N)) (convexMeasureDef_132 (fun l => L.artin_galois_eventually_lem_124 (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, f, d⟩ := convex_measure_ne_lem_12 hR hu N
  have core_arithmetic_eq_lem_13686 := convex_measure_le_lem_206 hν hπ hR hu hε₀ hε le_rfl
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [convexMeasureDef_132, ConvexMeasureNs832.abs_eq_lem_912, ConvexMeasureNs832.abs_ne_zero_lem_36, tensor_liouville_eq_lem_858, sqrt_le_lem_164 (NNReal.coe_nonneg _)]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top f, ?_, ?_⟩
  · rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ pos]
  · rwa [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]

end Sums

variable {W : ConvexMeasureNs210 K}

theorem convex_measure_eq_lem_5202 (L : ConvexMeasureNs832 W.M W.mass) (g : convexMeasureDef_312) : ∃ Ψ : FilteredRingGrading L.S → FilteredRingGrading L.S,
    (∀ ζ s, L.artin_galois_eventually_lem_124 s (Ψ ζ) = g • L.artin_galois_eventually_lem_124 s ζ) ∧ (∀ ζ, L.integralDef_50 (Ψ ζ) ≤ L.integralDef_50 ζ) ∧
    (∀ ζ R, ConvexMeasureExactNs ζ R → ConvexMeasureExactNs (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : FilteredRingGrading L.S),
      0 ≤ ϑ → L.ConvexMeasureNs24 ν ϑ z ζ → L.ConvexMeasureNs24 ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, ev, dg, range, min⟩ := L.convex_measure_prop_lem_1022 (W.act.hom g) (W.act.hom g⁻¹) (W.prop_fld_1460 g)
    (W.prop_fld_1460 g⁻¹) fun A => by rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, ev, dg, range, min⟩

variable [W.IsDense] {Γ Δ : Type} {E : towerBound → Γ} {Z : towerBound → Δ}

omit [Infinite K] in
theorem convex_measure_le_lem_2152 {MatrixLinearNs2518 : ℕ → towerBound → Γ} {g : ℕ → convexMeasureDef_312} (h : TendstoStruct2 Z MatrixLinearNs2518 g) (hi : Indep (MatrixLinearNs2518 0) Z)
    {x z : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 (MatrixLinearNs2518 0) x) (hz : ConvexMeasureConeNs2 Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (convexMeasureDef_132 (fun l => g l • (x ⊞₂ z)) N) z ^ 2 ≤ norm_integral_eq_of_measurable_lem (x ⊞₂ z) ^ 2 / N := by
  have fix : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z (MatrixLinearNs2518 0)) (x ⊞₂ z) := convex_measure_eq_lem_178 (hx.mono fun _ _ e => congrArg Prod.snd e)
      (hz.mono fun _ _ e => congrArg Prod.fst e)
  have sum_ne_zero_of_abs_lem := (tendsto_le_lem_42 h fix).1 N hN₀
  rwa [convex_measure_eq_lem_982 hi (fun _ _ e => e) hN hx hz, convex_measure_eq_lem_4636 hz] at sum_ne_zero_of_abs_lem

theorem IsPolynomialRingsLePred [Fintype Γ] (L : ConvexMeasureNs832 W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x wittSubspaceDef_1026 z : ι → W.M.F} {ξ : FilteredRingGrading L.S} (hν : CoreArithmeticNs48 ν π) (hπ : 0 ≤ π)
    (val_fld_2606 : 0 ≤ ϑ) (hR : 0 ≤ R) (hE : MatrixLinearNs1134 E) (hi : Indep E Z)
    (hx : ∀ i, ConvexMeasureConeNs14 (x i) ∧ ConvexMeasureConeNs2 E (x i) ∧ dist (wittSubspaceDef_1026 i) (x i) ≤ τ) (hz : ∀ i, ConvexMeasureConeNs2 Z (z i))
    (hA : ∀ i, norm_integral_eq_of_measurable_lem (wittSubspaceDef_1026 i ⊞₂ z i) ≤ A) (h : L.ConvexMeasureNs24 ν ϑ (fun i => wittSubspaceDef_1026 i ⊞₂ z i) ξ) (hξ : ConvexMeasureExactNs ξ R)
    {N : ℕ} (hN : 0 < N) (h_le_hyp_8596 : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.integralDef_50 ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.integralDef_50 ζ ≠ ∞ ∧
      L.InjTypeclass ν ϑ z ζ ≤ L.InjTypeclass ν ϑ (fun i => wittSubspaceDef_1026 i ⊞₂ z i) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨MatrixLinearNs2518, g, rfl, h_step_hyp_30830⟩ := convex_measure_exists_lem_2 hE hi
  choose Ψ ev dg range _ using fun l => convex_measure_eq_lem_5202 L (g l)
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  obtain ⟨fin, deg, fib⟩ := convex_measure_ne_lem_122 (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  simp only [ev, dist_comm (L.artin_galois_eventually_lem_124 _ _)] at fib
  refine ⟨_, fin, ?_⟩
  have abelian_heights_eq_lem_3072 : abelian_heights_eq_lem_3072 L ν z (convexMeasureDef_132 (fun l => Ψ l ξ) N) ≤
      abelian_heights_eq_lem_3072 L ν (fun i => wittSubspaceDef_1026 i ⊞₂ z i) ξ + (τ + κ + ε) := by
    refine (convex_measure_le_lem_4290 (by positivity) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add le_rfl (add_le_add le_rfl fib))
    obtain ⟨n, f, d⟩ := hx i
    have move : dist (x i ⊞₂ z i) (wittSubspaceDef_1026 i ⊞₂ z i) ≤ τ := by
      simpa [dist_comm] using (convex_measure_eq_lem_7224 (x i) (z i) (wittSubspaceDef_1026 i) (z i)).trans
          (by simpa [dist_comm] using d)
    have card_eq_lem_300 := convex_measure_le_lem_2152 h_step_hyp_30830 hi n f (hz i) hN
    have abs_le_lem_2132 : norm_integral_eq_of_measurable_lem (x i ⊞₂ z i) ≤ A + τ := by
      linarith [convex_measure_le_lem_3882 (x i ⊞₂ z i) (wittSubspaceDef_1026 i ⊞₂ z i), hA i]
    have first : dist (convexMeasureDef_132 (fun l => g l • (x i ⊞₂ z i)) N) (z i) ≤ κ := (abs_le_of_sq_le_sq'
      (card_eq_lem_300.trans <| (div_le_div_of_nonneg_right (pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) abs_le_lem_2132 2)
        (Nat.cast_nonneg N)).trans hκ) h_le_hyp_8596).2
    have second := convex_measure_le_lem_846 (fun l => g l • (x i ⊞₂ z i)) (fun l => g l • L.artin_galois_eventually_lem_124 (ν i) ξ) N
      (δ := τ + dist (wittSubspaceDef_1026 i ⊞₂ z i) (L.artin_galois_eventually_lem_124 (ν i) ξ)) (by positivity) fun l _ => by
        rw [_root_.dist_smul]; linarith [dist_triangle (x i ⊞₂ z i) (wittSubspaceDef_1026 i ⊞₂ z i) (L.artin_galois_eventually_lem_124 (ν i) ξ)]
    rw [dist_comm] at first
    linarith [dist_triangle4 (z i) (convexMeasureDef_132 (fun l => g l • (x i ⊞₂ z i)) N)
      (convexMeasureDef_132 (fun l => g l • L.artin_galois_eventually_lem_124 (ν i) ξ) N) (L.artin_galois_eventually_lem_124 (ν i) (convexMeasureDef_132 (fun l => Ψ l ξ) N))]
  have G := (convex_measure_le_lem_22 h val_fld_2606 hA).1
  rw [convex_measure_eq_lem_1218, convex_measure_eq_lem_1218]
  nlinarith [pow_le_pow_left₀ (sqrt_le_lem_132 _) abelian_heights_eq_lem_3072 2, mul_le_mul_of_nonneg_left deg val_fld_2606,
    mul_le_mul_of_nonneg_right G (by positivity : 0 ≤ τ + κ + ε)]
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
