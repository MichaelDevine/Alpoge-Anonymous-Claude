module

public import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLe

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
  ⟨FilteredRingGrading.convex_measure_lt_lem_302 neg_zero.le, fun _ ha => FilteredRingGrading.convex_measure_le_lem_886 ha⟩

theorem convex_measure_eq_zero_lem_604 (L : ConvexMeasureNs832 M hM) (s : K) : L.artin_galois_eventually_lem_124 s 0 = 0 := by simpa using L.abs_eq_lem_912 s 0 0

theorem convex_measure_eq_zero_lem_650 (L : ConvexMeasureNs832 M hM) : L.integralDef_50 0 = 0 := by simpa using L.abs_ne_zero_lem_36 0 0

theorem convex_measure_ne_lem_12 (hR : 0 ≤ R) (hu : ∀ l, ConvexMeasureExactNs (u l) R ∧ L.integralDef_50 (u l) ≠ ∞ ∧ (L.integralDef_50 (u l)).toReal ≤ D) (k : ℕ) :
    ConvexMeasureExactNs (abs_eq_zero_lem_246 u k) (k * R) ∧ L.integralDef_50 (abs_eq_zero_lem_246 u k) ≠ ∞ ∧ (L.integralDef_50 (abs_eq_zero_lem_246 u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [abs_eq_zero_lem_246, convex_measure_eq_zero_lem_650] using convex_measure_le_lem_2760
  | succ k ih =>
    have h_le_hyp_14672 : 0 ≤ k * R := by positivity
    have dg := convex_measure_ne_lem_132 (R := k * R + R) (ih.1.mono (by linarith)) ((hu k).1.mono (by linarith)) ih.2.1
      (hu k).2.1
    rw [abs_eq_zero_lem_246, Nat.cast_succ, add_one_mul, add_one_mul]
    exact ⟨ih.1.box (hu k).1, dg.1, dg.2.trans (add_le_add ih.2.2 (hu k).2.2)⟩

variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}

theorem convex_measure_le_lem_206 (hν : CoreArithmeticNs48 ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, ConvexMeasureExactNs (u l) R ∧ L.integralDef_50 (u l) ≠ ∞ ∧ (L.integralDef_50 (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    IsConvexMeasureLePred54 (fun i => dist (L.artin_galois_eventually_lem_124 (ν i) (abs_eq_zero_lem_246 u k)) (abs_eq_zero_lem_246 (fun l => L.artin_galois_eventually_lem_124 (ν i) (u l)) k)) ≤ k * ε := by
  induction k with
  | zero => simp [abs_eq_zero_lem_246, convex_measure_eq_zero_lem_604, IsConvexMeasureLePred54]
  | succ k ih =>
    have h_le_hyp_13218 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (hu 0).2.2
    obtain ⟨range, fin, dg⟩ := convex_measure_ne_lem_12 hR hu k
    have step := convex_measure_le_lem_3436 (R := N * R) (ε := ε) hν (by positivity) (range.mono (by gcongr; linarith))
      ((hu k).1.mono (le_mul_of_one_le_left hR (by linarith [k.cast_nonneg (α := ℝ)]))) fin (hu k).2.1 hε₀ <| by
        have : (L.integralDef_50 (abs_eq_zero_lem_246 u k)).toReal + (L.integralDef_50 (u k)).toReal ≤ N * D := by nlinarith [(hu k).2.2]
        calc _ ≤ 2 * (π * (2 * (N * R) * (N * D))) := by gcongr
          _ = 4 * π * N ^ 2 * R * D := by ring
          _ ≤ ε ^ 2 := hε
    refine ((sqrt_le_lem_158 (fun _ => dist_nonneg) fun i => ?_).trans (convex_measure_le_lem_1278 _ _)).trans
      ((add_le_add step (ih (by omega))).trans_eq (by push_cast; ring))
    refine (dist_triangle _ (L.artin_galois_eventually_lem_124 (ν i) (abs_eq_zero_lem_246 u k) ⊞₂ L.artin_galois_eventually_lem_124 (ν i) (u k)) _).trans (add_le_add le_rfl ?_)
    simpa [abs_eq_zero_lem_246] using convex_measure_eq_lem_7224 (L.artin_galois_eventually_lem_124 (ν i) (abs_eq_zero_lem_246 u k)) (L.artin_galois_eventually_lem_124 (ν i) (u k))
      (abs_eq_zero_lem_246 (fun l => L.artin_galois_eventually_lem_124 (ν i) (u l)) k) (L.artin_galois_eventually_lem_124 (ν i) (u k))

theorem convex_measure_ne_lem_122 (hν : CoreArithmeticNs48 ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, ConvexMeasureExactNs (u l) R ∧ L.integralDef_50 (u l) ≠ ∞ ∧ (L.integralDef_50 (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) : L.integralDef_50 (convexMeasureDef_132 u N) ≠ ∞ ∧ (L.integralDef_50 (convexMeasureDef_132 u N)).toReal ≤ D ∧
    IsConvexMeasureLePred54 (fun i => dist (L.artin_galois_eventually_lem_124 (ν i) (convexMeasureDef_132 u N)) (convexMeasureDef_132 (fun l => L.artin_galois_eventually_lem_124 (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, fin, dg⟩ := convex_measure_ne_lem_12 hR hu N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [convexMeasureDef_132, L.abs_ne_zero_lem_36, L.abs_eq_lem_912, CoreArithmeticNs3666.convex_measure_eq_zero_lem, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
    NNReal.coe_natCast]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top fin, (inv_mul_le_iff₀ hN').2 dg, ?_⟩
  rw [sqrt_le_lem_164 (by positivity), inv_mul_le_iff₀ hN']
  exact convex_measure_le_lem_206 hν hπ hR hu hε₀ hε le_rfl
end Sums

variable {W : ConvexMeasureNs210 K}

theorem convex_measure_eq_lem_5202 (L : ConvexMeasureNs832 W.M W.mass) (g : convexMeasureDef_312) : ∃ Ψ : FilteredRingGrading L.S → FilteredRingGrading L.S,
    (∀ ζ s, L.artin_galois_eventually_lem_124 s (Ψ ζ) = g • L.artin_galois_eventually_lem_124 s ζ) ∧ (∀ ζ, L.integralDef_50 (Ψ ζ) ≤ L.integralDef_50 ζ) ∧ (∀ ζ R, ConvexMeasureExactNs ζ R → ConvexMeasureExactNs (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : FilteredRingGrading L.S), 0 ≤ ϑ →
      L.ConvexMeasureNs24 ν ϑ z ζ → L.ConvexMeasureNs24 ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, h⟩ := L.convex_measure_prop_lem_1022 (W.act.hom g) (W.act.hom g⁻¹) (W.prop_fld_1460 g) (W.prop_fld_1460 g⁻¹) fun A => by
    rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, h⟩

variable [W.IsDense] {Γ Δ : Type} {E : towerBound → Γ} {Z : towerBound → Δ}

omit [Infinite K] in
theorem convex_measure_le_lem_2152 {MatrixLinearNs2518 : ℕ → towerBound → Γ} {g : ℕ → convexMeasureDef_312} (h : TendstoStruct2 Z MatrixLinearNs2518 g) (hi : Indep (MatrixLinearNs2518 0) Z) {x z : W.M.F}
    (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 (MatrixLinearNs2518 0) x) (hz : ConvexMeasureConeNs2 Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (convexMeasureDef_132 (fun l => g l • (x ⊞₂ z)) N) z ^ 2 ≤ norm_integral_eq_of_measurable_lem (x ⊞₂ z) ^ 2 / N := by
  have fix : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z (MatrixLinearNs2518 0)) (x ⊞₂ z) :=
    convex_measure_eq_lem_178 (hx.mono fun _ _ e => congrArg Prod.snd e) (hz.mono fun _ _ e => congrArg Prod.fst e)
  have mean := (tendsto_le_lem_42 h fix).1 N hN₀
  rwa [convex_measure_eq_lem_982 hi (fun _ _ e => e) hN hx hz, convex_measure_eq_lem_4636 hz] at mean

theorem IsPolynomialRingsLePred [Fintype Γ] (L : ConvexMeasureNs832 W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x wittSubspaceDef_1026 z : ι → W.M.F} {ξ : FilteredRingGrading L.S} (hν : CoreArithmeticNs48 ν π) (hπ : 0 ≤ π) (val_fld_2606 : 0 ≤ ϑ) (hR : 0 ≤ R)
    (hE : MatrixLinearNs1134 E) (hi : Indep E Z) (hx : ∀ i, ConvexMeasureConeNs14 (x i) ∧ ConvexMeasureConeNs2 E (x i) ∧ dist (wittSubspaceDef_1026 i) (x i) ≤ τ) (hz : ∀ i, ConvexMeasureConeNs2 Z (z i))
    (hA : ∀ i, norm_integral_eq_of_measurable_lem (wittSubspaceDef_1026 i ⊞₂ z i) ≤ A) (h : L.ConvexMeasureNs24 ν ϑ (fun i => wittSubspaceDef_1026 i ⊞₂ z i) ξ) (hξ : ConvexMeasureExactNs ξ R) {N : ℕ}
    (hN : 0 < N) (h_le_hyp_8596 : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.integralDef_50 ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.integralDef_50 ζ ≠ ∞ ∧
      L.InjTypeclass ν ϑ z ζ ≤ L.InjTypeclass ν ϑ (fun i => wittSubspaceDef_1026 i ⊞₂ z i) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨MatrixLinearNs2518, g, rfl, h_step_hyp_30830⟩ := convex_measure_exists_lem_2 hE hi
  choose Ψ ev dg range _ using fun l => convex_measure_eq_lem_5202 L (g l)
  obtain ⟨fin, h_step_hyp_26534, fib⟩ := convex_measure_ne_lem_122 (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  have h_eq_hyp_4466 : ∀ i, dist (x i ⊞₂ z i) (wittSubspaceDef_1026 i ⊞₂ z i) ≤ τ := fun i =>
    (convex_measure_eq_lem_7224 _ _ _ _).trans (by simpa [dist_comm] using (hx i).2.2)
  refine ⟨_, fin, ?_⟩
  have det_eq_lem_342 : abelian_heights_eq_lem_3072 L ν z (convexMeasureDef_132 (fun l => Ψ l ξ) N) ≤ abelian_heights_eq_lem_3072 L ν (fun i => wittSubspaceDef_1026 i ⊞₂ z i) ξ + (τ + κ + ε) := by
    refine (convex_measure_le_lem_4290 (add_nonneg hτ h_le_hyp_8596) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right fib _) _)
    have long : norm_integral_eq_of_measurable_lem (x i ⊞₂ z i) ≤ A + τ := by linarith [convex_measure_le_lem_3882 (x i ⊞₂ z i) (wittSubspaceDef_1026 i ⊞₂ z i), h_eq_hyp_4466 i, hA i]
    have IsConvexMeasureExistsPred58 : dist (convexMeasureDef_132 (fun l => g l • (x i ⊞₂ z i)) N) (z i) ≤ κ := by
      refine (abs_le_of_sq_le_sq' ((convex_measure_le_lem_2152 h_step_hyp_30830 hi (hx i).1 (hx i).2.1 (hz i) hN).trans (le_trans ?_ hκ)) h_le_hyp_8596).2
      gcongr
      exact convex_measure_eq_zero_lem_728 _
    have card_prod_le_lem_2 : dist (convexMeasureDef_132 (fun l => g l • (x i ⊞₂ z i)) N) (convexMeasureDef_132 (fun l => L.artin_galois_eventually_lem_124 (ν i) (Ψ l ξ)) N) ≤
        τ + dist (wittSubspaceDef_1026 i ⊞₂ z i) (L.artin_galois_eventually_lem_124 (ν i) ξ) := convex_measure_le_lem_846 _ _ _ (by positivity) fun l _ => by
      rw [ev, _root_.dist_smul]
      linarith [dist_triangle (x i ⊞₂ z i) (wittSubspaceDef_1026 i ⊞₂ z i) (L.artin_galois_eventually_lem_124 (ν i) ξ), h_eq_hyp_4466 i]
    beta_reduce
    linarith [dist_triangle4_left (convexMeasureDef_132 (fun l => g l • (x i ⊞₂ z i)) N) (convexMeasureDef_132 (fun l => L.artin_galois_eventually_lem_124 (ν i) (Ψ l ξ)) N) (z i)
      (L.artin_galois_eventually_lem_124 (ν i) (convexMeasureDef_132 (fun l => Ψ l ξ) N)), dist_comm (L.artin_galois_eventually_lem_124 (ν i) (convexMeasureDef_132 (fun l => Ψ l ξ) N))
      (convexMeasureDef_132 (fun l => L.artin_galois_eventually_lem_124 (ν i) (Ψ l ξ)) N)]
  have sq := pow_le_pow_left₀ (sqrt_le_lem_132 _) det_eq_lem_342 2
  have cross := mul_le_mul_of_nonneg_right (convex_measure_le_lem_22 h val_fld_2606 hA).1 (show 0 ≤ τ + κ + ε by positivity)
  have h_eq_hyp_3528 := mul_le_mul_of_nonneg_left h_step_hyp_26534 val_fld_2606
  rw [convex_measure_eq_lem_1218, convex_measure_eq_lem_1218]
  linarith

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
