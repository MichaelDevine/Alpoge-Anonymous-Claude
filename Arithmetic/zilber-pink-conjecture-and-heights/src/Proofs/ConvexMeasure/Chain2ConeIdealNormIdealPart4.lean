module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472Part7
public import Proofs.ConvexMeasure.Chain2ConvexMeasureConePart5
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Chain2
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Chain2 (ConvexMeasureConeNs24 convex_measure_lt_lem_328 log_le_lem_1560 convex_measure_eq_lem_2088)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Chain2
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (IsLogLePred30 convex_measure_exists_lem_56 convex_measure_le_lem_2242 convex_measure_eq_lem_3152 convex_measure_le_lem_2554)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Sc (IsConvexMeasureLePred convexMeasureDef_126)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Chain2
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.Chain2
open CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ}

namespace ConvexMeasureConeNs24
open _root_.PlacedTensorLiouville.MatrixLinearNs370.Chain2.ConvexMeasureConeNs24
variable {s : Sc} (h : ConvexMeasureConeNs24 s)
include h
theorem idealNormIdealDiscrDef_2 : (s.idealNormIdealDiscrDef_2 : ℝ) = s.lam := Real.coe_toNNReal _ h.tendsto_eventually_lem_46.le

theorem rho (r : ℕ) : (s.rho r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_nonneg h.convex_measure_le_lem_750.le r)

theorem convex_measure_le_lem_2342 : 0 < s.IsConvexMeasureLePred ∧ s.IsConvexMeasureLePred ≤ 1 := by
  have ht : 1 ≤ s.t := by linarith [h.t]
  exact ⟨by unfold Sc.IsConvexMeasureLePred; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)⟩

theorem convex_measure_le_lem_2288 : (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam : ℝ) ≤ 2 * s.lam := by
  rw [convexMeasureDef_912, Real.coe_toNNReal', polynomial_rings_prop_lem_12]
  exact max_le (by nlinarith [h.convex_measure_le_lem_2342, h.tendsto_eventually_lem_46]) (by linarith [h.tendsto_eventually_lem_46])

theorem core_arithmetic_le_lem_3084 : absDef_16 s.IsConvexMeasureLePred ≤ s.IsConvexMeasureLePred := by
  obtain ⟨h0, h1⟩ := h.convex_measure_le_lem_2342
  have hd : 0 < 1 - s.IsConvexMeasureLePred / 4 := by linarith
  rw [absDef_16]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one hd.ne', div_le_iff₀ hd]
  nlinarith

end ConvexMeasureConeNs24

def ConvexMeasurePermNs (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
theorem convex_measure_le_lem_1438 (n : ℕ) (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in val_eq_lem_8, ∀ k ≤ 2 * n + 51, ConvexMeasurePermNs s (s.matrix_linear_le_lem_4 n C₀ k) :=
  (log_le_lem_1560 n (by omega) (2 * n + 51)).mono fun _ h k hk => h k hk

theorem combinatorics_graph_le_lem_722 (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by
  unfold ex; omega

theorem convex_measure_le_lem_2222 (n j : ℕ) : 1 ≤ ex n j := by
  unfold ex; omega

theorem convex_measure_eventually_lem_94 {s : Sc} (h : 1 ≤ s.ArtinGaloisStruct12 n C₀) {k k' : ℕ} (hk : k ≤ k') :
    s.matrix_linear_le_lem_4 n C₀ k ≤ s.matrix_linear_le_lem_4 n C₀ k' :=
  Nat.add_le_add_right (Nat.pow_le_pow_right h hk) 2

theorem convex_measure_le_lem_174 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ k l, 1 ≤ k →
    ArtinGaloisNs1154 s n C₀ (core_arithmetic_iff_lem_206 (artinGaloisDef_50 (s.matrix_linear_le_lem_4 n C₀ k) l)) := by
  filter_upwards [zmod_le_lem_88 n (C₀ := C₀) (by omega)] with s submoduleDef_50 k l hk
  exact submoduleDef_50 _ _ ((Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _))
    (convex_measure_eq_lem_2088 (Nat.le_add_left 2 _) l)

theorem zmod_prop_lem_40 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ k l, 1 ≤ k → ∀ p : PolynomialRingsNs922 C₀ s.J,
    ∃ E : towerBound → ZMod ((p.1 : ℕ) ^ n), ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 (artinGaloisDef_50 (s.matrix_linear_le_lem_4 n C₀ k) l)) := by
  filter_upwards [convex_measure_le_lem_174 n h₀, ArtinGaloisNs1154.hat] with s submoduleDef_50 hat k l hk p using hat (submoduleDef_50 k l hk) p

theorem prime_le_lem (n : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p}
    (T : TowerConstants W n s.lam s.IsConvexMeasureLePred), ∀ j ≤ n, ∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (T.G j E) ≤ 1 := by
  filter_upwards [convex_measure_lt_lem_328, convex_measure_eventually_lem_10 n] with s h hn p _ _ W T j hj E hE
  have h0 : 0 ≤ absDef_16 s.IsConvexMeasureLePred := by
    rw [absDef_16]; apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith [h.convex_measure_le_lem_2342.2])]; linarith [h.convex_measure_le_lem_2342.1]
  have hη : (j : ℝ) * absDef_16 s.IsConvexMeasureLePred ≤ 1 :=
    calc (j : ℝ) * absDef_16 s.IsConvexMeasureLePred ≤ s.t * s.IsConvexMeasureLePred := by
          gcongr; exacts [h.convex_measure_le_lem_750.le, (Nat.cast_le.2 hj).trans hn, h.core_arithmetic_le_lem_3084]
      _ = s.t⁻¹ := by rw [Sc.IsConvexMeasureLePred, ← Sc.t]; field_simp [h.convex_measure_le_lem_750.ne']
      _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.t])
  nlinarith [(T.prop_fld_1926 j hj E hE).1, convex_measure_eq_zero_lem_728 (T.G j E)]

section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]
omit [CoreArithmeticNs176 X] in
theorem combinatorics_graph_le_lem_1850 (x y : X) : norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem y + dist x y := by
  rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, add_comm]; exact dist_triangle x y 0

theorem convex_measure_le_lem_1508 (x y : X) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  nlinarith [convex_measure_le_lem_3988 x y, abs_le_lem_606 x y, le_abs_self (tensorLiouvilleDef_126 x y), convex_measure_eq_zero_lem_728 (x ⊞₂ y),
    convex_measure_eq_zero_lem_728 x, convex_measure_eq_zero_lem_728 y]

variable [MulAction convexMeasureDef_312 X] [IsIsometricSMul convexMeasureDef_312 X] [SMulCommClass convexMeasureDef_312 ℝ≥0 X]
theorem convex_measure_le_lem_1530 {Γ : Type} (Z : towerBound → Γ) (u : X) : ConvexMeasureConeNs2 Z (absDef_484 Z u) :=
  CoreArithmeticNs176.abelian_heights_mem_of_submodule_lem_2 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2) u

theorem zmod_eventually_lem_12 {Γ : Type} (Z : towerBound → Γ) : ConvexMeasureConeNs2 Z (0 : X) :=
  fun g _ => convex_measure_eq_zero_lem_972 g

end Cone

variable (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem zmod_eventually_lem (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ {q : ℕ} [NeZero q] (W : towerBound → ZMod q)
    (u : A.M.F) (R D : ℝ), MatrixLinearNs1134 W → ConvexMeasurePermNs s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧
      norm_integral_eq_of_measurable_lem v ≤ norm_integral_eq_of_measurable_lem u + s.lam * s.t / 20 + 2 ∧ ConvexMeasureNs2124 (s.convexMeasureDef_126 1) fun p : PolynomialRingsNs922 C₀ s.J =>
        dist (A.primeDef_126 p.1 v) (A.primeDef_126 p.1 u ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W) ≤ 2 := by
  obtain ⟨polynomialRingsDef_1176, hF0⟩ := convex_measure_exists_lem_56 hA 2
  obtain ⟨CoreArithmeticNs2008, hB0⟩ := convex_measure_le_lem_2242 hA h₀ (c + 3)
  refine ⟨polynomialRingsDef_1176 + CoreArithmeticNs2008 + 2, ?_⟩
  filter_upwards [hF0, hB0, convex_measure_lt_lem_328, convex_measure_le_lem_3066 1 (polynomialRingsDef_1176 + 1)] with s hF hB h matrix_eq_zero_lem_168 q _ W u R D hW hq hu hR hD
  clear hF0 hB0
  have hl := h.tendsto_eventually_lem_46
  have hH : H W ≤ s.t ^ 2 / 400 := by rw [hW.H, ZMod.card]; unfold ConvexMeasurePermNs at hq; linarith
  obtain ⟨w, hw, abs_lt_lem_58⟩ := hF W hW.1 (by nlinarith)
  have h_step_hyp_14074 := hw.smul hA s.idealNormIdealDiscrDef_2
  rw [h.idealNormIdealDiscrDef_2, ← pow_succ'] at h_step_hyp_14074
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : s.lam * s.convexMeasureDef_126 2 = s.convexMeasureDef_126 1 := by unfold Sc.convexMeasureDef_126; field_simp
  have h_step_hyp_52440 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 W) ≤ s.t / 20 := by
    nlinarith [convex_measure_eq_lem_5852 (W := A.toConvexMeasureNs210) hW.1, convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 W), h.convex_measure_le_lem_750]
  obtain ⟨v, core_arithmetic_eq_lem_15176, val_iff_lem_160, mv⟩ := hB u _ R _ D _ hu h_step_hyp_14074 (hR.trans (h.artin_galois_le_of_nat_deg_lem (by omega)))
    (by nlinarith [h.convex_measure_le_lem_4136, h.artin_galois_le_of_nat_deg_lem (show 2 ≤ c + 3 by omega)])
    (hD.trans h.convex_measure_le_lem_2644) (by linarith [h.convex_measure_le_lem_2644])
  have t1 := h.convex_measure_le_lem_3678 1
  have matrix_linear_le_lem_2088 := h.convex_measure_le_lem_3056 (show 1 ≤ c + 3 by omega)
  refine ⟨v, core_arithmetic_eq_lem_15176.mono le_rfl ?_, ?_, mv.mono matrix_linear_le_lem_2088 fun p hp => ?_⟩
  · linarith [h.convex_measure_le_lem_3190 (show polynomialRingsDef_1176 + 1 < polynomialRingsDef_1176 + CoreArithmeticNs2008 + 2 by omega) (show CoreArithmeticNs2008 < polynomialRingsDef_1176 + CoreArithmeticNs2008 + 2 by omega)]
  · have e1 := combinatorics_graph_le_lem_1850 v (u ⊞₂ s.idealNormIdealDiscrDef_2 • w)
    have e2 := convex_measure_le_lem_1508 u (s.idealNormIdealDiscrDef_2 • w)
    rw [convex_measure_eq_lem_6884, h.idealNormIdealDiscrDef_2] at e2
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left
      ((combinatorics_graph_le_lem_1850 w (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 W)).trans (add_le_add h_step_hyp_52440 abs_lt_lem_58)) hl.le
    nlinarith
  · have matrix_linear_eq_lem_8308 : dist (A.primeDef_126 p.1 (s.idealNormIdealDiscrDef_2 • w)) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W) ≤ s.convexMeasureDef_126 1 := by
      rw [MatrixLinearNs110.convex_measure_eq_lem_6320, ← convex_measure_eq_lem_3152 p.1 hW.1, CoreArithmeticNs3666.convex_measure_eq_zero_lem, h.idealNormIdealDiscrDef_2, ← polynomial_rings_mem_of_mvpoly_poly_lem_170]
      exact mul_le_mul_of_nonneg_left ((convex_measure_le_lem_2554 _ _ _).trans abs_lt_lem_58) hl.le
    have e := convex_measure_eq_lem_7224 (A.primeDef_126 p.1 u) (A.primeDef_126 p.1 (s.idealNormIdealDiscrDef_2 • w)) (A.primeDef_126 p.1 u)
      (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W)
    rw [dist_self, zero_add] at e
    linarith [dist_triangle (A.primeDef_126 p.1 v) (A.primeDef_126 p.1 u ⊞₂ A.primeDef_126 p.1 (s.idealNormIdealDiscrDef_2 • w))
      (A.primeDef_126 p.1 u ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W)]

theorem zmod_eventually_lem_10 (r k c : ℕ) (hk : 1 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s)
    {Γ : Type} (Z : towerBound → Γ) {q : ℕ} [NeZero q] (W : towerBound → ZMod q) (y : A.M.F)
    (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → MatrixLinearNs1134 W → ConvexMeasurePermNs s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧
      ConvexMeasureNs2124 (2 * s.convexMeasureDef_126 1) fun p =>
        dist (A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4 (absDef_484 Z (s.rho r • yo p ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W W))) ≤
          s.t ^ r * dist (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (yo p)) + 3 := by
  obtain ⟨C1, h_step_hyp_48100⟩ := zmod_eventually_lem hA h₀ (k + 1)
  obtain ⟨ArtinGaloisNs674, h_le_hyp_11598⟩ := convex_measure_eventually_lem_98 (n := n) hA h₀ (k + 1)
  refine ⟨c + C1 + ArtinGaloisNs674 + 3, ?_⟩
  filter_upwards [h_step_hyp_48100, h_le_hyp_11598, convex_measure_lt_lem_328, convex_measure_le_lem_3816 100 r, convex_measure_le_lem_3066 1 (c + C1 + 2)]
    with s h1 h2 h hr matrix_eq_zero_lem_168 𝒮 Γ Z q _ W y yo IsConvexMeasureExistsPred82 hW hq hy
  clear h_step_hyp_48100 h_le_hyp_11598
  have hl := h.tendsto_eventually_lem_46
  have hρ := hy.smul hA (s.rho r)
  rw [h.rho r] at hρ
  have hrk (m : ℕ) : s.t ^ r * s.lam ^ m ≤ s.lam ^ (m + 1) / 100 := by
    rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right hr (pow_pos hl m).le, pow_pos hl m]
  have hm := h.convex_measure_le_lem_3190 (show c + 1 < c + C1 + 2 by omega) (show C1 < c + C1 + 2 by omega)
  have hB : s.t ^ r * s.lam ^ c + s.lam ^ C1 ≤ s.lam ^ (c + C1 + 2) := by
    linarith [hrk c, h.convex_measure_le_lem_26 (c + 1)]
  obtain ⟨v, core_arithmetic_eq_lem_15176, -, mv⟩ := h1 W (s.rho r • y) _ _ hW hq hρ
    (by linarith [hrk k, h.convex_measure_le_lem_26 (k + 1)]) (by linarith [h.convex_measure_le_lem_26 C1])
  have hL : s.lam ≤ s.lam ^ (k + 1) := by simpa using h.artin_galois_le_of_nat_deg_lem (show 1 ≤ k + 1 by omega)
  have hR : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    nlinarith [hrk k, h.convex_measure_le_lem_4136, h.artin_galois_le_of_nat_deg_lem (show 2 ≤ k + 1 by omega), h.matrix_linear_mem_of_mvpoly_poly_lem_134]
  obtain ⟨w, hw, -, submodule_eq_lem_196⟩ := h2 𝒮 Z v _ _ (fun p => s.rho r • yo p ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W W) IsConvexMeasureExistsPred82 core_arithmetic_eq_lem_15176
    (by linarith [h.convex_measure_le_lem_26 (k + 1)]) (by linarith [h.log_eventually_lem_26, h.convex_measure_le_lem_26 C1])
  have idealDef_134 := h.convex_measure_le_lem_3056 (show 1 ≤ k + 1 by omega)
  refine ⟨w, hw.mono (by linarith) ?_, (mv.core_arithmetic_eq_lem_264 submodule_eq_lem_196).mono (by linarith) fun p ⟨hb, hp⟩ => ?_⟩
  · linarith [h.convex_measure_le_lem_3190 (show c + C1 + 2 < c + C1 + ArtinGaloisNs674 + 3 by omega)
      (show ArtinGaloisNs674 < c + C1 + ArtinGaloisNs674 + 3 by omega)]
  · rw [ConvexMeasureIncNs.convex_measure_eq_lem_510, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, ConvexMeasureIncNs.convex_measure_iff_lem_276 (𝒮 p) hW.1] at hp
    have e := convex_measure_eq_lem_7224 (A.primeDef_126 p.1 (s.rho r • y)) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W)
      (s.rho r • (𝒮 p).convexMeasureDef_4 (yo p)) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W)
    rw [dist_self, add_zero, MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, h.rho] at e
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320] at hb
    linarith [dist_triangle (A.primeDef_126 p.1 v)
      (s.rho r • A.primeDef_126 p.1 y ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W)
      (s.rho r • (𝒮 p).convexMeasureDef_4 (yo p) ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W), h.convex_measure_le_lem_3678 (k + 1)]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Chain2
