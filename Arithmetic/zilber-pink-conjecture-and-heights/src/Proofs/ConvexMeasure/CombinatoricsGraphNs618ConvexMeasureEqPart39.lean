module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmod38
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogLe452

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (PolynomialRingsNs2078 : WittSubspaceNs1120 D)

namespace ConvexMeasureNs116

variable {n : ℕ} {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)}

theorem convex_measure_eq_of_zmod_lem_44 {x y : ZMod (p ^ (n + 1))}
    (h1 : ((x.val : ℕ) : ZMod (p ^ n)) = ((y.val : ℕ) : ZMod (p ^ n))) (h2 : zmodZmodDef_38 p n x = zmodZmodDef_38 p n y) :
    x = y := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  unfold zmodZmodDef_38 at h2
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  have hlt : ∀ z : ZMod (p ^ (n + 1)), z.val / p ^ n < p := fun z => by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp n), mul_comm, ← pow_succ]
    exact ZMod.val_lt z
  rw [Nat.mod_eq_of_lt (hlt x), Nat.mod_eq_of_lt (hlt y)] at h2
  apply ZMod.val_injective
  rw [← Nat.mod_add_div x.val (p ^ n), ← Nat.mod_add_div y.val (p ^ n), h1, h2]

def IsBijCardZmodLtPred (p n : ℕ) [Fact p.Prime] : ZMod (p ^ (n + 1)) ≃ ZMod (p ^ n) × ZMod p :=
  Equiv.ofBijective (fun x => (((x.val : ℕ) : ZMod (p ^ n)), zmodZmodDef_38 p n x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y h => convex_measure_eq_of_zmod_lem_44 (Prod.mk.inj h).1 (Prod.mk.inj h).2, by
        simp [ZMod.card, pow_succ]⟩)

omit [W.IsDense] in
theorem convex_measure_lt_lem_140 {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 (n + 1) a) :
    ConvexMeasureNs1910 n (fun i μ => if i < n then a i μ - 1 else 0) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases hm : m < n
    · simp only [hm, ↓reduceIte]
      exact (ha.1 m).sub measurable_const
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · dsimp only
    split_ifs
    · exact le_trans tsub_le_self (hB m μ)
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact tsub_le_tsub_right (ha.2.2.1 m μ) 1
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_refl _
  · funext μ
    simp only [show ¬ m < n by omega, ↓reduceIte, Pi.zero_apply]

omit [W.IsDense] in
theorem convex_measure_lt_lem_292 {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 (n + 1) a) :
    ConvexMeasureNs1910 n (fun i μ => if i < n then a i μ else 0) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases hm : m < n
    · simp only [hm, ↓reduceIte]
      exact ha.1 m
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · dsimp only
    split_ifs
    · exact hB m μ
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact ha.2.2.1 m μ
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_refl _
  · funext μ
    simp only [show ¬ m < n by omega, ↓reduceIte, Pi.zero_apply]

omit [W.IsDense] in
theorem convex_measure_lt_lem_322 (j : ℕ) : ConvexMeasureNs1910 j (IsPrimeZmodLtPred4 j 1) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [IsPrimeZmodLtPred4]
    split_ifs
    · exact measurable_const
    · exact measurable_const
  · simp only [IsPrimeZmodLtPred4]
    split_ifs <;> simp
  · simp only [IsPrimeZmodLtPred4]
    split_ifs with h1 h2 <;> simp
    omega
  · simp only [IsPrimeZmodLtPred4]
    simp only [show ¬ m < j by omega, ↓reduceIte]

omit [W.IsDense] in
theorem convex_measure_eq_of_zmod_lem_564 {Γ : Type} [Fintype Γ] {Z : towerBound → Γ} (hU : MatrixLinearNs1134 fun o => ((h_step_hyp_41600 o, h_zmod_hyp_8 o), Z o))
    (c : ZMod (p ^ n)) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun o => h_step_hyp_41600 o + c * h_zmod_hyp_8 o) h_zmod_hyp_8) Z) := by
  let e : (ZMod (p ^ n) × ZMod (p ^ n)) × Γ ≃ (ZMod (p ^ n) × ZMod (p ^ n)) × Γ :=
    { toFun := fun q => ((q.1.1 + c * q.1.2, q.1.2), q.2)
      invFun := fun q => ((q.1.1 - c * q.1.2, q.1.2), q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU e

theorem convex_measure_prop_of_zmod_lem_60 (hW : IsConvexMeasureIffPred8) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 (n + 1) a) (hc : ConvexMeasureNs1910 n c)
    (polynomial_rings_lt_lem_106 : ∀ i ≤ n, ∀ μ ∈ matrix_linear_eq_lem_80 p, 1 ≤ a i μ) (han : ∀ μ ∈ matrix_linear_eq_lem_80 p, a n μ ≤ 1)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ] {F₁ F₂ : towerBound → ZMod (p ^ (n + 1))} {Q : towerBound → ρ}
    {SchemesCurvesNs64 h_zmod_hyp_2 : towerBound → ZMod (p ^ n)} (hF₁ : MatrixLinearNs1134 F₁) (hF₂ : MatrixLinearNs1134 F₂)
    (hr₁ : ∀ o, (((F₁ o).val : ℕ) : ZMod (p ^ n)) = SchemesCurvesNs64 o) (hr₂ : ∀ o, (((F₂ o).val : ℕ) : ZMod (p ^ n)) = h_zmod_hyp_2 o)
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 SchemesCurvesNs64 h_zmod_hyp_2) fun o => (zmodZmodDef_38 p n (F₁ o), Q o))) :
    (primeZmodDef_20 PolynomialRingsNs2078 n (fun i μ => if i < n then a i μ else 0) SchemesCurvesNs64 ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n c h_zmod_hyp_2) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 W (fun o => (zmodZmodDef_38 p n (F₁ o), Q o)) =
      (primeZmodDef_20 PolynomialRingsNs2078 (n + 1) a F₁ ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 (n + 1) c F₂) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Q := by
  set top : towerBound → ZMod p := fun o => zmodZmodDef_38 p n (F₁ o) with htop
  obtain ⟨hLE, h_step_hyp_21332, h_step_hyp_26658⟩ := convex_measure_iff_lem_102.1 hU
  obtain ⟨h_step_hyp_10218, h_step_hyp_56398, h_step_hyp_56082⟩ := convex_measure_iff_lem_102.1 hLE
  obtain ⟨h_step_hyp_98, h_step_hyp_42156, h_step_hyp_5246⟩ := convex_measure_iff_lem_102.1 (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 top Q) from h_step_hyp_21332)
  have fL : IsConvexMeasureEqPred184 SchemesCurvesNs64 (mvpoly_poly_eq_lem_28 SchemesCurvesNs64 h_zmod_hyp_2) := fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    exact h.1
  have h_step_hyp_13574 : IsConvexMeasureEqPred184 h_zmod_hyp_2 (mvpoly_poly_eq_lem_28 SchemesCurvesNs64 h_zmod_hyp_2) := fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    exact h.2
  have artinGaloisDef_540 : IsConvexMeasureEqPred184 top (mvpoly_poly_eq_lem_28 top Q) := fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    exact h.1
  have mvpolyPolyProdDef_12 : IsConvexMeasureEqPred184 Q (mvpoly_poly_eq_lem_28 top Q) := fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    exact h.2
  have h_step_hyp_33310 : Indep (mvpoly_poly_eq_lem_28 SchemesCurvesNs64 h_zmod_hyp_2) (mvpoly_poly_eq_lem_28 top Q) := h_step_hyp_26658
  have h_ne_zero_hyp_832 : Indep SchemesCurvesNs64 top := h_step_hyp_33310.mono fL artinGaloisDef_540
  have h_step_hyp_15638 : Indep top (mvpoly_poly_eq_lem_28 SchemesCurvesNs64 h_zmod_hyp_2) := h_step_hyp_33310.symm.mono artinGaloisDef_540 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  set b : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then a i μ - 1 else 0 with h_step_hyp_54758
  have hb : ConvexMeasureNs1910 n b := convex_measure_lt_lem_140 ha
  have hb1 : ConvexMeasureNs1910 (n + 1) b := ⟨hb.1, hb.2.1, hb.2.2.1, fun m hm => hb.2.2.2 m (by omega)⟩
  have hA : primeZmodDef_20 PolynomialRingsNs2078 (n + 1) a F₁ = primeZmodDef_20 PolynomialRingsNs2078 n b SchemesCurvesNs64 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W F₁ := by
    rw [convex_measure_eq_lem_4094 PolynomialRingsNs2078 (b := b + IsPrimeZmodLtPred4 (n + 1) 1) (fun i μ hμ => ?_), convex_measure_eq_lem_6886 PolynomialRingsNs2078 hb1 (convex_measure_lt_lem_322 _) hF₁,
      convex_measure_eq_lem_1766 PolynomialRingsNs2078 hW le_rfl hF₁, (convex_measure_eq_lem_5850 PolynomialRingsNs2078 hb (Nat.le_succ n) hF₁).2]
    · have e1 : zmodZmodDef p n ∘ F₁ = SchemesCurvesNs64 := funext fun o => hr₁ o
      have e2 : zmodZmodDef p (n + 1) ∘ F₁ = F₁ := funext fun o => zmod_le_lem_66 _
      rw [e1, e2]
    · simp only [Pi.add_apply, h_step_hyp_54758, IsPrimeZmodLtPred4]
      rcases lt_trichotomy i n with hi | rfl | hi
      · simp only [hi, show i < n + 1 by omega, ↓reduceIte, Pi.one_apply]
        exact (tsub_add_cancel_of_le (polynomial_rings_lt_lem_106 i hi.le μ hμ)).symm
      · simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, Pi.one_apply, zero_add]
        exact le_antisymm (han μ hμ) (polynomial_rings_lt_lem_106 _ le_rfl μ hμ)
      · simp only [show ¬ i < n by omega, show ¬ i < n + 1 by omega, ↓reduceIte, ha.2.2.2 i (by omega)]
        simp
  have hX : primeZmodDef_20 PolynomialRingsNs2078 n (fun i μ => if i < n then a i μ else 0) SchemesCurvesNs64 = primeZmodDef_20 PolynomialRingsNs2078 n b SchemesCurvesNs64 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64 := by
    rw [convex_measure_eq_lem_4094 PolynomialRingsNs2078 (b := b + IsPrimeZmodLtPred4 n 1) (fun i μ hμ => ?_), convex_measure_eq_lem_6886 PolynomialRingsNs2078 hb (convex_measure_lt_lem_322 _) h_step_hyp_10218,
      convex_measure_eq_lem_1766 PolynomialRingsNs2078 hW le_rfl h_step_hyp_10218]
    · have e2 : zmodZmodDef p n ∘ SchemesCurvesNs64 = SchemesCurvesNs64 := funext fun o => zmod_le_lem_66 _
      rw [e2]
    · simp only [Pi.add_apply, h_step_hyp_54758, IsPrimeZmodLtPred4]
      by_cases hi : i < n
      · simp only [hi, ↓reduceIte, Pi.one_apply]
        exact (tsub_add_cancel_of_le (polynomial_rings_lt_lem_106 i hi.le μ hμ)).symm
      · simp only [hi, ↓reduceIte, Pi.zero_apply, add_zero]
  have hC : primeZmodDef_20 PolynomialRingsNs2078 (n + 1) c F₂ = primeZmodDef_20 PolynomialRingsNs2078 n c h_zmod_hyp_2 := by
    rw [(convex_measure_eq_lem_5850 PolynomialRingsNs2078 hc (Nat.le_succ n) hF₂).2]
    congr 1
    exact funext fun o => hr₂ o
  have hFE : IsMvpolyPolyIdealEqZeroPred12 W F₁ = IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W top := by
    rw [← (convex_measure_eq_zero_lem_1022 h_ne_zero_hyp_832).1]
    apply convex_measure_eq_lem_5488
    · intro ω ω' h
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
      exact convex_measure_eq_of_zmod_lem_44 (by rw [hr₁, hr₁, h.1]) h.2
    · intro ω ω' h
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, htop]
      exact ⟨by rw [← hr₁ ω, ← hr₁ ω', h], by rw [h]⟩
  have IsConvexMeasureExistsPred82 : IsMvpolyPolyIdealEqZeroPred12 W (fun o => (zmodZmodDef_38 p n (F₁ o), Q o)) = IsMvpolyPolyIdealEqZeroPred12 W top ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Q := (convex_measure_eq_zero_lem_1022 h_step_hyp_5246).1
  have h_eq_hyp_7012 := (PolynomialRingsNs2078.abs_prop_lem_10 h_step_hyp_10218).2 _ (abs_mem_lem_258 PolynomialRingsNs2078 hb (E := SchemesCurvesNs64))
  have h_eq_hyp_690 := (PolynomialRingsNs2078.abs_prop_lem_10 h_step_hyp_10218).2 _ (abs_mem_lem_258 PolynomialRingsNs2078 (convex_measure_lt_lem_292 ha) (E := SchemesCurvesNs64))
  have complex_analytic_mem_lem_166 := (PolynomialRingsNs2078.abs_prop_lem_10 h_step_hyp_56398).2 _ (abs_mem_lem_258 PolynomialRingsNs2078 hc (E := h_zmod_hyp_2))
  set X := primeZmodDef_20 PolynomialRingsNs2078 n (fun i μ => if i < n then a i μ else 0) SchemesCurvesNs64 with h_step_hyp_53260
  set B := primeZmodDef_20 PolynomialRingsNs2078 n b SchemesCurvesNs64 with h_step_hyp_21066
  set C := primeZmodDef_20 PolynomialRingsNs2078 n c h_zmod_hyp_2 with h_step_hyp_33144
  have s1 : B ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W top) = IsMvpolyPolyIdealEqZeroPred12 W top ⊞₂ X := by
    calc B ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W top) = (IsMvpolyPolyIdealEqZeroPred12 W top ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64) ⊞₂ B := by
          rw [convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64) (IsMvpolyPolyIdealEqZeroPred12 W top), convex_measure_eq_lem_5090 B]
      _ = IsMvpolyPolyIdealEqZeroPred12 W top ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64 ⊞₂ B) :=
          (convex_measure_eq_lem_3186 h_ne_zero_hyp_832.symm (convex_measure_eq_lem_3042 h_step_hyp_98.1) (convex_measure_eq_lem_6708 h_step_hyp_98.1) (convex_measure_eq_lem_6708 h_step_hyp_10218.1) h_eq_hyp_7012.2).2.symm
      _ = IsMvpolyPolyIdealEqZeroPred12 W top ⊞₂ X := by rw [convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64) B, hX]
  have s2 : (IsMvpolyPolyIdealEqZeroPred12 W top ⊞₂ X) ⊞₂ C = IsMvpolyPolyIdealEqZeroPred12 W top ⊞₂ (X ⊞₂ C) :=
    (convex_measure_eq_lem_3186 h_step_hyp_15638 (convex_measure_eq_lem_3042 h_step_hyp_98.1) (convex_measure_eq_lem_6708 h_step_hyp_98.1) (h_eq_hyp_690.2.mono fL) (complex_analytic_mem_lem_166.2.mono h_step_hyp_13574)).2.symm
  have h_eq_zero_hyp_34 : ConvexMeasureConeNs14 (X ⊞₂ C) := (convex_measure_eq_lem_350 h_step_hyp_56082 h_eq_hyp_690.1 h_eq_hyp_690.2 complex_analytic_mem_lem_166.2).2 complex_analytic_mem_lem_166.1
  have h_step_hyp_20210 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 SchemesCurvesNs64 h_zmod_hyp_2) (X ⊞₂ C) := fun g hg => by
    rw [convex_measure_eq_lem_3814, h_eq_hyp_690.2.mono fL g hg, complex_analytic_mem_lem_166.2.mono h_step_hyp_13574 g hg]
  have witt_subspace_eq_lem_2272 : (X ⊞₂ C) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W top ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Q) = ((X ⊞₂ C) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W top) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Q :=
    (convex_measure_eq_lem_3186 h_step_hyp_33310 h_eq_zero_hyp_34 h_step_hyp_20210 ((convex_measure_eq_lem_6708 h_step_hyp_98.1).mono artinGaloisDef_540) ((convex_measure_eq_lem_6708 h_step_hyp_42156.1).mono mvpolyPolyProdDef_12)).2
  rw [hC, hA, hFE, IsConvexMeasureExistsPred82, witt_subspace_eq_lem_2272, convex_measure_eq_lem_5090 (X ⊞₂ C) (IsMvpolyPolyIdealEqZeroPred12 W top), ← s2, ← s1]


end ConvexMeasureNs116

end AnalyticZeroFree
