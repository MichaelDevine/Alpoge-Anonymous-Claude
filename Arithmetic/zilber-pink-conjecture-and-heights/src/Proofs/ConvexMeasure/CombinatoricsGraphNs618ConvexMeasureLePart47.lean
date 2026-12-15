module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart18
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixDetCoprime
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace ConvexMeasureNs490

theorem convex_measure_le_lem_2024 {S p a b q₁ mvpolyPolyMvpolyDef_40 : ℝ} (hS : 100 ≤ S) (hp : 0 ≤ p) (h_lt_hyp_1364 : 0 < mvpolyPolyMvpolyDef_40)
    (ha : a ≤ p / q₁) (hb : b ≤ p / mvpolyPolyMvpolyDef_40) (hq₁ : 100 * p * S ^ 60 ≤ q₁) (h_le_hyp_11268 : 4 * p * S ^ 20 ≤ mvpolyPolyMvpolyDef_40)
    (h_step_hyp_62604 : mvpolyPolyMvpolyDef_40 * S ^ 40 ≤ q₁) : a + b + 12 * mvpolyPolyMvpolyDef_40 / q₁ ≤ tau_2 S := by
  have hS1 : 1 ≤ S := by linarith
  set T : ℝ := S ^ 20 with hT
  have h_le_hyp_9024 : 48 ≤ T := by
    have : S ≤ S ^ 20 := le_self_pow₀ hS1 (by norm_num)
    linarith
  have val_fld_2864 : 0 < T := by linarith
  have h_eq_hyp_5498 : S ^ 40 = T * T := by rw [hT]; ring
  have h_le_hyp_4054 : S ^ 60 = T * T * T := by rw [hT]; ring
  have h_ne_zero_hyp_1600 : 0 < q₁ := by
    have : 0 < mvpolyPolyMvpolyDef_40 * S ^ 40 := by rw [h_eq_hyp_5498]; positivity
    linarith
  have e1 : p / q₁ ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ h_ne_zero_hyp_1600 (by positivity)]
    rw [h_le_hyp_4054] at hq₁
    nlinarith [mul_nonneg hp val_fld_2864.le, mul_nonneg (mul_nonneg hp val_fld_2864.le) val_fld_2864.le]
  have e2 : p / mvpolyPolyMvpolyDef_40 ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ h_lt_hyp_1364 (by positivity)]
    linarith
  have matrix_linear_eq_lem_9940 : 12 * mvpolyPolyMvpolyDef_40 / q₁ ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ h_ne_zero_hyp_1600 (by positivity)]
    rw [h_eq_hyp_5498] at h_step_hyp_62604
    nlinarith [mul_nonneg h_lt_hyp_1364.le val_fld_2864.le]
  have h_eq_hyp_2368 : tau_2 S = 1 / T := by
    unfold tau_2
    rw [inv_pow, hT, one_div]
  rw [h_eq_hyp_2368]
  have matrix_linear_eq_lem_662 : 1 / (4 * T) = 1 / 4 * (1 / T) := (one_div_mul_one_div 4 T).symm
  have matrix_linear_eq_lem_8308 : 0 < 1 / T := by positivity
  linarith

theorem log_sqrt_le_lem_26 {S L : ℝ} (hL : 2 ≤ L) (hS : 1 ≤ S) (h_log_hyp_372 : Real.log S ≤ L) :
    0 ≤ 20 * √L * √(1 + Real.log (√L * S)) + 2 ∧ 20 * √L * √(1 + Real.log (√L * S)) + 2 ≤ 41 * L := by
  have h_le_hyp_4022 : 0 < L := by linarith
  have hsL : 0 < √L := Real.sqrt_pos.mpr h_le_hyp_4022
  have h_le_hyp_4556 : 1 ≤ √L := Real.one_le_sqrt.mpr (by linarith)
  have h_le_hyp_4758 : √L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h_log_hyp_282 : Real.log (√L * S) = Real.log √L + Real.log S := Real.log_mul hsL.ne' (by linarith)
  have h_log_le_hyp_342 : Real.log √L ≤ L := (Real.log_le_sub_one_of_pos hsL).trans (by linarith)
  have h0 : 0 ≤ Real.log (√L * S) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_le_hyp_4556 hS)
  have core_arithmetic_prop_lem_2620 : 1 + Real.log (√L * S) ≤ 3 * L := by linarith
  have key : √L * √(1 + Real.log (√L * S)) ≤ 2 * L := by
    rw [← Real.sqrt_mul h_le_hyp_4022.le]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  refine ⟨by positivity, ?_⟩
  have e : 20 * √L * √(1 + Real.log (√L * S)) = 20 * (√L * √(1 + Real.log (√L * S))) := by ring
  rw [e]
  linarith

theorem combinatorics_graph_le_lem_2546 {L l R : ℝ} {c₀ : ℕ} (hL : 2 ≤ L) (hl : 2 ≤ l) (h_log_le_hyp_950 : Real.log l ≤ L)
    (h_step_hyp_14068 : 0 ≤ R) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (∑ _v : Fin 3, l * (l * L ^ c₀) +
      4000 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))) ≤
      l * L ^ (c₀ + 40) := by
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have h_le_hyp_4022 : 0 < L := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr h_ne_zero_hyp_608.le), inv_mul_le_iff₀ h_ne_zero_hyp_608]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  set T : ℝ := l * R + 3 with hT
  have val_fld_5644 : 3 ≤ T := by have : 0 ≤ l * R := mul_nonneg h_ne_zero_hyp_608.le h_step_hyp_14068; linarith
  have h_le_hyp_6890 : T ≤ 42 * (l * L) := by
    have h1 : l * R ≤ l * (41 * L) := mul_le_mul_of_nonneg_left hR h_ne_zero_hyp_608.le
    have h2 : 4 ≤ l * L := by nlinarith
    linarith
  have val_fld_4274 : (1512 : ℝ) ≤ L ^ 11 := by
    have : (2 : ℝ) ^ 11 ≤ L ^ 11 := pow_le_pow_left₀ (by norm_num) hL 11
    norm_num at this ⊢; linarith
  have h_log_abs_hyp_6 : Real.log L ≤ L := (Real.log_le_sub_one_of_pos h_le_hyp_4022).trans (by linarith)
  have h_step_hyp_24144 : 2 * 6 * (3 * T) ≤ L ^ 11 * l * L := by
    have h1 : 2 * 6 * (3 * T) ≤ 1512 * (l * L) := by linarith
    have h2 : 1512 * (l * L) ≤ L ^ 11 * (l * L) := mul_le_mul_of_nonneg_right val_fld_4274 (by positivity)
    linarith
  have diff_on_diff_exists_lem_8 : Real.log (2 * 6 * (3 * T)) ≤ 13 * L := by
    have h1 := Real.log_le_log (by positivity) h_step_hyp_24144
    rw [Real.log_mul (by positivity) h_le_hyp_4022.ne', Real.log_mul (by positivity) h_ne_zero_hyp_608.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * 6 * (3 * T)) := Real.log_nonneg (by linarith)
  have hsq : (3 * T) ^ 2 ≤ (126 * (l * L)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hX : 4000 * (3 * T) ^ 2 * Real.log (2 * 6 * (3 * T)) ≤ 4000 * (126 * (l * L)) ^ 2 * (13 * L) := by
    have := mul_le_mul hsq diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)
    nlinarith
  set M : ℝ := L ^ c₀ with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by linarith)
  have hK : (2 : ℝ) ^ 37 ≤ L ^ 37 := pow_le_pow_left₀ (by norm_num) hL 37
  have hC : 8 ≤ L ^ 3 := by
    have : (2 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
    norm_num at this; linarith
  have hsplit : L ^ (c₀ + 40) = M * L ^ 37 * L ^ 3 := by rw [hM, ← pow_add, ← pow_add]
  have val_fld_4420 : L * L * L = L ^ 3 := by ring
  have key : 3 * M + 825552000 * L ^ 3 ≤ M * L ^ 37 * L ^ 3 := by
    have h1 : M * L ^ 3 * 2 ^ 37 ≤ M * L ^ 3 * L ^ 37 :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    have h2 : M ≤ M * L ^ 3 := by nlinarith
    have h3 : L ^ 3 ≤ M * L ^ 3 := by nlinarith
    nlinarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ l * l := by positivity
  calc (3 : ℝ) * (l * (l * M)) + 4000 * (3 * T) ^ 2 * Real.log (2 * 6 * (3 * T))
      ≤ 3 * (l * (l * M)) + 4000 * (126 * (l * L)) ^ 2 * (13 * L) := by linarith
    _ = (l * l) * (3 * M + 825552000 * L ^ 3) := by rw [← val_fld_4420]; ring
    _ ≤ (l * l) * (M * L ^ 37 * L ^ 3) := mul_le_mul_of_nonneg_left key polynomial_rings_mem_of_mvpoly_poly_lem_170
    _ = l * (l * L ^ (c₀ + 40)) := by rw [hsplit]; ring

theorem convex_measure_le_lem_1306 {S L l R : ℝ} (hS : 100 ≤ S) (h_finrank_le_hyp_28 : L ≤ S) (hl : 1 ≤ l) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3) + 2 * ((3 : ℕ) : ℝ)) ≤ S ^ 7 := by
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr h_ne_zero_hyp_608.le), inv_mul_le_iff₀ h_ne_zero_hyp_608]
  push_cast
  have h_norm_le_hyp_38 : 138 ≤ S ^ 6 := by
    have : (100 : ℝ) ^ 6 ≤ S ^ 6 := pow_le_pow_left₀ (by norm_num) hS 6
    norm_num at this; linarith
  have h_step_hyp_7288 : 138 * S ≤ S ^ 7 := by
    have : S ^ 7 = S ^ 6 * S := by ring
    rw [this]; nlinarith
  have h1 : l * R ≤ l * (41 * S) := mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_608.le
  have h2 : l * (138 * S) ≤ l * S ^ 7 := mul_le_mul_of_nonneg_left h_step_hyp_7288 h_ne_zero_hyp_608.le
  nlinarith

open Classical in
theorem convex_measure_prop_of_measurable_prime_lem (w : CombinatoricsGraphNs232) {P : Nat.Primes} (h_step_hyp_8564 : 7 ≤ (P : ℕ)) {l : ℝ} (polynomial_rings_mem_of_mvpoly_poly_lem_170 : 2 ≤ l)
    {U : ℝ → ℝ≥0} (h_step_hyp_16730 : Measurable U) (val_fld_4958 : ∀ μ, U μ ≤ 1) {f g : ℝ → ℝ≥0} (hfm : Measurable f)
    (hgm : Measurable g) (h_step_hyp_44570 : ∀ μ, (f μ : ℝ) ≤ 3) (hg3 : ∀ μ, (g μ : ℝ) ≤ 3)
    (h_mem_hyp_2010 : ∀ e₁ e₂ : towerBound → ZMod (P : ℕ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂) →
      IsConvexMeasureExistsPred82 (P : ℕ) (fun i => ((convexMeasureDef_106 i : ℕ) : ℤ))
               (fun v => l.toNNReal • w.zmod_eq_of_measurable_lem_2 P U fun ω => e₁ ω + ((convexMeasureDef_106 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
        l.toNNReal • (w.zmod_eq_of_measurable_lem_2 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.zmod_eq_of_measurable_lem_2 P g (fun ω => e₁ ω + 2 * e₂ ω)))
    {E₆ E' : towerBound → ZMod ((P : ℕ) ^ 1)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₆ E')) {y : Fin 3 → w.A.M.F} {d : Fin 3 → ℝ}
    (hy : ∀ v, dist (w.A.primeDef_126 P (y v)) (w.ideal_mem_of_mvpoly_poly_lem P 1 (fun (_ : Unit) => convexMeasureDef_644 U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - convexMeasureDef_106 v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω)) ≤ d v)
    {IsPolynomialRingsLtPred96 : w.A.M.F} {δ : ℝ}
    (hF : ∀ nd : Fin 3 → OnePoint (PrimeZmodPrimeStruct P), Function.Injective nd →
      (∀ v, mvpolyPolySumDef_34 (MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v)) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) → ∀ s : OnePoint (PrimeZmodPrimeStruct P), s ∉ Set.range nd →
      (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : PrimeZmodPrimeStruct P) = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : PrimeZmodPrimeStruct P) →
      ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F,
        dist (w.A.primeDef_126 P IsPolynomialRingsLtPred96) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (w.A.primeDef_126 P (l.toNNReal • y v)) (z (nd v)) + 2 * ((3 : ℕ) : ℝ) + δ + |∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem|) :
    dist (w.A.primeDef_126 P (l⁻¹.toNNReal • IsPolynomialRingsLtPred96))
        (w.ideal_mem_of_mvpoly_poly_lem P 1 (Sum.elim (fun (_ : Unit) => convexMeasureDef_644 f) (fun (_ : Unit) => convexMeasureDef_644 g))
          (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))) ≤
      ∑ v, d v + (6 + δ) / l := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  set χ : ZMod ((P : ℕ) ^ 1) ≃+* ZMod (P : ℕ) := ZMod.ringEquivCongr (pow_one (P : ℕ)) with hχ
  have h_step_hyp_27402 : ∀ x : ZMod ((P : ℕ) ^ 1), zmodZmodDef_58 (P : ℕ) 0 x = χ x := by
    intro x
    rw [zmod_eq_lem_938 (p := (P : ℕ)) (n := 0) x]
    exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod (P : ℕ)))
      (χ : ZMod ((P : ℕ) ^ 1) →+* ZMod (P : ℕ))) x
  set e₁ : towerBound → ZMod (P : ℕ) := fun ω => χ (E₆ ω - 6 * E' ω) with he₁
  set e₂ : towerBound → ZMod (P : ℕ) := fun ω => χ (E' ω) with he₂
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂) := by
    let g : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod (P : ℕ) × ZMod (P : ℕ) :=
      { toFun := fun x => (χ (x.1 - 6 * x.2), χ x.2)
        invFun := fun x => (χ.symm x.1 + 6 * χ.symm x.2, χ.symm x.2)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
    exact hE.comp (convex_measure_eq_lem_4216 g)
  have h_step_hyp_45128 : ∀ k : ℕ, k ≤ 6 → ∀ ω,
      zmodZmodDef_58 (P : ℕ) 0 (E₆ ω - ((6 - k : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) = e₁ ω + (k : ZMod (P : ℕ)) * e₂ ω := by
    intro k hk ω
    rw [h_step_hyp_27402]
    simp only [he₁, he₂, Nat.cast_sub hk, map_sub, map_mul, map_natCast, map_ofNat]
    ring
  have h_val_hyp_232 : ∀ ω, zmodZmodDef_58 (P : ℕ) 0 (E₆ ω) = e₁ ω + 6 * e₂ ω := by
    intro ω
    rw [h_step_hyp_27402]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have htwo : ∀ ω, zmodZmodDef_58 (P : ℕ) 0 (E₆ ω - 4 * E' ω) = e₁ ω + 2 * e₂ ω := by
    intro ω
    rw [h_step_hyp_27402]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have h_step_hyp_63470 : ∀ c : ZMod ((P : ℕ) ^ 1), MatrixLinearNs1134 fun ω => E₆ ω - c * E' ω := by
    intro c
    have h := MatrixLinearNs1712.matrix_linear_eq_lem_9026 hE (-c)
    have e : (fun ω => E₆ ω - c * E' ω) = fun ω => E₆ ω + -c * E' ω := by
      funext ω; ring
    rw [e]; exact h
  have hn3 : ∀ v : Fin 3, convexMeasureDef_106 v ≤ 6 := by
    intro v; fin_cases v <;> simp [convexMeasureDef_106]
  have h_cont_hyp_126 : ∀ v : Fin 3, w.ideal_mem_of_mvpoly_poly_lem P 1 (fun (_ : Unit) => convexMeasureDef_644 U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - convexMeasureDef_106 v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) =
        w.zmod_eq_of_measurable_lem_2 P U (fun ω => e₁ ω + ((convexMeasureDef_106 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
    intro v
    rw [CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_10, CombinatoricsGraphNs232.convex_measure_eq_of_measurable_prime_lem_6 w h_step_hyp_8564 h_step_hyp_16730 ⟨1, val_fld_4958⟩ (h_step_hyp_63470 _)]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    exact h_step_hyp_45128 _ (hn3 v) ω
  have h_le_hyp_3424 : ∀ μ, f μ ≤ 3 := fun μ => by exact_mod_cast h_step_hyp_44570 μ
  have h_le_hyp_15086 : ∀ μ, g μ ≤ 3 := fun μ => by exact_mod_cast hg3 μ
  have hT : w.ideal_mem_of_mvpoly_poly_lem P 1 (Sum.elim (fun (_ : Unit) => convexMeasureDef_644 f) (fun (_ : Unit) => convexMeasureDef_644 g))
        (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω)) =
      w.zmod_eq_of_measurable_lem_2 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.zmod_eq_of_measurable_lem_2 P g (fun ω => e₁ ω + 2 * e₂ ω) := by
    rw [CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_40]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [CombinatoricsGraphNs232.convex_measure_eq_of_measurable_prime_lem_6 w h_step_hyp_8564 hfm ⟨3, h_le_hyp_3424⟩ (MatrixLinearNs1134.computable_eq_lem_10 hE),
      CombinatoricsGraphNs232.convex_measure_eq_of_measurable_prime_lem_6 w h_step_hyp_8564 hgm ⟨3, h_le_hyp_15086⟩ (h_step_hyp_63470 4)]
    have h_step_hyp_53056 : (zmodZmodDef_58 (P : ℕ) 0 ∘ E₆) = fun ω => e₁ ω + 6 * e₂ ω := funext h_val_hyp_232
    have norm_le_lem_26 : (zmodZmodDef_58 (P : ℕ) 0 ∘ fun ω => E₆ ω - 4 * E' ω) = fun ω => e₁ ω + 2 * e₂ ω := funext htwo
    rw [h_step_hyp_53056, norm_le_lem_26]
  set nd : Fin 3 → OnePoint (PrimeZmodPrimeStruct P) := fun v => ((((convexMeasureDef_106 v : ℕ) : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) with hnd
  set convexMeasureDef_462 : Fin 3 → (w.A.res P).M.F :=
    fun v => l.toNNReal • w.zmod_eq_of_measurable_lem_2 P U fun ω => e₁ ω + ((convexMeasureDef_106 v : ℕ) : ZMod (P : ℕ)) * e₂ ω with val_fld_5684
  have hinj : Function.Injective nd := OnePoint.coe_injective.comp (inj_zmod_mem_lem h_step_hyp_8564)
  set z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := fun x => convexMeasureDef_462 (Function.invFun nd x) with h_step_hyp_5108
  have witt_subspace_prop_lem_538 : ∀ v, z (nd v) = convexMeasureDef_462 v := by
    intro v
    show convexMeasureDef_462 (Function.invFun nd (nd v)) = convexMeasureDef_462 v
    rw [Function.leftInverse_invFun hinj v]
  have artin_galois_le_lem_3434 : ∀ v, mvpolyPolySumDef_34 (MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v)) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0 := by
    intro v
    simp [mvpolyPolySumDef_34, MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred, ConvexMeasureNs2026.IsConvexMeasureExistsPred2, hnd]
  have h_eq_hyp_5288 : (((6 : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) ∉ Set.range nd := by
    rintro ⟨v, core_arithmetic_eq_lem_15176⟩
    have h1 : (((convexMeasureDef_106 v : ℕ) : ℤ) : PrimeZmodPrimeStruct P) = ((6 : ℤ) : PrimeZmodPrimeStruct P) := OnePoint.coe_injective core_arithmetic_eq_lem_15176
    have h3 : (((6 - ((convexMeasureDef_106 v : ℕ) : ℤ)) : ℤ) : PrimeZmodPrimeStruct P) = 0 := by
      rw [Int.cast_sub, ← h1, sub_self]
    rw [CharP.intCast_eq_zero_iff (PrimeZmodPrimeStruct P) (P : ℕ)] at h3
    have h_log_le_hyp_782 : convexMeasureDef_106 v ≤ 3 := by fin_cases v <;> simp [convexMeasureDef_106]
    have hpos : (0 : ℤ) < 6 - ((convexMeasureDef_106 v : ℕ) : ℤ) := by omega
    have hle := Int.le_of_dvd hpos h3
    have hP : (7 : ℤ) ≤ ((P : ℕ) : ℤ) := by exact_mod_cast h_step_hyp_8564
    omega
  have matrix_linear_exists_lem_288 : (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (((6 : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : PrimeZmodPrimeStruct P) =
      (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (((6 : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : PrimeZmodPrimeStruct P) := by
    simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  have h_step_hyp_11026 := hF nd hinj artin_galois_le_lem_3434 _ h_eq_hyp_5288 matrix_linear_exists_lem_288 z
  have hinf : convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z (((6 : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) =
      l.toNNReal • (w.zmod_eq_of_measurable_lem_2 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.zmod_eq_of_measurable_lem_2 P g (fun ω => e₁ ω + 2 * e₂ ω)) := by
    rw [hnd, MatrixLinearNs1712.matrix_linear_eq_of_prime_lem_36 P convexMeasureDef_462 z witt_subspace_prop_lem_538]
    exact h_mem_hyp_2010 e₁ e₂ h_step_hyp_18170
  rw [hinf] at h_step_hyp_11026
  have hsum : ∑ v, dist (w.A.primeDef_126 P (l.toNNReal • y v)) (z (nd v)) ≤ l * ∑ v, d v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [witt_subspace_prop_lem_538]
    simp only [val_fld_5684]
    rw [← h_cont_hyp_126 v, MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, Real.coe_toNNReal _ h_ne_zero_hyp_608.le]
    exact mul_le_mul_of_nonneg_left (hy v) h_ne_zero_hyp_608.le
  have h_eq_hyp_8354 : ∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [witt_subspace_prop_lem_538]
    simp only [val_fld_5684]
    rw [← h_cont_hyp_126 v, FilteredRingGrading.integral_le_lem_12,
      w.convex_measure_eq_zero_of_zmod_lem_16 P h_step_hyp_8564 (fun _ => convex_measure_prop_of_measurable_lem_30 h_step_hyp_16730 ⟨1, val_fld_4958⟩) (MatrixLinearNs1712.witt_subspace_eq_of_zmod_lem_30 (h_step_hyp_63470 _)), mul_zero]
  rw [h_eq_hyp_8354, abs_zero, add_zero] at h_step_hyp_11026
  have hinv : l⁻¹.toNNReal * l.toNNReal = 1 := by
    rw [← Real.toNNReal_mul (inv_nonneg.mpr h_ne_zero_hyp_608.le), inv_mul_cancel₀ h_ne_zero_hyp_608.ne', Real.toNNReal_one]
  have h_step_hyp_16948 : w.zmod_eq_of_measurable_lem_2 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.zmod_eq_of_measurable_lem_2 P g (fun ω => e₁ ω + 2 * e₂ ω) =
      l⁻¹.toNNReal • (l.toNNReal • (w.zmod_eq_of_measurable_lem_2 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
        w.zmod_eq_of_measurable_lem_2 P g (fun ω => e₁ ω + 2 * e₂ ω))) := by
    rw [smul_smul, hinv, one_smul]
  rw [hT, h_step_hyp_16948, MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, Real.toNNReal_inv, NNReal.coe_inv,
    Real.coe_toNNReal _ h_ne_zero_hyp_608.le]
  have key : dist (w.A.primeDef_126 P IsPolynomialRingsLtPred96) (l.toNNReal • (w.zmod_eq_of_measurable_lem_2 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
      w.zmod_eq_of_measurable_lem_2 P g (fun ω => e₁ ω + 2 * e₂ ω))) ≤ l * ∑ v, d v + (6 + δ) := by
    have core_arithmetic_eq_lem_23628 : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
    linarith
  calc l⁻¹ * dist (w.A.primeDef_126 P IsPolynomialRingsLtPred96) _ ≤ l⁻¹ * (l * ∑ v, d v + (6 + δ)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr h_ne_zero_hyp_608.le)
    _ = ∑ v, d v + (6 + δ) / l := by field_simp

end ConvexMeasureNs490

end AnalyticZeroFree
