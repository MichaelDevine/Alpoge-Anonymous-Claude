module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618
import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreLogCardLe
import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart6
import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart11
import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodExists30
import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreConvexMeasureEq
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart4
import Proofs.ConvexMeasure.CombinatoricsGraphNs618SplitZmodZmodLt
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart24
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbelianHeightsMemPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.drop {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → 𝓞 L}
    {V' : σ' → towerBound → 𝓞 L} (ht : w.ArtinGaloisNs2378 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V'))
    (ha : w.ArtinGaloisNs2378 ω S n a V)
    (hind : ∀ P ∈ ω.S, ∃ (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (E' : σ' → towerBound → ZMod ((P : ℕ) ^ n)),
      w.CombinatoricsGraphNs150 P n (tau_2 S) (Sum.elim E E') (Sum.elim V V') ∧
        Indep (fun o α => E' α o) (mvpoly_poly_eq_lem_28 (fun o α => V α o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : w.ConvexMeasureNs1088 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') B e) :
    w.ConvexMeasureNs1088 ω S n a V (B + S ^ 30) (e + 1 / S) := by
  classical
  obtain ⟨hS0, val_fld_2938, h_le_hyp_64, h_le_hyp_576, val_fld_3972, h_step_hyp_33530, h_dvd_hyp_186, h_step_hyp_58986⟩ := convex_measure_le_lem_2530 hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hc : w.artinGaloisDef_1328 ≤ S := le_trans (le_self_pow₀ (by linarith [w.val_fld_6436.hundred]) (by norm_num)) hreg.2.2
  have polyCoeffSumDef_2 : w.artinGaloisDef_1328 ≤ G ^ 2 := by
    have : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, hfy⟩ := h
  have h_step_hyp_29060 : Loc (fun o α => V α o) := Loc.coreArithmeticDef_34 ha.1
  have h_le_hyp_2896 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have val_fld_4070 : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h_step_hyp_63332 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, -, h_step_hyp_56812⟩ := w.convex_measure_prop_of_log_sqrt_lem_2 ω hreg.2.1 (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) h_le_hyp_64 polyCoeffSumDef_2 h_le_hyp_576
    (by linarith) (R := S ^ 3) (B := B) val_fld_3972 (by linarith) h_step_hyp_29060 hy val_fld_4070 (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) h_step_hyp_58986
  choose! E E' h_step_hyp_336 using hind
  have hu' : w.IsRat u (S ^ 3 + S⁻¹ ^ 9 / 2) (B + S ^ 30) :=
    hu.mono le_rfl (by have := AnalyticZeroFree.Field.Quantitative.log_le_lem_1400 w hS hc val_fld_2938 hreg.1.2.2.1 hN2; linarith)
  have h_le_hyp_8702 : 0 ≤ tau_2 S := by unfold tau_2; positivity
  have h_step_hyp_52822 : S ^ 3 + S⁻¹ ^ 9 / 2 ≤ S ^ 7 := by
    have h1 : S ^ 3 * 2 ≤ S ^ 7 := by
      have : S ^ 7 = S ^ 3 * S ^ 4 := by ring
      rw [this]
      have : (2 : ℝ) ≤ S ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show (2:ℝ) ≤ S by linarith) 4]
      nlinarith [pow_pos hS0 3]
    have h2 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ (by linarith)
    linarith
  refine w.convex_measure_prop_of_prime_sum_lem_2 hreg ha hu' h_step_hyp_52822 E (fun P hP => ?_) core_arithmetic_eq_zero_lem_46 (by linarith) hfe ?_
  · obtain ⟨hH, -⟩ := h_step_hyp_336 P hP
    exact ⟨(convex_measure_eq_of_zmod_lem_658 hH.1).1, fun α => (hH.2 (Sum.inl α)).trans (by linarith)⟩
  · have hε : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2 ≤ S⁻¹ ^ 9 := by ring_nf; exact le_rfl
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω h_step_hyp_56812 hε fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
    obtain ⟨hH, hi⟩ := h_step_hyp_336 P hP
    obtain ⟨hst, supp_coeff_le_of_mvpoly_poly_lem_80, hnl, -⟩ := ha.2.2 P hP
    have hst' : ∀ α, ConvexMeasureNs1910 n (a' P α) := fun α => (ht.2.2 P hP).1 (Sum.inr α)
    have h_analytic_hyp_18 : w.CombinatoricsGraphNs150 P n (tau_2 S) (E P) V := ⟨(convex_measure_eq_of_zmod_lem_658 hH.1).1, fun α => hH.2 (Sum.inl α)⟩
    have h_lt_hyp_82 : ∀ α i μ, a P α i μ ≤ S.toNNReal := fun α i μ =>
      (Real.le_toNNReal_iff_coe_le (by linarith)).2 (supp_coeff_le_of_mvpoly_poly_lem_80 α i μ)
    have hτ1 : tau_2 S ≤ 1 / 4 := by
      have : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
      have : tau_2 S ≤ S⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      linarith
    have matrix_eq_lem_588 : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (m : τ → ℕ → ℝ → ℝ≥0) (F : τ → towerBound → ZMod ((P : ℕ) ^ n)),
        w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n m F = (w.core P).convexMeasureDef_4 (Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n m fun o α => F α o) :=
      fun m F => w.combinatoricsGraphDef_32.convex_measure_eq_of_prime_zmod_lem_2 h7 n m F
    set ArtinGaloisNs970 : towerBound → σ → 𝓞 L := fun o α => V α o with h_ideal_eq_hyp
    set xa := Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n (a P) fun o α => E P α o with hxa
    set xj := Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n (Sum.elim (a P) (a' P)) fun o α => Sum.elim (E P) (E' P) α o with hxj
    have h2 : absDef_484 ArtinGaloisNs970 xj = absDef_484 ArtinGaloisNs970 xa := convex_measure_eq_of_zmod_lem_588 (w.sys P h7) hst hst' hH.1 hi
    have h3 : dist xa (absDef_484 ArtinGaloisNs970 xa) ≤
        4 * (S.toNNReal : ℝ) * Fintype.card σ * artinGaloisDef_72 (2 * tau_2 S) (n * Real.log ((P : ℕ) : ℝ)) :=
      AnalyticZeroFree.Field.Quantitative.log_card_le_of_zmod_lem_4 (w.sys P h7) w hst h_lt_hyp_82 ha.1 h_le_hyp_8702 hτ1 h_analytic_hyp_18
    have h1 := hQ xj
    have h4 := hfy P hP (Sum.elim (E P) (E' P)) hH
    beta_reduce at h4
    rw [matrix_eq_lem_588] at h4
    have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * artinGaloisDef_72 (2 * tau_2 S) (n * Real.log ((P : ℕ) : ℝ)) ≤
        S⁻¹ ^ 4 := by
      rw [Real.coe_toNNReal _ (by linarith)]
      have h_le_hyp_5262 : 0 ≤ artinGaloisDef_72 (2 * tau_2 S) (n * Real.log ((P : ℕ) : ℝ)) := Real.sqrt_nonneg _
      have core_arithmetic_le_lem_1142 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
      calc 4 * S * Fintype.card σ * artinGaloisDef_72 (2 * tau_2 S) (n * Real.log ((P : ℕ) : ℝ))
          ≤ 4 * S * S * artinGaloisDef_72 (2 * tau_2 S) (n * Real.log ((P : ℕ) : ℝ)) := by gcongr; exact ha.2.1
        _ ≤ S⁻¹ ^ 4 := convex_measure_le_lem_1186 hS (by positivity) (by linarith) core_arithmetic_le_lem_1142 hnl
    have hE := sqrt_le_lem_4 hS h_le_hyp_2896 hk
    rw [matrix_eq_lem_588]
    calc dist (w.zmodZmodDef P u) ((w.core P).convexMeasureDef_4 xa)
        ≤ dist (w.zmodZmodDef P u) ((w.core P).convexMeasureDef_4 (absDef_484 ArtinGaloisNs970 xa)) +
            dist ((w.core P).convexMeasureDef_4 (absDef_484 ArtinGaloisNs970 xa)) ((w.core P).convexMeasureDef_4 xa) := dist_triangle _ _ _
      _ = dist (w.zmodZmodDef P u) ((w.core P).convexMeasureDef_4 (absDef_484 ArtinGaloisNs970 xj)) + dist xa (absDef_484 ArtinGaloisNs970 xa) := by
          rw [h2, (w.core P).convex_measure_eq_lem_1636.dist_eq, dist_comm xa]
      _ ≤ f P + S⁻¹ ^ 2 := by linarith

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.zmod_prop_of_prime_sum_lem_2 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → 𝓞 L} (ha : w.ArtinGaloisNs2378 ω S n a V) {B e : ℝ}
    (hB : B ≤ 4 * G) (he : e ≤ 3) (h : w.ConvexMeasureNs1088 ω S n a V B e) :
    ∃ (y : w.W.M.F) (f : Nat.Primes → ℝ), w.IsRat y (S ^ 3 + 1) (B + S ^ 30) ∧
      dist y (absDef_484 (fun o α => V α o) y) ≤ 1 / S ∧ (∀ P, 0 ≤ f P) ∧ ∑ P ∈ ω.S, ω.w P * f P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ n), w.CombinatoricsGraphNs150 P n (tau_2 S) E V →
        dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E) ≤ f P := by
  classical
  obtain ⟨hS0, val_fld_2938, h_le_hyp_64, h_le_hyp_576, val_fld_3972, h_step_hyp_33530, h_dvd_hyp_186, h_step_hyp_58986⟩ := convex_measure_le_lem_2530 hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hc : w.artinGaloisDef_1328 ≤ S := le_trans (le_self_pow₀ (by linarith [w.val_fld_6436.hundred]) (by norm_num)) hreg.2.2
  have polyCoeffSumDef_2 : w.artinGaloisDef_1328 ≤ G ^ 2 := by
    have : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, hfy⟩ := h
  have h_step_hyp_29060 : Loc (fun o α => V α o) := Loc.coreArithmeticDef_34 ha.1
  have h_le_hyp_2896 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have val_fld_4070 : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h_step_hyp_63332 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, hdu, h_step_hyp_56812⟩ := w.convex_measure_prop_of_log_sqrt_lem_2 ω hreg.2.1 (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) h_le_hyp_64 polyCoeffSumDef_2 h_le_hyp_576
    (by linarith) (R := S ^ 3) (B := B) val_fld_3972 (by linarith) h_step_hyp_29060 hy val_fld_4070 (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) h_step_hyp_58986
  set ArtinGaloisNs970 : towerBound → σ → 𝓞 L := fun o α => V α o with h_ideal_eq_hyp
  set Q : Nat.Primes → Prop := fun P => ∀ x : (w.core P).W'.M.F,
    dist (w.zmodZmodDef P u) ((w.core P).convexMeasureDef_4 (absDef_484 ArtinGaloisNs970 x)) ≤
      dist (w.zmodZmodDef P y) ((w.core P).convexMeasureDef_4 x) + (S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (⌈S ^ 20⌉₊ * (S⁻¹ ^ 9 / 2)))
    with h_step_hyp_55996
  have hC : 0 ≤ S ^ 3 + 1 + S ^ 2 := by positivity
  refine ⟨u, fun P => f P + S⁻¹ ^ 2 + (if Q P then 0 else S ^ 3 + 1 + S ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · exact hu.mono (by linarith)
      (by have := AnalyticZeroFree.Field.Quantitative.log_le_lem_1400 w hS hc val_fld_2938 hreg.1.2.2.1 hN2; linarith)
  · have hK := closed_abs_eq_lem_2 (X := w.W.M.F) ArtinGaloisNs970
    calc dist u (absDef_484 ArtinGaloisNs970 u) ≤ dist u (absDef_484 ArtinGaloisNs970 y) :=
          CoreArithmeticNs176.convex_measure_le_lem_2912 (hK.1.convex_measure_eq_of_closed_lem hK.2) u (convex_measure_le_of_closed_lem hK.1 hK.2 y).1
      _ ≤ 1 / S := le_trans hdu (sqrt_le_lem_148 hS h_le_hyp_2896)
  · intro P
    have := core_arithmetic_eq_zero_lem_46 P
    beta_reduce
    split_ifs <;> positivity
  · beta_reduce
    have hm := sum_le_of_prime_lem_4 ω (f := f) (c := S⁻¹ ^ 2) hC h_step_hyp_56812
    have h_step_hyp_23802 : (S ^ 3 + 1 + S ^ 2) * (S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2) + S⁻¹ ^ 2 ≤ 1 / S := by
      have e : (S ^ 3 + 1 + S ^ 2) * (S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2) + S⁻¹ ^ 2 =
          S⁻¹ ^ 6 + S⁻¹ ^ 9 + S⁻¹ ^ 7 + S⁻¹ ^ 2 := by field_simp; ring
      rw [e]
      have matrix_linear_exists_lem_1318 : 0 < S⁻¹ := inv_pos.2 hS0
      have core_arithmetic_eq_lem_1284 : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
      have p2 : S⁻¹ ^ 2 ≤ S⁻¹ * (1 / 100) := by rw [pow_two]; exact mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_1284 matrix_linear_exists_lem_1318.le
      have matrix_linear_eq_lem_10522 : S⁻¹ ^ 6 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one matrix_linear_exists_lem_1318.le (by linarith) (by norm_num)
      have val_fld_5902 : S⁻¹ ^ 7 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one matrix_linear_exists_lem_1318.le (by linarith) (by norm_num)
      have h_eq_hyp_2622 : S⁻¹ ^ 9 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one matrix_linear_exists_lem_1318.le (by linarith) (by norm_num)
      rw [one_div]; linarith
    linarith
  · intro P hP E hE
    beta_reduce
    have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
    have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hreg.2.1 hP
    obtain ⟨hst, supp_coeff_le_of_mvpoly_poly_lem_80, hnl, -⟩ := ha.2.2 P hP
    have h4 := hfy P hP E hE
    have matrix_eq_lem_588 : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E = (w.core P).convexMeasureDef_4 (Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n (a P) fun o α => E α o) :=
      w.combinatoricsGraphDef_32.convex_measure_eq_of_prime_zmod_lem_2 h7 n (a P) E
    by_cases hq : Q P
    · rw [if_pos hq, add_zero]
      have h_lt_hyp_82 : ∀ α i μ, a P α i μ ≤ S.toNNReal := fun α i μ =>
        (Real.le_toNNReal_iff_coe_le (by linarith)).2 (supp_coeff_le_of_mvpoly_poly_lem_80 α i μ)
      have h_le_hyp_8702 : 0 ≤ tau_2 S := by unfold tau_2; positivity
      have hτ1 : tau_2 S ≤ 1 / 4 := by
        have : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
        have : tau_2 S ≤ S⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
        linarith
      set xa := Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n (a P) fun o α => E α o with hxa
      have h3 : dist xa (absDef_484 ArtinGaloisNs970 xa) ≤
          4 * (S.toNNReal : ℝ) * Fintype.card σ * artinGaloisDef_72 (2 * tau_2 S) (n * Real.log ((P : ℕ) : ℝ)) :=
        AnalyticZeroFree.Field.Quantitative.log_card_le_of_zmod_lem_4 (w.sys P h7) w hst h_lt_hyp_82 ha.1 h_le_hyp_8702 hτ1 hE
      have h1 := hq xa
      rw [matrix_eq_lem_588] at h4
      have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * artinGaloisDef_72 (2 * tau_2 S) (n * Real.log ((P : ℕ) : ℝ)) ≤
          S⁻¹ ^ 4 := by
        rw [Real.coe_toNNReal _ (by linarith)]
        have h_le_hyp_5262 : 0 ≤ artinGaloisDef_72 (2 * tau_2 S) (n * Real.log ((P : ℕ) : ℝ)) := Real.sqrt_nonneg _
        have core_arithmetic_le_lem_1142 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
        calc 4 * S * Fintype.card σ * artinGaloisDef_72 (2 * tau_2 S) (n * Real.log ((P : ℕ) : ℝ))
            ≤ 4 * S * S * artinGaloisDef_72 (2 * tau_2 S) (n * Real.log ((P : ℕ) : ℝ)) := by gcongr; exact ha.2.1
          _ ≤ S⁻¹ ^ 4 := convex_measure_le_lem_1186 hS (by positivity) (by linarith) core_arithmetic_le_lem_1142 hnl
      have val_fld_1674 := sqrt_le_lem_4 hS h_le_hyp_2896 hk
      rw [matrix_eq_lem_588]
      calc dist (w.zmodZmodDef P u) ((w.core P).convexMeasureDef_4 xa)
          ≤ dist (w.zmodZmodDef P u) ((w.core P).convexMeasureDef_4 (absDef_484 ArtinGaloisNs970 xa)) +
              dist ((w.core P).convexMeasureDef_4 (absDef_484 ArtinGaloisNs970 xa)) ((w.core P).convexMeasureDef_4 xa) := dist_triangle _ _ _
        _ = dist (w.zmodZmodDef P u) ((w.core P).convexMeasureDef_4 (absDef_484 ArtinGaloisNs970 xa)) + dist xa (absDef_484 ArtinGaloisNs970 xa) := by
            rw [(w.core P).convex_measure_eq_lem_1636.dist_eq, dist_comm xa]
        _ ≤ f P + S⁻¹ ^ 2 := by linarith
    · rw [if_neg hq]
      have hu1 : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P u) ≤ S ^ 3 + 1 := by
        unfold CombinatoricsGraphNs232.zmodZmodDef
        rw [dif_pos hSp, (w.toConvexMeasureReductionNs.convex_measure_eq_lem_1674 _ u).2]
        exact le_trans (hu.range.abs_le_lem_2132 w.W.mass).1 (by linarith)
      have hm := w.convex_measure_le_of_prime_zmod_lem_12 ha hP hE.1
      have hd : dist (w.zmodZmodDef P u) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E) ≤ norm_integral_eq_of_measurable_lem (w.zmodZmodDef P u) + norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E) := by
        have key : ∀ x z : (w.A.res P).M.F, dist x z ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem z := fun x z => by
          unfold norm_integral_eq_of_measurable_lem
          exact le_trans (dist_triangle _ 0 _) (by rw [dist_comm (0 : (w.A.res P).M.F) z])
        exact key _ _
      have := core_arithmetic_eq_zero_lem_46 P
      have : 0 ≤ S⁻¹ ^ 2 := by positivity
      linarith

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.drop {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hs : ConvexMeasureShapesNs ω S n fun P => Sum.elim (a P) (a' P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.ArtinGaloisNs1154 ω S n (Sum.elim q q')) {B e : ℝ} (hB : B ≤ 4 * G)
    (he : e ≤ 3) (h : w.ConvexMeasureNs74 ω S n (fun P => Sum.elim (a P) (a' P)) β (Sum.elim q q') B e) :
    w.ConvexMeasureNs74 ω S n a β q (B + S ^ 30) (e + 1 / S) := by
  classical
  intro X hX
  have hS : 100 ≤ S := hreg.1.1
  obtain ⟨hst, hcard, hnl⟩ := hs
  have h_card_lt_hyp_8 : (Fintype.card σ : ℝ) ≤ S := by
    refine le_trans ?_ hcard
    rw [Fintype.card_sum]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _)]
  have h_step_hyp_20624 : ConvexMeasureShapesNs ω S n a :=
    ⟨fun P hP => ⟨fun α => (hst P hP).1 (Sum.inl α), fun α m μ => (hst P hP).2 (Sum.inl α) m μ⟩, h_card_lt_hyp_8, hnl⟩
  have h_mem_hyp_18 : w.ArtinGaloisNs1154 ω S n q := fun α => hq (Sum.inl α)
  obtain ⟨Y, hY, hYX⟩ := sum_eq_zero_of_submodule_card_lem ((α : σ') → convexMeasureDef_696 w.D (q' α)) hX.1
  set h_witt_hyp : (γ : σ ⊕ σ') → towerBound → convexMeasureDef_696 w.D (Sum.elim q q' γ) := fun γ =>
    Sum.rec (motive := fun γ => towerBound → convexMeasureDef_696 w.D (Sum.elim q q' γ)) (fun α => X α) (fun α o => Y o α) γ with h_step_hyp_25760
  have hU : MatrixLinearNs1134 fun o γ => h_witt_hyp γ o := by
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (convex_measure_iff_lem_102.2 ⟨hX, hY, hYX.symm⟩)
      (Equiv.sumPiEquivProdPi fun γ => convexMeasureDef_696 w.D (Sum.elim q q' γ)).symm
    convert this using 1
    funext o γ
    cases γ <;> rfl
  have matrix_eq_zero_lem_168 := h h_witt_hyp hU
  set V : σ → towerBound → 𝓞 L := fun α o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α o) with hV
  set V' : σ' → towerBound → 𝓞 L := fun α o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (Y o α) with hV'
  have h_exp_le_hyp_62 : (fun γ o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (h_witt_hyp γ o)) = Sum.elim V V' := by
    funext γ
    cases γ <;> rfl
  have h_step_hyp_16600 : (fun γ => w.artinGaloisDef_1058 β (h_witt_hyp γ)) = Sum.elim V V' := h_exp_le_hyp_62
  rw [h_exp_le_hyp_62] at matrix_eq_zero_lem_168
  have htJ : w.ArtinGaloisNs2378 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') := by
    have := AnalyticZeroFree.Field.Quantitative.artin_galois_prop_lem_3100 w (β := β) (by linarith) hreg.2.1 ⟨hst, hcard, hnl⟩ hq hU
    rwa [h_step_hyp_16600] at this
  have htA : w.ArtinGaloisNs2378 ω S n a V := AnalyticZeroFree.Field.Quantitative.artin_galois_prop_lem_3100 w (β := β) (by linarith) hreg.2.1 h_step_hyp_20624 h_mem_hyp_18 hX
  refine CombinatoricsGraphNs232.ConvexMeasureNs1088.drop hreg htJ htA ?_ hB he matrix_eq_zero_lem_168
  intro P hP
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hreg.2.1 hP
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h_eq_hyp_5914 : ∀ γ, 4 * ((((P : ℕ) ^ n : ℕ)) : ℝ) * S ^ 20 ≤ Sum.elim q q' γ := fun γ => by
    push_cast; exact (hq γ).2 P hP
  have hm : ∀ γ, (P : ℕ) ^ n ≤ Sum.elim q q' γ := fun γ => by
    have h1 := h_eq_hyp_5914 γ
    have h_le_hyp_11598 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have h0 : (0 : ℝ) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) := Nat.cast_nonneg _
    exact_mod_cast (show ((((P : ℕ) ^ n : ℕ)) : ℝ) ≤ Sum.elim q q' γ by nlinarith)
  obtain ⟨Θ, h_exists_hyp_50, h_le_hyp_2786, h_le_hyp_3946, E, Q, dec, -, h_exists_hyp_268, h_le_hyp_1350, h_step_hyp_48452, h_step_hyp_49338⟩ :=
    AnalyticZeroFree.Field.Quantitative.zmod_exists_lem_30 w (β := β) hX hY.1 hYX.symm hSp (n := n) fun α => hm (Sum.inl α)
  letI := h_exists_hyp_50
  letI := h_le_hyp_2786
  letI := h_le_hyp_3946
  have h_coeff_hyp_8 : MatrixLinearNs1134 fun o α => E α o := convex_measure_eq_lem_4390 h_le_hyp_1350
  have h_step_hyp_31650 : Indep (fun o α => Y o α) (mvpoly_poly_eq_lem_28 (fun o α => X α o) (fun o α => E α o)) :=
    h_step_hyp_48452.symm.mono (fun o o' h => h) fun o o' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
  obtain ⟨witt_fld, h_step_hyp_47642, h_step_hyp_4342, h_step_hyp_35666, E', Q', matrix_linear_eq_zero_lem_1628, -, h_step_hyp_51786, h_step_hyp_60454, h_step_hyp_21348, h_step_hyp_37208⟩ :=
    AnalyticZeroFree.Field.Quantitative.zmod_exists_lem_30 w (β := β) (X := fun α o => Y o α) hY (hX.1.mvpoly_poly_eq_lem_28 h_coeff_hyp_8.1) h_step_hyp_31650 hSp (n := n)
      fun α => hm (Sum.inr α)
  letI := h_step_hyp_47642
  letI := h_step_hyp_4342
  letI := h_step_hyp_35666
  have h_step_hyp_1980 : MatrixLinearNs1134 fun o α => E' α o := convex_measure_eq_lem_4390 h_step_hyp_60454
  have h_step_hyp_53998 : IsConvexMeasureEqPred184 (fun o α => E' α o)
      (fun o => ((fun α => Y o α), (fun α => E' α o), (fun α => Q' α o))) := fun o o' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2.1
  have h_step_hyp_45422 : Indep (fun o α => E α o) (fun o α => E' α o) :=
    (h_step_hyp_21348.mono h_step_hyp_53998 fun o o' h => congrArg Prod.snd h).symm
  refine ⟨E, E', ⟨convex_measure_eq_of_zmod_lem_472 h_coeff_hyp_8 h_step_hyp_1980 h_step_hyp_45422, ?_⟩, ?_⟩
  · rintro (α | α)
    · refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 (B := fun o => X α o ≠ dec α (E α o, Q α o)) fun o ho heq => ho ?_)
        ((h_step_hyp_49338 α).trans (convex_measure_le_lem_3582 hS (h_eq_hyp_5914 (Sum.inl α))))
      show E α o = w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α o))
      rw [heq, h_exists_hyp_268]
    · refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 (B := fun o => Y o α ≠ matrix_linear_eq_zero_lem_1628 α (E' α o, Q' α o)) fun o ho heq => ho ?_)
        ((h_step_hyp_37208 α).trans (convex_measure_le_lem_3582 hS (h_eq_hyp_5914 (Sum.inr α))))
      show E' α o = w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (Y o α))
      rw [heq, h_step_hyp_51786]
  · refine h_step_hyp_21348.mono h_step_hyp_53998 fun o o' h => ?_
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨?_, h.2⟩
    funext α
    show core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α o) = core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α o')
    rw [congrFun h.1 α]

end AnalyticZeroFree.Field.Quantitative
