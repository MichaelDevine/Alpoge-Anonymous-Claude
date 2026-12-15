module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart110
public import Proofs.ArtinGalois.SchemesCurvesNs564Star
public import Proofs.ArtinGalois.SchemesCurvesNs564IdealNormIdeal
public import Proofs.CoreArithmetic.CoreArithmeticNs2344AbsLe872
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisStruct138
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.CoreArithmetic.ArtinGaloisNs2056CardLe818
public import Proofs.ArtinGalois.ArtinGaloisNs2056ArtinGaloisEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem prime_exists_lem (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → ArtinGaloisNs950 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.CoreArithmeticNs114 m r₁ F → E.CoreArithmeticNs114 m r₂ F' → E.IsArtinGaloisNeZeroPred16 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.SchemesCurvesNs40 m (r₁ + r₂) Q →
      E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, ConvexMeasureNs1540 E.w E.sc m (q z)) → E.IsArtinGaloisPropPred54 X → j₁ < E.CoreArithmeticNs2718 → j₂ < E.CoreArithmeticNs2718 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ b b' : ℕ,
      (∀ a : 𝓞 L, ∃ s : PrimeZmodPrimeStruct E.p.1.P,
        s ^ ((E.p.1.P : ℕ) ^ b) = E.p.1.ι (τ • a) ∧ s ^ ((E.p.1.P : ℕ) ^ b') = E.p.1.ι (τ' • a)) ∧
      max (((E.p.1.P : ℕ) : ℝ) ^ b * (E.expDef_24 j₁ * Real.exp E.artinGaloisDef_610)) (((E.p.1.P : ℕ) : ℝ) ^ b' * (E.expDef_24 j₂ * Real.exp E.artinGaloisDef_610)) ≤
        (Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) : ℝ) / 2 * min (((E.p.1.P : ℕ) : ℝ) ^ b * E.expDef_24 j₁) (((E.p.1.P : ℕ) : ℝ) ^ b' * E.expDef_24 j₂) ∧
      (((E.p.1.P : ℕ) : ℝ) ^ b * (E.expDef_24 j₁ * Real.exp E.artinGaloisDef_610) ≤ Real.exp (-E.g.η) * (((E.p.1.P : ℕ) : ℝ) ^ b' * E.expDef_24 j₂) ∨
        ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.expDef_24 j₂ * Real.exp E.artinGaloisDef_610) ≤ Real.exp (-E.g.η) * (((E.p.1.P : ℕ) : ℝ) ^ b * E.expDef_24 j₁)) ∧
      ((E.p.1.P : ℕ) : ℝ) ^ b ≤ E.Z ^ 3 ∧ ((E.p.1.P : ℕ) : ℝ) ^ b' ≤ E.Z ^ 3 ∧
      E.expDef_24 j₁ * Real.exp E.artinGaloisDef_610 ≤ E.g.β * E.Z ^ 2 ∧ E.expDef_24 j₂ * Real.exp E.artinGaloisDef_610 ≤ E.g.β * E.Z ^ 2 ∧
      0 ≤ E.g.β ∧ 0 < E.g.η ∧ E.g.η⁻¹ ≤ E.Z ∧ E.g.η ≤ 1 := by
  intro κ
  refine ⟨0, ?_⟩
  intro E _ ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _ _ _ _ _ hC hC' h_step_hyp_47320 _ htx _ ht _ _ _ _ _ _ _ _
    hj₁ hj₂ hF hF' det_exists_lem_30
  obtain ⟨f, hf1, h_card_hyp_60⟩ := card_le_lem_818 E.p.1
  have hnorm : Ideal.absNorm E.p.1.prime_eventually_lem = E.P ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact h_card_hyp_60
  obtain ⟨h_step_hyp_39358, h_nat_deg_hyp_6⟩ := SchemesCurvesNs564.card_le_of_ideal_norm_ideal_lem E f hnorm
  obtain ⟨c', hc'⟩ := SchemesCurvesNs564.artin_galois_eq_lem_2482 E τ τ' det_exists_lem_30
  have hi : i + 1 ≤ r₁ := by have := (ht x).1; rw [htx] at this; exact this
  have hj : j + 1 ≤ r₂ := by have := (ht x).2; rw [htx] at this; exact this
  have hpos₁ : F r₁ τ j₁ ≠ 0 := by
    have h1 : F (i + 1) τ j₁ = F i τ j₁ + 1 := by rw [hF, Function.update_self, Function.update_self]
    have := matrix_linear_le_lem_1662 E hC τ j₁ (i + 1) r₁ hi le_rfl
    omega
  have hpos₂ : F' r₂ τ' j₂ ≠ 0 := by
    have h1 : F' (j + 1) τ' j₂ = F' j τ' j₂ + 1 := by rw [hF', Function.update_self, Function.update_self]
    have := matrix_linear_le_lem_1662 E hC' τ' j₂ (j + 1) r₂ hj le_rfl
    omega
  have coeff_ne_zero_of_val_lem : ¬ ((f * E.m₁ : ℕ) : ℤ) ∣ (j₁ : ℤ) - j₂ - c' * E.m₁ := by
    intro hd
    exact h_step_hyp_47320 (τ, j₁) (τ', j₂) hj₁ hj₂ hpos₁ hpos₂ (by rw [hc']; exact convex_measure_eq_of_exp_lem_12 E h_step_hyp_39358 τ c' j₁ j₂ hj₁ hj₂ hd)
  have h_step_hyp_29356 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.core_arithmetic_le_lem_6742
  have h_lt_hyp_200 : (0 : ℝ) < ((E.p.1.P : ℕ) : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by linarith
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  have hη := E.g.val_fld_6058
  have hβ := E.g.val_fld_5168
  have hN₁ : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.prop_fld_1156
  have hm₁ : (1 : ℝ) ≤ E.m₁ := by exact_mod_cast E.prop_fld_324
  have h_log_le_hyp_12 : Real.log ((E.p.1.P : ℕ) : ℝ) = E.N₁ * E.m₁ * E.g.η := E.IsConvexMeasureLePred64.symm
  have h_step_hyp_24038 : ∀ n : ℕ, ((E.p.1.P : ℕ) : ℝ) ^ n = Real.exp (n * (E.N₁ * E.m₁ * E.g.η)) := by
    intro n; rw [← h_log_le_hyp_12, Real.exp_nat_mul, Real.exp_log h_lt_hyp_200]
  have h_le_hyp_3118 : (E.g.K : ℝ) = E.N₁ * E.CoreArithmeticNs2718 := by exact_mod_cast E.matrix_linear_eq_lem_10742
  have hK : Real.exp (E.N₁ * E.CoreArithmeticNs2718 * E.g.η) ≤ E.Z := by have := E.exp_le_of_log_lem_10; rwa [h_le_hyp_3118] at this
  have hPf : ((E.p.1.P : ℕ) : ℝ) ^ f ≤ E.Z := le_trans (pow_le_pow_right₀ hP1 h_nat_deg_hyp_6) E.pow_le
  have hPK : ((E.p.1.P : ℕ) : ℝ) ^ (E.CoreArithmeticNs2718 / E.m₁) ≤ E.Z := by
    rw [h_step_hyp_24038]
    refine le_trans (Real.exp_le_exp.2 ?_) hK
    have h0 : ((E.CoreArithmeticNs2718 / E.m₁ : ℕ) : ℝ) * E.m₁ ≤ E.CoreArithmeticNs2718 := by exact_mod_cast Nat.div_mul_le_self _ _
    have h := mul_le_mul_of_nonneg_right h0 (le_of_lt (mul_pos (by linarith : (0 : ℝ) < E.N₁) hη))
    calc ((E.CoreArithmeticNs2718 / E.m₁ : ℕ) : ℝ) * (E.N₁ * E.m₁ * E.g.η) = ((E.CoreArithmeticNs2718 / E.m₁ : ℕ) : ℝ) * E.m₁ * (E.N₁ * E.g.η) := by ring
      _ ≤ E.CoreArithmeticNs2718 * (E.N₁ * E.g.η) := h
      _ = E.N₁ * E.CoreArithmeticNs2718 * E.g.η := by ring
  obtain ⟨b, b', h_ne_zero_hyp_1932, hD0, val_fld_5152, hb, hb'⟩ := CoreArithmeticNs2344.abs_le_lem_872 (E.p.1.P : ℕ) E.m₁ f E.CoreArithmeticNs2718 c' j₁ j₂ E.Z
    (by have := E.core_arithmetic_le_lem_6742; omega) hf1 E.prop_fld_324 hj₁ hj₂ hPf hPK coeff_ne_zero_of_val_lem
  have h_log_le_hyp_340 : Real.log 4 + 1 / 25 ≤ Real.log 5 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    norm_num at h
    linarith
  have h_log_le_hyp_508 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have h_log_eq_hyp_6 := Real.log_two_gt_d9
  have h_log_le_hyp_320 : Real.log 5 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_le_log (by norm_num) h_step_hyp_29356
  have hfR : (1 : ℝ) ≤ f := by exact_mod_cast hf1
  have h_le_hyp_7922 : Real.log 5 ≤ f * (E.N₁ * E.m₁ * E.g.η) := by
    rw [← h_log_le_hyp_12]
    have := mul_le_mul_of_nonneg_right hfR (le_trans (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)) h_log_le_hyp_320)
    linarith
  have h_eq_hyp_4 : E.artinGaloisDef_610 + E.g.η = E.N₁ * E.g.η := by unfold SchemesCurvesNs564.artinGaloisDef_610; ring
  have h_le_hyp_13104 : E.artinGaloisDef_610 ≤ 1 / 50 := by linarith [E.prop_fld_1272]
  have h_card_le_hyp_260 : (Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) : ℝ) = Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) := by
    rw [h_card_hyp_60]; push_cast; rw [h_step_hyp_24038]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ n combinatoricsGraphDef_306 : ℕ, ((E.p.1.P : ℕ) : ℝ) ^ n * E.expDef_24 combinatoricsGraphDef_306 =
      E.g.β * Real.exp (E.N₁ * E.g.η * ((combinatoricsGraphDef_306 + n * E.m₁ : ℕ) : ℝ)) := by
    intro n combinatoricsGraphDef_306
    rw [h_step_hyp_24038, SchemesCurvesNs564.expDef_24, mul_left_comm, ← Real.exp_add]
    congr 2
    push_cast; ring
  have key : ∀ X Y : ℝ, X - Y ≤ f * (E.N₁ * E.m₁ * E.g.η) / 2 →
      E.g.β * Real.exp X * Real.exp E.artinGaloisDef_610 ≤
        Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * (E.g.β * Real.exp Y) := by
    intro X Y hXY
    have h2 : Real.exp X * Real.exp E.artinGaloisDef_610 * 2 ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) * Real.exp Y := by
      rw [← Real.exp_add, ← Real.exp_add]
      calc Real.exp (X + E.artinGaloisDef_610) * 2 = Real.exp (X + E.artinGaloisDef_610 + Real.log 2) := by
            rw [Real.exp_add (X + E.artinGaloisDef_610), Real.exp_log (by norm_num)]
        _ ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η) + Y) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp X * Real.exp E.artinGaloisDef_610 ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * Real.exp Y := by
      linarith
    calc E.g.β * Real.exp X * Real.exp E.artinGaloisDef_610 = E.g.β * (Real.exp X * Real.exp E.artinGaloisDef_610) := by ring
      _ ≤ E.g.β * (Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * Real.exp Y) :=
          mul_le_mul_of_nonneg_left h3 hβ.le
      _ = _ := by ring
  have core_arithmetic_eq_of_matrix_lem_356 : ∀ X Y : ℝ, X + E.artinGaloisDef_610 ≤ -E.g.η + Y →
      E.g.β * Real.exp X * Real.exp E.artinGaloisDef_610 ≤ Real.exp (-E.g.η) * (E.g.β * Real.exp Y) := by
    intro X Y hXY
    have h3 : Real.exp X * Real.exp E.artinGaloisDef_610 ≤ Real.exp (-E.g.η) * Real.exp Y := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 hXY
    calc E.g.β * Real.exp X * Real.exp E.artinGaloisDef_610 = E.g.β * (Real.exp X * Real.exp E.artinGaloisDef_610) := by ring
      _ ≤ E.g.β * (Real.exp (-E.g.η) * Real.exp Y) := mul_le_mul_of_nonneg_left h3 hβ.le
      _ = _ := by ring
  have h_le_hyp_866 : 2 * |((j₁ + b * E.m₁ : ℕ) : ℝ) - ((j₂ + b' * E.m₁ : ℕ) : ℝ)| ≤ (f : ℝ) * E.m₁ := by
    have := val_fld_5152; push_cast at this ⊢; exact_mod_cast this
  obtain ⟨hlo, hhi⟩ := abs_le.1 (show |((j₁ + b * E.m₁ : ℕ) : ℝ) - ((j₂ + b' * E.m₁ : ℕ) : ℝ)| ≤ f * E.m₁ / 2 by
    linarith)
  have ha : 0 ≤ (E.N₁ : ℝ) * E.g.η := by positivity
  have core_arithmetic_eq_lem_3242 : E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ) - E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ) ≤
      f * (E.N₁ * E.m₁ * E.g.η) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hhi ha]
  have has_deriv_eq_lem_62 : E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ) - E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ) ≤
      f * (E.N₁ * E.m₁ * E.g.η) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hlo ha]
  have hF0 : 0 ≤ f * (E.N₁ * E.m₁ * E.g.η) / 2 := by positivity
  have h_step_hyp_45132 : ∀ combinatoricsGraphDef_306 : ℕ, combinatoricsGraphDef_306 < E.CoreArithmeticNs2718 → E.expDef_24 combinatoricsGraphDef_306 * Real.exp E.artinGaloisDef_610 ≤ E.g.β * E.Z ^ 2 := by
    intro combinatoricsGraphDef_306 h_step_hyp_38906
    have hjj' : (combinatoricsGraphDef_306 : ℝ) + 1 ≤ E.CoreArithmeticNs2718 := by exact_mod_cast h_step_hyp_38906
    unfold SchemesCurvesNs564.expDef_24
    rw [mul_assoc, ← Real.exp_add]
    have hle : Real.exp (combinatoricsGraphDef_306 * E.N₁ * E.g.η + E.artinGaloisDef_610) ≤ E.Z := by
      refine le_trans (Real.exp_le_exp.2 ?_) hK
      have := mul_le_mul_of_nonneg_right hjj' ha
      unfold SchemesCurvesNs564.artinGaloisDef_610
      linarith
    have h_step_hyp_33202 : E.Z ≤ E.Z ^ 2 := le_self_pow₀ val_fld_588 (by norm_num)
    exact mul_le_mul_of_nonneg_left (le_trans hle h_step_hyp_33202) hβ.le
  refine ⟨b, b', ?_, ?_, ?_, hb, hb', h_step_hyp_45132 j₁ hj₁, h_step_hyp_45132 j₂ hj₂, hβ.le, hη, ?_, by linarith [E.g.prop_fld_1322]⟩
  · intro a
    have hle : b ≤ f * (b + 1) := le_trans (Nat.le_succ b) (Nat.le_mul_of_pos_left (b + 1) hf1)
    refine ⟨E.p.1.ι (τ • a) ^ ((E.p.1.P : ℕ) ^ (f * (b + 1) - b)), ?_, ?_⟩
    · rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hle]
      rw [artin_galois_eq_lem_4208 E h_step_hyp_39358 hf1 (τ • a) (e₁ := f * (b + 1)) (e₂ := 0) ⟨-((b : ℤ) + 1), by push_cast; ring⟩,
        pow_zero, pow_one]
    · rw [← pow_mul, ← pow_add, hc', mul_smul, artin_galois_eq_lem_4426]
      refine artin_galois_eq_lem_4208 E h_step_hyp_39358 hf1 (τ • a) ?_
      have h := (Int.ModEq.dvd h_ne_zero_hyp_1932).sub (dvd_mul_right (f : ℤ) ((b : ℤ) + 1))
      convert h using 1
      push_cast [Nat.cast_sub hle]
      ring
  · rw [← mul_assoc, ← mul_assoc, polynomial_rings_le_of_mvpoly_poly_lem_152, polynomial_rings_le_of_mvpoly_poly_lem_152, h_card_le_hyp_260, mul_min_of_nonneg _ _ (by positivity)]
    refine max_le (le_min (key _ _ (by linarith)) (key _ _ core_arithmetic_eq_lem_3242)) (le_min (key _ _ has_deriv_eq_lem_62) (key _ _ (by linarith)))
  · have e1 : ((E.p.1.P : ℕ) : ℝ) ^ b * (E.expDef_24 j₁ * Real.exp E.artinGaloisDef_610) =
        E.g.β * Real.exp (E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ)) * Real.exp E.artinGaloisDef_610 := by
      rw [← mul_assoc, polynomial_rings_le_of_mvpoly_poly_lem_152]
    have e2 : ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.expDef_24 j₂ * Real.exp E.artinGaloisDef_610) =
        E.g.β * Real.exp (E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ)) * Real.exp E.artinGaloisDef_610 := by
      rw [← mul_assoc, polynomial_rings_le_of_mvpoly_poly_lem_152]
    rw [e1, e2, polynomial_rings_le_of_mvpoly_poly_lem_152 b j₁, polynomial_rings_le_of_mvpoly_poly_lem_152 b' j₂]
    have hne' : ((j₁ + b * E.m₁ : ℕ) : ℝ) ≠ ((j₂ + b' * E.m₁ : ℕ) : ℝ) := by
      intro h
      have h' : ((j₁ + b * E.m₁ : ℕ) : ℤ) = ((j₂ + b' * E.m₁ : ℕ) : ℤ) := by exact_mod_cast h
      rw [h', sub_self, abs_zero] at hD0
      exact lt_irrefl _ hD0
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · left
      apply core_arithmetic_eq_of_matrix_lem_356
      have h1 : ((j₁ + b * E.m₁ : ℕ) : ℝ) + 1 ≤ ((j₂ + b' * E.m₁ : ℕ) : ℝ) := by
        have : j₁ + b * E.m₁ < j₂ + b' * E.m₁ := by exact_mod_cast hlt
        exact_mod_cast this
      linarith [mul_le_mul_of_nonneg_left h1 ha]
    · right
      apply core_arithmetic_eq_of_matrix_lem_356
      have h1 : ((j₂ + b' * E.m₁ : ℕ) : ℝ) + 1 ≤ ((j₁ + b * E.m₁ : ℕ) : ℝ) := by
        have : j₂ + b' * E.m₁ < j₁ + b * E.m₁ := by exact_mod_cast hlt
        exact_mod_cast this
      linarith [mul_le_mul_of_nonneg_left h1 ha]
  · have h_log_hyp_282 : 1 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := by linarith
    have h_nat_deg_hyp_70 : (E.m₁ : ℝ) ≤ E.CoreArithmeticNs2718 := by exact_mod_cast E.prop_fld_2270
    have h1 : 1 ≤ E.N₁ * E.CoreArithmeticNs2718 * E.g.η := by
      rw [h_log_le_hyp_12] at h_log_hyp_282
      linarith [mul_le_mul_of_nonneg_right h_nat_deg_hyp_70 ha]
    calc E.g.η⁻¹ ≤ E.g.η⁻¹ * (E.N₁ * E.CoreArithmeticNs2718 * E.g.η) := le_mul_of_one_le_right (inv_nonneg.2 hη.le) h1
      _ = E.N₁ * E.CoreArithmeticNs2718 := by field_simp
      _ ≤ E.Z := by rw [← h_le_hyp_3118]; exact E.core_arithmetic_ne_lem_180

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2056

end
