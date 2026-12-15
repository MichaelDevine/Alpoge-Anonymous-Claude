module

public import Proofs.ArtinGalois.ArtinGaloisNs38PrimeZmod52
public import Proofs.ArtinGalois.ArtinGaloisNs38Smul
public import Proofs.ArtinGalois.ArtinGaloisNs38ArtinGaloisPrimePart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs530DisjointCardAbs
public import Proofs.ArtinGalois.ArtinGaloisNs1474ArtinGaloisPrime
public import Proofs.ArtinGalois.ArtinGaloisNs1474CoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs1474ArtinGaloisNe
public import Proofs.ArtinGalois.ArtinGaloisNs1474ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2474ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1474ArtinGalois2036
public import Proofs.ArtinGalois.QuantitativeConvexMeasureLePart4
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart10
public import Proofs.ArtinGalois.QuantitativeMono
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct
public import Proofs.ArtinGalois.ArtinGaloisNs398ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs2572ArtinGaloisPrime

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem log_exp_le_lem_94 (w₀ : CombinatoricsGraphNs232 L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : CombinatoricsGraphNs232 L, w.toConvexMeasureReductionNs = w₀.toConvexMeasureReductionNs →
    ∀ {ω : ConvexMeasureNs10} {S G : ℝ}, w.ConvexMeasureNs2052 ω S G → (∀ P ∈ ω.S, C ≤ (P : ℝ)) →
    ∀ {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0}, 0 < c₀ → c₀ ≤ 1 →
    (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S →
    (∀ P ∈ ω.S, r < (P : ℕ)) → ∀ {β₀ : ℝ}, ConvexMeasureNs1968 ω n k f β₀ h η →
    ∀ {q₁ q₂ m : ℕ} [NeZero q₁] [NeZero q₂], q₂ = q₁ * m → C ^ r * S ^ 30 ≤ m → ContainsSpecialLinear ω S n q₁ →
    w.ArtinGaloisNs1154 ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₁) →
    w.ArtinGaloisNs1154 ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) →
    ConvexMeasureShapesNs ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • artinGaloisDef_1022 (n := k) f h η r h ν.1.1 ν.1.2) →
    ∀ {R B e δ : ℝ}, R ≤ S ^ 6 → B + S ^ 40 ≤ G → 0 ≤ e → e ≤ 1 → δ ≤ S⁻¹ ^ 10 →
    ∀ τ : L ≃ₐ[ℚ] L,
    MatrixLinearExpansionNs w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • artinGaloisDef_1022 (n := k) f h η r h β i) (fun P _ => w.matrix_linear_exists_lem_470 P n (τ • ϖ)) R B e δ →
    ArtinGaloisNs3200 w ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • artinGaloisDef_1022 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q₁) (B + S ^ 40) (e + 1 / S) := by
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨C₁, hC₁, hfr⟩ := ArtinGaloisNs1474.zmod_eq_of_lin_indep_lem_2 w₀ ϖ
  obtain ⟨C₂, hC₂, h_nat_deg_hyp_74⟩ := ArtinGaloisNs1474.artin_galois_ne_of_prime_lem ϖ hconj
  refine ⟨max (max C₁ C₂) 8, by positivity, ?_⟩
  intro w hw ω S G hreg h_step_hyp_33864 n N k M r f h η c₀ hc₀ h_le_hyp_5498 hcard h_poly_hyp_56 β₀ h_le_hyp_860 q₁ q₂ m _ _ hq hm h_eq_hyp_6070 h_step_hyp_45774 h_step_hyp_1894
    hst R B e δ hR h_le_hyp_7698 he0 he1 hδ τ h_step_hyp_47996
  subst hq
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
  have h_eq_hyp_1090 : (0 : ℝ) ≤ S⁻¹ := by positivity
  have deriv_coeff_nat_deg_le_lem_6 : ∀ a b : ℕ, a ≤ b → S⁻¹ ^ b ≤ S⁻¹ ^ a := fun a b hab =>
    pow_le_pow_of_le_one h_eq_hyp_1090 (by linarith) hab
  have h_mem_hyp_3180 : ∀ a : ℕ, S * S⁻¹ ^ (a + 1) = S⁻¹ ^ a := fun a => by
    rw [pow_succ, mul_comm (S⁻¹ ^ a), ← mul_assoc, mul_inv_cancel₀ hS0.ne', one_mul]
  have hω : w.ArtinGaloisNs846 ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.card_le_of_matrix_lem_2
  have h_eq_hyp_8870 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_card_hyp_16 : (Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have e1 : Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L)) =
        Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod]; ring
    rw [e1]; exact hcard
  have h_card_le_hyp_88 : (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) ≤ S := by
    refine le_trans ?_ h_card_hyp_16
    rw [Fintype.card_prod (Fin (r + 1) × (Fin N × Fin k × Fin M))]
    exact_mod_cast Nat.le_mul_of_pos_right _ h_eq_hyp_8870
  set C := max (max C₁ C₂) 8 with h_step_hyp_33144
  have val_fld_5610 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have val_fld_1540 : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h_step_hyp_4288 : (8 : ℝ) ≤ C := le_max_right _ _
  have h_mem_hyp_258 : (1 : ℝ) ≤ C ^ r := one_le_pow₀ (by linarith)
  have prop_fld_2190 : C ^ r * S ^ 30 ≤ (m : ℝ) := hm
  have h_le_hyp_14602 : (1 : ℝ) ≤ S ^ 30 := one_le_pow₀ hS1
  have hm1 : (1 : ℝ) ≤ m := by nlinarith
  haveI : NeZero m := ⟨by intro h0; rw [h0] at hm1; norm_num at hm1⟩
  have hrS : ∀ _ : (Fin N × Fin k × Fin M), ((r : ℝ) + 1) ≤ S := by
    intro inf_place_fld_8
    have hf := (h_step_hyp_1894 (inf_place_fld_8, 0)).1
    have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
      have : Nonempty w.D := (w.matrix_linear_eq_of_mvpoly_poly_lem 1).index_nonempty
      exact_mod_cast Fintype.card_pos
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
    have matrix_linear_iff_lem_194 : (m : ℝ) ≤ ((q₁ * m : ℕ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_left (by positivity) polynomial_rings_eq_lem_774
    have h_log_hyp_70 : Real.log m ≤ Real.log ((q₁ * m : ℕ) : ℝ) := Real.log_le_log (by linarith) matrix_linear_iff_lem_194
    have h_log_le_hyp_998 : 0 ≤ Real.log ((q₁ * m : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    have h_log_hyp_372 : Real.log ((q₁ * m : ℕ) : ℝ) ≤ S := le_trans (le_mul_of_one_le_left h_log_le_hyp_998 hD1) hf
    have h_le_hyp_8742 : (8 : ℝ) ^ r ≤ m := by
      have h1 : (8 : ℝ) ^ r ≤ C ^ r := pow_le_pow_left₀ (by norm_num) h_step_hyp_4288 r
      exact h1.trans (le_trans (le_mul_of_one_le_right (by positivity) h_le_hyp_14602) prop_fld_2190)
    have h_log_le_hyp_546 : (r : ℝ) * Real.log 8 ≤ Real.log m := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h_le_hyp_8742
    have h_dvd_hyp_98 : (2 : ℝ) < Real.log 8 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he := Real.exp_one_lt_d9
      have he0 := Real.exp_pos 1
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]
      nlinarith
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h_le_hyp_7764 : (r : ℝ) * 2 ≤ (r : ℝ) * Real.log 8 := mul_le_mul_of_nonneg_left h_dvd_hyp_98.le hr0
    linarith
  obtain ⟨X₀, T, MatrixLinearNs2220, J, -, -, hU, -, h_step_hyp_35894, hoff⟩ :=
    disjoint_exists_lem_44 (r := r) (ν := (Fin N × Fin k × Fin M)) (Θ := Fin (r + 1) × (Fin N × Fin k × Fin M) → convexMeasureDef_696 w.D m) (Γ := convexMeasureDef_696 w.D q₁) ∅
  set a'' : Nat.Primes → (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun _ x => c₀ • artinGaloisDef_1022 (n := k) f h η r h x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1) with ha''
  have h_step_hyp_464 : ConvexMeasureShapesNs ω S n a'' := by
    refine ⟨fun P hP => ⟨fun x => ?_, fun x j μ => ?_⟩, h_card_hyp_16, hst.2.2⟩
    · exact (hst.1 P hP).1 ((x.1.2, if x.2 = τ then x.1.1 else Fin.rev x.1.1), x.2)
    · exact (hst.1 P hP).2 ((x.1.2, if x.2 = τ then x.1.1 else Fin.rev x.1.1), x.2) j μ
  have hXs : MatrixLinearNs1134 fun o (y : (Fin N × Fin k × Fin M) × Fin (r + 1)) => X₀ (y.2, y.1) o :=
    MatrixLinearNs1134.tensor_liouville_eq_of_matrix_lem (E := fun x o => X₀ x o) hU.computable_eq_lem_10 (i := fun y : (Fin N × Fin k × Fin M) × Fin (r + 1) => (y.2, y.1))
      (fun y y' h_step_hyp_19990 => by
        simp only [Prod.mk.injEq] at h_step_hyp_19990
        exact Prod.ext h_step_hyp_19990.2 h_step_hyp_19990.1)
  have h_step_hyp_2438 : ConvexMeasureShapesNs ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • artinGaloisDef_1022 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2)) := by
    refine ⟨fun P hP => ⟨fun x => ?_, fun x j μ => ?_⟩, hcard, hst.2.2⟩
    · exact (hst.1 P hP).1 ((x.1.1, if x.2 = τ then x.1.2 else Fin.rev x.1.2), x.2)
    · exact (hst.1 P hP).2 ((x.1.1, if x.2 = τ then x.1.2 else Fin.rev x.1.2), x.2) j μ
  refine ArtinGaloisNs1474.artin_galois_prop_of_prime_lem_16 (X := fun y => X₀ (y.2, y.1)) h_step_hyp_2438 hω hXs ?_
  let eqv : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) ≃ ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) :=
    (Equiv.prodComm _ _).prodCongr (Equiv.refl _)
  suffices h_eq_hyp_1326 : w.ConvexMeasureNs1088 ω S n a'' (zmodZmodDef_186 w X₀) (B + S ^ 40) (e + 1 / S) by
    exact CombinatoricsGraphNs232.ConvexMeasureNs1088.tensor_liouville_eq_of_matrix_lem h_step_hyp_464 h_eq_hyp_1326 eqv
  obtain ⟨Z, c, h_step_hyp_21332, h_step_hyp_49708⟩ := hfr w hw X₀ T hU
  obtain ⟨y, hy, polynomial_rings_eq_lem_148⟩ := h_step_hyp_47996 Z (by convert h_step_hyp_21332)
  have hH : H (mvpoly_poly_eq_lem_28 (fun o x => X₀ x o) T) ≤ S ^ 2 := by
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have hm0 : (0 : ℝ) < m := by linarith
    have hqm : (1 : ℝ) ≤ (q₁ : ℝ) * m := by
      have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
      nlinarith
    have hcd : (Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M) → convexMeasureDef_696 w.D q₁) ×
        (Fin (r + 1) × (Fin N × Fin k × Fin M) → convexMeasureDef_696 w.D m)) : ℝ) =
        (((q₁ : ℝ) * m) ^ Fintype.card w.D) ^ Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) := by
      simp only [Fintype.card_prod, Fintype.card_fun, w.card_le_lem_32]
      push_cast
      rw [mul_pow, mul_pow]
    rw [MatrixLinearNs1134.H hU, hcd, Real.log_pow, Real.log_pow]
    rcases Nat.eq_zero_or_pos (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M))) with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_mul]; positivity
    · obtain ⟨x₀⟩ : Nonempty (Fin (r + 1) × (Fin N × Fin k × Fin M)) := Fintype.card_pos_iff.1 hpos
      have hf : (Fintype.card w.D : ℝ) * Real.log ((q₁ * m : ℕ) : ℝ) ≤ S := (h_step_hyp_1894 (x₀.2, 0)).1
      rw [Nat.cast_mul] at hf
      have h_ne_zero_hyp_608 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log ((q₁ : ℝ) * m) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hqm)
      calc (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) *
            ((Fintype.card w.D : ℝ) * Real.log ((q₁ : ℝ) * m)) ≤ S * S := mul_le_mul h_card_le_hyp_88 hf h_ne_zero_hyp_608 hS0.le
        _ = S ^ 2 := by ring
  have h_step_hyp_3308 : ∀ P : Nat.Primes, ∃ F : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      P ∈ ω.S →
      w.IsPrimeZmodPropPred2 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁) F (fun x => w.artinGaloisDef_1058 1 (X₀ x)) ∧
      Indep (fun o i => F i o) T ∧
      ∀ (A : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, ConvexMeasureNs1910 n (A i)) →
      ∀ ϱ : ℝ≥0, (ϱ : ℝ) ≤ S → (∀ i, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ), A i 0 μ ≤ ϱ) →
      ∀ (u : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
        (φ : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (Fin (r + 1) × (Fin N × Fin k × Fin M) → convexMeasureDef_696 w.D m) →
          ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
        (∀ i t (Y Y' : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
          (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') →
        dist (coreArithmeticDef_1372 (w.A.res P) MatrixLinearNs2220 ϱ (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n A fun i o =>
            (u i : ZMod ((P : ℕ) ^ n)) * F i o + φ i (T o) (fun j => F j o)))
          (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n A F) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
    intro P
    by_cases hP : P ∈ ω.S
    · haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨F, Q, hF, h_eq_hyp_1298, h_step_hyp_15028⟩ := artin_galois_prop_of_prime_card_lem_2 w (hω hP) (ω.prop_fld_2172 P hP) (n := n) (r := r) (ν := (Fin N × Fin k × Fin M))
        (Θ := Fin (r + 1) × (Fin N × Fin k × Fin M) → convexMeasureDef_696 w.D m) (S := S) hS (q₁ := q₁) (h_eq_hyp_6070 P hP) h_card_hyp_16 X₀ (T := T) hU hH MatrixLinearNs2220 h_step_hyp_35894 hoff
      refine ⟨F, fun _ => ⟨hF, ?_, fun A hA ϱ h_lt_hyp_82 h_ne_zero_hyp_1368 u φ hφ => ?_⟩⟩
      · exact h_eq_hyp_1298.mvpoly_poly_val_le_lem.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 T)
      · exact h_step_hyp_15028 A hA ϱ h_lt_hyp_82 h_ne_zero_hyp_1368 u (fun i t Y _ => φ i t Y)
          (fun i t Y Y' _ _ hY _ => hφ i t Y Y' hY)
    · exact ⟨fun _ _ => 0, fun h => absurd h hP⟩
  choose F hF using h_step_hyp_3308
  have hε₁ : ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁ ≤ S⁻¹ ^ 30 := by
    intro P hP
    have hb := h_eq_hyp_6070 P hP
    have h_mem_hyp_3346 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ n := by
      have : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q₁ := lt_of_lt_of_le (by positivity) hb
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
    push_cast
    have h31 : S ^ 31 ≤ S ^ 80 := pow_le_pow_right₀ hS1 (by norm_num)
    have hs : S⁻¹ ^ 30 * S ^ 31 = S := by
      rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (by positivity)]; ring
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ n ≤ S * ((P : ℕ) : ℝ) ^ n := by gcongr
      _ = S⁻¹ ^ 30 * (((P : ℕ) : ℝ) ^ n * S ^ 31) := by
          rw [show S⁻¹ ^ 30 * (((P : ℕ) : ℝ) ^ n * S ^ 31) = (S⁻¹ ^ 30 * S ^ 31) * ((P : ℕ) : ℝ) ^ n by ring, hs]
      _ ≤ S⁻¹ ^ 30 * q₁ := by
          gcongr
          exact (mul_le_mul_of_nonneg_left h31 h_mem_hyp_3346.le).trans hb
  have hε₂ : 4 * ((Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) * Fintype.card w.D) * C₁ ^ r / m ≤ 4 * S⁻¹ ^ 28 := by
    have hm0 : (0 : ℝ) < m := by linarith
    rw [div_le_iff₀ hm0]
    have h_le_hyp_4306 : C₁ ^ r ≤ C ^ r := pow_le_pow_left₀ (by linarith) val_fld_5610 r
    have hs : S⁻¹ ^ 28 * S ^ 30 = S * S := by
      rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (by positivity)]; ring
    calc 4 * ((Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) * Fintype.card w.D) * C₁ ^ r
        ≤ 4 * (S * S) * C ^ r := by gcongr
      _ = 4 * S⁻¹ ^ 28 * (C ^ r * S ^ 30) := by
          rw [show 4 * S⁻¹ ^ 28 * (C ^ r * S ^ 30) = 4 * (S⁻¹ ^ 28 * S ^ 30) * C ^ r by ring, hs]
      _ ≤ 4 * S⁻¹ ^ 28 * m := by gcongr
  have h_ideal_hyp_78 : ∀ P ∈ ω.S, w.IsPrimeZmodPropPred2 P n (AnalyticZeroFree.tau_2 S)
      (fun y o => ConvexMeasureNs188.sumDef_528 (-w.matrix_linear_exists_lem_470 P n (y.2 • ϖ)) (fun i => F P ((i, y.1.1), y.2) o +
        w.matrix_linear_exists_lem_470 P n (y.2 • ((q₁ : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2)
      (fun ν => w.artinGaloisDef_1058 1 (Z ν)) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have val_fld_1424 : MatrixLinearNs1134 (fun o i => F P i o) := by convert (hF P hP).1.1
    have h_le_hyp_9538 := convex_measure_iff_lem_102.2 ⟨val_fld_1424, hU.snd, (hF P hP).2.1⟩
    have h1 := ArtinGaloisNs1474.artin_galois_prop_of_prime_sum_lem w (hω hP) ϖ X₀ T Z c h_step_hyp_49708 (F P) (hF P hP).1 h_le_hyp_9538
    refine ⟨h1.1, fun α τ' => (h1.2 α τ').trans ?_⟩
    have hr : ((r : ℝ) + 1) ≤ S := hrS α.1
    have e1 := hε₁ P hP
    have e2 : ((r : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁) ≤ S⁻¹ ^ 29 := by
      rw [← h_mem_hyp_3180 29]
      exact mul_le_mul hr e1 (by positivity) hS0.le
    have matrix_linear_eq_lem_9940 : S⁻¹ ^ 28 ≤ S⁻¹ ^ 20 * (1 / 100) := by
      rw [show (28 : ℕ) = 20 + 8 from rfl, pow_add]
      exact mul_le_mul_of_nonneg_left ((deriv_coeff_nat_deg_le_lem_6 1 8 (by norm_num)).trans (by rw [pow_one]; exact hinv))
        (by positivity)
    have matrix_linear_eq_lem_662 : S⁻¹ ^ 29 ≤ S⁻¹ ^ 28 := deriv_coeff_nat_deg_le_lem_6 28 29 (by norm_num)
    have matrix_linear_eq_lem_8308 := hε₂
    refine le_trans (add_le_add matrix_linear_eq_lem_8308 e2) ?_
    have core_arithmetic_eq_lem_18972 : (0 : ℝ) ≤ S⁻¹ ^ 20 := by positivity
    unfold AnalyticZeroFree.tau_2
    linarith
  obtain ⟨PolynomialRingsNs1206, h_step_hyp_4904⟩ : ∃ PolynomialRingsNs1206 : ∀ P : Nat.Primes, ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → towerBound →
      ZMod ((P : ℕ) ^ n), ∀ P, PolynomialRingsNs1206 P = fun y o => ConvexMeasureNs188.sumDef_528 (-w.matrix_linear_exists_lem_470 P n (y.2 • ϖ)) (fun i => F P ((i, y.1.1), y.2) o +
        w.matrix_linear_exists_lem_470 P n (y.2 • ((q₁ : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2 := ⟨_, fun _ => rfl⟩
  have hc0 := polynomial_rings_eq_lem_148 PolynomialRingsNs1206 (fun P hP => by rw [h_step_hyp_4904 P]; exact h_ideal_hyp_78 P hP)
  have matrix_linear_exists_lem_288 : ∀ P ∈ ω.S, ∃ (u : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
      (φ : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) →
        (Fin (r + 1) × (Fin N × Fin k × Fin M) → convexMeasureDef_696 w.D m) →
        ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
      (∀ i t (Y Y' : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
        (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') ∧
      primeZmodDef_52 w P n (fun β i => c₀ • artinGaloisDef_1022 (n := k) f h η r h β i) (fun _ => w.matrix_linear_exists_lem_470 P n (τ • ϖ)) (PolynomialRingsNs1206 P) =
        w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a'' P) (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have val_fld_1424 : MatrixLinearNs1134 (fun o i => F P i o) := by convert (hF P hP).1.1
    have h_le_hyp_9538 := convex_measure_iff_lem_102.2 ⟨val_fld_1424, hU.snd, (hF P hP).2.1⟩
    rw [h_step_hyp_4904 P]
    exact ArtinGaloisNs1474.artin_galois_prop_of_prime_zmod_lem_26 w (ω.prop_fld_2172 P hP) (fun β i => c₀ • artinGaloisDef_1022 (n := k) f h η r h β i)
      (fun κ i => (hst.1 P hP).1 ((κ, i), τ)) (fun κ => ArtinGaloisNs1474.artin_galois_prop_lem_738 h_le_hyp_860 c₀ r κ P)
      (fun τ' => w.matrix_linear_exists_lem_470 P n (τ' • ϖ)) τ
      (fun τ' coeff_ne_zero_of_val_lem => h_nat_deg_hyp_74 w P (hω hP) (val_fld_1540.trans (h_step_hyp_33864 P hP)) n τ τ' (Ne.symm coeff_ne_zero_of_val_lem)) (F P) T
      (fun y t => w.matrix_linear_exists_lem_470 P n (y.2 • ((q₁ : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (t y.1) - ((q₁ * m : ℕ) : 𝓞 L) * c t y.1))) h_le_hyp_9538
  have h_step_hyp_48100 : S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 * (1 / 100) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have h_step_hyp_13094 := deriv_coeff_nat_deg_le_lem_6 10 11 (by norm_num)
  have h_eq_hyp_32 : (0 : ℝ) ≤ S⁻¹ ^ 9 := by positivity
  have h12 := deriv_coeff_nat_deg_le_lem_6 10 12 (by norm_num)
  have h_step_hyp_38266 := deriv_coeff_nat_deg_le_lem_6 2 9 (by norm_num)
  have h_le_hyp_520 : ((S.toNNReal : ℝ≥0) : ℝ) ≤ S := by rw [Real.coe_toNNReal _ hS0.le]
  have h_le_hyp_3982 : (0 : ℝ) ≤ S ^ 40 := by positivity
  have h_le_hyp_14626 : S ^ 6 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
  obtain ⟨y₂, hy₂, hc₂⟩ : ∃ y₂ : w.W.M.F, w.IsRat y₂ (S ^ 7) (B + S ^ 40) ∧
      CoreArithmeticNs3040 w ω y₂ (fun P => w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a'' P) (F P)) e (S⁻¹ ^ 9) := by
    rcases isEmpty_or_nonempty (Fin N × Fin k × Fin M) with hν | ⟨⟨inf_place_fld_8⟩⟩
    · refine ⟨y, ⟨hy.fin, hy.mean, hy.range.mono (hR.trans h_le_hyp_14626), hy.ht.trans (le_add_of_nonneg_right h_le_hyp_3982)⟩,
        ArtinGaloisNs2572.artin_galois_prop_of_prime_lem_54 (η := 0) hc0 (fun P hP => ?_) le_rfl (by linarith)⟩
      obtain ⟨u, φ, -, heq⟩ := matrix_linear_exists_lem_288 P hP
      have hfe : (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o) = F P :=
        funext fun x => isEmptyElim x.1.2
      dsimp only
      rw [heq, hfe]
      exact (dist_self _).le
    · have hr1 : ((r : ℝ) + 1) ≤ S := hrS inf_place_fld_8
      have h_ne_hyp_104 : ∀ j, norm_integral_eq_of_measurable_lem ((MatrixLinearNs2220 j).top w.W) ^ 2 ≤ S ^ 2 := fun j =>
        ArtinGaloisNs398.artin_galois_le_lem_2240 w X₀ T hU hH (MatrixLinearNs2220 j) j (h_step_hyp_35894 j)
      have h_sum_hyp_130 : ∀ b ∈ (List.finRange (r + 1)).map (fun j => (MatrixLinearNs2220 j, S.toNNReal)),
          norm_integral_eq_of_measurable_lem (b.1.top w.W) ^ 2 ≤ S ^ 2 ∧ (b.2 : ℝ) ≤ S := by
        intro b hb
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
        exact ⟨h_ne_hyp_104 j, h_le_hyp_520⟩
      have hlen : (((List.finRange (r + 1)).map fun j => (MatrixLinearNs2220 j, S.toNNReal)).length : ℝ) = (r : ℝ) + 1 := by
        simp
      have h31 : ((r : ℝ) + 1) * S ^ 30 ≤ S ^ 40 :=
        calc ((r : ℝ) + 1) * S ^ 30 ≤ S * S ^ 30 := mul_le_mul_of_nonneg_right hr1 (by positivity)
          _ = S ^ 31 := by ring
          _ ≤ S ^ 40 := pow_le_pow_right₀ hS1 (by norm_num)
      have h5 : ((r : ℝ) + 1) * S ^ 4 ≤ S ^ 5 :=
        calc ((r : ℝ) + 1) * S ^ 4 ≤ S * S ^ 4 := mul_le_mul_of_nonneg_right hr1 (by positivity)
          _ = S ^ 5 := by ring
      have h_le_hyp_344 : S ^ 5 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
      have h_le_hyp_4580 : S ^ 6 + S ^ 6 ≤ S ^ 7 := by
        have : S ^ 7 = S * S ^ 6 := by ring
        have core_arithmetic_eq_lem_23628 : 0 ≤ S ^ 6 := by positivity
        have h2 : 2 * S ^ 6 ≤ S * S ^ 6 := mul_le_mul_of_nonneg_right (by linarith) core_arithmetic_eq_lem_23628
        linarith
      obtain ⟨y', hy', hc'⟩ := CoreArithmeticNs3040.artin_galois_prop_of_prime_lem_22 hreg hy hR (by linarith) hc0
        ((List.finRange (r + 1)).map fun j => (MatrixLinearNs2220 j, S.toNNReal)) (by rw [hlen]; exact hr1) h_sum_hyp_130
        (by rw [hlen]; linarith)
      have h13 : S ^ (-13 : ℝ) = S⁻¹ ^ 13 := by
        rw [Real.rpow_neg hS0.le, show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
      have h_ne_zero_hyp_1368 : ∀ P ∈ ω.S, ∀ i, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ), a'' P i 0 μ ≤ S.toNNReal :=
        fun P hP i μ _ => by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0.le]
          exact (h_step_hyp_464.1 P hP).2 i 0 μ
      have h_step_hyp_15028 : ∀ P ∈ ω.S, dist (((List.finRange (r + 1)).map fun j => (MatrixLinearNs2220 j, S.toNNReal)).foldr
            (fun b z => ArtinDedekindLSeries.ArtinGaloisNs38.ideal_exists_lem (w.A.res P) b.1 b.2 z)
            (primeZmodDef_52 w P n (fun β i => c₀ • artinGaloisDef_1022 (n := k) f h η r h β i) (fun _ => w.matrix_linear_exists_lem_470 P n (τ • ϖ)) (PolynomialRingsNs1206 P)))
          (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a'' P) (F P)) ≤ 6 * ((r : ℝ) + 1) * S⁻¹ ^ 13 := by
        intro P hP
        obtain ⟨u, φ, hφ, heq⟩ := matrix_linear_exists_lem_288 P hP
        rw [heq]
        have h1 := (hF P hP).2.2 (a'' P) (fun i => (h_step_hyp_464.1 P hP).1 i) S.toNNReal h_le_hyp_520 (h_ne_zero_hyp_1368 P hP) u φ hφ
        have h2 : ∀ z, ((List.finRange (r + 1)).map fun j => (MatrixLinearNs2220 j, S.toNNReal)).foldr
            (fun b z => ArtinDedekindLSeries.ArtinGaloisNs38.ideal_exists_lem (w.A.res P) b.1 b.2 z) z = coreArithmeticDef_1372 (w.A.res P) MatrixLinearNs2220 S.toNNReal z := by
          intro z
          simp only [coreArithmeticDef_1372, List.foldl_reverse, List.foldr_map]
        have h3 := h2 (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a'' P) fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o)
        refine (le_of_eq (congrArg (fun z => dist z (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a'' P) (F P))) h3)).trans ?_
        refine h1.trans (le_of_eq ?_)
        rw [h13]
      have h_card_le_hyp_404 : 6 * ((r : ℝ) + 1) * S⁻¹ ^ 13 ≤ 6 * S⁻¹ ^ 12 := by
        have := mul_le_mul_of_nonneg_right hr1 (show (0 : ℝ) ≤ S⁻¹ ^ 13 by positivity)
        rw [h_mem_hyp_3180 12] at this
        linarith
      have h_step_hyp_55524 : ((r : ℝ) + 1) * S⁻¹ ^ 12 ≤ S⁻¹ ^ 11 := by
        have := mul_le_mul_of_nonneg_right hr1 (show (0 : ℝ) ≤ S⁻¹ ^ 12 by positivity)
        rw [h_mem_hyp_3180 11] at this
        exact this
      have h_le_hyp_9840 : w.IsRat y' (S ^ 7) (B + S ^ 40) := ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht.trans ?_⟩
      · refine ⟨y', h_le_hyp_9840, ArtinGaloisNs2572.artin_galois_prop_of_prime_lem_54 hc' h_step_hyp_15028 (by positivity) ?_⟩
        rw [hlen]; linarith
      · rw [hlen]; linarith
      · rw [hlen]; linarith
  obtain ⟨g, hg0, IsSumExistsPred28, hm⟩ := hc₂
  have hε : ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁ ≤ AnalyticZeroFree.tau_2 S := fun P hP => by
    unfold AnalyticZeroFree.tau_2; exact (hε₁ P hP).trans (deriv_coeff_nat_deg_le_lem_6 20 30 (by norm_num))
  have h_step_hyp_52250 : ∀ α, Loc (zmodZmodDef_186 w X₀ α) := fun α => (hU.computable_eq_lem_10).1.convex_measure_eq_lem_7476 (fun o o' h_supp_eq_hyp_58 => by
    have h' : X₀ α.1 o = X₀ α.1 o' := congrFun h_supp_eq_hyp_58 α.1
    simp only [zmodZmodDef_186, CombinatoricsGraphNs232.artinGaloisDef_1058, h'])
  have h_ne_zero_hyp_1558 : ∀ P ∈ ω.S, ∃ E : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      w.CombinatoricsGraphNs150 P n (AnalyticZeroFree.tau_2 S) E (zmodZmodDef_186 w X₀) := fun P hP =>
    ⟨F P, by convert (hF P hP).1.1, fun i => ((hF P hP).1.2 i.1 i.2).trans (hε P hP)⟩
  have val_fld_2596 : ∀ P ∈ ω.S, w.CombinatoricsGraphNs150 P n (4 * AnalyticZeroFree.tau_2 S) (F P) (zmodZmodDef_186 w X₀) := fun P hP =>
    ⟨by convert (hF P hP).1.1, fun i => ((hF P hP).1.2 i.1 i.2).trans ((hε P hP).trans (by unfold AnalyticZeroFree.tau_2; linarith [show (0 : ℝ) ≤ S⁻¹ ^ 20 by positivity]))⟩
  exact w.convex_measure_prop_of_prime_sum_lem_2 hreg ⟨h_step_hyp_52250, h_step_hyp_464.2.1, fun P hP => ⟨(h_step_hyp_464.1 P hP).1, (h_step_hyp_464.1 P hP).2, h_step_hyp_464.2.2 P hP, h_ne_zero_hyp_1558 P hP⟩⟩ hy₂ le_rfl F val_fld_2596 hg0 (by linarith) IsSumExistsPred28
    (ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := ω) hm le_rfl fun P _ hd => hd.trans (by linarith))

end ArtinDedekindLSeries.ArtinGaloisNs38
