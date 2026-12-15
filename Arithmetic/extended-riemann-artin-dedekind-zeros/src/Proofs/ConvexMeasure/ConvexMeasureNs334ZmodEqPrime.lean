module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776
public import Proofs.ConvexMeasure.ConvexMeasureNs1312AbelianHeights530
public import Proofs.ConvexMeasure.ConvexMeasureNs1312ArtinGaloisNot
public import Proofs.ConvexMeasure.ConvexMeasureNs1312ConvexMeasureSurj
public import Proofs.ConvexMeasure.ConvexMeasureNs298ConvexMeasureLe
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrimePart2
public import Proofs.ConvexMeasure.PolynomialRingsNs50CharPConvexMeasureEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs768ConvexMeasure1160

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs334

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

private theorem zmod_eq_of_prime_lem_62 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (e : CombinatoricsGraphPairNs Unit Empty (Fin 2)) (P : Nat.Primes) (n : ℕ)
    (st : Fin 2 → ℕ → ℝ → ℝ≥0) (s : ℕ → ℝ → ℝ≥0) (hst : ∀ α, ConvexMeasureNs1910 n (st α)) (hs : ConvexMeasureNs1910 n s)
    (hle : ∀ α j μ, st α j μ ≤ s j μ) (u : ℤ) (E : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n))
    (hE : MatrixLinearNs1134 fun ω α => E α ω) {Γ : Type} (V : towerBound → Γ) (hV : Loc V) :
    tensorLiouvilleDef_126 (w.cone_2 P n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) ⊞₂
             w.cone_2 P n (st (e.lo ())) (E (e.lo ()))) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) ≤
      tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P n s (E α)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) := by
  have coeff_ne_zero_of_val_lem : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have huniv : (Finset.univ : Finset (Fin 2)) = {e.up (), e.lo ()} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨y, rfl⟩ := e.surjective x
    rcases y with ⟨⟨⟩, i⟩ | y
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact y.elim
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, h7, ↓reduceDIte]
    rw [← PlacedTensorLiouville.MatrixLinearNs370.Core.convex_measure_eq_lem_510, ← AnalyticZeroFree.Core.convex_measure_eq_lem_4208, ← PlacedTensorLiouville.MatrixLinearNs370.Core.convex_measure_iff_lem_276 (w.core P) hV,
      ((w.core P).convex_measure_eq_lem_6734 _ _).1, ((w.core P).convex_measure_eq_lem_6734 _ _).1]
    have key := ArtinDedekindLSeries.PolynomialRingsNs50.zmod_le_of_matrix_det_lem (w.sys P h7) (n := n) hst hs hle
      (Matrix.transvection (e.up ()) (e.lo ()) u)
      (by rw [Matrix.det_transvection_of_ne _ _ coeff_ne_zero_of_val_lem]; simp) hE hV
    refine le_of_eq_of_le ?_ key
    congr 1
    simp only [AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem]
    rw [huniv, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878.convex_measure_eq_lem_6586 coeff_ne_zero_of_val_lem]
    congr 2
    · funext ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transvection, Matrix.map_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, Fin.sum_univ_two]
      generalize e.up () = a at coeff_ne_zero_of_val_lem ⊢
      generalize e.lo () = b at coeff_ne_zero_of_val_lem ⊢
      fin_cases a <;> fin_cases b <;> simp at coeff_ne_zero_of_val_lem ⊢ <;> ring
    · funext ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transvection, Matrix.map_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, Fin.sum_univ_two]
      generalize e.up () = a at coeff_ne_zero_of_val_lem ⊢
      generalize e.lo () = b at coeff_ne_zero_of_val_lem ⊢
      fin_cases a <;> fin_cases b <;> simp at coeff_ne_zero_of_val_lem ⊢
  · simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, h7, ↓reduceDIte]
    rw [huniv, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878.convex_measure_eq_lem_6586 coeff_ne_zero_of_val_lem]

private theorem convex_measure_prop_lem_136 (g : CoreArithmeticNs2422) {m n : ℕ} (hm : m ≤ n) (l L : ℕ) :
    ConvexMeasureNs1910 n (ConvexMeasureNs1312.convexMeasureDef_300 g m l L) := by
  have hI : MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.absDef_114 i) :=
    Finset.measurableSet_biUnion _ fun i _ => measurableSet_Ioc
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold ConvexMeasureNs1312.convexMeasureDef_300 AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem
    split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold ConvexMeasureNs1312.convexMeasureDef_300 AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem
    split_ifs
    · exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
    · simp
  · unfold ConvexMeasureNs1312.convexMeasureDef_300 AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem
    by_cases h : j + 1 < m
    · simp only [h, (by omega : j < m), ↓reduceIte]
      exact le_rfl
    · simp only [h, ↓reduceIte]
      exact zero_le
  · have hjm : ¬ j < m := by omega
    unfold ConvexMeasureNs1312.convexMeasureDef_300    AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem
    simp [hjm]

private theorem convex_measure_le_lem_476 {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {Pl h_step_hyp_49496 σ : Type} [Fintype σ]
    {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ}
    (hC : ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H) (α : σ) (j : ℕ) (μ : ℝ) :
    st α j μ ≤ ConvexMeasureNs1312.convexMeasureDef_300 g m l L j μ := by
  by_cases h0 : st α j μ = 0
  · rw [h0]
    exact zero_le
  obtain ⟨i, hi, hμ⟩ := hC.supp α j μ h0
  have hj : j < m := by
    by_contra hj
    exact h0 (by rw [(hC.convex_measure_eq_lem_2594 α).2.2.2 j (by omega)]; rfl)
  unfold ConvexMeasureNs1312.convexMeasureDef_300 AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem
  have hmem : μ ∈ ⋃ i ∈ Finset.Ico l (l + L), g.absDef_114 i := Set.mem_biUnion (s := (Finset.Ico l (l + L) : Set ℕ)) hi hμ
  simp only [hj, ↓reduceIte, Set.indicator_of_mem hmem, Pi.one_apply]
  exact hC.le_one α j μ

private theorem matrix_linear_le_lem_862 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (e : CombinatoricsGraphPairNs Unit Empty (Fin 2))
      (st : Fin 2 → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : Fin 2 → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
        tensorLiouvilleDef_126 ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))
          (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨IsTensorLiouvilleLePred, hK⟩ := ConvexMeasureNs1312.exp_prime_le_lem hS (c₁ + 1)
  obtain ⟨matrixDef_284, h_step_hyp_24732⟩ := ConvexMeasureNs298.core_arithmetic_ne_of_prime_zmod_lem (c₁ + 4)
  refine ⟨max IsTensorLiouvilleLePred matrixDef_284, ?_⟩
  intro c hc w sc g hR hG e st m l L q₀ N Q _ _ H hC J u hu B' Z h_step_hyp_11636
  have h_le_hyp_15204 : IsTensorLiouvilleLePred ≤ c := le_trans (le_max_left _ _) hc
  have hcR : matrixDef_284 ≤ c := le_trans (le_max_right _ _) hc
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := hR.2.2.2.1
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) hβ
  have hV : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B' o) (Z o) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (convex_measure_eq_lem_6780 (Q := Q) (N := N)) _ h_step_hyp_11636
  have val_fld_2332 : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h := hC.val_fld_5682 ()
    have h1 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ val_fld_2864.le (by nlinarith) c
    have h_ne_zero_hyp_280 : 0 ≤ H := le_trans zero_le_one hC.convex_measure_eq_zero_lem_708
    have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q (e.lo ()) := Nat.cast_nonneg _
    calc H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h_ne_zero_hyp_280) h_ne_zero_hyp_604
      _ ≤ Q (e.up ()) := h
  have hcard : (Fintype.card (Fin 2) : ℝ) ≤ 2 := by simp
  obtain ⟨-, h_step_hyp_55342⟩ := h_step_hyp_24732 c hcR e J hC.convex_measure_eq_zero_lem_708 hu val_fld_2332 hR.1.1 _ hV
  have hB' : MatrixLinearNs1134 B' := (convex_measure_iff_lem_102.1 h_step_hyp_11636).1
  have h_step_hyp_16176 : ∀ P : Nat.Primes, norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') ≤ sc.T := by
    intro P
    have hH : PlacedTensorLiouville.MatrixLinearNs370.H B' ≤ sc.T ^ 2 := by
      rw [log_card_eq_lem_12 hB', Fintype.card_pi]
      simp only [ZMod.card]
      rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
      calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Fin 2, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_fld_2 α
        _ = 2 * (sc.T / 100) := by simp
        _ ≤ sc.T ^ 2 := by nlinarith
    have h2 := convex_measure_eq_lem_5852 (W := w.A.res P) hB'.1
    nlinarith [convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B')]
  refine (hK c h_le_hyp_15204 w sc g hR hG m l L q₀ N Q hC.prime hC.artin_galois_le_lem_2970 hC.contNormDef hC.log_exp_le_lem_162 hC.depth hC.convex_measure_le_lem_1188
    hC.prop_fld_278 hC.log_fld_2 hC.prop_fld_720 hcard B' Z h_step_hyp_11636 _ ((sc.T ^ (c₁ + 1))⁻¹) (by positivity) ?_).trans ?_
  · refine AnalyticZeroFree.ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω h_step_hyp_55342 ?_ ?_
    · have h4 : (4 : ℝ) ≤ sc.T ^ (c₁ + 4) := le_trans (by linarith) (le_self_pow₀ val_fld_5822 (by omega))
      rw [one_div]
      exact inv_anti₀ (by norm_num) h4
    · intro P _ hP E hE hpr
      obtain ⟨hd, -⟩ := hP E ⟨hE, hpr⟩
      have hmono := zmod_eq_of_prime_lem_62 w e P sc.n st (ConvexMeasureNs1312.convexMeasureDef_300 g m l L) (fun α => (J α).convex_measure_eq_lem_2594)
        (convex_measure_prop_lem_136 g hC.depth l L) (convex_measure_le_lem_476 hC) u E hE B' hB'.1
      set F := IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B'
      set y := w.cone_2 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
        E (e.lo ()) ω) ⊞₂ w.cone_2 P sc.n (st (e.lo ())) (E (e.lo ()))
      set x := w.A.primeDef_126 P ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y fun o => IsZmodZmodEqPred20 (B' o) (Z o))
      have hlip : tensorLiouvilleDef_126 x F ≤ tensorLiouvilleDef_126 y F + norm_integral_eq_of_measurable_lem F * dist x y := by
        have h := abs_le_lem_896 F x y
        rw [convex_measure_eq_lem_500 F x, convex_measure_eq_lem_500 F y] at h
        linarith [(abs_le.1 h).2]
      have mvpoly_poly_tot_deg_le_lem_206 : norm_integral_eq_of_measurable_lem F * dist x y ≤ sc.T * (sc.T ^ (c₁ + 4))⁻¹ :=
        mul_le_mul (h_step_hyp_16176 P) hd dist_nonneg val_fld_2864.le
      have hnum : sc.T * (sc.T ^ (c₁ + 4))⁻¹ ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
        have hp : sc.T ^ (c₁ + 4) = sc.T ^ (c₁ + 1) * sc.T * sc.T ^ 2 := by ring
        have val_fld_6406 : 1 ≤ sc.T ^ 2 := one_le_pow₀ val_fld_5822
        have hA : 0 < sc.T ^ (c₁ + 1) := by positivity
        rw [hp, mul_inv, mul_inv, ← mul_assoc]
        calc sc.T * ((sc.T ^ (c₁ + 1))⁻¹ * sc.T⁻¹) * (sc.T ^ 2)⁻¹ = (sc.T ^ (c₁ + 1))⁻¹ * (sc.T ^ 2)⁻¹ := by
              field_simp
          _ ≤ (sc.T ^ (c₁ + 1))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ val_fld_6406) (inv_nonneg.2 hA.le)
          _ = (sc.T ^ (c₁ + 1))⁻¹ := mul_one _
      linarith
  · have hp : sc.T ^ (c₁ + 1) = sc.T ^ c₁ * sc.T := pow_succ _ _
    have hA : 0 < sc.T ^ c₁ := by positivity
    rw [hp, mul_inv]
    have hTi : sc.T⁻¹ * 2 ≤ 1 := by rw [inv_mul_le_iff₀ val_fld_2864]; linarith
    nlinarith [inv_pos.2 hA]

theorem convex_measure_le_lem_1348 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
        tensorLiouvilleDef_126 ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))
          (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₂, h₂⟩ := matrix_linear_le_lem_862 hS (c₁ + 2)
  obtain ⟨c₃, h₃⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.exp_exists_of_prime_lem_8 hS (c₁ + 2)
  refine ⟨max (max c₂ c₃) 10, ?_⟩
  intro c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B' Z h_step_hyp_11636
  have hc₂ : c₂ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_le_hyp_7092 : 10 ≤ c := le_trans (le_max_right _ _) hc
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have val_fld_2864 : 0 < sc.T := by linarith
  rw [ArtinDedekindLSeries.ConvexMeasureNs768.sum_eq_of_zmod_lem_8 e _ u B' Z h_step_hyp_11636]
  have hP : ∀ π : Pl, tensorLiouvilleDef_126 ((IsZmodZmodEqPred6 ConvexMeasureNs1312.abelianHeightsDef_530 (fun i => (J (ConvexMeasureNs1312.injDef_22 e π i)).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y
          (fun o => IsZmodZmodEqPred20 (fun i => B' o (ConvexMeasureNs1312.injDef_22 e π i)) (fun i => Z o (ConvexMeasureNs1312.injDef_22 e π i))))
          (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o i => B' o (ConvexMeasureNs1312.injDef_22 e π i)) ≤ (sc.T ^ (c₁ + 2))⁻¹ := fun π =>
    h₂ c hc₂ w sc g hR hG ConvexMeasureNs1312.abelianHeightsDef_530 (fun i => st (ConvexMeasureNs1312.injDef_22 e π i)) m l L q₀
      (fun i => N (ConvexMeasureNs1312.injDef_22 e π i)) (fun i => Q (ConvexMeasureNs1312.injDef_22 e π i)) H
      (ConvexMeasureNs1312.convex_measure_eq_lem_2518 e hC π) (fun i => J (ConvexMeasureNs1312.injDef_22 e π i)) u hu _ _
      (ConvexMeasureNs1312.matrix_linear_eq_lem_14012 e h_step_hyp_11636 π)
  have hI : ∀ i : h_step_hyp_49496, tensorLiouvilleDef_126 ((J (e (Sum.inr i))).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o) (e (Sum.inr i))))
          (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => B' o (e (Sum.inr i))) ≤ (sc.T ^ (c₁ + 2))⁻¹ := by
    intro i
    set α := e (Sum.inr i) with hα
    have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => B' o α) (fun o => Z o α)) := by
      let φ : (Box Q × Box N) →+ ZMod (Q α) × ZMod (N α) :=
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α).prodMap (Pi.evalAddMonoidHom (fun β => ZMod (N β)) α)
      have hφ : Function.Surjective φ := fun y =>
        ⟨(Pi.single α y.1, Pi.single α y.2), by simp [φ]⟩
      exact PolynomialRingsNs52.convex_measure_eq_lem_5558 (ConvexMeasureNs1312.convex_measure_prop_of_surj_lem φ hφ) _ h_step_hyp_11636
    have h_le_hyp_9270 : (N α : ℝ) * sc.T ^ 10 ≤ Q α := by
      refine le_trans ?_ (hC.prop_fld_278 α)
      gcongr
    have h_log_hyp_64 : Real.log (Q α) ≤ sc.T / 2 := by
      have := hC.log_fld_2 α
      linarith
    have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) hR.2.2.2.1
    have h_le_hyp_9182 : (g.β * sc.T) ^ c₃ ≤ sc.G :=
      le_trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ val_fld_5822) hc₃) hG
    have hN₃ : (q₀ : ℝ) ^ m * sc.T ^ c₃ ≤ N α :=
      le_trans (by gcongr) (hC.convex_measure_le_lem_1188 α)
    have h := h₃ w sc g (ConvexMeasureNs326.mono hc₃ hR) h_le_hyp_9182 q₀ hC.prime hC.artin_galois_le_lem_2970 l L hC.contNormDef hC.log_exp_le_lem_162 (st α) m
      hC.depth (hC.convex_measure_eq_lem_2594 α) (hC.le_one α) (hC.tiles α) (hC.supp α) (N α) hN₃ (Q α) h_le_hyp_9270 h_log_hyp_64 (J α)
      (fun o => B' o α) (fun o => Z o α) h_step_hyp_18170
    have hY : (fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) = mvpolyPolyDef_12 (fun o => B' o α) (core_arithmetic_iff_lem_206 fun o => Z o α) := by
      funext o
      simp [IsZmodZmodEqPred20, mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
    rw [hY]
    exact h
  have h_eq_hyp_352 : (Fintype.card Pl : ℝ) * 2 + Fintype.card h_step_hyp_49496 = Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast h
  have h_step_hyp_59844 : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hsP := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => hP π
  have h_step_hyp_59778 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hI i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsP h_step_hyp_59778
  set a := (sc.T ^ c₁)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e2 : (sc.T ^ (c₁ + 2))⁻¹ = a * sc.T⁻¹ * sc.T⁻¹ := by
    rw [show c₁ + 2 = c₁ + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
  rw [e2] at hsP h_step_hyp_59778
  have hPl : (0 : ℝ) ≤ Fintype.card Pl := Nat.cast_nonneg _
  have h_card_le_hyp_294 : (0 : ℝ) ≤ Fintype.card h_step_hyp_49496 := Nat.cast_nonneg _
  have hsum : ((Fintype.card Pl : ℝ) + Fintype.card h_step_hyp_49496) ≤ sc.T := by linarith
  have h_step_hyp_26376 : ((Fintype.card Pl : ℝ) + Fintype.card h_step_hyp_49496) * (a * sc.T⁻¹ * sc.T⁻¹) ≤ a * sc.T⁻¹ := by
    calc ((Fintype.card Pl : ℝ) + Fintype.card h_step_hyp_49496) * (a * sc.T⁻¹ * sc.T⁻¹)
        ≤ sc.T * (a * sc.T⁻¹ * sc.T⁻¹) := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = a * sc.T⁻¹ := by field_simp
  have hTi : a * sc.T⁻¹ ≤ a := by
    have : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ val_fld_5822
    nlinarith
  nlinarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs334
