module

public import Proofs.ArtinGalois.ArtinGaloisNs1824ArtinGalois720
public import Proofs.ArtinGalois.ArtinGaloisNs344Abs246
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe
public import Proofs.ArtinGalois.QuantitativeArtinGaloisNe
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
public import Proofs.CoreArithmetic.FieldZmodEq1158
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs2826
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs66 ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1824

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_6558 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} {s : Finset σ} {u v : σ → X}
    (h : ∀ i ∈ s, u i = v i) : core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s v := by
  unfold core_arithmetic_prop_lem_1546
  rw [List.map_congr_left fun j hj => h j (Finset.mem_toList.mp hj)]

theorem artin_galois_eq_zero_lem_362 {w : CombinatoricsGraphNs232 L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, (u i).integrable_integral_eq_of_tendsto_lem = 0) : (core_arithmetic_prop_lem_1546 s u).integrable_integral_eq_of_tendsto_lem = 0 := by
  unfold core_arithmetic_prop_lem_1546
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).integrable_integral_eq_of_tendsto_lem = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : w.W.M.F).integrable_integral_eq_of_tendsto_lem = 0
      rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 (0 : w.W.M.F), FilteredRingGrading.integral_le_lem_12]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem artin_galois_eq_lem_366 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {K : Set X} (hK : CoreArithmeticNs488 K)
    (n : ℕ) (u : ℕ → X) (hu : ∀ j < n, u j ∈ K) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin n => u i) = core_arithmetic_prop_lem_1546 (Finset.range n) u := by
  classical
  let v : ℕ → X := fun j => if j < n then u j else 0
  have core_arithmetic_eq_lem_15176 : ∀ j, v j ∈ K := fun j => by
    by_cases h : j < n
    · simp only [v, if_pos h]; exact hu j h
    · simp only [v, if_neg h]; exact hK.zero
  have h1 : (core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin n => u i) = core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin n => v (Fin.val i) :=
    artin_galois_eq_lem_6558 fun i _ => by simp only [v, if_pos i.2]
  have h2 := AnalyticZeroFree.convex_measure_mem_lem_464 hK v core_arithmetic_eq_lem_15176 (Fin.val : Fin n → ℕ) (Finset.univ : Finset (Fin n))
    fun i _ j _ h => Fin.ext h
  have h3 : (Finset.univ : Finset (Fin n)).image Fin.val = Finset.range n := by
    ext j
    constructor
    · intro h
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 i.2
    · intro h
      exact Finset.mem_image.2 ⟨⟨j, Finset.mem_range.1 h⟩, Finset.mem_univ _, rfl⟩
  rw [h1, h2, h3]
  exact artin_galois_eq_lem_6558 fun j hj => by simp only [v, if_pos (Finset.mem_range.1 hj)]

end ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs2826

namespace ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1824
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs66 ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs2826

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_402 (c : ℕ) (w : CombinatoricsGraphNs232 L) (cp : ArtinGaloisStruct10 w.toExt) (p₀ : CoreArithmeticNs226 L)
    (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p₀) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (m : ℕ)
    (C : ArtinGaloisNs3010 g m G.n convexMeasureDef_462 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (matrixDef_284 : ℕ) (B : ℝ) (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B) :
    1 ≤ m → m ≤ sc.n → ArtinGaloisStruct632 w G c (CoreArithmeticNs3364.depth sc m) g p₀ convexMeasureDef_462 → (∀ r ≤ G.n, ArtinGaloisNs2378 w sc matrixDef_284 B m (C.convex_measure_ne_zero_lem_166 r)) →
    (∀ k < G.n, ConvexMeasureNs1540 w sc m (G.CoreArithmeticNs3984 k) ∧ ConvexMeasureNs1540 w sc m (G.M k)) → 0 < G.n →
    ∀ ComplexAnalyticNs166 : towerBound → convexMeasureDef_696 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (ComplexAnalyticNs166 = G.R ∨ ∃ j < G.N, ComplexAnalyticNs166 = G.CoreArithmeticNs286 j) →
    ∀ γ γ₀ : convexMeasureDef_312, (∀ k < G.n, convex_measure_eq_lem_1760 γ (G.X k) = w.zmodDef_188 1 (G.X k) fun o => G.prodDef_2 k * w.artinGaloisDef_1058 1 ComplexAnalyticNs166 o) →
    (∀ k < G.n, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (convex_measure_eq_lem_1760 γ₀ (w.zmodDef_188 1 (G.X k) fun o => G.prodDef_2 k * w.artinGaloisDef_1058 1 ComplexAnalyticNs166 o)) o ≠
      G.small (w.artinGaloisDef_1058 1 ComplexAnalyticNs166) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ)) →
      dist (S.nu_2 (g.β.toNNReal • core_arithmetic_prop_lem_1546 (Finset.range G.n) fun j =>
          ℛ.matrix_linear_exists_lem_470 (C.convex_measure_ne_zero_lem_166 (G.n - j)) (G.CoreArithmeticNs3984 j) (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X j)))))
        (S.nu_2 (g.β.toNNReal • artinGaloisDef_720 ℛ G C.convex_measure_ne_zero_lem_166 G.CoreArithmeticNs3984 (G.small (zmodDef_248 w 1 ComplexAnalyticNs166)) 0)) ≤ g.β * (20 * sc.e) := by
  classical
  intro hm1 hmn hF hT hA hnpos ComplexAnalyticNs166 h_supp_mem_hyp_58 γ γ₀ hγ h_step_hyp_46566
  have h_step_hyp_35408 : ∀ k : Fin G.n, ArtinGaloisNs2378 w sc matrixDef_284 B m (C.convex_measure_ne_zero_lem_166 (G.n - k)) := fun k => hT _ (Nat.sub_le _ _)
  have combinatoricsGraphDef_90 : ∀ k : Fin G.n, ConvexMeasureNs1540 w sc m (G.CoreArithmeticNs3984 k) := fun k => (hA k k.2).1
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.card_le_lem_8
  have hcard : (Fintype.card (Fin G.n) : ℝ) ≤ sc.T := by
    rw [Fintype.card_fin]
    have h := hF.card_le
    have hT' : (CoreArithmeticNs3364.depth sc m).T = sc.T := rfl
    rw [hT'] at h
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith
  have h_step_hyp_25760 : MatrixLinearNs1134 fun o (k : Fin G.n) => G.X k o := by
    have h0 := G.deriv_norm_eventually_lem.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.fst _ _) Prod.fst_surjective)
    exact h0
  have val_fld_4958 : MatrixLinearNs1134 fun o (k : Fin G.n) => convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X k)) o := (h_step_hyp_25760.convex_measure_eq_lem_1760 γ).convex_measure_eq_lem_1760 γ₀
  have polynomial_rings_le_lem_644 : MatrixLinearNs1134 fun o (k : Fin G.n) => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 k) (G.small (zmodDef_248 w 1 ComplexAnalyticNs166) k o) :=
    artin_galois_eq_lem_3222 w G ComplexAnalyticNs166 h_supp_mem_hyp_58 1
  obtain ⟨hu1, hI1⟩ := (convex_measure_iff_lem_316 (E := fun k : Fin G.n => convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X k)))).1 val_fld_4958
  obtain ⟨hu2, hI2⟩ := (convex_measure_iff_lem_316
    (E := fun (k : Fin G.n) o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 k) (G.small (zmodDef_248 w 1 ComplexAnalyticNs166) k o))).1 polynomial_rings_le_lem_644
  have poly_eq_of_mvpoly_lem_166 := ℛ.prop_fld_2346 m (fun k : Fin G.n => C.convex_measure_ne_zero_lem_166 (G.n - k)) (fun k => G.CoreArithmeticNs3984 k)
    (fun k => convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X k))) (fun _ => 1) hcard h_step_hyp_35408 combinatoricsGraphDef_90 hu1 (fun _ => le_rfl)
  have mvpoly_poly_eq_lem_1896 := ℛ.prop_fld_2346 m (fun k : Fin G.n => C.convex_measure_ne_zero_lem_166 (G.n - k)) (fun k => G.CoreArithmeticNs3984 k)
    (fun (k : Fin G.n) o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 k) (G.small (zmodDef_248 w 1 ComplexAnalyticNs166) k o)) (fun _ => 1) hcard h_step_hyp_35408 combinatoricsGraphDef_90 hu2
    (fun _ => le_rfl)
  have hω : w.ArtinGaloisNs846 sc.ω := hF.exp_eventually_lem_18.2.2.1.2.1
  have prop_fld_2202 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans w.finrank_card_le_lem_22
  have hc : w.artinGaloisDef_1328 ≤ sc.T := by
    have h_step_hyp_48100 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T := hF.exp_eventually_lem_18.2.2.2
    have : w.artinGaloisDef_1328 ≤ w.artinGaloisDef_1328 ^ 10 := le_self_pow₀ prop_fld_2202 (by norm_num)
    linarith
  have htop : zmodDef_248 w 1 ComplexAnalyticNs166 = w.artinGaloisDef_1058 1 ComplexAnalyticNs166 := by
    funext o
    show ((1 : ℤ) : 𝓞 L) * _ = _
    rw [Int.cast_one, one_mul]
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos G.e
  have h_exp_le_hyp_62 : ∀ α : Fin G.n, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X α))) o ≠
      w.artinGaloisDef_1058 1 (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 α) (G.small (zmodDef_248 w 1 ComplexAnalyticNs166) α o)) o) ≤ (CoreArithmeticNs3364.depth sc m).τ / 2 := by
    intro α
    have hiv : w.artinGaloisDef_1058 1 (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 α) (G.small (zmodDef_248 w 1 ComplexAnalyticNs166) α o)) =
        G.small (w.artinGaloisDef_1058 1 ComplexAnalyticNs166) α := by
      funext o
      show core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 α) (G.small (zmodDef_248 w 1 ComplexAnalyticNs166) α o)) = _
      rw [htop, CoreArithmeticNs3528.CoreArithmeticNs2550.core_arithmetic_eq_lem_214 G _ α.2 o, zmod_eq_lem_198 (w.matrix_linear_eq_of_mvpoly_poly_lem 1)]
    show card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X α))) o ≠
      w.artinGaloisDef_1058 1 (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 α) (G.small (zmodDef_248 w 1 ComplexAnalyticNs166) α o)) o) ≤ sc.τ / 2
    rw [hγ α α.2, hiv]
    refine (h_step_hyp_46566 α α.2).trans ?_
    have h_step_hyp_4998 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ sc.τ * G.u := (div_le_iff₀ hu).1 hF.card_le_fld_20
    rw [div_le_iff₀ hu]
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith [mul_nonneg core_arithmetic_le_lem_1142 (le_trans zero_le_one core_arithmetic_eq_lem_3242)]
  have artin_galois_ne_lem_14 : ∀ P ∈ (CoreArithmeticNs3364.depth sc m).ω.S, ∃ E : Fin G.n × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n),
      w.IsPrimeZmodPropPred2 P (CoreArithmeticNs3364.depth sc m).n ((CoreArithmeticNs3364.depth sc m).τ / 4) E fun α => w.artinGaloisDef_1058 1 (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X α))) := by
    intro P hP
    have h_step_hyp_36616 : P ∈ w.IsMultiplicativeSpectrumPoint := hω hP
    have hQR : (0 : ℝ) < (G.PolynomialRingsNs134 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.PolynomialRingsNs134)
    have h_le_hyp_7570 : (G.PolynomialRingsNs134 : ℝ) ≤ (G.B₀ : ℝ) := by
      have hB := G.prop_fld_1816
      have h4 : (1 : ℝ) ≤ w.artinGaloisDef_1328 ^ 4 * G.val_fld_1494 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ prop_fld_2202) G.prop_fld_2388
      have hS : (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ) : ℝ) = (G.PolynomialRingsNs134 : ℝ) := rfl
      rw [hS] at hB
      nlinarith
    have hh := hF.artin_galois_ne_lem_14 P hP
    have h_mem_hyp_3346 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ (CoreArithmeticNs3364.depth sc m).n := by positivity
    have hX : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (CoreArithmeticNs3364.depth sc m).n / (G.PolynomialRingsNs134 : ℝ) ≤ sc.τ / 32 := by
      have e1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (CoreArithmeticNs3364.depth sc m).n / (G.PolynomialRingsNs134 : ℝ) =
          4 * ((G.n : ℝ) + 1) * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (CoreArithmeticNs3364.depth sc m).n / (G.PolynomialRingsNs134 : ℝ)) := by
        ring
      rw [e1] at hh
      have hx0 : 0 ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (CoreArithmeticNs3364.depth sc m).n / (G.PolynomialRingsNs134 : ℝ) := by positivity
      have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
      have hτ' : (CoreArithmeticNs3364.depth sc m).τ = sc.τ := rfl
      rw [hτ'] at hh
      nlinarith
    have h_le_hyp_15198 : (P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n ≤ G.B₀ := by
      have : ((P : ℕ) : ℝ) ^ (CoreArithmeticNs3364.depth sc m).n ≤ (G.PolynomialRingsNs134 : ℝ) := by
        have h' : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (CoreArithmeticNs3364.depth sc m).n ≤ sc.τ / 32 * G.PolynomialRingsNs134 :=
          (div_le_iff₀ hQR).1 hX
        have hτ1 : sc.τ ≤ 1 := by
          have hT : (0 : ℝ) < sc.T := by linarith [sc.artin_galois_le_lem_1846]
          have h_ideal_eq_hyp_18 : sc.e / sc.T ≤ 1 := by
            rw [div_le_one hT]
            have : sc.e ≤ 1 / sc.T := sc.tot_deg_le_lem_36
            have : 1 / sc.T ≤ 1 := by rw [div_le_one hT]; linarith [sc.artin_galois_le_lem_1846]
            linarith [sc.artin_galois_le_lem_1846]
          exact sc.prop_fld_2020.trans (pow_le_one₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le hT.le) h_ideal_eq_hyp_18)
        nlinarith
      exact_mod_cast this.trans h_le_hyp_7570
    have hBN : ∀ α : Fin G.n, G.B₀ ≤ G.CoreArithmeticNs3984 α := fun α => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
    obtain ⟨E, hE⟩ := w.card_zmod_eq_of_prime_lem_6 h_step_hyp_36616 (CoreArithmeticNs3364.depth sc m).n (q := fun α : Fin G.n => G.CoreArithmeticNs3984 α) G.B₀ h_le_hyp_15198 hBN
      (fun α => convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X α))) val_fld_4958
    have h_sum_hyp_8 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n : ℕ) : ℝ) / (G.B₀ : ℝ) ≤
        (CoreArithmeticNs3364.depth sc m).τ / 4 := by
      push_cast
      have hB0 : (0 : ℝ) < G.B₀ := hQR.trans_le h_le_hyp_7570
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (CoreArithmeticNs3364.depth sc m).n / (G.B₀ : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (CoreArithmeticNs3364.depth sc m).n / (G.PolynomialRingsNs134 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hQR h_le_hyp_7570
        _ ≤ sc.τ / 32 := hX
        _ ≤ sc.τ / 4 := by linarith [sc.core_arithmetic_lt_lem_244]
    exact ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans h_sum_hyp_8⟩
  have hdist := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs2986.integral_le_lem w poly_eq_of_mvpoly_lem_166 mvpoly_poly_eq_lem_1896 hω hc h_exp_le_hyp_62 artin_galois_ne_lem_14
  ·
    haveI : w.W.IsDense := w.toConvexMeasureReductionNs.toExt.artin_galois_eq_lem_1964
    obtain ⟨K1, hK1, h_mem_hyp_2744, -⟩ := convex_measure_mem_lem_294 (W := w.W) hI1
      (x := fun k : Fin G.n => ℛ.matrix_linear_exists_lem_470 (C.convex_measure_ne_zero_lem_166 (G.n - k)) (G.CoreArithmeticNs3984 k) (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X k))))
      fun k => ⟨ℛ.coreArithmeticDef_824 _ (h_step_hyp_35408 k) (combinatoricsGraphDef_90 k) (hu1 k), ℛ.fix _ (h_step_hyp_35408 k) (combinatoricsGraphDef_90 k) (hu1 k)⟩
    obtain ⟨K2, hK2, h_mem_hyp_668, -⟩ := convex_measure_mem_lem_294 (W := w.W) hI2
      (x := fun k : Fin G.n => ℛ.matrix_linear_exists_lem_470 (C.convex_measure_ne_zero_lem_166 (G.n - k)) (G.CoreArithmeticNs3984 k)
        fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 k) (G.small (zmodDef_248 w 1 ComplexAnalyticNs166) k o))
      fun k => ⟨ℛ.coreArithmeticDef_824 _ (h_step_hyp_35408 k) (combinatoricsGraphDef_90 k) (hu2 k), ℛ.fix _ (h_step_hyp_35408 k) (combinatoricsGraphDef_90 k) (hu2 k)⟩
    have hb1 : (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin G.n =>
        ((fun _ => (1 : ℝ≥0)) k) • ℛ.matrix_linear_exists_lem_470 (C.convex_measure_ne_zero_lem_166 (G.n - k)) (G.CoreArithmeticNs3984 k) (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X k)))) =
        core_arithmetic_prop_lem_1546 (Finset.range G.n) fun j => ℛ.matrix_linear_exists_lem_470 (C.convex_measure_ne_zero_lem_166 (G.n - j)) (G.CoreArithmeticNs3984 j) (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X j))) := by
      rw [artin_galois_eq_lem_6558 fun k _ => one_smul ℝ≥0 _]
      exact artin_galois_eq_lem_366 hK1 G.n
        (fun j => ℛ.matrix_linear_exists_lem_470 (C.convex_measure_ne_zero_lem_166 (G.n - j)) (G.CoreArithmeticNs3984 j) (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X j)))) fun j hj => h_mem_hyp_2744 ⟨j, hj⟩
    have hb2 : (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin G.n =>
        ((fun _ => (1 : ℝ≥0)) k) • ℛ.matrix_linear_exists_lem_470 (C.convex_measure_ne_zero_lem_166 (G.n - k)) (G.CoreArithmeticNs3984 k)
          fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 k) (G.small (zmodDef_248 w 1 ComplexAnalyticNs166) k o)) =
        artinGaloisDef_720 ℛ G C.convex_measure_ne_zero_lem_166 G.CoreArithmeticNs3984 (G.small (zmodDef_248 w 1 ComplexAnalyticNs166)) 0 := by
      rw [artin_galois_eq_lem_6558 fun k _ => one_smul ℝ≥0 _, artin_galois_eq_lem_4112]
      exact artin_galois_eq_lem_366 hK2 G.n
        (fun j => ℛ.matrix_linear_exists_lem_470 (C.convex_measure_ne_zero_lem_166 (G.n - j)) (G.CoreArithmeticNs3984 j) fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 j) (G.small (zmodDef_248 w 1 ComplexAnalyticNs166) j o))
        fun j hj => h_mem_hyp_668 ⟨j, hj⟩
    have hx := hdist
    rw [hb1, hb2] at hx
    have h_eq_hyp_9754 : (core_arithmetic_prop_lem_1546 (Finset.range G.n) fun j =>
        ℛ.matrix_linear_exists_lem_470 (C.convex_measure_ne_zero_lem_166 (G.n - j)) (G.CoreArithmeticNs3984 j) (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X j)))).integrable_integral_eq_of_tendsto_lem = 0 :=
      artin_galois_eq_zero_lem_362 _ _ fun j hj => (ℛ.coreArithmeticDef_824 _ (h_step_hyp_35408 ⟨j, Finset.mem_range.1 hj⟩) (combinatoricsGraphDef_90 ⟨j, Finset.mem_range.1 hj⟩)
        (hu1 ⟨j, Finset.mem_range.1 hj⟩)).integrable_integral_eq_of_tendsto_lem
    have h_eq_hyp_374 : (artinGaloisDef_720 ℛ G C.convex_measure_ne_zero_lem_166 G.CoreArithmeticNs3984 (G.small (zmodDef_248 w 1 ComplexAnalyticNs166)) 0).integrable_integral_eq_of_tendsto_lem = 0 := by
      rw [artin_galois_eq_lem_4112]
      exact artin_galois_eq_zero_lem_362 _ _ fun j hj => (ℛ.coreArithmeticDef_824 _ (h_step_hyp_35408 ⟨j, Finset.mem_range.1 hj⟩)
        (combinatoricsGraphDef_90 ⟨j, Finset.mem_range.1 hj⟩) (hu2 ⟨j, Finset.mem_range.1 hj⟩)).integrable_integral_eq_of_tendsto_lem
    have h_mem_hyp_3636 : ∀ y : w.W.M.F, y.integrable_integral_eq_of_tendsto_lem = 0 → y.matrix_linear_eq_lem_3254 = y := fun y hy => by
      unfold FilteredRingGrading.matrix_linear_eq_lem_3254
      rw [hy, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ y : w.W.M.F, y.integrable_integral_eq_of_tendsto_lem = 0 → (g.β.toNNReal • y).integrable_integral_eq_of_tendsto_lem = 0 := fun y hy => by
      rw [FilteredRingGrading.integral_le_lem_12, hy, mul_zero]
    have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.val_fld_5168.le
    have h1 := (S.norm_iff_lem.abs_eq_zero_lem_218 (g.β.toNNReal • core_arithmetic_prop_lem_1546 (Finset.range G.n) fun j =>
        ℛ.matrix_linear_exists_lem_470 (C.convex_measure_ne_zero_lem_166 (G.n - j)) (G.CoreArithmeticNs3984 j) (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X j))))
      (g.β.toNNReal • artinGaloisDef_720 ℛ G C.convex_measure_ne_zero_lem_166 G.CoreArithmeticNs3984 (G.small (zmodDef_248 w 1 ComplexAnalyticNs166)) 0)).1
    rw [h_mem_hyp_3636 _ (polynomial_rings_eq_of_mvpoly_poly_lem_560 _ h_eq_hyp_9754), h_mem_hyp_3636 _ (polynomial_rings_eq_of_mvpoly_poly_lem_560 _ h_eq_hyp_374), CoreArithmeticNs3666.convex_measure_eq_zero_lem, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hx g.val_fld_5168.le)

end ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1824
