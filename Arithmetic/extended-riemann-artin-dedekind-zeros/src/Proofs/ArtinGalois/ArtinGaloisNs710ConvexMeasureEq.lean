module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart5
public import Proofs.ArtinGalois.ArtinGaloisNs318AbsMem8
public import Proofs.ArtinGalois.QuantitativeCardLt12
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.CoreArithmetic.CoreArithmeticNs1624PolynomialRingsEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs710

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace CoreArithmeticNs2976

theorem convex_measure_eq_lem_4318 (v : AnalyticZeroFree.CombinatoricsGraphNs232) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ τ : Type} [Fintype σ]
    [DecidableEq σ] [Fintype τ] [DecidableEq τ] (a : σ × τ → ℕ → ℝ → ℝ≥0) (ha : ∀ i, ConvexMeasureNs1910 n (a i))
    (E : σ × τ → towerBound → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 fun o i => E i o) :
    v.ideal_mem_of_mvpoly_poly_lem P n a E =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => core_arithmetic_prop_lem_1546 Finset.univ fun β => v.cone_2 P n (a (α, β)) (E (α, β)) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  have h_eq_hyp_4118 := convex_measure_prop_of_zmod_lem_218 hE
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 (convex_measure_eq_of_zmod_lem_4 hE) (x := fun i => primeZmodDef_20 (v.sys P h7) n (a i) (E i))
    fun i => ⟨(AnalyticZeroFree.Cone.convex_measure_eq_lem_180 (v.sys P h7) (ha i)).coreArithmeticDef_824 _ (h_eq_hyp_4118 i),
      (AnalyticZeroFree.Cone.convex_measure_eq_lem_180 (v.sys P h7) (ha i)).eqv.polynomial_rings_exists_lem (h_eq_hyp_4118 i)⟩
  have hc : ∀ (b : ℕ → ℝ → ℝ≥0) (F : towerBound → ZMod ((P : ℕ) ^ n)),
      v.cone_2 P n b F = (v.core P).convexMeasureDef_4 (primeZmodDef_20 (v.sys P h7) n b F) := fun b F => by
    rw [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos h7]
  have e1 := AnalyticZeroFree.Core.convex_measure_eq_lem_4208 (v.core P) Finset.univ (fun i => primeZmodDef_20 (v.sys P h7) n (a i) (E i))
  have matrix_linear_eq_lem_9940 := AnalyticZeroFree.Core.convex_measure_eq_lem_4208 (v.core P) Finset.univ
    (fun α => core_arithmetic_prop_lem_1546 Finset.univ fun β => primeZmodDef_20 (v.sys P h7) n (a (α, β)) (E (α, β)))
  have e2 : ∀ α, (v.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ fun β => primeZmodDef_20 (v.sys P h7) n (a (α, β)) (E (α, β))) =
      core_arithmetic_prop_lem_1546 Finset.univ fun β => v.cone_2 P n (a (α, β)) (E (α, β)) := fun α => by
    rw [AnalyticZeroFree.Core.convex_measure_eq_lem_4208]; simp only [hc]
  calc v.ideal_mem_of_mvpoly_poly_lem P n a E = (v.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ fun i => primeZmodDef_20 (v.sys P h7) n (a i) (E i)) := by
        rw [e1]; simp only [AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem, hc]
    _ = (v.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ fun α => core_arithmetic_prop_lem_1546 Finset.univ fun β =>
          primeZmodDef_20 (v.sys P h7) n (a (α, β)) (E (α, β))) := by
        rw [CoreArithmeticNs488.core_arithmetic_eq_lem_576 hK (w := fun i => primeZmodDef_20 (v.sys P h7) n (a i) (E i)) hmem]
    _ = _ := by rw [matrix_linear_eq_lem_9940]; simp only [e2]

end CoreArithmeticNs2976

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_of_card_lem_88 {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 sc.ω S G) (hc : w.artinGaloisDef_1328 ≤ sc.T)
    (hST : S ≤ sc.T) (h_lt_hyp_240 : sc.e ≤ S⁻¹ ^ 14) (h_le_hyp_8974 : sc.τ ≤ tau_2 S) {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (a α))
    (h_log_height_hyp_40 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α))
    (hX : MatrixLinearNs1134 (fun o α => X α o)) :
    ∃ x' : w.W.M.F, w.IsRat x' (sc.G ^ 2 * S ^ 20) (sc.G ^ 2 * S ^ 20) ∧ dist x' (w.artinGaloisDef_958 J X) ≤ S⁻¹ ∧
      sc.ω.ConvexMeasureNs2124 S⁻¹ fun P => ∀ E : σ × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n),
        w.IsPrimeZmodPropPred2 P sc.n sc.τ E (fun α => w.artinGaloisDef_1058 1 (X α)) →
          dist (w.zmodZmodDef P (w.artinGaloisDef_958 J X)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (fun i => a i.1 i.2) E) ≤ S⁻¹ := by
  classical
  have hIn : w.ArtinGaloisNs846 sc.ω := hreg.2.1
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have hG : 100 ≤ sc.G := hT.trans sc.polynomial_rings_le_lem_1844
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  obtain ⟨h_det_hyp_82, -⟩ := (convex_measure_iff_lem_316 (E := X)).mp hX
  obtain ⟨N₁, h_step_hyp_1254⟩ : ∃ k : ℕ, k = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  obtain ⟨N₂, h_step_hyp_43222⟩ : ∃ k : ℕ, k = max (Fintype.card σ) 1 := ⟨_, rfl⟩
  have hN₁ : 1 ≤ N₁ := by rw [h_step_hyp_1254]; exact Fintype.card_pos
  have hN₂ : 1 ≤ N₂ := by rw [h_step_hyp_43222]; exact le_max_right _ _
  have h_mem_hyp_574 : Fintype.card σ ≤ N₂ := by rw [h_step_hyp_43222]; exact le_max_left _ _
  have h_le_hyp_7720 : Fintype.card w.D = N₁ := by
    rw [h_step_hyp_1254, w.finrank_card_le_lem_2, ← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_eq_fintype_card]
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have h_mem_hyp_1054 : w.artinGaloisDef_1328 ≤ S := (le_self_pow₀ (core_arithmetic_eq_lem_3242.trans hdc) (by norm_num)).trans hreg.2.2
  have h_le_hyp_4788 : (N₁ : ℝ) ≤ S := by rw [← h_le_hyp_7720]; linarith
  have hM : (N₁ : ℝ) * N₂ ≤ S := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · have : N₂ = 1 := by simp [h_step_hyp_43222, h0]
      rw [this, Nat.cast_one, mul_one]; exact h_le_hyp_4788
    · have : N₂ = Fintype.card σ := by rw [h_step_hyp_43222]; exact max_eq_left h0
      rw [Fintype.card_prod, Nat.cast_mul] at h_log_height_hyp_40
      rw [this, h_step_hyp_1254, mul_comm]; exact h_log_height_hyp_40
  have hu1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have he₀ : sc.e ≤ S⁻¹ ^ 4 := h_lt_hyp_240.trans (pow_le_pow_of_le_one (by positivity) hu1 (by norm_num))
  set S₁ : ℝ := (N₁ : ℝ) * (sc.G + 2) with hS₁
  set B₁ : ℝ := (N₁ : ℝ) * sc.G + w.artinGaloisDef_1328 * N₁ * S₁ * Real.log (2 * S₁ / S⁻¹ ^ 4) with hB₁
  set S₂ : ℝ := (N₂ : ℝ) * (2 * S₁ + 2) with hS₂
  set e₂ : ℝ := 20 * (N₁ : ℝ) * S⁻¹ ^ 4 with he₂
  set B₂ : ℝ := (N₂ : ℝ) * B₁ + w.artinGaloisDef_1328 * N₂ * S₂ * Real.log (2 * S₂ / e₂) with hB₂
  obtain ⟨h_step_hyp_27026, h_step_hyp_48482, h_le_hyp_13314, h_le_hyp_7976, h_eq_hyp_3684, h_le_hyp_732, hR, hB⟩ := CoreArithmeticNs1624.IsValIffPred12 (d := (Fintype.card w.D : ℝ))
    (Λ := sc.ω.Λ) (e := sc.e) hS hG (by exact_mod_cast hN₁) (by exact_mod_cast hN₂) hM h_mem_hyp_1054 core_arithmetic_eq_lem_3242 hdc he0
    h_lt_hyp_240 sc.prop_fld_1558 hS₁ hB₁ hS₂ he₂ hB₂
  have core_arithmetic_prop_lem_2390 : ∀ α, w.ConvexMeasureNs14 (w.mvpoly_poly_matrix_eq_lem_62 (J α) (X α)) (2 * S₁) B₁ e₂ ∧
      sc.ω.ConvexMeasureNs2124 (S⁻¹ ^ 3) fun P => dist (w.zmodZmodDef P (w.mvpoly_poly_matrix_eq_lem_62 (J α) (X α)))
        (core_arithmetic_prop_lem_1546 Finset.univ fun τ' => w.zmodZmodDef P ((J α τ').Y (X α))) ≤ e₂ + S⁻¹ ^ 3 := by
    intro α
    obtain ⟨h1, h2⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := N₁) (by rw [h_step_hyp_1254]; exact Finset.card_univ.le) hN₁
      (fun τ' => (J α τ').Y (X α)) (fun _ => 1) sc.ω hIn (R₀ := sc.G) (B₀ := sc.G) (e₀ := S⁻¹ ^ 4)
      (e₁ := S⁻¹ ^ 3) (S := S₁) (fun τ' _ => ((J α τ').coreArithmeticDef_824 _ (h_det_hyp_82 α)).integrable_integral_eq_of_tendsto_lem)
      (fun τ' _ => AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs14.mono w ((J α τ').approx _ (h_det_hyp_82 α)) le_rfl le_rfl he₀)
      (fun _ _ => le_rfl) (by linarith) (by linarith) (by positivity)
      (pow_le_one₀ (by positivity) hu1) (by positivity) hS₁ h_step_hyp_27026
    simp only [one_smul] at h1 h2
    exact ⟨h1, h2⟩
  have prop_fld_860 := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.artin_galois_eq_lem_8628 w J X h_det_hyp_82
  obtain ⟨hA, hC⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := N₂) (Finset.card_univ.le.trans h_mem_hyp_574) hN₂
    (fun α => w.mvpoly_poly_matrix_eq_lem_62 (J α) (X α)) (fun _ => 1) sc.ω hIn (R₀ := 2 * S₁) (B₀ := B₁) (e₀ := e₂)
    (e₁ := S⁻¹ ^ 3) (S := S₂) (fun α _ => (prop_fld_860.1 α).2.integrable_integral_eq_of_tendsto_lem) (fun α _ => (core_arithmetic_prop_lem_2390 α).1)
    (fun _ _ => le_rfl) h_le_hyp_7976 h_le_hyp_13314 h_eq_hyp_3684 h_le_hyp_732 (by positivity) hS₂ h_step_hyp_48482
  simp only [one_smul] at hA hC
  obtain ⟨hdist, h_step_hyp_34028, h_step_hyp_47216⟩ := CoreArithmeticNs1624.abelian_heights_le_of_log_lem_6 (m := (Fintype.card σ : ℝ)) (e := sc.e) hS
    (by exact_mod_cast hN₁) (by exact_mod_cast hN₂) (by positivity) (by exact_mod_cast h_mem_hyp_574) hM he0.le h_lt_hyp_240
  obtain ⟨y, hy, h_step_hyp_37684⟩ := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs14.mono w hA hR hB h_step_hyp_47216
  refine ⟨y, hy, h_step_hyp_37684, ?_⟩
  have h_step_hyp_38256 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 sc.ω (Finset.univ : Finset (σ × (L ≃ₐ[ℚ] L))) (fun _ => sc.e) _
    (fun i _ => (J i.1 i.2).names (X i.1) (h_det_hyp_82 i.1))
  have h_eq_hyp_126 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 sc.ω (Finset.univ : Finset σ) (fun _ => S⁻¹ ^ 3) _
    (fun α _ => (core_arithmetic_prop_lem_2390 α).2)
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω h_step_hyp_38256 h_eq_hyp_126) hC) ?_ ?_
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
      ← h_step_hyp_1254]
    linarith
  rintro P hP ⟨⟨h_mem_hyp_3346, hPs⟩, hPc⟩ E hE
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have val_fld_2826 : MatrixLinearNs1134 (fun o i => E i o) := by convert hE.1
  have hIs : ∀ α τ', w.ConvexMeasureNs1418 P sc.n sc.τ (E (α, τ')) (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem τ') (X α o)) := by
    intro α τ'
    refine ⟨(convex_measure_iff_lem_316.mp val_fld_2826).1 (α, τ'), ?_⟩
    have h := hE.2 α τ'
    have h_eq_hyp_9734 : (fun o => E (α, τ') o ≠ w.matrix_linear_exists_lem_470 P sc.n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem τ') (X α o))) =
        fun o => E (α, τ') o ≠ w.matrix_linear_exists_lem_470 P sc.n (τ' • w.artinGaloisDef_1058 1 (X α) o) := by
      funext o; rw [← w.artin_galois_eq_lem_4820 τ' (X α) o]
    rw [h_eq_hyp_9734]; exact h
  have matrix_linear_exists_of_mvpoly_poly_lem_80 := CoreArithmeticNs2976.convex_measure_eq_lem_4318 w.combinatoricsGraphDef_32 h7 sc.n (fun i => a i.1 i.2) (fun i => (J i.1 i.2).convex_measure_eq_lem_2594) E val_fld_2826
  have has_deriv_eq_lem_62 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.zmodZmodDef P (w.mvpoly_poly_matrix_eq_lem_62 (J α) (X α)))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => core_arithmetic_prop_lem_1546 Finset.univ fun τ' => w.zmodZmodDef P ((J α τ').Y (X α))) ≤
      Fintype.card σ * (e₂ + S⁻¹ ^ 3) := by
    refine (sum_le_lem_206 _ _ _).trans ((Finset.sum_le_sum fun α _ => hPs α (Finset.mem_univ α)).trans
      (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have core_arithmetic_prop_lem_2620 : ∀ α, dist (core_arithmetic_prop_lem_1546 Finset.univ fun τ' => w.zmodZmodDef P ((J α τ').Y (X α)))
      (core_arithmetic_prop_lem_1546 Finset.univ fun τ' => w.combinatoricsGraphDef_32.cone_2 P sc.n (a α τ') (E (α, τ'))) ≤ N₁ * sc.e := fun α => by
    refine (sum_le_lem_206 _ _ _).trans ((Finset.sum_le_sum fun τ' _ =>
      h_mem_hyp_3346 (α, τ') (Finset.mem_univ _) (E (α, τ')) (hIs α τ')).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_hyp_1254]
  have h_poly_hyp_102 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => core_arithmetic_prop_lem_1546 Finset.univ fun τ' => w.zmodZmodDef P ((J α τ').Y (X α)))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => core_arithmetic_prop_lem_1546 Finset.univ fun τ' => w.combinatoricsGraphDef_32.cone_2 P sc.n (a α τ') (E (α, τ'))) ≤
      Fintype.card σ * (N₁ * sc.e) := by
    refine (sum_le_lem_206 _ _ _).trans ((Finset.sum_le_sum fun α _ => core_arithmetic_prop_lem_2620 α).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [matrix_linear_exists_of_mvpoly_poly_lem_80]
  calc dist (w.zmodZmodDef P (w.artinGaloisDef_958 J X))
        (core_arithmetic_prop_lem_1546 Finset.univ fun α => core_arithmetic_prop_lem_1546 Finset.univ fun τ' => w.combinatoricsGraphDef_32.cone_2 P sc.n (a α τ') (E (α, τ')))
      ≤ dist (w.zmodZmodDef P (w.artinGaloisDef_958 J X)) (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.zmodZmodDef P (w.mvpoly_poly_matrix_eq_lem_62 (J α) (X α))) +
          dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.zmodZmodDef P (w.mvpoly_poly_matrix_eq_lem_62 (J α) (X α)))
            (core_arithmetic_prop_lem_1546 Finset.univ fun α => core_arithmetic_prop_lem_1546 Finset.univ fun τ' => w.zmodZmodDef P ((J α τ').Y (X α))) +
          dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => core_arithmetic_prop_lem_1546 Finset.univ fun τ' => w.zmodZmodDef P ((J α τ').Y (X α)))
            (core_arithmetic_prop_lem_1546 Finset.univ fun α => core_arithmetic_prop_lem_1546 Finset.univ fun τ' => w.combinatoricsGraphDef_32.cone_2 P sc.n (a α τ') (E (α, τ'))) :=
        dist_triangle4 _ _ _ _
    _ ≤ (20 * N₂ * e₂ + S⁻¹ ^ 3) + Fintype.card σ * (e₂ + S⁻¹ ^ 3) + Fintype.card σ * (N₁ * sc.e) :=
        add_le_add_three hPc has_deriv_eq_lem_62 h_poly_hyp_102
    _ ≤ S⁻¹ := hdist

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs710
