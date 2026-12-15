module

public import Proofs.ConvexMeasure.ConvexMeasureNs1448PolynomialRingsNs50
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLePart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPrimeInjLe
public import Proofs.ConvexMeasure.ConvexMeasureNs508ConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs1106ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs570CoprimeEqPrime
import Proofs.CombinatoricsGraph.AnalyticZeroFreeConvexMeasureEq
import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart2
import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureEqPart2
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1448.ConvexMeasureNs1020

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries

namespace ArtinGaloisNs1522

theorem artin_galois_prop_lem_2486 {A : MatrixLinearNs110} {Γ Δ : Type} {Y : towerBound → Γ} {Z : towerBound → Δ} (h : IsConvexMeasureEqPred184 Y Z) {y : A.M.F}
    (hy : ConvexMeasureConeNs2 Y y) : ConvexMeasureConeNs2 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

end ArtinGaloisNs1522

open ArtinGaloisNs1522 in
theorem log_le_lem_1370 (hH : IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.ConvexMeasureNs1206 sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → ZmodLogZmodStruct w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : towerBound → ZMod (q' α)), MatrixLinearNs1134 X →
        |norm_integral_eq_of_measurable_lem ((ζ' α h).Y X) ^ 2 - sumIntegralDef sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
    ∀ (CoreArithmeticNs3504 : σ → ℕ) [∀ α, NeZero (CoreArithmeticNs3504 α)], (∀ α ∈ ch, CoreArithmeticNs3504 α = primeProdPrimeDef_2 Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (CoreArithmeticNs3504 α) P) →
      (∀ α ∈ ch, (CoreArithmeticNs3504 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : towerBound → PolynomialRingsNs50 N ch q CoreArithmeticNs3504) (Z : towerBound → ArtinGaloisNs1492 N ch q q'), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C Z) →
      tensorLiouvilleDef_126 (w.zmodDef_132 N J fun k ω => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) ≤
        100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T := by
  classical
  obtain ⟨c₁, h₁⟩ := ArtinDedekindLSeries.ConvexMeasureNs1106.convex_measure_prop_of_log_lem_66 hH
  refine ⟨c₁, ?_⟩
  intro c hc w hw sc g S z h_step_hyp_10188 σ _ _ N a q Ω _ hF J M hM h_ne_zero_hyp_434 h_step_hyp_5328 ch q' _ h_le_hyp_10924 h_step_hyp_26940 ζ' hζ' m Q A _ _ _ _ _ CoreArithmeticNs3504 _
    _ hcop h_le_hyp_14392 C Z h_eq_hyp_8466
  obtain ⟨X₁, E, X', hU, h_step_hyp_20834, hcell, -, -⟩ := witt_subspace_ne_zero_of_prime_spectrum_ideal_lem N ch q q' CoreArithmeticNs3504 w C Z h_eq_hyp_8466
  have core_arithmetic_eq_lem_15176 : (fun k ω => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k) = zmodZmodDef_180 ch X₁ E X' :=
    funext fun k => funext fun ω => h_step_hyp_20834 k ω
  rw [core_arithmetic_eq_lem_15176, hcell]
  set V : ∀ k : σ × Fin N, towerBound → ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) :=
    fun k ω => (X₁ k ω, E k ω, X' k ω) with h_step_hyp_56340
  have hUV : MatrixLinearNs1134 fun ω k => V k ω := hU
  have h_step_hyp_26658 : CombinatoricsGraphNs454 V := (convex_measure_iff_lem_316.1 hUV).2
  have h_le_hyp_12146 : ∀ k, MatrixLinearNs1134 (V k) := (convex_measure_iff_lem_316.1 hUV).1
  have h_mem_hyp_4110 : ∀ k, MatrixLinearNs1134 (zmodZmodDef_180 ch X₁ E X' k) := by
    intro k
    let hk : ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun b =>
      if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((CoreArithmeticNs3504 k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
    let e : ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) ≃ ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) :=
      { toFun := fun p => (p.1 + hk p.2, p.2)
        invFun := fun p => (p.1 - hk p.2, p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (h_le_hyp_12146 k) e
    have h2 : (fun ω => e (V k ω)) = mvpoly_poly_eq_lem_28 (zmodZmodDef_180 ch X₁ E X' k) (fun ω => (E k ω, X' k ω)) := by
      funext ω
      simp only [e, hk, Equiv.coe_fn_mk, zmodZmodDef_180, mvpoly_poly_eq_lem_28, h_step_hyp_56340]
      by_cases hk' : k.1 ∈ ch <;> simp [hk', add_assoc]
    rw [h2] at h1
    exact MatrixLinearNs1134.computable_eq_lem_10 h1
  have h_eq_hyp_9734 : ∀ k, IsConvexMeasureEqPred184 (zmodZmodDef_180 ch X₁ E X' k) (V k) := by
    intro k ω ω' h
    simp only [h_step_hyp_56340, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [zmodZmodDef_180, h1, h2, h3]
  let mvpoly_poly_eq_zero_of_prime_val_lem : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) → ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) :=
    fun _ x => (x.1, x.2.1)
  have hV2 : CombinatoricsGraphNs454 fun k => mvpoly_poly_eq_zero_of_prime_val_lem k ∘ V k := AnalyticZeroFree.core_arithmetic_eq_lem_23552 h_step_hyp_26658 mvpoly_poly_eq_zero_of_prime_val_lem
  have hL2 : ∀ k, Loc (mvpoly_poly_eq_zero_of_prime_val_lem k ∘ V k) := hV2.1
  have h_step_hyp_18170 : ∀ k, mvpoly_poly_eq_lem_28 (X₁ k) (E k) = mvpoly_poly_eq_zero_of_prime_val_lem k ∘ V k := fun k => funext fun ω => rfl
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210) hV2
    (x := fun k => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_zero_of_prime_val_lem k ∘ V k)) fun k => ⟨convex_measure_eq_lem_3042 (hL2 k), convex_measure_eq_lem_6708 (hL2 k)⟩
  set y : σ × Fin N → w.A.M.F := fun k => if k.1 ∈ ch then IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) else 0
    with h_step_hyp_12596
  have hcp : w.zmodDef_34 ch X₁ E = core_arithmetic_prop_lem_1546 Finset.univ y := by
    unfold CombinatoricsGraphNs232.zmodDef_34
    exact ConvexMeasureNs570.convex_measure_eq_lem_3712 h_step_hyp_13302 (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => by rw [h_step_hyp_18170 k]; exact hmem k
  set x : σ × Fin N → w.A.M.F := fun k => (J k.1).Y (zmodZmodDef_180 ch X₁ E X' k) with h_step_hyp_6264
  have hx : ∀ k, (x k).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (V k) (x k) := fun k =>
    ⟨(J k.1).mean _ (h_mem_hyp_4110 k), artin_galois_prop_lem_2486 (h_eq_hyp_9734 k) ((J k.1).fix _ (h_mem_hyp_4110 k))⟩
  have hy : ∀ k, (y k).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (V k) (y k) := by
    intro k
    by_cases hk : k.1 ∈ ch
    · simp only [h_step_hyp_12596, if_pos hk]
      rw [h_step_hyp_18170 k]
      refine ⟨AnalyticZeroFree.combinatorics_graph_eq_zero_lem_344 _ (hL2 k), artin_galois_prop_lem_2486 (fun ω ω' h => by simp only [Function.comp, h]) (convex_measure_eq_lem_6708 (hL2 k))⟩
    · simp only [h_step_hyp_12596, if_neg hk]
      exact ⟨FilteredRingGrading.convex_measure_eq_zero_lem_854, (closed_abs_eq_lem_2 _).1.zero⟩
  have h_eq_hyp_3608 : w.zmodDef_132 N J (zmodZmodDef_180 ch X₁ E X') = core_arithmetic_prop_lem_1546 Finset.univ x := by
    unfold CombinatoricsGraphNs232.zmodDef_132 CombinatoricsGraphNs232.IsZmodEqPred2
    rfl
  rw [h_eq_hyp_3608, hcp, (AnalyticZeroFree.IsMvpolyPolyEqPred34 h_step_hyp_26658 hx hy).2.2]
  have val_fld_2864 : 0 ≤ 100 / Real.sqrt sc.T := by positivity
  have h_abs_hyp_36 : ∀ k : σ × Fin N, tensorLiouvilleDef_126 (x k) (y k) ≤ 100 / Real.sqrt sc.T := by
    intro k
    by_cases hk : k.1 ∈ ch
    · have h_step_hyp_49442 := (h₁ c hc w hw sc g S z h_step_hyp_10188 (a k.1) (hF.tiles k.1) (q k.1) (hF.log_le_fld_12 k.1) (J k.1) (M k.1)
        (hM k.1) (h_ne_zero_hyp_434 k.1) (h_step_hyp_5328 k.1) (q' k.1) (h_le_hyp_10924 k.1 hk) (ζ' k.1 hk) (hζ' k.1 hk) (CoreArithmeticNs3504 k.1) (hcop k.1 hk)
        (h_le_hyp_14392 k.1 hk) (X₁ k) (E k) (X' k) (h_le_hyp_12146 k)).1
      have hxk : x k = (J k.1).Y fun o => X₁ k o + ((E k o).val : ZMod (q k.1)) +
          ((CoreArithmeticNs3504 k.1 * (X' k o).val : ℕ) : ZMod (q k.1)) := by
        show (J k.1).Y (zmodZmodDef_180 ch X₁ E X' k) = _
        congr 1
        funext o
        simp [zmodZmodDef_180, hk]
      rw [hxk]
      simp only [h_step_hyp_12596, if_pos hk]
      exact (le_abs_self _).trans h_step_hyp_49442
    · simp only [h_step_hyp_12596, if_neg hk, convex_measure_eq_zero_lem_128]
      exact val_fld_2864
  calc ∑ k, tensorLiouvilleDef_126 (x k) (y k) ≤ ∑ _k : σ × Fin N, 100 / Real.sqrt sc.T := Finset.sum_le_sum fun k _ => h_abs_hyp_36 k
    _ = 100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      ring

end ArtinDedekindLSeries.ConvexMeasureNs1448.ConvexMeasureNs1020

end
