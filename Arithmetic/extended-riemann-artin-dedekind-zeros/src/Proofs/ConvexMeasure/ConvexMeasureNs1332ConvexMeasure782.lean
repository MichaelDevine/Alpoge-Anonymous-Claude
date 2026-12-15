module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.CoreArithmetic.FilterZmod308
public import Proofs.ConvexMeasure.ConvexMeasureNs1826ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1826LogLe1228
public import Proofs.CombinatoricsGraph.ConvexMeasureNs1826CombinatoricsGraphLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1332

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

open ArtinDedekindLSeries.ConvexMeasureNs1826

section CombinatoricsGraphNs822

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))

private theorem convex_measure_prop_lem_782 {sc : CoreArithmeticNs3364} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) a) {B : towerBound → MatrixLinearNs796 (κ := κ) Q} (hB : MatrixLinearNs1134 B) {K : ℝ} (hK : 0 < K)
    (hF : ConvexMeasureNs1216 K Q) {b : ℤ} (hb : |b| ≤ 2) {τ' err : ℝ}
    (hτ' : ∀ i : Fin (m + 1), (m + 1) * sc.τ + (2 / K + 2 / Q i) ≤ τ')
    (hP : ∀ E' : MatrixLinearNs1586 κ m → towerBound → ZMod ((P : ℕ) ^ sc.n),
      (∀ α, ConvexMeasureNs634 τ' (E' α) (core_arithmetic_iff_lem_206 fun o => combinatorics_graph_eq_lem_26 b (B o) α)) →
        dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α : MatrixLinearNs1586 κ m =>
            ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • (J α.2).Y (fun o => combinatorics_graph_eq_lem_26 b (B o) α)))
          (core_arithmetic_prop_lem_1546 Finset.univ fun α : MatrixLinearNs1586 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.cone_2 P sc.n a (E' α)) ≤ err)
    (E : MatrixLinearNs1586 κ m → towerBound → ZMod ((P : ℕ) ^ sc.n)) (hE : CombinatoricsGraphNs150 sc.τ E (fun α o => ((B o α).val : ℤ))) :
    dist (w.A.primeDef_126 P ((convexMeasureDef_134 (κ := κ) J (some b)).Y B))
        ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
          IsAbsZmodPropPred8 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) (some b))) ≤ err ∧
      (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
          IsAbsZmodPropPred8 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) (some b)).integrable_integral_eq_of_tendsto_lem = 0 := by
  classical
  have h_step_hyp_49948 : MatrixLinearNs1134 fun o α =>
      combinatorics_graph_eq_lem_26 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE.1 (Equiv.ofBijective _ (bij_prop_lem_62 (κ := κ)
      (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b))
  have h_eq_hyp_4374 : ∀ α : MatrixLinearNs1586 κ m, ConvexMeasureNs634 τ' (fun o => combinatorics_graph_eq_lem_26 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b
      (fun β => E β o) α) (core_arithmetic_iff_lem_206 fun o => combinatorics_graph_eq_lem_26 b (B o) α) := fun α =>
    ⟨(convex_measure_iff_lem_316.1 h_step_hyp_49948).1 α, (convex_measure_prop_of_abs_lem_30 hK hF hb hB hE α.1 α.2).trans (hτ' α.2)⟩
  have hd := hP _ h_eq_hyp_4374
  obtain ⟨𝒦, h_step_hyp_45768, hmem, hIn⟩ := combinatorics_graph_mem_of_zmod_lem_2 (w := w) h7 (J 0).convex_measure_eq_lem_2594 h_step_hyp_49948
  have coreArithmeticDef_2274 := combinatorics_graph_prop_of_zmod_lem_14 h7 (J 0).convex_measure_eq_lem_2594 b E h_step_hyp_49948 h_step_hyp_45768 hmem
  have hcone : (core_arithmetic_prop_lem_1546 Finset.univ fun α : MatrixLinearNs1586 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.cone_2 P sc.n a
      (fun o => combinatorics_graph_eq_lem_26 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α)) =
      (w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ fun α : MatrixLinearNs1586 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
        primeZmodDef_20 (w.sys P h7) sc.n a
          (fun o => combinatorics_graph_eq_lem_26 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α)) := by
    rw [Core.convex_measure_eq_lem_4208]
    refine convex_measure_eq_lem_5068 fun α _ => ?_
    rw [Core.convex_measure_eq_zero_lem_566]
    simp only [CombinatoricsGraphNs232.cone_2, h7, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · rw [coreArithmeticDef_2274, ← hcone]
    exact hd
  · rw [coreArithmeticDef_2274]
    exact ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem (hIn _ (h_step_hyp_45768.core_arithmetic_mem_lem_430 fun α _ => h_step_hyp_45768.smul _ _ (hmem α)))

private theorem convex_measure_prop_lem_1512 {sc : CoreArithmeticNs3364} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) a) {B : towerBound → MatrixLinearNs796 (κ := κ) Q} {τ' err : ℝ} (hτ' : sc.τ ≤ τ')
    (hP : ∀ E' : MatrixLinearNs1586 κ m → towerBound → ZMod ((P : ℕ) ^ sc.n),
      (∀ α, ConvexMeasureNs634 τ' (E' α) (core_arithmetic_iff_lem_206 fun o => bijZmodDef (B o) α)) →
        dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α : MatrixLinearNs1586 κ m =>
            ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • (J (Fin.rev α.2)).Y (fun o => bijZmodDef (B o) α)))
          (core_arithmetic_prop_lem_1546 Finset.univ fun α : MatrixLinearNs1586 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.cone_2 P sc.n a (E' α)) ≤ err)
    (E : MatrixLinearNs1586 κ m → towerBound → ZMod ((P : ℕ) ^ sc.n)) (hE : CombinatoricsGraphNs150 sc.τ E (fun α o => ((B o α).val : ℤ))) :
    dist (w.A.primeDef_126 P ((convexMeasureDef_134 (κ := κ) J none).Y B))
        ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
          IsAbsZmodPropPred8 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) none)) ≤ err ∧
      (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
          IsAbsZmodPropPred8 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) none).integrable_integral_eq_of_tendsto_lem = 0 := by
  classical
  set σ : MatrixLinearNs1586 κ m ≃ MatrixLinearNs1586 κ m := Equiv.prodCongr (Equiv.refl (Fin κ)) Fin.revPerm with hσ
  have h_step_hyp_49948 : MatrixLinearNs1134 fun o (α : MatrixLinearNs1586 κ m) => E (α.1, Fin.rev α.2) o := by
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE.1 (Equiv.arrowCongr σ (Equiv.refl (ZMod ((P : ℕ) ^ sc.n))))
    convert h using 1
    funext o α
    simp [hσ, Equiv.arrowCongr, Fin.revPerm]
    rfl
  have h_step_hyp_57612 : ∀ α, MatrixLinearNs1134 (E α) := fun α => (convex_measure_iff_lem_316.1 hE.1).1 α
  have h_eq_hyp_4374 : ∀ α : MatrixLinearNs1586 κ m, ConvexMeasureNs634 τ' (E (α.1, Fin.rev α.2)) (core_arithmetic_iff_lem_206 fun o => bijZmodDef (B o) α) := fun α =>
    ⟨h_step_hyp_57612 _, (hE.2 (α.1, Fin.rev α.2)).trans hτ'⟩
  have hd := hP _ h_eq_hyp_4374
  obtain ⟨𝒦, h_step_hyp_45768, hmem, hIn⟩ := combinatorics_graph_mem_of_zmod_lem_2 (w := w) h7 (J 0).convex_measure_eq_lem_2594 h_step_hyp_49948
  have coreArithmeticDef_2274 := combinatorics_graph_eq_of_zmod_lem_146 h7 (J 0).convex_measure_eq_lem_2594 E h_step_hyp_57612 h_step_hyp_45768 hmem
  have hcone : (core_arithmetic_prop_lem_1546 Finset.univ fun α : MatrixLinearNs1586 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.cone_2 P sc.n a
      (E (α.1, Fin.rev α.2))) =
      (w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ fun α : MatrixLinearNs1586 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
        primeZmodDef_20 (w.sys P h7) sc.n a (E (α.1, Fin.rev α.2))) := by
    rw [Core.convex_measure_eq_lem_4208]
    refine convex_measure_eq_lem_5068 fun α _ => ?_
    rw [Core.convex_measure_eq_zero_lem_566]
    simp only [CombinatoricsGraphNs232.cone_2, h7, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · rw [coreArithmeticDef_2274, ← hcone]
    exact hd
  · rw [coreArithmeticDef_2274]
    exact ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem (hIn _ (h_step_hyp_45768.core_arithmetic_mem_lem_430 fun α _ => h_step_hyp_45768.smul _ _ (hmem α)))

end CombinatoricsGraphNs822

private theorem artin_galois_le_lem_3090 (sc : CoreArithmeticNs3364) : 1 ≤ sc.Y := by
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have h1 := (sc.computable_exists_lem_38 P₀ hP₀).2
  have h2 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.prop_fld_2172 P₀ hP₀
  linarith


theorem log_le_lem_96 : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], ConvexMeasureNs1216 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) a) (B : towerBound → MatrixLinearNs796 (κ := κ) Q), MatrixLinearNs1134 B →
      sc.ω.ConvexMeasureNs2124 (1 / 16) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : MatrixLinearNs1586 κ m → towerBound → ZMod ((P : ℕ) ^ sc.n)),
        CombinatoricsGraphNs150 sc.τ E (fun α o => ((B o α).val : ℤ)) → ∀ v : Fin 3,
        dist (w.A.primeDef_126 P ((convexMeasureDef_134 (κ := κ) J (polynomial_rings_dvd_of_mvpoly_poly_lem v)).Y B))
            ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
              IsAbsZmodPropPred8 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (polynomial_rings_dvd_of_mvpoly_poly_lem v))) ≤ ConvexMeasureNs1482.tendstoDef sc 2 ∧
          (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
              IsAbsZmodPropPred8 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (polynomial_rings_dvd_of_mvpoly_poly_lem v)).integrable_integral_eq_of_tendsto_lem = 0 := by
  refine ⟨20, ?_⟩
  intro w sc g h_le_hyp_8786 Θ hΘ h_eq_hyp_7168 κ m hm1 h_le_hyp_6188 h_le_hyp_4042 Q _ hF _ a J B hB
  classical
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have val_fld_2864 : 0 < sc.T := by linarith
  have he0 := sc.polynomial_rings_lt_lem_40
  have h_le_hyp_14096 : sc.e ≤ (sc.T ^ 20)⁻¹ := h_le_hyp_8786.exp_eventually_lem_18.1.1
  have h_mem_hyp_2884 : g.β⁻¹ ≤ sc.τ := h_le_hyp_8786.exp_eventually_lem_18.1.2
  have h_le_hyp_8702 := sc.core_arithmetic_lt_lem_244
  have h_ne_zero_hyp_1696 := g.val_fld_5168
  have prop_fld_1586 : Θ ≤ sc.T := (le_self_pow₀ (by linarith : (1 : ℝ) ≤ Θ) (by norm_num : (20 : ℕ) ≠ 0)).trans h_eq_hyp_7168
  have h_le_hyp_7224 : (m : ℝ) ≤ sc.T := h_le_hyp_6188.trans prop_fld_1586
  have h_le_hyp_8556 : (κ : ℝ) ≤ sc.T := h_le_hyp_4042.trans prop_fld_1586
  have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = κ * (m + 1) := by simp [MatrixLinearNs1586]
  have h_le_hyp_5262 : (0 : ℝ) ≤ κ := by positivity
  have hN2 : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ 2 * sc.T ^ 2 := by
    rw [hcard]
    have : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have := mul_le_mul h_le_hyp_8556 this (by positivity) val_fld_2864.le
    nlinarith
  have prop_fld_854 : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) + 1 ≤ 3 * sc.G ^ 2 := by
    have : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ val_fld_2864.le h_step_hyp_47444 2
    nlinarith
  have h_le_hyp_11988 : (m : ℝ) ≤ sc.G := h_le_hyp_7224.trans h_step_hyp_47444
  have h_le_hyp_12366 : sc.T * (sc.T ^ 20)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact le_self_pow₀ (by linarith) (by norm_num)
  have h_step_hyp_3144 : (m : ℝ) * sc.e ≤ 1 :=
    (mul_le_mul h_le_hyp_7224 h_le_hyp_14096 he0.le val_fld_2864.le).trans h_le_hyp_12366
  have h_le_hyp_3382 := convex_measure_le_lem_800 hT he0.le h_le_hyp_14096 h_le_hyp_8702.le sc.prop_fld_2020 h_le_hyp_7224
  set τ' : ℝ := (sc.T ^ 40)⁻¹ with h_step_hyp_7552
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hττ' : sc.τ ≤ τ' := by nlinarith
  have hτ1 : 2 * τ' ≤ 1 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    have : τ' ≤ 100⁻¹ := by rw [h_step_hyp_7552]; exact inv_anti₀ (by norm_num) this
    linarith
  set K : ℝ := (g.β * sc.T) ^ 20 with h_step_hyp_26958
  have hK0 : 0 < K := by positivity
  have h_le_hyp_11068 : sc.τ ≤ 1 := by linarith
  have h_compact_hyp_22 : 1 / K ≤ sc.τ := by
    have h1 : sc.τ⁻¹ ≤ g.β := (inv_le_comm₀ h_ne_zero_hyp_1696 h_le_hyp_8702).1 h_mem_hyp_2884
    have h2 : 1 ≤ sc.τ⁻¹ := (one_le_inv₀ h_le_hyp_8702).2 h_le_hyp_11068
    have h3 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right h_ne_zero_hyp_1696.le (by linarith)
    have h4 : g.β * sc.T ≤ K := le_self_pow₀ (by linarith) (by norm_num)
    rw [one_div]
    exact (inv_le_comm₀ hK0 h_le_hyp_8702).2 (by linarith)
  have hY := artin_galois_le_lem_3090 sc
  have h_mem_hyp_746 : ∀ i, 2 / (Q i : ℝ) ≤ sc.τ / 5 := by
    intro i
    have hQ : (0 : ℝ) < Q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
    have h1 := (J i).hat
    have h2 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ hY
    rw [div_le_div_iff₀ hQ (by norm_num)]
    linarith
  have h_step_hyp_30494 : ∀ i : Fin (m + 1), (m + 1) * sc.τ + (2 / K + 2 / Q i) ≤ τ' := by
    intro i
    have a1 : 2 / K ≤ 2 * sc.τ := by
      have : 2 / K = 2 * (1 / K) := by ring
      rw [this]; linarith
    have a2 := h_mem_hyp_746 i
    nlinarith
  have hwt : ∀ α : MatrixLinearNs1586 κ m, (((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := fun α => by
    exact_mod_cast (tsub_le_self : (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0) ≤ m)
  have h_card_eq_hyp_30 : ∀ b : ℤ, ∀ α : MatrixLinearNs1586 κ m, MatrixLinearNs1134 fun o => combinatorics_graph_eq_lem_26 b (B o) α := fun b α =>
    (convex_measure_iff_lem_316.1 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hB (Equiv.ofBijective _ (bij_prop_lem_62 (κ := κ) (Q := Q) b)))).1 α
  have h_step_hyp_62182 : ∀ α : MatrixLinearNs1586 κ m, MatrixLinearNs1134 fun o => bijZmodDef (B o) α := fun α =>
    (convex_measure_iff_lem_316.1 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hB (Equiv.ofBijective _ (bij_zmod_eq_lem_4 (κ := κ) (Q := Q))))).1 α
  have M0 := combinatorics_graph_prop_of_log_exp_lem (w := w) hm1 (q := fun α => Q α.2) (fun α => J α.2) (fun α o => combinatorics_graph_eq_lem_26 (-1) (B o) α)
    (h_card_eq_hyp_30 (-1)) (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 prop_fld_854 h_le_hyp_11988 h_step_hyp_3144
  have MatrixLinearNs328 := combinatorics_graph_prop_of_log_exp_lem (w := w) hm1 (q := fun α => Q α.2) (fun α => J α.2) (fun α o => combinatorics_graph_eq_lem_26 (-2) (B o) α)
    (h_card_eq_hyp_30 (-2)) (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 prop_fld_854 h_le_hyp_11988 h_step_hyp_3144
  have M2 := combinatorics_graph_prop_of_log_exp_lem (w := w) hm1 (q := fun α => Q (Fin.rev α.2)) (fun α => J (Fin.rev α.2))
    (fun α o => bijZmodDef (B o) α) h_step_hyp_62182 (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 prop_fld_854 h_le_hyp_11988 h_step_hyp_3144
  have h_coeff_eq_hyp_48 : ((Fintype.card (MatrixLinearNs1586 κ m) : ℝ) + 1) * sc.e ≤ 1 / 48 := by
    have h_step_hyp_41014 : (144 : ℝ) ≤ sc.T ^ 18 := by
      have : (100 : ℝ) ^ 18 ≤ sc.T ^ 18 := pow_le_pow_left₀ (by norm_num) hT 18
      have : (144 : ℝ) ≤ 100 ^ 18 := by norm_num
      linarith
    calc ((Fintype.card (MatrixLinearNs1586 κ m) : ℝ) + 1) * sc.e ≤ (3 * sc.T ^ 2) * (sc.T ^ 20)⁻¹ :=
          mul_le_mul (by nlinarith) h_le_hyp_14096 he0.le (by positivity)
      _ = 3 / sc.T ^ 18 := by field_simp
      _ ≤ 1 / 48 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have core_arithmetic_exists_lem_758 : 0 ≤ artinGaloisDef_72 (2 * τ') sc.T := Real.sqrt_nonneg _
  have h_sum_hyp_8 := convex_measure_le_lem_1644 hT he0.le h_le_hyp_14096 hN2 hm0 h_le_hyp_7224 core_arithmetic_exists_lem_758 (combinatorics_graph_le_lem_2116 hT)
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω M0 MatrixLinearNs328) M2) (by linarith) ?_
  rintro P _ ⟨⟨h0, h1⟩, h2⟩ h7 E hE v
  fin_cases v
  · have h := convex_measure_prop_lem_782 (w := w) h7 J hB hK0 hF (b := -1) (by norm_num) h_step_hyp_30494 h0 E hE
    exact ⟨h.1.trans h_sum_hyp_8, h.2⟩
  · have h := convex_measure_prop_lem_782 (w := w) h7 J hB hK0 hF (b := -2) (by norm_num) h_step_hyp_30494 h1 E hE
    exact ⟨h.1.trans h_sum_hyp_8, h.2⟩
  · have h := convex_measure_prop_lem_1512 (w := w) h7 J hττ' h2 E hE
    exact ⟨h.1.trans h_sum_hyp_8, h.2⟩

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1332
