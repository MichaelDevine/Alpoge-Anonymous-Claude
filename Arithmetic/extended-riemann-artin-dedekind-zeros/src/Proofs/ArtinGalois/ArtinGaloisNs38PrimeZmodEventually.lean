module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureShapes
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart4
public import Proofs.ConvexMeasure.AnalyticZeroFreeSplitZmodZmodLt
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeAdd
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart5
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs64

theorem prime_zmod_eventually_lem {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → towerBound → ZMod (q α)} (hX : MatrixLinearNs1134 fun o α => X α o) (P : Nat.Primes) (n : ℕ) {τ : ℝ}
    (hτ : τ ≤ 1) (hq : ∀ α, ((P : ℕ) : ℝ) ^ n ≤ τ * q α) :
    ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ n), MatrixLinearNs1134 (fun o α => E α o) ∧
      ∀ α, card_abs_prod_le_lem (fun o => E α o ≠ matrixLinearDef_666 ((P : ℕ) ^ n) (core_arithmetic_iff_lem_206 (X α)) o) ≤ τ := by
  obtain ⟨IsMonoMemPred, hIX⟩ := hX.1
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have matrix_linear_iff_lem_194 : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
    have h1 : τ * q α ≤ q α := by nlinarith
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := (hq α).trans h1
    exact_mod_cast this
  obtain ⟨E, Q, h_le_hyp_1350, -, hpr⟩ := AnalyticZeroFree.zmod_exists_lem_30 hX (Z := fun _ : towerBound => ()) ⟨∅, fun _ _ _ => rfl⟩
    (convex_measure_prop_of_disjoint_lem_2 hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)) matrix_linear_iff_lem_194
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Fin (q α / (P : ℕ) ^ n)) ≃
      ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Fin (q α / (P : ℕ) ^ n)) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o α => E α o) (fun o α => Q α o)) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_le_hyp_1350 e
  refine ⟨E, CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ matrixLinearDef_666 ((P : ℕ) ^ n) (core_arithmetic_iff_lem_206 (X α)) o} ⊆
      {o | core_arithmetic_iff_lem_206 (X α) o ≠ core_arithmetic_iff_lem_206 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)} := by
    intro o ho heq
    apply ho
    simp only [matrixLinearDef_666]
    rw [heq]
    simp only [PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero]
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  calc card_abs_prod_le_lem (fun o => E α o ≠ matrixLinearDef_666 ((P : ℕ) ^ n) (core_arithmetic_iff_lem_206 (X α)) o)
      ≤ card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (X α) o ≠ core_arithmetic_iff_lem_206 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)) :=
        measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ τ := by
      rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
      push_cast
      exact hq α

theorem convex_measure_le_lem_568 {N G e Λ : ℝ} (hN : 1 ≤ N) (h_dvd_hyp_186 : N ≤ G) (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1)
    (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) / e ^ 3
      ≤ Λ := by
  set S := N * (G + 2) with hS
  have hS0 : 0 < S := by positivity
  have val_fld_3972 : 3 ≤ S := by nlinarith
  have hS2 : S ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right h_dvd_hyp_186 (by linarith)
    nlinarith
  have hx : 0 < 2 * S / e := by positivity
  have h_le_hyp_4022 : 0 ≤ Real.log (2 * S / e) := Real.log_nonneg (by rw [le_div_iff₀ he]; nlinarith)
  have hL : Real.log (2 * S / e) ≤ 4 * G ^ 2 / e := by
    have h1 : Real.log (2 * S / e) ≤ 2 * S / e := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) he.le)
  have prop_fld_854 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ (by linarith) h_dvd_hyp_186 3
  have h_ne_zero_hyp_1506 : 0 ≤ G := by linarith
  have val_fld_3692 : G ^ 2 ≤ G ^ 5 / e := by
    have h1 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact h1.trans (le_div_self (by positivity) he he1)
  have hH : N * G + 2000 * N * S * Real.log (2 * S / e) ≤ 16001 * (G ^ 5 / e) := by
    have h1 : N * G ≤ G ^ 2 := by nlinarith
    have h2 : 2000 * N * S * Real.log (2 * S / e) ≤ 2000 * G * (2 * G ^ 2) * (4 * G ^ 2 / e) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h_dvd_hyp_186 (by norm_num)) hS2 hS0.le (by positivity)) hL h_le_hyp_4022
        (by positivity)
    have h3 : 2000 * G * (2 * G ^ 2) * (4 * G ^ 2 / e) = 16000 * (G ^ 5 / e) := by ring
    linarith
  have h_ne_zero_hyp_280 : 0 ≤ N * G + 2000 * N * S * Real.log (2 * S / e) := by positivity
  have hP : 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) ≤
      8 * (2 * G ^ 2) * G ^ 3 * (16001 * (G ^ 5 / e)) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hS2 (by norm_num)) prop_fld_854 (by positivity) (by positivity)) hH
      h_ne_zero_hyp_280 (by positivity)
  have h_le_hyp_13034 : (256016 : ℝ) ≤ G ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 10)
  have h_le_hyp_14096 : e ^ 20 ≤ e ^ 4 := pow_le_pow_of_le_one he.le he1 (by norm_num)
  refine le_trans ?_ hΛ
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / e ^ 3
      ≤ 8 * (2 * G ^ 2) * G ^ 3 * (16001 * (G ^ 5 / e)) / e ^ 3 :=
        div_le_div_of_nonneg_right hP (by positivity)
    _ = 256016 * G ^ 10 / e ^ 4 := by field_simp; ring
    _ ≤ (G / e) ^ 20 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 256016 * G ^ 10 * e ^ 20 ≤ 256016 * G ^ 10 * e ^ 4 :=
            mul_le_mul_of_nonneg_left h_le_hyp_14096 (by positivity)
        _ ≤ G ^ 10 * G ^ 10 * e ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_hyp_13034 (by positivity)) (by positivity)
        _ = G ^ 20 * e ^ 4 := by ring

theorem tensor_liouville_le_lem_172 {S : ℝ} (hS : 100 ≤ S) (j k : ℕ) (hjk : j + 5 ≤ k) : 22 * S * S⁻¹ ^ k ≤ S⁻¹ ^ j := by
  have hS0 : 0 < S := by linarith
  have hu0 : 0 < S⁻¹ := inv_pos.2 hS0
  have hu : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  obtain ⟨t, rfl⟩ : ∃ t, k = j + 4 + 1 + t := ⟨k - (j + 5), by omega⟩
  have h_mvpoly_poly_hyp_42 : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
  have h4 : S⁻¹ ^ 4 ≤ 100⁻¹ ^ 4 := pow_le_pow_left₀ hu0.le hu 4
  have ht : S⁻¹ ^ t ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have hj : 0 ≤ S⁻¹ ^ j := by positivity
  have e1 : 22 * S * S⁻¹ ^ (j + 4 + 1 + t) = 22 * (S * S⁻¹) * S⁻¹ ^ j * S⁻¹ ^ 4 * S⁻¹ ^ t := by ring
  rw [e1, h_mvpoly_poly_hyp_42]
  have h_le_hyp_5664 : 22 * S⁻¹ ^ 4 ≤ 1 := by nlinarith
  calc 22 * 1 * S⁻¹ ^ j * S⁻¹ ^ 4 * S⁻¹ ^ t ≤ 22 * 1 * S⁻¹ ^ j * S⁻¹ ^ 4 * 1 := by gcongr
    _ = S⁻¹ ^ j * (22 * S⁻¹ ^ 4) := by ring
    _ ≤ S⁻¹ ^ j * 1 := mul_le_mul_of_nonneg_left h_le_hyp_5664 hj
    _ = S⁻¹ ^ j := mul_one _

end ArtinGaloisNs64

theorem artin_galois_prop_lem_2860 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {S G : ℝ} (hreg : ConvexMeasureNs2052 sc.ω S G) (hST : S ≤ sc.T)
    (h_lt_hyp_240 : sc.e ≤ S⁻¹ ^ 14) (h_le_hyp_8974 : sc.τ ≤ tau_2 S) {σ : Type} [Fintype σ]
    [DecidableEq σ] [Nonempty σ] {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : ArtinGaloisNs1154 sc.ω S sc.n q)
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs sc.ω S sc.n fun _ => a) (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α))
    {R D ε : ℝ} (hR : R ≤ S ^ 7) (hD : D ≤ G) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (h : w.CoreArithmeticNs3442 J R D ε)
    {c₀ : ℝ≥0} (hc₀ : (c₀ : ℝ) = (Fintype.card σ : ℝ) ^ (-(1 / 2 : ℝ))) :
    w.ConvexMeasureNs74 sc.ω S sc.n (fun _ α => c₀ • a α) q (c₀ * D) (ε + 1 / S) := by
  classical
  intro X hX
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have h_le_hyp_12420 : (Fintype.card σ : ℝ) ≤ S := ha.2.1
  have hN1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have hep := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 := sc.prop_fld_2020.trans
    (pow_le_one₀ (div_nonneg hep.le (by linarith)) ((div_le_self hep.le (by linarith)).trans he1))
  have h_le_hyp_10768 : sc.τ ≤ 4 * tau_2 S := by
    have : 0 ≤ AnalyticZeroFree.tau_2 S := by unfold AnalyticZeroFree.tau_2; positivity
    linarith
  have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 (X α) := AnalyticZeroFree.convex_measure_prop_of_zmod_lem_206 hX
  have h_le_hyp_10350 : (0 : ℝ) ≤ c₀ := c₀.2
  have h_le_hyp_5498 : (c₀ : ℝ) ≤ 1 := by
    rw [hc₀]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have h_sqrt_card_eq_hyp : (c₀ : ℝ) * Real.sqrt (Fintype.card σ) = 1 := by
    rw [hc₀, Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]; norm_num
  obtain ⟨y, hy, hyx⟩ := h X hX
  have hyr : IsRat w.d (c₀ • y) (c₀ * R) (c₀ * D) := hy.smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 c₀
  have hst : ConvexMeasureShapesNs sc.ω S sc.n fun (_ : Nat.Primes) α => c₀ • a α := by
    refine ⟨fun P _ => ⟨fun α => (J α).convex_measure_eq_lem_2594.smul c₀, fun α m μ => ?_⟩, ha.2.1, ha.2.2⟩
    have h1 : ((a α m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast (J α).le_one m μ
    have h2 : (0 : ℝ) ≤ a α m μ := (a α m μ).2
    show ((c₀ * a α m μ : ℝ≥0) : ℝ) ≤ S
    push_cast
    nlinarith
  have ht := AnalyticZeroFree.artin_galois_prop_lem_3100 (by linarith) hst hq hX
  have hex : ∀ P : Nat.Primes, ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), P ∈ sc.ω.S →
      MatrixLinearNs1134 (fun o α => E α o) ∧ ∀ α, card_abs_prod_le_lem (fun o => E α o ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 (X α)) o) ≤ sc.τ := by
    intro P
    by_cases hP : P ∈ sc.ω.S
    · have h_step_hyp_49020 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
      have hq' : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * q α := by
        intro α
        have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_49020 _
        have h2 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h1
        have h3 := (J α).hat
        linarith
      obtain ⟨E, val_fld_2826, val_fld_1674⟩ := ArtinGaloisNs64.prime_zmod_eventually_lem hX P sc.n hτ1 hq'
      exact ⟨E, fun _ => ⟨val_fld_2826, val_fld_1674⟩⟩
    · exact ⟨fun _ _ => 0, fun h' => absurd h' hP⟩
  choose E hE using hex
  have h_step_hyp_568 := (w.convex_measure_eq_of_log_card_lem_10 Finset.univ (le_of_eq Finset.card_univ) Fintype.card_pos
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω (fun α _ => (J α).mean _ (h_step_hyp_7040 α))
    (fun α _ => (J α).approx _ (h_step_hyp_7040 α)) (fun _ _ => le_rfl) (by linarith) (by linarith) hep he1 hep rfl
    (ArtinGaloisNs64.convex_measure_le_lem_568 hN1 (by linarith) (by linarith) hep he1 sc.prop_fld_1558)).2
  simp only [one_smul] at h_step_hyp_568
  have h_step_hyp_38256 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 (ω := sc.ω) Finset.univ (fun _ => sc.e)
    (fun α P => ∀ E' : towerBound → ZMod ((P : ℕ) ^ sc.n), ConvexMeasureNs634 sc.τ E' (core_arithmetic_iff_lem_206 (X α)) →
      dist (w.A.primeDef_126 P ((J α).Y (X α))) (w.cone_2 P sc.n (a α) E') ≤ sc.e)
    fun α _ => (J α).names (X α) (h_step_hyp_7040 α)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_step_hyp_38256
  have hRS : (c₀ : ℝ) * R ≤ S ^ 7 := by
    rcases le_total 0 R with h_step_hyp_14068 | h_step_hyp_14068
    · calc (c₀ : ℝ) * R ≤ 1 * R := mul_le_mul_of_nonneg_right h_le_hyp_5498 h_step_hyp_14068
        _ = R := one_mul R
        _ ≤ S ^ 7 := hR
    · have h1 : (c₀ : ℝ) * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_le_hyp_10350 h_step_hyp_14068
      have h2 : (0 : ℝ) ≤ S ^ 7 := by positivity
      linarith
  have h_step_hyp_13280 : (Fintype.card σ + 1 : ℝ) * sc.e ≤ 22 * S * S⁻¹ ^ 14 :=
    mul_le_mul (by linarith) h_lt_hyp_240 hep.le (by positivity)
  have h_card_le_hyp_128 : (21 * Fintype.card σ + 1 : ℝ) * sc.e ≤ 22 * S * S⁻¹ ^ 14 :=
    mul_le_mul (by linarith) h_lt_hyp_240 hep.le (by positivity)
  have h_step_hyp_34028 : (Fintype.card σ : ℝ) * sc.e + sc.e ≤ S⁻¹ ^ 9 := by
    have h1 := ArtinGaloisNs64.tensor_liouville_le_lem_172 hS 9 14 (by norm_num)
    have e1 : (Fintype.card σ + 1 : ℝ) * sc.e = Fintype.card σ * sc.e + sc.e := by ring
    linarith
  have h_step_hyp_47216 : 20 * (Fintype.card σ : ℝ) * sc.e + sc.e + Fintype.card σ * sc.e ≤ S⁻¹ ^ 2 := by
    have h1 := ArtinGaloisNs64.tensor_liouville_le_lem_172 hS 2 14 (by norm_num)
    have e1 : (21 * Fintype.card σ + 1 : ℝ) * sc.e = 20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e := by
      ring
    linarith
  refine w.convex_measure_prop_of_prime_sum_lem_2 hreg ht hyr hRS E (fun P hP => ⟨(hE P hP).1, fun α => ((hE P hP).2 α).trans h_le_hyp_10768⟩)
    (g := fun _ => ε) (fun _ => hε) (e := ε) (by linarith) (ConvexMeasureNs10.log_prime_sum_iff_lem_4 (ω := sc.ω) fun _ _ => le_rfl) ?_
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := sc.ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := sc.ω) h_step_hyp_38256 h_step_hyp_568) h_step_hyp_34028 ?_
  rintro P hP ⟨hn, hm⟩
  have h_step_hyp_12922 := hE P hP
  have h_eq_hyp_4118 := AnalyticZeroFree.convex_measure_prop_of_zmod_lem_218 h_step_hyp_12922.1
  have hyx' : dist y (core_arithmetic_prop_lem_1546 Finset.univ fun α => (J α).Y (X α)) ≤ ε * Real.sqrt (Fintype.card σ) := hyx
  have hsum : dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.A.primeDef_126 P ((J α).Y (X α)))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (a α) (E P α)) ≤ Fintype.card σ * sc.e := by
    refine (sum_le_lem_206 _ _ _).trans ?_
    calc ∑ α, dist (w.A.primeDef_126 P ((J α).Y (X α))) (w.cone_2 P sc.n (a α) (E P α)) ≤ ∑ _α : σ, sc.e :=
          Finset.sum_le_sum fun α _ => hn α (Finset.mem_univ _) (E P α) ⟨h_eq_hyp_4118 α, h_step_hyp_12922.2 α⟩
      _ = Fintype.card σ * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_eq_hyp_322 : dist (w.A.primeDef_126 P y) (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (a α) (E P α)) ≤
      ε * Real.sqrt (Fintype.card σ) + (20 * Fintype.card σ * sc.e + sc.e) + Fintype.card σ * sc.e :=
    (dist_triangle4 _ (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => (J α).Y (X α)))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.A.primeDef_126 P ((J α).Y (X α))) _).trans
      (add_le_add (add_le_add ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_le_lem_2554 P y _).trans hyx') hm) hsum)
  have prod_prop_lem : w.ideal_mem_of_mvpoly_poly_lem P sc.n (fun α => c₀ • a α) (E P) =
      c₀ • core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (a α) (E P α) := by
    unfold AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem
    rw [combinatorics_graph_eq_lem_4698]
    congr 1
    funext α
    exact w.combinatorics_graph_eq_of_prime_zmod_lem_6 P (J α).convex_measure_eq_lem_2594 c₀ (h_eq_hyp_4118 α)
  show dist (w.A.primeDef_126 P (c₀ • y)) (w.ideal_mem_of_mvpoly_poly_lem P sc.n (fun α => c₀ • a α) (E P)) ≤ ε + S⁻¹ ^ 2
  rw [PlacedTensorLiouville.MatrixLinearNs110.convex_measure_eq_lem_6320, prod_prop_lem, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  have h_ne_zero_hyp_604 : 0 ≤ 20 * (Fintype.card σ : ℝ) * sc.e + sc.e + Fintype.card σ * sc.e := by positivity
  have h_card_le_hyp_266 : (c₀ : ℝ) * (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e) ≤
      20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e := mul_le_of_le_one_left h_ne_zero_hyp_604 h_le_hyp_5498
  calc (c₀ : ℝ) * dist (w.A.primeDef_126 P y) (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (a α) (E P α))
      ≤ c₀ * (ε * Real.sqrt (Fintype.card σ) + (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e)) := by
        refine mul_le_mul_of_nonneg_left ?_ h_le_hyp_10350
        linarith
    _ = ε * (c₀ * Real.sqrt (Fintype.card σ)) +
          c₀ * (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e) := by ring
    _ ≤ ε + S⁻¹ ^ 2 := by rw [h_sqrt_card_eq_hyp]; linarith

end ArtinDedekindLSeries.ArtinGaloisNs38
