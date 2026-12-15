module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs194ConvexMeasure146
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart3
public import Proofs.ConvexMeasure.PairArtinGaloisLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs148

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Pair

theorem log_abs_le_of_inj_lem_16 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    (∀ (α : MatrixLinearNs1586 κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.ConvexMeasureNs1206 sc Q₂ (IsSumZmodLePred g i₀ kl val_fld_1420 α))) →
    ∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc N₁ (IsSumZmodLePred g i₀ kl val_fld_1420 α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      Le (fun (p : MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N) (D : MatrixLinearNs1586 κ m → ZMod N₁) => (p.1, zmodDef_64 p.2 D))
        (PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.fst (PolynomialRingsNs52.tensorLiouvilleDef_10 (fun p : MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N => convexMeasureDef_326 1 p.1 p.2) convex_measure_prop_lem_1638
          (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)))
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (ConvexMeasureNs1482.tendstoDef sc 5) := by
  refine ⟨0, 4000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_mem_hyp_2278 h_step_hyp_37910 Q _ hQ h_step_hyp_55370 J N₁ _ hN₁ hN₁' hsup ζ hζ
  rcases 𝓔.eq_empty_or_nonempty with h_step_hyp_38796 | h_step_hyp_38796
  · have h_step_hyp_4904 : IsEmpty (MatrixLinearNs2330 𝓔 N) := ⟨fun x => by have h := x.1.2; simp [h_step_hyp_38796] at h⟩
    refine ⟨fun D => ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩, fun A X _ => ?_⟩
    exact isEmptyElim (A (Classical.arbitrary _))
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hΘ : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_7448 : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hS.prop_fld_538 (show (0 : ℝ) ≤ 1 / 1000 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
    have matrix_linear_eq_lem_662 : ((4000 : ℕ) : ℝ) * (1 / 1000) = ((4 : ℕ) : ℝ) := by norm_num
    rw [matrix_linear_eq_lem_662, Real.rpow_natCast] at h
    exact h
  have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ Θ ^ 4 := by
    have hc : Fintype.card (MatrixLinearNs1586 κ m) = κ * (m + 1) := by simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
    rw [hc]; push_cast
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.val_fld_5624
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have h1 := mul_le_mul hk (show (m : ℝ) + 1 ≤ Θ + 1 by linarith) (by positivity) (by linarith)
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 4 := by
      have : Θ + 1 ≤ Θ ^ 3 := by nlinarith [sq_nonneg Θ]
      calc Θ * (Θ + 1) ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_left this (by linarith)
        _ = Θ ^ 4 := by ring
    linarith
  have h_le_hyp_6890 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 10 := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_48436 : ∀ i, (N₁ : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    obtain ⟨e, he⟩ := h_step_hyp_38796
    have h_le_hyp_2576 : 0 < κ := by rw [hS.prop_fld_498]; exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    have abelianHeightsDef_526 := h_mem_hyp_2278 (⟨e, he⟩, fun _ => 0) (⟨0, h_le_hyp_2576⟩, 0)
    have r1 := h_mem_hyp_2278 (⟨e, he⟩, fun _ => ((N - 1 : ℕ) : ZMod N)) (⟨0, h_le_hyp_2576⟩, 0)
    simp only [convexMeasureDef_790, ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt hN1 one_pos)] at abelianHeightsDef_526 r1
    push_cast [Nat.cast_sub hN1] at abelianHeightsDef_526 r1
    have hR : (N : ℝ) - 1 ≤ 2 * IsMatrixLinearNePred4 := by
      rw [abs_le] at abelianHeightsDef_526 r1; linarith [abelianHeightsDef_526.1, abelianHeightsDef_526.2, r1.1, r1.2]
    have h_le_hyp_6108 : 0 ≤ IsMatrixLinearNePred4 := le_trans (abs_nonneg _) abelianHeightsDef_526
    have h_le_hyp_10548 : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
    have h_ne_zero_hyp_2010 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ val_fld_5822 (by norm_num)
    have val_fld_1524 : sc.T ≤ sc.T ^ 4000 := le_self_pow₀ val_fld_5822 (by norm_num)
    have h_step_hyp_44056 : sc.T ^ 10 ≤ N₁ * sc.T ^ 10 := le_mul_of_one_le_left (by positivity) h_le_hyp_10548
    have h_step_hyp_53540 : IsMatrixLinearNePred4 * 4 ≤ IsMatrixLinearNePred4 * sc.T ^ 4000 := mul_le_mul_of_nonneg_left (by linarith [sc.artin_galois_le_lem_1846]) h_le_hyp_6108
    linarith [hQ i, sc.artin_galois_le_lem_1846]
  have h_log_le_hyp_1100 : ∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) := fun i =>
    (h_step_hyp_55370 i).trans (by have := Real.rpow_nonneg (show (0 : ℝ) ≤ sc.T by linarith [sc.artin_galois_le_lem_1846]) (1 / 1000 : ℝ); linarith)
  have h_log_le_hyp_390 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_14442 : (10 : ℝ) ^ 8 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]) h_le_hyp_7448
  have h_ne_zero_hyp_2010 : sc.T ^ 10 = (sc.T ^ (1 / 1000 : ℝ)) ^ 10000 := by
    rw [← Real.rpow_natCast (sc.T ^ (1 / 1000 : ℝ)), ← Real.rpow_mul h_log_le_hyp_390.le, ← Real.rpow_natCast]
    norm_num
  have val_fld_6406 : sc.T ^ (1 / 2000 : ℝ) = √(sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h_log_le_hyp_390.le]; norm_num
  have h1 : ∀ α : MatrixLinearNs1586 κ m, Le (ConvexMeasureNs1482.zmodZmodDef_162 (Q α.2) N₁) (J α).toArtinGaloisNs814.toConvexMeasureNs1988 (ζ α).toConvexMeasureNs1988 (ConvexMeasureNs1482.tendstoDef sc 1) := by
    intro α
    have hq : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    obtain ⟨hA, hB, hC, hD⟩ := log_exp_le_lem_70 h_le_hyp_14442 hq (h_step_hyp_55370 α.2)
    have : NeZero ⌊Real.exp (sc.T ^ (1 / 1000 : ℝ))⌋₊ := ⟨by omega⟩
    obtain ⟨J₂⟩ := hsup α ⌊Real.exp (sc.T ^ (1 / 1000 : ℝ))⌋₊ (by rw [val_fld_6406]; exact hC) hB
    exact ArtinDedekindLSeries.ConvexMeasureNs1482.convex_measure_prop_of_log_lem_58 (fun _ _ => le_rfl) (J α) (J α) (by rw [h_ne_zero_hyp_2010]; exact hA) hB J₂ (hζ α)
      (h_step_hyp_48436 α.2) (h_log_le_hyp_1100 α.2) hE.polynomial_rings_exists_lem_300
  have h2 := ArtinDedekindLSeries.PolynomialRingsNs52.sqrt_sum_eq_lem h1
  have h_step_hyp_48842 := convex_measure_prop_lem_1638 (κ := κ) (m := m) (N := N) (𝓔 := 𝓔) (Q := Q)
  set F : ConvexMeasureNs1988 w (MatrixLinearNs796 (κ := κ) Q) := ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988 with hF
  set f : MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N → MatrixLinearNs796 (κ := κ) Q := fun p => convexMeasureDef_326 1 p.1 p.2 with hf
  let wrap : MatrixLinearNs2330 𝓔 N → (MatrixLinearNs1586 κ m → ZMod N₁) → MatrixLinearNs1586 κ m → ℕ := fun x D α =>
    if N ≤ (x.2 α).val + (D α).val then N else 0
  let h_step_hyp_62640 : MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N → (MatrixLinearNs1586 κ m → ZMod N₁) → MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N := fun p D =>
    (fun α => p.1 α + ((wrap p.2 D α : ℕ) : ZMod (Q α.2)), zmodDef_64 p.2 D)
  have h_step_hyp_29566 : N₁ ≤ N := by
    have h_ideal_le_hyp_20 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
    have : (N₁ : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ideal_le_hyp_20) hN₁
    exact_mod_cast this
  have h_bij_hyp_10 : ∀ D, Function.Bijective fun p => h_step_hyp_62640 p D := by
    intro D
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have e2 : zmodDef_64 p.2 D = zmodDef_64 q.2 D := congrArg Prod.snd h
      have e1 := congrArg Prod.fst h
      have hx : p.2 = q.2 := by
        simp only [zmodDef_64, Prod.mk.injEq] at e2
        refine Prod.ext e2.1 (funext fun α => ?_)
        have := congrFun e2.2 α
        simp only [IsZmodZmodEqPred20] at this
        exact add_right_cancel this
      refine Prod.ext (funext fun α => ?_) hx
      have := congrFun e1 α
      simp only [h_step_hyp_62640, hx] at this
      exact add_right_cancel this
    · set x : MatrixLinearNs2330 𝓔 N := (q.2.1, fun α => q.2.2 α - ((D α).val : ZMod N)) with h_step_hyp_6264
      have hsx : zmodDef_64 x D = q.2 := by
        refine Prod.ext rfl (funext fun α => ?_)
        simp [x, zmodDef_64, IsZmodZmodEqPred20]
      refine ⟨(fun α => q.1 α - ((wrap x D α : ℕ) : ZMod (Q α.2)), x), ?_⟩
      refine Prod.ext (funext fun α => ?_) hsx
      simp [h_step_hyp_62640]
  have h_eq_hyp_322 : ∀ (ξ : ZMod N) (d : ZMod N₁),
      (ξ + ((d.val : ℕ) : ZMod N)).val + (if N ≤ ξ.val + d.val then N else 0) = ξ.val + d.val := by
    intro ξ d
    have hξ : ξ.val < N := ZMod.val_lt ξ
    have hd : d.val < N := lt_of_lt_of_le (ZMod.val_lt d) h_step_hyp_29566
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hd]
    split_ifs with h
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp
  have hcomm : ∀ p D, f (h_step_hyp_62640 p D) = (fun α => ConvexMeasureNs1482.zmodZmodDef_162 (Q α.2) N₁ (f p α) (D α)) := by
    intro p D
    funext α
    have hk := congrArg (fun n : ℕ => (n : ZMod (Q α.2))) (h_eq_hyp_322 (p.2.2 α) (D α))
    push_cast at hk
    simp only [f, h_step_hyp_62640, wrap, convexMeasureDef_326, zmodDef_64, IsZmodZmodEqPred20, convexMeasureDef_790, ConvexMeasureNs1482.zmodZmodDef_162, one_mul]
    push_cast
    linear_combination hk
  have h3 := ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs194.convex_measure_prop_of_bij_lem_8 h2 h_step_hyp_48842 h_bij_hyp_10 hcomm
  let matrix_linear_eq_lem_9510 : MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N → (MatrixLinearNs1586 κ m → ZMod N₁) → MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N := fun p D =>
    (p.1, zmodDef_64 p.2 D)
  have hshift : ∀ D : MatrixLinearNs1586 κ m → ZMod N₁, Function.Bijective fun x : MatrixLinearNs2330 𝓔 N => zmodDef_64 x D := by
    intro D
    refine ⟨fun x y h => ?_, fun y => ⟨(y.1, fun α => y.2 α - ((D α).val : ZMod N)), ?_⟩⟩
    · simp only [zmodDef_64, Prod.mk.injEq] at h
      refine Prod.ext h.1 (funext fun α => ?_)
      have := congrFun h.2 α
      simp only [IsZmodZmodEqPred20] at this
      exact add_right_cancel this
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [zmodDef_64, IsZmodZmodEqPred20]
  have h_bij_hyp_4 : ∀ D, Function.Bijective fun p => matrix_linear_eq_lem_9510 p D := by
    intro D
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have e1 := congrArg Prod.fst h
      have e2 := congrArg Prod.snd h
      exact Prod.ext e1 ((hshift D).1 e2)
    obtain ⟨x, hx⟩ := (hshift D).2 q.2
    exact ⟨(q.1, x), Prod.ext rfl hx⟩
  set τ : ℝ := (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * N₁ / N with h_step_hyp_22742
  have h_le_hyp_8702 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := by
    have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [h_step_hyp_22742, div_le_one val_fld_4070]
    calc (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * N₁ ≤ sc.T ^ 10 * N₁ :=
          mul_le_mul_of_nonneg_right (hcard.trans (h_le_hyp_7448.trans h_le_hyp_6890)) (Nat.cast_nonneg _)
      _ ≤ N := by linarith [hN₁]
  have hτ : (((Finset.univ.filter fun p : (MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N) × (MatrixLinearNs1586 κ m → ZMod N₁) =>
      matrix_linear_eq_lem_9510 p.1 p.2 ≠ h_step_hyp_62640 p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card (MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N) * Fintype.card (MatrixLinearNs1586 κ m → ZMod N₁))) := by
    classical
    have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hα : ∀ α : MatrixLinearNs1586 κ m, ((Finset.univ.filter fun q : (MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N) × (MatrixLinearNs1586 κ m → ZMod N₁) =>
        N ≤ (q.1.2.2 α).val + (q.2 α).val).card : ℝ) ≤
        N₁ * (Fintype.card (MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N) * Fintype.card (MatrixLinearNs1586 κ m → ZMod N₁)) / N := by
      intro α
      have h := card_le_of_bij_zmod_lem N N₁ (fun q : (MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N) × (MatrixLinearNs1586 κ m → ZMod N₁) => q.1.2.2 α)
        (fun q => (q.2 α).val) (fun q => (ZMod.val_lt _).le)
        (fun t q => ((q.1.1, (q.1.2.1, q.1.2.2 + Pi.single α t)), q.2)) ?_ ?_ (fun _ _ => rfl)
      · rw [Fintype.card_prod] at h
        rw [le_div_iff₀ val_fld_4070]
        have h' := (Nat.cast_le (α := ℝ)).mpr h
        push_cast at h'
        linarith
      · intro t
        refine ⟨fun a b h => ?_, fun b => ⟨((b.1.1, (b.1.2.1, b.1.2.2 - Pi.single α t)), b.2), ?_⟩⟩
        · simp only [Prod.mk.injEq, add_left_inj] at h
          exact Prod.ext (Prod.ext h.1.1 (Prod.ext h.1.2.1 h.1.2.2)) h.2
        · simp
      · intro t q; simp
    have hsub : (Finset.univ.filter fun p : (MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N) × (MatrixLinearNs1586 κ m → ZMod N₁) =>
        matrix_linear_eq_lem_9510 p.1 p.2 ≠ h_step_hyp_62640 p.1 p.2) ⊆ Finset.univ.biUnion fun α : MatrixLinearNs1586 κ m =>
        Finset.univ.filter fun q : (MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N) × (MatrixLinearNs1586 κ m → ZMod N₁) =>
          N ≤ (q.1.2.2 α).val + (q.2 α).val := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hq ⊢
      refine Classical.byContradiction fun hc => hq (Prod.ext (funext fun α => ?_) rfl)
      simp [matrix_linear_eq_lem_9510, h_step_hyp_62640, wrap, show ¬ N ≤ (q.1.2.2 α).val + (q.2 α).val from fun h => hc ⟨α, h⟩]
    have h1 : ((Finset.univ.filter fun p : (MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N) × (MatrixLinearNs1586 κ m → ZMod N₁) =>
        matrix_linear_eq_lem_9510 p.1 p.2 ≠ h_step_hyp_62640 p.1 p.2).card : ℝ) ≤ ∑ α : MatrixLinearNs1586 κ m,
        ((Finset.univ.filter fun q : (MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N) × (MatrixLinearNs1586 κ m → ZMod N₁) =>
          N ≤ (q.1.2.2 α).val + (q.2 α).val).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine (h1.trans (Finset.sum_le_sum fun α _ => hα α)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_hyp_22742]
    ring
  have h_card_le_hyp_88 : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hcard.trans h_le_hyp_7448
  have val_fld_1900 := ArtinDedekindLSeries.ConvexMeasureNs1482.card_eq_of_log_lem_6 hE.polynomial_rings_exists_lem_300 h_card_le_hyp_88 (fun α => h_log_le_hyp_1100 α.2) J le_rfl
  have hM := ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_prop_lem_1650 h_step_hyp_48842 val_fld_1900
  have h4 := ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_prop_of_bij_card_lem_4 h3 h_bij_hyp_4 h_le_hyp_8702 hτ1 (by convert hτ) hM
  have h5 := ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs194.convex_measure_prop_of_bij_lem_2 (w := w) (Δ := MatrixLinearNs1586 κ m → ZMod N₁) h_bij_hyp_4 1
    (Prod.fst : MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N → MatrixLinearNs796 (κ := κ) Q) (fun _ _ => rfl)
  have core_arithmetic_eq_lem_23628 := ArtinDedekindLSeries.PolynomialRingsNs52.core_arithmetic_le_lem_86 h4 h5
  have hn1 : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.add (PolynomialRingsNs52.tensorLiouvilleDef_10 f h_step_hyp_48842 F) (PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.fst PolynomialRingsNs52.mvpoly_poly_eq_lem_20))
      (PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.fst (PolynomialRingsNs52.tensorLiouvilleDef_10 f h_step_hyp_48842 F)) 0 := by
    intro X _
    simp [PolynomialRingsNs52.add, ConvexMeasureNs1988.convexMeasureDef_800, PolynomialRingsNs52.convex_measure_prop_lem_130, PolynomialRingsNs52.mvpoly_poly_eq_lem_20, convex_measure_eq_lem_2438]
  have hn2 : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) PolynomialRingsNs52.mvpoly_poly_eq_lem_20) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) 0 := by
    intro X _
    simp [PolynomialRingsNs52.add, ConvexMeasureNs1988.convexMeasureDef_800, PolynomialRingsNs52.mvpoly_poly_eq_lem_20, convex_measure_eq_lem_2852]
  have h7 := ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_prop_lem_1752 (ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_prop_lem_472 core_arithmetic_eq_lem_23628 hn1) hn2
  refine ⟨h7.1, fun A X h_log_hyp_334 => (h7.2 A X h_log_hyp_334).trans ?_⟩
  have he1 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have hsum : √(∑ _α : MatrixLinearNs1586 κ m, ConvexMeasureNs1482.tendstoDef sc 1 ^ 2) = ConvexMeasureNs1482.tendstoDef sc 1 * √(Fintype.card (MatrixLinearNs1586 κ m) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he1, mul_comm]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hu : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_card_le_hyp_44 : τ ≤ sc.T ^ (-9 : ℝ) := by
    have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_le_hyp_9092 : sc.T ^ (-9 : ℝ) * sc.T ^ 10 = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_add val_fld_2864]; norm_num
    rw [h_step_hyp_22742, div_le_iff₀ val_fld_4070]
    have h_ne_zero_hyp_1750 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    have hp : 0 ≤ sc.T ^ (-9 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
    calc (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * N₁ ≤ sc.T * N₁ :=
          mul_le_mul_of_nonneg_right (h_card_le_hyp_88.trans hu) h_ne_zero_hyp_1750
      _ = sc.T ^ (-9 : ℝ) * (N₁ * sc.T ^ 10) := by
          rw [show sc.T ^ (-9 : ℝ) * (N₁ * sc.T ^ 10) = (sc.T ^ (-9 : ℝ) * sc.T ^ 10) * N₁ by ring, h_le_hyp_9092]
      _ ≤ sc.T ^ (-9 : ℝ) * N := mul_le_mul_of_nonneg_left hN₁ hp
  have hS : ∑ α : MatrixLinearNs1586 κ m, Real.log (Q α.2) ≤ sc.T := by
    calc ∑ α : MatrixLinearNs1586 κ m, Real.log (Q α.2) ≤ ∑ _α : MatrixLinearNs1586 κ m, sc.T ^ (1 / 1000 : ℝ) :=
          Finset.sum_le_sum fun α _ => h_log_le_hyp_1100 α.2
      _ = (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right h_card_le_hyp_88 (Real.rpow_nonneg val_fld_2864.le _)
      _ = sc.T ^ (2 / 1000 : ℝ) := by rw [← Real.rpow_add val_fld_2864]; norm_num
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hfin := artin_galois_le_lem_2246 hE.polynomial_rings_exists_lem_300 h_card_le_hyp_88 h_le_hyp_8702 h_card_le_hyp_44 hS
  rw [hsum]
  linarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs148
