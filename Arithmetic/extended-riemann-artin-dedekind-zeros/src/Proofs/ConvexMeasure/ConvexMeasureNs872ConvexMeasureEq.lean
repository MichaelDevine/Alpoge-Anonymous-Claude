module
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart3
public import Proofs.CoreArithmetic.CoreArithmeticNs1232CoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1346LogCardNe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CoreArithmetic.AnalyticZeroFreeZmodAbsZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeAdd
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart5
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLogPart4
public import Proofs.ConvexMeasure.ConeSubmoduleLe94

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs872
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

open ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1346 in
set_option maxHeartbeats 800000 in
private theorem convex_measure_eq_of_log_card_lem_18 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {σ : Type} [Fintype σ]
    [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (h_log_hyp_76 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (a α))
    (c : σ → ℝ≥0) (h_step_hyp_22396 : ∀ α, c α ≤ 1) {S : ℝ} (hS : ∑ α, Real.log (Q α) ≤ S) :
    TensorLiouvilleNs16 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul (c α) (J α).toArtinGaloisNs814.toConvexMeasureNs1988) S 8 (ConvexMeasureNs1482.tendstoDef sc 1 * √(Fintype.card σ)) := by
  classical
  intro X X' hX hX' τ h_le_hyp_8702 hτ1 hpr
  have core_arithmetic_exists_lem_758 : 0 ≤ artinGaloisDef_72 τ S := Real.sqrt_nonneg _
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have h_step_hyp_51018 : 0 ≤ tendstoDef sc 1 := Real.rpow_nonneg h_lt_hyp_1728.le _
  show dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y fun o => X o α)
    (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y fun o => X' o α) ≤ tendstoDef sc 1 * √(Fintype.card σ) + 8 * artinGaloisDef_72 τ S
  rcases isEmpty_or_nonempty σ with h_zmod_eq_hyp_50 | h_step_hyp_12912
  · have h_eq_hyp_9734 : (fun α => c α • (J α).Y fun o => X o α) = fun α => c α • (J α).Y fun o => X' o α :=
      funext fun α => isEmptyElim α
    rw [h_eq_hyp_9734, dist_self]; positivity
  obtain ⟨N, h_step_hyp_57466⟩ : ∃ N : ℕ, N = Fintype.card σ := ⟨_, rfl⟩
  rw [← h_step_hyp_57466] at hσ ⊢
  have h_le_hyp_1950 : 0 < N := h_step_hyp_57466 ▸ Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_le_hyp_1950
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 / 100 := sc.zmod_ne_lem_36
  have hG : 100 ≤ sc.G := h_le_hyp_13692.trans sc.polynomial_rings_le_lem_1844
  have h_step_hyp_48100 := CoreArithmeticNs1232.core_arithmetic_le_lem_2454 hT
  have h_le_hyp_15008 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_lt_hyp_1728.le _
  have h_step_hyp_44056 : (N : ℝ) ≤ sc.T := by linarith
  have h_dvd_hyp_186 : 10 * (N : ℝ) ≤ sc.G := by linarith [sc.polynomial_rings_le_lem_1844]
  have h_step_hyp_34902 := sc.core_arithmetic_lt_lem_244
  have h_eq_hyp_2388 := CoreArithmeticNs1232.core_arithmetic_le_lem_3842 (sc := sc)
  have val_fld_5644 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_step_hyp_60502 : sc.τ * sc.T ≤ sc.e ^ 4 := le_trans (mul_le_mul_of_nonneg_left val_fld_5644 h_step_hyp_34902.le) h_eq_hyp_2388
  have h_lt_hyp_2108 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he0.le (by linarith)
  have h_mem_hyp_4058 : sc.τ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ sc.T) h_step_hyp_34902.le
    linarith
  have h_eq_hyp_154 := CoreArithmeticNs1232.core_arithmetic_le_lem_5854 hT
  have h_step_hyp_2420 : tendstoDef sc 1 ≤ 1 := by
    unfold tendstoDef; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h_le_hyp_402 : (N : ℝ) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_hyp_44056 he0.le
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by linarith
  have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 fun o => X o α := fun α => convex_measure_prop_of_zmod_lem_206 (X := fun α o => X o α) hX α
  have h_step_hyp_15460 : ∀ α, MatrixLinearNs1134 fun o => X' o α := fun α => convex_measure_prop_of_zmod_lem_206 (X := fun α o => X' o α) hX' α
  have hΛ := log_le_lem_132 hG he0 he1 hN1 h_dvd_hyp_186 sc.prop_fld_1558
  obtain ⟨hA, hC⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := N) (h_step_hyp_57466 ▸ le_rfl) h_le_hyp_1950
    (fun α => (J α).Y fun o => X o α) c sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (h_step_hyp_7040 α))
    (fun α _ => (J α).approx _ (h_step_hyp_7040 α)) (fun α _ => h_step_hyp_22396 α) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  obtain ⟨hA', hC'⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := N) (h_step_hyp_57466 ▸ le_rfl) h_le_hyp_1950
    (fun α => (J α).Y fun o => X' o α) c sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (h_step_hyp_15460 α))
    (fun α _ => (J α).approx _ (h_step_hyp_15460 α)) (fun α _ => h_step_hyp_22396 α) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  have hM := ConvexMeasureNs10.matrix_linear_mem_lem_1724 sc.ω Finset.univ (fun _ => sc.e) _ fun α _ => (J α).names _ (h_step_hyp_7040 α)
  have hM' := ConvexMeasureNs10.matrix_linear_mem_lem_1724 sc.ω Finset.univ (fun _ => sc.e) _ fun α _ => (J α).names _ (h_step_hyp_15460 α)
  obtain ⟨β, h_step_hyp_31898⟩ : ∃ β : towerBound → Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))),
      β = fun o => if X o = X' o then none else some (X o, X' o) := ⟨_, rfl⟩
  have hβ : Loc β := by
    rw [h_step_hyp_31898]
    exact (hX.1.mvpoly_poly_eq_lem_28 hX'.1).comp fun x : (∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)) =>
      if x.1 = x.2 then none else some (x.1, x.2)
  have h_step_hyp_22710 : √(H β) ≤ 2 * artinGaloisDef_72 τ S := by
    rw [h_step_hyp_31898]; exact convex_measure_le_of_log_sum_lem_2 hX.1 hX'.1 h_le_hyp_8702 hτ1 hpr hS
  have h_step_hyp_55342 : sc.ω.ConvexMeasureNs2124 (((∑ _α : σ, sc.e) + sc.e / 4) + ((∑ _α : σ, sc.e) + sc.e / 4))
      fun P => dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y fun o => X o α))
        (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y fun o => X' o α)) ≤
        2 * (20 * N * sc.e + sc.e / 4) + 2 * (N * sc.e) + 4 * (2 * artinGaloisDef_72 τ S + 2 * sc.e) := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hM hC)
      (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hM' hC')) le_rfl ?_
    rintro P hP ⟨⟨hn, hc⟩, ⟨hn', hc'⟩⟩
    have h_step_hyp_8564 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have polynomial_rings_eq_lem_1442 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have h_mem_hyp_3346 : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * Q α / 10 := fun α => by
      have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
      have h2 := (J α).hat
      linarith
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
      have h' : ((P : ℕ) : ℝ) ^ sc.n ≤ Q α := by nlinarith [h_mem_hyp_3346 α, polynomial_rings_eq_lem_1442 α]
      exact_mod_cast h'
    have h_ne_zero_hyp_1444 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (Q α : ℝ) ≤ sc.τ / 10 := fun α => by
      rw [div_le_iff₀ (polynomial_rings_eq_lem_1442 α)]; push_cast; nlinarith [h_mem_hyp_3346 α]
    obtain ⟨E, h_step_hyp_57612, h_step_hyp_29080⟩ := zmod_ne_of_prime_lem_2 (X := fun α o => X o α) hX (m := (P : ℕ) ^ sc.n) hm
    obtain ⟨E', h_step_hyp_49948, h_step_hyp_52334⟩ := zmod_ne_of_prime_lem_2 (X := fun α o => X' o α) hX' (m := (P : ℕ) ^ sc.n) hm
    have h_mem_hyp_1912 : ∀ α, card_abs_prod_le_lem (fun o => E α o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 fun o => X o α) o) ≤ sc.τ / 10 :=
      fun α => (h_step_hyp_29080 α).trans (h_ne_zero_hyp_1444 α)
    have h_step_hyp_57756 : ∀ α, card_abs_prod_le_lem (fun o => E' α o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 fun o => X' o α) o) ≤ sc.τ / 10 :=
      fun α => (h_step_hyp_52334 α).trans (h_ne_zero_hyp_1444 α)
    have h3 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • w.A.primeDef_126 P ((J α).Y fun o => X o α))
        (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • w.cone_2 P sc.n (a α) (E α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (c α • w.A.primeDef_126 P ((J α).Y fun o => X o α)) (c α • w.cone_2 P sc.n (a α) (E α)) :=
            sum_le_lem_206 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
            exact (mul_le_of_le_one_left dist_nonneg (h_step_hyp_22396 α)).trans
              (hn α (Finset.mem_univ α) (E α) ⟨convex_measure_prop_of_zmod_lem_206 h_step_hyp_57612 α, (h_mem_hyp_1912 α).trans (by linarith)⟩)
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_hyp_57466]
    have h_eq_hyp_9622 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • w.A.primeDef_126 P ((J α).Y fun o => X' o α))
        (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • w.cone_2 P sc.n (a α) (E' α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (c α • w.A.primeDef_126 P ((J α).Y fun o => X' o α)) (c α • w.cone_2 P sc.n (a α) (E' α)) :=
            sum_le_lem_206 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
            exact (mul_le_of_le_one_left dist_nonneg (h_step_hyp_22396 α)).trans
              (hn' α (Finset.mem_univ α) (E' α) ⟨convex_measure_prop_of_zmod_lem_206 h_step_hyp_49948 α, (h_step_hyp_57756 α).trans (by linarith)⟩)
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_hyp_57466]
    obtain ⟨f, hf⟩ : ∃ f : Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))) → (σ → ZMod ((P : ℕ) ^ sc.n)),
        f = fun c => c.elim 0 fun x α => (((x.1 α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) -
          (((x.2 α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have h_step_hyp_48690 : ∀ o, (∀ α, E α o = matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 fun o => X o α) o) →
        (∀ α, E' α o = matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 fun o => X' o α) o) → ((fun α => E α o) - fun α => E' α o) = f (β o) := by
      intro o h1 h2
      funext α
      simp only [Pi.sub_apply, h1 α, h2 α, h_step_hyp_31898, hf]
      split_ifs with h
      · simp [matrixLinearDef_666, core_arithmetic_iff_lem_206, h]
      · simp [matrixLinearDef_666, core_arithmetic_iff_lem_206]
    have hπ : card_abs_prod_le_lem (fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)) ≤ N * (sc.τ / 5) := by
      calc _ ≤ card_abs_prod_le_lem fun o => ∃ α ∈ (Finset.univ : Finset σ),
              E α o ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 fun o => X o α) o ∨ E' α o ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 fun o => X' o α) o :=
            ConvexMeasureNs72.convex_measure_iff_lem_124 fun o ho => by
              by_contra hcon
              push Not at hcon
              exact ho (h_step_hyp_48690 o (fun α => (hcon α (Finset.mem_univ α)).1)
                fun α => (hcon α (Finset.mem_univ α)).2)
        _ ≤ ∑ α ∈ (Finset.univ : Finset σ), card_abs_prod_le_lem fun o =>
              E α o ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 fun o => X o α) o ∨ E' α o ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 fun o => X' o α) o :=
            AnalyticZeroFree.sum_exists_lem_126 _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), (sc.τ / 10 + sc.τ / 10) := Finset.sum_le_sum fun α _ =>
            (ConvexMeasureNs72.convex_measure_le_lem_1206 fun o h1 h2 h3 => h3.elim h1 h2).trans (add_le_add (h_mem_hyp_1912 α) (h_step_hyp_57756 α))
        _ = N * (sc.τ / 5) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_hyp_57466]; ring
    have hD : Loc fun o => (fun α => E α o) - fun α => E' α o :=
      (h_step_hyp_57612.1.mvpoly_poly_eq_lem_28 h_step_hyp_49948.1).comp fun x : (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) => x.1 - x.2
    have h_step_hyp_1538 := log_card_ne_lem hD hβ f
    have nat_deg_lt_fld_2 := CombinatoricsGraphNs104.convex_measure_le_lem_3616 fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_le_hyp_10786 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.computable_exists_lem_38 P hP).2) (Nat.cast_nonneg _)).trans sc.log_le_fld_60
    have h_log_le_hyp_998 : 0 ≤ (sc.n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hcard : Real.log (Fintype.card (σ → ZMod ((P : ℕ) ^ sc.n))) = N * (sc.n * Real.log P) := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow, h_step_hyp_57466]
    have h_val_hyp_198 : N * (sc.τ / 5) ≤ sc.e ^ 4 := by
      have := mul_le_mul_of_nonneg_right h_step_hyp_44056 h_step_hyp_34902.le
      have : 0 ≤ sc.e ^ 4 := by positivity
      linarith
    have h_mem_hyp_882 : (card_abs_prod_le_lem fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)) *
        Real.log (Fintype.card (σ → ZMod ((P : ℕ) ^ sc.n))) ≤ sc.e ^ 4 := by
      rw [hcard]
      have h1 : (N : ℝ) * (sc.n * Real.log P) ≤ N * sc.T := mul_le_mul_of_nonneg_left h_le_hyp_10786 (by positivity)
      have h2 := mul_le_mul hπ h1 (by positivity) (by positivity)
      have h3 : N * (sc.τ / 5) * (N * sc.T) ≤ sc.τ * sc.T ^ 3 := by
        have hNN : (N : ℝ) * N ≤ sc.T * sc.T := mul_le_mul h_step_hyp_44056 h_step_hyp_44056 (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_left hNN (by positivity : 0 ≤ sc.τ * sc.T)
        have e1 : (N : ℝ) * (sc.τ / 5) * (N * sc.T) = sc.τ * sc.T * (N * N) / 5 := by ring
        have e2 : sc.τ * sc.T ^ 3 = sc.τ * sc.T * (sc.T * sc.T) := by ring
        have : 0 ≤ sc.τ * sc.T * (N * N) := by positivity
        rw [e1, e2]; linarith
      linarith
    have h_step_hyp_47216 := CoreArithmeticNs1232.core_arithmetic_le_lem_2614 (sc := sc) nat_deg_lt_fld_2 (hπ.trans h_val_hyp_198) h_mem_hyp_882
    have h_ne_zero_hyp_280 : 0 ≤ H β := log_le_lem_1278 β
    have hsq : √(H fun o => (fun α => E α o) - fun α => E' α o) ≤ 2 * artinGaloisDef_72 τ S + 2 * sc.e := by
      calc √(H fun o => (fun α => E α o) - fun α => E' α o) ≤ √((√(H β) + 2 * sc.e) ^ 2) := by
            apply Real.sqrt_le_sqrt
            nlinarith [Real.sq_sqrt h_ne_zero_hyp_280, Real.sqrt_nonneg (H β)]
        _ = √(H β) + 2 * sc.e := Real.sqrt_sq (by positivity)
        _ ≤ 2 * artinGaloisDef_72 τ S + 2 * sc.e := by linarith
    have hcone : ∀ F : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), (MatrixLinearNs1134 fun o α => F α o) →
        (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • w.cone_2 P sc.n (a α) (F α)) =
          core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (fun m μ => c α * a α m μ) (F α) := fun F hF => by
      congr 1; funext α
      exact (w.combinatorics_graph_eq_of_prime_zmod_lem_6 P (J α).convex_measure_eq_lem_2594 (c α) (convex_measure_prop_of_zmod_lem_206 (X := F) hF α)).symm
    have absDef_164 := convex_measure_le_of_prime_zmod_lem_2 (w := w) P h_step_hyp_8564 (a := fun α m μ => c α * a α m μ)
      (fun α => (J α).convex_measure_eq_lem_2594.smul (c α)) (fun α m μ => mul_le_one' (h_step_hyp_22396 α) ((J α).le_one m μ)) h_step_hyp_57612 h_step_hyp_49948
    rw [← hcone E h_step_hyp_57612, ← hcone E' h_step_hyp_49948] at absDef_164
    rw [dist_comm] at h_eq_hyp_9622 hc'
    have t1 := dist_triangle4 (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y fun o => X o α))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • w.A.primeDef_126 P ((J α).Y fun o => X o α))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • w.cone_2 P sc.n (a α) (E α))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • w.cone_2 P sc.n (a α) (E' α))
    have t2 := dist_triangle4 (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y fun o => X o α))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • w.cone_2 P sc.n (a α) (E' α))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • w.A.primeDef_126 P ((J α).Y fun o => X' o α))
      (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y fun o => X' o α))
    linarith
  have hsum : ∑ _α : σ, sc.e = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_hyp_57466]
  have h_eq_hyp_7758 := CoreArithmeticNs1232.log_le_lem_126 hG he0 he1 hN1 h_dvd_hyp_186 sc.prop_fld_1558
  have h_eq_hyp_7502 := log_le_lem_1488 hG he0 he1 hN1 h_dvd_hyp_186 sc.prop_fld_1558 h_eq_hyp_7758
  have val_fld_3972 : 2 * ((N : ℝ) * (sc.G + 2)) + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by linarith
  have hK : 0 < sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1)) := by positivity
  have key := w.sqrt_le_of_card_lem hA hA' (by positivity : (0 : ℝ) < sc.e / 64) val_fld_3972 val_fld_3972 hK sc.ω h_step_hyp_55342
    (by rw [hsum]; linarith)
  have h_eq_hyp_4650 : Real.sqrt (8 * (2 * ((N : ℝ) * (sc.G + 2)) + 1) *
      (sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1)))) = sc.e / 8 := by
    have hpos : (0 : ℝ) < 2 * (N * (sc.G + 2)) + 1 := by positivity
    rw [show 8 * (2 * ((N : ℝ) * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1))) =
      (sc.e / 8) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [h_eq_hyp_4650] at key
  have h_le_hyp_12970 : 1 ≤ √(N : ℝ) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hN1
  have h_le_hyp_1484 : tendstoDef sc 1 ≤ tendstoDef sc 1 * √(N : ℝ) := le_mul_of_one_le_right h_step_hyp_51018 h_le_hyp_12970
  have heN : sc.e ≤ N * sc.e := le_mul_of_one_le_left he0.le hN1
  linarith


theorem card_prop_of_log_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}
    (ρ₀ : ℝ≥0) (hσ : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)] (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (g α)) {S : ℝ}
    (hS : ∑ α, Real.log (Q α) ≤ S) :
    TensorLiouvilleNs16 (CoreArithmeticNs32.IsZmodPropPred18 ρ₀ J) S (8 * (r + ρ₀)) ((r + ρ₀) * ConvexMeasureNs1482.tendstoDef sc 1 * √(Fintype.card (Φ × Fin (r + 1)))) := by
  classical
  set K : ℝ≥0 := (r : ℝ≥0) + ρ₀ with hK
  have h_le_hyp_9172 : ∀ α : Φ × Fin (r + 1), (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) ≤ K := fun α => by
    rw [hK]; gcongr; exact_mod_cast Nat.sub_le _ _
  set c : Φ × Fin (r + 1) → ℝ≥0 := fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) / K with hc
  have hc1 : ∀ α, c α ≤ 1 := fun α => div_le_one_of_le₀ (h_le_hyp_9172 α) bot_le
  have h_le_hyp_15204 : ∀ α, K * c α = (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) := fun α => by
    rcases eq_or_ne K 0 with h0 | h0
    · have h := h_le_hyp_9172 α
      rw [h0] at h ⊢
      rw [zero_mul]; exact (le_antisymm h bot_le).symm
    · exact mul_div_cancel₀ _ h0
  have hM := PolynomialRingsNs52.convex_measure_prop_lem_350 K (convex_measure_eq_of_log_card_lem_18 hT hσ h_step_hyp_55370 J c hc1 hS)
  have hY : ∀ Z, (CoreArithmeticNs32.IsZmodPropPred18 ρ₀ J).Y Z =
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul (c α) (J α).toArtinGaloisNs814.toConvexMeasureNs1988).smul K).Y Z := by
    intro Z
    show (core_arithmetic_prop_lem_1546 Finset.univ fun α => _) = K • core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • _
    rw [PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_336]
    congr 1; funext α
    rw [smul_smul, h_le_hyp_15204]
    rfl
  have hKr : (K : ℝ) = r + ρ₀ := by rw [hK]; push_cast; ring
  intro X X' hX hX' τ h0 h1 hpr
  rw [hY, hY]
  have key := hM X X' hX hX' τ h0 h1 hpr
  rw [hKr] at key
  linarith

end ArtinDedekindLSeries.Full.ConvexMeasureNs872
