module

public import Proofs.CombinatoricsGraph.AnalyticZeroFreeArtinGaloisLe
public import Proofs.MatrixLinear.AnalyticZeroFreeWittSubspace454
public import Proofs.CoreArithmetic.AnalyticZeroFreeTendstoCardNcard
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCardLe100
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticMem
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureEqPart2
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureEqPart4
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs616AbsEqZero
public import Proofs.WittSubspace.PlacedTensorLiouvilleMvpolyPolyEqPart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

private theorem combinatorics_graph_eq_lem_5780 (w : CombinatoricsGraphNs232) : IsArtinGaloisEqPred1330 w.A :=
  fun ℓ _ _ hx hx' => convex_measure_eq_lem_1334 w.exact ℓ hx hx'

private def IsConvexMeasureEqPred198 {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

private def coreArithmeticDef_646 {σ : Type} {q v : σ → ℕ} (Ω : σ → ℕ) (P : ℕ) (α : σ)
    (p : (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) : ZMod P × ℕ × Fin (v α) :=
  (((p.1 α).val : ZMod P), (p.1 α).val / Ω α, p.2 α)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q v : σ → ℕ} [∀ α, NeZero (q α)]

private theorem artin_galois_eq_of_ideal_lem_42 (Ω : σ → ℕ) (P : ℕ) {E : towerBound → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))}
    (hE : MatrixLinearNs1134 E) : CombinatoricsGraphNs454 fun α ω => coreArithmeticDef_646 Ω P α (E ω) := by
  have h1 : MatrixLinearNs1134 fun ω α => ((E ω).1 α, (E ω).2 α) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (IsConvexMeasureEqPred198 _ _)
  have h2 : CombinatoricsGraphNs454 fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((convex_measure_iff_lem_316 (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact core_arithmetic_eq_lem_23552 h2 fun α (p : ZMod (q α) × Fin (v α)) => (((p.1).val : ZMod P), p.1.val / Ω α, p.2)

private theorem artin_galois_eq_of_ideal_lem_16 (A : MatrixLinearNs110) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0) :
    ConvexMeasureStruct116 (fun E : towerBound → (∀ α, ZMod (q α)) × (∀ α, Fin (v α)) =>
      coreArithmeticDef_1216 A.toConvexMeasureNs210 (fun α ω => coreArithmeticDef_646 Ω P α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => coreArithmeticDef_646 Ω P α (E ω) := fun α => hE.1.comp (coreArithmeticDef_646 Ω P α)
    unfold coreArithmeticDef_1216
    rw [abs_eq_lem_178]
    congr 1
    funext α
    rw [smul_comm g (s α), convex_measure_eq_lem_5350 g (hL α)]
    rfl
  · exact convex_measure_mem_lem_406 A.prod (combinatorics_graph_eq_zero_lem_106 (fun α => hE.1.comp (coreArithmeticDef_646 Ω P α)) s)

private theorem artin_galois_eq_of_ideal_lem_50 (A : MatrixLinearNs110) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0)
    {E : towerBound → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))} (hE : MatrixLinearNs1134 E) :
    CoreArithmeticNs3832 A (coreArithmeticDef_1216 A.toConvexMeasureNs210 (fun α ω => coreArithmeticDef_646 Ω P α (E ω)) s) :=
  CombinatoricsGraphNs616.artin_galois_prop_lem_1130 _ (artin_galois_eq_of_ideal_lem_42 Ω P hE) s

private theorem core_arithmetic_eq_lem_4340 (w : CombinatoricsGraphNs232) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : σ × ι → Type}
    {Z : ∀ k, towerBound → Γ k} (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (u : σ × ι → w.A.M.F) (hu : ∀ k, (u k).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (Z k) (u k)) :
    core_arithmetic_prop_lem_1546 Finset.univ u = core_arithmetic_prop_lem_1546 Finset.univ fun i => core_arithmetic_prop_lem_1546 Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 IsConvexMeasureExistsPred82 (x := u) fun k => ⟨convex_measure_mem_lem_406 w.A.prod (hu k).1, (hu k).2⟩
  exact core_arithmetic_eq_lem_7622 hK u hmem

theorem artin_galois_prop_of_galois_lem_22 (h : IsExpGaloisExistsPred) : IsLogCardExistsPred4 := by
  obtain ⟨c₀, h_le_hyp_1434⟩ := card_le_of_galois_lem h (wittSubspaceDef_454 h)
  refine ⟨max c₀ 12, ?_⟩
  intro w sc g h_card_lt_hyp σ _ _ h_step_hyp_59844 S h_finite_hyp_88 hi h_step_hyp_30200 q _ z hq hqz h_eq_hyp_6356 J R D ε h_eq_hyp_8388 hR1 h_eq_hyp_8782 h_le_hyp_8456 hε0 prop_fld_734 Ω h_step_hyp_14296 h_le_hyp_14074 h_step_hyp_31284
    Ps h_step_hyp_62072 s val_fld_2002 hs h_step_hyp_40234 h_sqrt_card_eq_hyp_2 N h_step_hyp_44056 h_not_hyp_44 v _ h_step_hyp_30824 X Rx hU ν hνs h_lt_hyp_1986
  have hc0 : c₀ ≤ max c₀ 12 := le_max_left _ _
  have h_le_hyp_5458 : 12 ≤ max c₀ 12 := le_max_right _ _
  have h_le_hyp_13692 : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have h_step_hyp_45072 : 1 ≤ sc.T ^ max c₀ 12 := one_le_pow₀ val_fld_5822
  have h_step_hyp_55652 : sc.T ^ max c₀ 12 ≤ g.β := h_card_lt_hyp.2.2.2.1
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans h_step_hyp_45072 h_step_hyp_55652
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := by nlinarith
  have hN1 : (1 : ℝ) ≤ N := le_trans h_step_hyp_45072 h_step_hyp_44056
  have h_eq_hyp_562 : 1 ≤ N := by exact_mod_cast hN1
  have h_step_hyp_22862 : ConvexMeasureNs326 c₀ sc g := ConvexMeasureNs326.mono hc0 h_card_lt_hyp
  have h_lt_hyp_112 : sc.T ^ c₀ ≤ sc.T ^ max c₀ 12 := pow_le_pow_right₀ val_fld_5822 hc0
  have h_le_hyp_10276 : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ h_le_hyp_5008 hc0
  have polynomial_rings_eq_lem_1442 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left h_le_hyp_10276 hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by positivity)
      exact le_trans h0 (Nat.cast_nonneg _)
  have h_le_hyp_13504 : ∀ α, sc.T ^ c₀ ≤ Ω α := fun α => le_trans h_lt_hyp_112 (h_le_hyp_14074 α)
  have h_step_hyp_61792 : ∀ α, (Ω α : ℝ) * sc.T ^ c₀ ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left h_lt_hyp_112 (Nat.cast_nonneg _)) (h_step_hyp_31284 α)
  have h_le_hyp_4430 : 1 ≤ (N : ℝ) * R * sc.T := by
    have h1 : 1 ≤ (N : ℝ) * R := one_le_mul_of_one_le_of_one_le hN1 hR1
    exact one_le_mul_of_one_le_of_one_le h1 val_fld_5822
  have h_mem_hyp_2032 : Real.exp 1 ≤ g.β * sc.G := by
    have hG : 100 ≤ sc.G := le_trans h_le_hyp_13692 sc.polynomial_rings_le_lem_1844
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith
  have val_fld_5668 : 1 ≤ Real.log (g.β * sc.G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) h_mem_hyp_2032)]
    exact h_mem_hyp_2032
  have h_le_hyp_5162 : 1 ≤ (N : ℝ) * R * sc.T * Real.log (g.β * sc.G) := one_le_mul_of_one_le_of_one_le h_le_hyp_4430 val_fld_5668
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have hD : 0 ≤ D := CoreArithmeticNs3442.tensor_liouville_le_lem_6 w h_eq_hyp_8388
    refine ⟨0, ?_, ?_, ?_⟩
    · exact (IsRat.mvpoly_poly_eq_lem_20 w.witt_subspace_eq_of_mvpoly_poly_lem_350).mono (pow_nonneg (by linarith) _)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _))
    · have h0 : w.IsZmodEqPred2 (fun k : σ × Fin N => J k.1) X = 0 := by
        unfold CombinatoricsGraphNs232.IsZmodEqPred2
        rw [Finset.univ_eq_empty, disjoint_eq_zero_lem_2]
      rw [h0, dist_self]
      positivity
    · have h0 : w.d.logSumDef_14 ν 0 = 0 := by
        unfold ConvexMeasureNs62.logSumDef_14
        rw [ConvexMeasureNs62.witt_subspace_eq_lem_1384, Finset.sum_eq_zero fun ℓ _ => by rw [Place.mvpoly_poly_eq_lem_1076, mul_zero], sub_zero]
      rw [h0]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _)
  set k : ℝ := (Fintype.card σ : ℝ) with hk
  have schemes_curves_mem_lem_272 : 1 ≤ k := by
    rw [hk]
    exact_mod_cast Fintype.card_pos
  have h_step_hyp_21172 : 0 ≤ z := by
    obtain ⟨α⟩ := hσ
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact le_trans (Real.log_nonneg polynomial_rings_eq_lem_774) (hqz α)
  have h_step_hyp_3350 : sc.T ^ 9 ≤ N := le_trans (pow_le_pow_right₀ val_fld_5822 (by omega)) h_step_hyp_44056
  set sM : Nat.Primes → ℝ := fun P => min (val_fld_2002 P) (g.β * sc.T) with h_step_hyp_19844
  have h_le_hyp_12292 : ∀ P, 0 ≤ sM P := fun P => le_min (h_sqrt_card_eq_hyp_2 P) (by positivity)
  have h_le_hyp_4842 : ∀ P, sM P ≤ g.β * sc.T := fun P => min_le_right _ _
  have h_le_hyp_2388 : ∀ α P, s α P ≤ sM P := by
    intro α P
    refine le_min (h_step_hyp_40234 α P) ?_
    rcases hs α P with h0 | h0
    · rw [h0]; positivity
    · exact h0.2
  let IsAbelianHeightsLtPred32 : (towerBound → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.IsZmodEqPred2 J fun α ω => E ω α
  let tt : Nat.Primes → (towerBound → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) → w.A.M.F := fun P E =>
    coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α ω => coreArithmeticDef_646 Ω (P : ℕ) α (E ω)) fun α => (s α P).toNNReal
  let γ : Nat.Primes → ℝ := fun P => ∑ α, ((S α).wittSubspaceDef_534 (hi α) (s α P) P - g.β / (2 * sc.T))
  let ϱ : Nat.Primes → ℝ := fun P => 10 * sM P * Real.sqrt (k * z)
  have h_eq_hyp_322 : ∀ P : Nat.Primes, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (towerBound → Θ) → w.A.M.F),
      Eqv r ∧ (∀ G, MatrixLinearNs1134 G → (r G).integrable_integral_eq_of_tendsto_lem = 0) ∧ (P ∈ Ps → ∀ (E : towerBound → ∀ α, ZMod (q α))
        (E' : towerBound → ∀ α, Fin (v α)) (G : towerBound → Θ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E E') G) →
        γ P ≤ (w.A.pl P).b (IsAbelianHeightsLtPred32 E) ((w.A.pl P).nu_2 (tt P (mvpoly_poly_eq_lem_28 E E') ⊞₂ r G)) ∧
        norm_integral_eq_of_measurable_lem (tt P (mvpoly_poly_eq_lem_28 E E') ⊞₂ r G) ≤ ϱ P ∧ norm_integral_eq_of_measurable_lem (r G) ≤ ϱ P) := by
    intro P
    by_cases hP : P ∈ Ps
    · obtain ⟨Θ, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, r, hr, hr0, hm⟩ := h_le_hyp_1434 w sc g h_step_hyp_22862 σ h_step_hyp_59844 S h_finite_hyp_88 hi h_step_hyp_30200 q z polynomial_rings_eq_lem_1442 hqz h_eq_hyp_6356 J Ω h_step_hyp_14296
        h_le_hyp_13504 h_step_hyp_61792 P (h_step_hyp_62072 P hP) (fun α => s α P) (sM P) (fun α => hs α P) (fun α => h_le_hyp_2388 α P) (h_le_hyp_12292 P)
        (h_le_hyp_4842 P) v h_step_hyp_30824
      exact ⟨Θ, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · have hP2 : ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℝ) ≤ sc.T := by
        show ((2 : ℕ) : ℝ) ≤ sc.T
        norm_num
        linarith
      obtain ⟨Θ, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, r, hr, hr0, -⟩ := h_le_hyp_1434 w sc g h_step_hyp_22862 σ h_step_hyp_59844 S h_finite_hyp_88 hi h_step_hyp_30200 q z polynomial_rings_eq_lem_1442 hqz h_eq_hyp_6356 J Ω h_step_hyp_14296
        h_le_hyp_13504 h_step_hyp_61792 ⟨2, Nat.prime_two⟩ hP2 (fun α => s α P) (sM P) (fun α => hs α P) (fun α => h_le_hyp_2388 α P)
        (h_le_hyp_12292 P) (h_le_hyp_4842 P) v h_step_hyp_30824
      exact ⟨Θ, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, r, hr, hr0, fun h => absurd h hP⟩
  choose Θ h_step_hyp_48996 iN r hr hr0 hm using h_eq_hyp_322
  let _ : ∀ P, Fintype (Θ P) := h_step_hyp_48996
  have _ : ∀ P, Nonempty (Θ P) := iN
  let CombinatoricsGraphNs270 : Fin N → towerBound → ∀ α, ZMod (q α) := fun i ω α => X (α, i) ω
  let h_step_hyp_18274 : Fin N → towerBound → ∀ α, Fin (v α) := fun i ω α => Rx (α, i) ω
  let coreArithmeticDef_782 : (∀ k : σ × Fin N, ZMod (q k.1) × Fin (v k.1)) ≃ (Fin N → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) :=
    { toFun := fun f i => (fun α => (f (α, i)).1, fun α => (f (α, i)).2)
      invFun := fun f k => ((f k.2).1 k.1, (f k.2).2 k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUs : MatrixLinearNs1134 fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU coreArithmeticDef_782
  have h_step_hyp_25466 := (convex_measure_iff_lem_316 (E := fun k ω => (X k ω, Rx k ω))).mp hU
  have h_step_hyp_7792 : ∀ k, MatrixLinearNs1134 (X k) := fun k => ((convex_measure_iff_lem_102 (E := X k) (E' := Rx k)).1 (h_step_hyp_25466.1 k)).1
  have h_eq_hyp_2426 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ fun i => tt P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) := by
    intro P hP
    rw [h_lt_hyp_1986 P hP]
    congr 1
    refine core_arithmetic_eq_lem_4340 w h_step_hyp_25466.2 _ fun k => ⟨?_, ?_⟩
    · exact ((core_arithmetic_eq_lem_18084 (A := w.A) ((h_step_hyp_25466.1 k).1.comp
        fun p : ZMod (q k.1) × Fin (v k.1) => (((p.1).val : ZMod (P : ℕ)), p.1.val / Ω k.1, p.2))).smul _).convex_measure_eq_zero_lem_854
    · refine (closed_abs_eq_lem_2 _).1.smul _ _ ((convex_measure_eq_lem_6708 ((h_step_hyp_25466.1 k).1.comp
        fun p : ZMod (q k.1) × Fin (v k.1) => (((p.1).val : ZMod (P : ℕ)), p.1.val / Ω k.1, p.2))).mono ?_)
      intro ω ω' e
      simp only [Function.comp, Prod.mk.injEq] at e ⊢
      rw [e.1, e.2]
      exact ⟨rfl, rfl, rfl⟩
  have h_eq_hyp_3608 : w.IsZmodEqPred2 (fun k : σ × Fin N => J k.1) X = core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i) := by
    refine core_arithmetic_eq_lem_4340 w h_step_hyp_25466.2 _ fun k => ⟨(J k.1).mean (X k) (h_step_hyp_7792 k), ?_⟩
    exact ((J k.1).fix (X k) (h_step_hyp_7792 k)).mono fun ω ω' e => congrArg Prod.fst e
  have h_coeff_hyp_82 : Eqv IsAbelianHeightsLtPred32 := by
    intro g' E hE
    show g' • core_arithmetic_prop_lem_1546 Finset.univ _ = core_arithmetic_prop_lem_1546 Finset.univ _
    rw [abs_eq_lem_178]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((convex_measure_iff_lem_316 (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have h_ne_zero_hyp_1232 : ∀ E, MatrixLinearNs1134 E → (IsAbelianHeightsLtPred32 E).integrable_integral_eq_of_tendsto_lem = 0 := fun E hE =>
    w.convex_measure_eq_zero_lem_772 Finset.univ _ fun α _ => (J α).mean _ ((convex_measure_iff_lem_316 (E := fun α ω => E ω α)).mp hE |>.1 α)
  have hδ : (0 : ℝ) < 1 / (N * sc.T ^ 5) := by positivity
  have hδ1 : 1 / ((N : ℝ) * sc.T ^ 5) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ val_fld_5822
    nlinarith
  obtain ⟨y, hy1, hy2, h_eq_hyp_7082⟩ := tendstoCardNcardDef w (combinatorics_graph_eq_lem_5780 w) Θ Ps IsAbelianHeightsLtPred32 h_coeff_hyp_82 h_ne_zero_hyp_1232 (R := R) (D := D) (ε' := ε * √k)
    (ζ := 2 * √sc.T * k) (δ := 1 / (N * sc.T ^ 5)) hR1 hδ hδ1 (fun E hE => h_eq_hyp_8388 (fun α ω => E ω α) hE)
    (fun E hE => card_le_lem_100 w sc J (fun α ω => E ω α) hE) tt (fun P => artin_galois_eq_of_ideal_lem_16 w.A Ω P _)
    (fun P E hE => artin_galois_eq_of_ideal_lem_50 w.A Ω P _ hE) r hr hr0 γ ϱ (fun P hP E E' G hG => (hm P hP E E' G hG).1)
    (fun P hP E E' G hG => (hm P hP E E' G hG).2) h_eq_hyp_562 CombinatoricsGraphNs270 h_step_hyp_18274 hUs ν hνs h_eq_hyp_2426
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := log_le_of_exp_lem_8 (N := N) (R := R) (T := sc.T) (β := g.β) (G := sc.G) (k := k)
    (ε := ε) (δ := 1 / (N * sc.T ^ 5)) hN1 hR1 h_le_hyp_13692 h_mem_hyp_2032 schemes_curves_mem_lem_272 hε0 rfl
  have h_le_hyp_2962 : ((N : ℝ) * R * sc.T) ^ 12 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ h_le_hyp_4430 h_le_hyp_5458
  have hpow2 : ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ 12 ≤
      ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ max c₀ 12 := pow_le_pow_right₀ h_le_hyp_5162 h_le_hyp_5458
  have h_le_hyp_12956 : 0 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_nonneg (by linarith) _
  have hper : ∀ P ∈ Ps, (N : ℝ) * (Real.log P * ∑ α, ((S α).wittSubspaceDef_534 (hi α) (s α P) P - g.β / sc.T -
      100 * ε * val_fld_2002 P * Real.sqrt z)) ≤ Real.log P * (N * (γ P - ε * √k * ϱ P) -
        (√N * (2 * √sc.T * k + ε * √k) + 16 * N ^ 2 * (1 / (N * sc.T ^ 5))) * ϱ P) := by
    intro P _
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hnum := artin_galois_prop_lem_1710 (T := sc.T) (N := N) (k := k) (z := z) (ε := ε) (β := g.β)
      (ζ := 2 * √sc.T * k) (val_fld_2002 := val_fld_2002 P) (δ := 1 / (N * sc.T ^ 5)) h_le_hyp_13692 schemes_curves_mem_lem_272 h_step_hyp_59844 h_step_hyp_21172 h_eq_hyp_6356 hε0 prop_fld_734 h_step_hyp_3350 h_not_hyp_44
      (by positivity) le_rfl (h_sqrt_card_eq_hyp_2 P) rfl
    have e1 : ∑ α, ((S α).wittSubspaceDef_534 (hi α) (s α P) P - g.β / sc.T - 100 * ε * val_fld_2002 P * Real.sqrt z) =
        ∑ α, (S α).wittSubspaceDef_534 (hi α) (s α P) P - k * (g.β / sc.T) - k * (100 * ε * val_fld_2002 P * Real.sqrt z) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have e2 : γ P = ∑ α, (S α).wittSubspaceDef_534 (hi α) (s α P) P - k * (g.β / (2 * sc.T)) := by
      simp only [γ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have matrix_linear_eq_lem_9940 : ϱ P = 10 * min (val_fld_2002 P) (g.β * sc.T) * √(k * z) := rfl
    rw [e1, e2, matrix_linear_eq_lem_9940]
    have core_arithmetic_prop_lem_2620 : (N : ℝ) * (∑ α, (S α).wittSubspaceDef_534 (hi α) (s α P) P - k * (g.β / sc.T) -
        k * (100 * ε * val_fld_2002 P * Real.sqrt z)) ≤ N * (∑ α, (S α).wittSubspaceDef_534 (hi α) (s α P) P -
          k * (g.β / (2 * sc.T)) - ε * √k * (10 * min (val_fld_2002 P) (g.β * sc.T) * √(k * z))) -
        (√N * (2 * √sc.T * k + ε * √k) + 16 * N ^ 2 * (1 / (N * sc.T ^ 5))) *
          (10 * min (val_fld_2002 P) (g.β * sc.T) * √(k * z)) := by
      have matrix_linear_eq_lem_662 : (N : ℝ) * k * g.β / (2 * sc.T) = N * (k * (g.β / (2 * sc.T))) := by ring
      have matrix_linear_eq_lem_8308 : (N : ℝ) * k * (g.β / sc.T + 100 * ε * val_fld_2002 P * √z) =
          N * (k * (g.β / sc.T)) + N * (k * (100 * ε * val_fld_2002 P * √z)) := by ring
      have core_arithmetic_eq_lem_18972 : (N : ℝ) * (ε * √k) * (10 * min (val_fld_2002 P) (g.β * sc.T) * √(k * z)) =
          N * (ε * √k * (10 * min (val_fld_2002 P) (g.β * sc.T) * √(k * z))) := by ring
      linarith
    calc (N : ℝ) * (Real.log P * (∑ α, (S α).wittSubspaceDef_534 (hi α) (s α P) P - k * (g.β / sc.T) -
          k * (100 * ε * val_fld_2002 P * Real.sqrt z)))
        = Real.log P * ((N : ℝ) * (∑ α, (S α).wittSubspaceDef_534 (hi α) (s α P) P - k * (g.β / sc.T) -
          k * (100 * ε * val_fld_2002 P * Real.sqrt z))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 diff_on_diff_exists_lem_8
  have hsum := Finset.sum_le_sum hper
  rw [← Finset.mul_sum] at hsum
  refine ⟨y, hy1.mono (m1.trans h_le_hyp_2962) (by linarith), ?_, ?_⟩
  · rw [h_eq_hyp_3608]
    exact hy2.trans val_fld_1812
  · linarith

end AnalyticZeroFree
