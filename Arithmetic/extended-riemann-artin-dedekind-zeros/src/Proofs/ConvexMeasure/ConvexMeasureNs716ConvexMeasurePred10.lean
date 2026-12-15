module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeArtinGaloisLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeTendstoCardNcard
public import Proofs.MatrixLinear.AnalyticZeroFreeWittSubspace454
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

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1356.ConvexMeasureNs716

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def IsConvexMeasurePropPred10 {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

def zmodZmodDef_132 {σ : Type} {q v : σ → ℕ} (Ω : σ → ℕ) (P : ℕ) (α : σ)
    (p : (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) : ZMod P × ℕ × Fin (v α) :=
  (((p.1 α).val : ZMod P), (p.1 α).val / Ω α, p.2 α)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q v : σ → ℕ} [∀ α, NeZero (q α)]

theorem convex_measure_eq_of_zmod_lem_590 (Ω : σ → ℕ) (P : ℕ) {E : towerBound → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))}
    (hE : MatrixLinearNs1134 E) : CombinatoricsGraphNs454 fun α ω => zmodZmodDef_132 Ω P α (E ω) := by
  have h1 : MatrixLinearNs1134 fun ω α => ((E ω).1 α, (E ω).2 α) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (IsConvexMeasurePropPred10 _ _)
  have h2 : CombinatoricsGraphNs454 fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((convex_measure_iff_lem_316 (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact core_arithmetic_eq_lem_23552 h2 fun α (p : ZMod (q α) × Fin (v α)) => (((p.1).val : ZMod P), p.1.val / Ω α, p.2)

theorem zmod_eq_lem_244 (A : MatrixLinearNs110) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0) :
    ConvexMeasureStruct116 (fun E : towerBound → (∀ α, ZMod (q α)) × (∀ α, Fin (v α)) =>
      AnalyticZeroFree.coreArithmeticDef_1216 A.toConvexMeasureNs210 (fun α ω => zmodZmodDef_132 Ω P α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => zmodZmodDef_132 Ω P α (E ω) := fun α => hE.1.comp (zmodZmodDef_132 Ω P α)
    unfold AnalyticZeroFree.coreArithmeticDef_1216
    rw [abs_eq_lem_178]
    congr 1
    funext α
    rw [smul_comm g (s α), convex_measure_eq_lem_5350 g (hL α)]
    rfl
  · exact convex_measure_mem_lem_406 A.prod (combinatorics_graph_eq_zero_lem_106 (fun α => hE.1.comp (zmodZmodDef_132 Ω P α)) s)

theorem convex_measure_eq_of_zmod_lem_148 (A : MatrixLinearNs110) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0)
    {E : towerBound → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))} (hE : MatrixLinearNs1134 E) :
    CoreArithmeticNs3832 A (AnalyticZeroFree.coreArithmeticDef_1216 A.toConvexMeasureNs210 (fun α ω => zmodZmodDef_132 Ω P α (E ω)) s) :=
  CombinatoricsGraphNs616.artin_galois_prop_lem_1130 _ (convex_measure_eq_of_zmod_lem_590 Ω P hE) s

theorem convex_measure_eq_lem_4592 (w : CombinatoricsGraphNs232) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : σ × ι → Type}
    {Z : ∀ k, towerBound → Γ k} (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (u : σ × ι → w.A.M.F)
    (hu : ∀ k, (u k).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (Z k) (u k)) :
    core_arithmetic_prop_lem_1546 Finset.univ u = core_arithmetic_prop_lem_1546 Finset.univ fun i => core_arithmetic_prop_lem_1546 Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 IsConvexMeasureExistsPred82 (x := u) fun k => ⟨convex_measure_mem_lem_406 w.A.prod (hu k).1, (hu k).2⟩
  exact core_arithmetic_eq_lem_7622 hK u hmem


theorem log_card_le_lem_238 (hH : IsExpGaloisExistsPred) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → WittSubspaceNs8 g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).Below (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (S α).convex_measure_eq_lem_2594) (R D ε' ζ : ℝ), 1 ≤ R →
      (∀ X : ∀ α, towerBound → ZMod (q α), MatrixLinearNs1134 (fun ω α => X α ω) →
        ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (w.IsZmodEqPred2 J X) ≤ ε') →
      (∀ X : ∀ α, towerBound → ZMod (q α), MatrixLinearNs1134 (fun ω α => X α ω) → norm_integral_eq_of_measurable_lem (w.IsZmodEqPred2 J X) ≤ ζ) →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (val_fld_2002 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ val_fld_2002 P) →
      (∀ P, 0 ≤ val_fld_2002 P) → (∀ P, val_fld_2002 P ≤ g.β * sc.T) →
    ∀ (N : ℕ), 1 ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1), MatrixLinearNs1134 (fun ω k => X k ω) →
    ∀ ν : MatrixLinearNs110.ConvexMeasureNs w.A, ν.supp = Ps →
      (∀ P ∈ Ps, ν.n P = (w.A.pl P).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N =>
        (s k.1 P).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
          (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)))) →
    ∃ y : w.A.M.F, IsRat w.d y (2 * (N * (R + 2)))
        (N * D + N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ)) ∧
      dist y (w.IsZmodEqPred2 (fun k : σ × Fin N => J k.1) X) ≤ √N * ε' + 4 * N * δ ∧
      w.d.logSumDef_14 ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (∑ α, ((S α).wittSubspaceDef_534 (hi α) (s α P) P - g.β / (2 * sc.T)) -
            ε' * (10 * val_fld_2002 P * √(Fintype.card σ * z))) -
          (√N * (ζ + ε') + 16 * N ^ 2 * δ) * (10 * val_fld_2002 P * √(Fintype.card σ * z))) +
        N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) := by
  obtain ⟨c₀, h_le_hyp_1434⟩ := card_le_of_galois_lem hH (wittSubspaceDef_454 hH)
  refine ⟨c₀, ?_⟩
  intro w hI sc g h_card_lt_hyp σ _ _ h_step_hyp_59844 S h_finite_hyp_88 hi h_step_hyp_30200 q _ z hq hqz h_eq_hyp_6356 J R D ε' ζ hR1 h_eq_hyp_8388 hζ Ω h_step_hyp_14296 h_le_hyp_14074 h_step_hyp_31284
    Ps h_step_hyp_62072 s val_fld_2002 hs h_step_hyp_40234 h_sqrt_card_eq_hyp_2 h_le_hyp_4842 N hN1 δ hδ hδ1 X hU ν hνs h_lt_hyp_1986
  have h_step_hyp_30824 : ∀ α, Real.log (((fun _ : σ => (1 : ℕ)) α : ℕ) : ℝ) ≤ z := by
    intro α
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    simp only [Nat.cast_one, Real.log_one]
    exact le_trans (Real.log_nonneg polynomial_rings_eq_lem_774) (hqz α)
  let IsAbelianHeightsLtPred32 : (towerBound → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.IsZmodEqPred2 J fun α ω => E ω α
  let tt : Nat.Primes → (towerBound → (∀ α, ZMod (q α)) × (∀ _ : σ, Fin 1)) → w.A.M.F := fun P E =>
    AnalyticZeroFree.coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α ω => zmodZmodDef_132 (v := fun _ => 1) Ω (P : ℕ) α (E ω))
      fun α => (s α P).toNNReal
  let γ : Nat.Primes → ℝ := fun P => ∑ α, ((S α).wittSubspaceDef_534 (hi α) (s α P) P - g.β / (2 * sc.T))
  let ϱ : Nat.Primes → ℝ := fun P => 10 * val_fld_2002 P * Real.sqrt (Fintype.card σ * z)
  have h_eq_hyp_322 : ∀ P : Nat.Primes, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (towerBound → Θ) → w.A.M.F),
      Eqv r ∧ (∀ G, MatrixLinearNs1134 G → (r G).integrable_integral_eq_of_tendsto_lem = 0) ∧ (P ∈ Ps → ∀ (E : towerBound → ∀ α, ZMod (q α))
        (E' : towerBound → ∀ _ : σ, Fin 1) (G : towerBound → Θ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E E') G) →
        γ P ≤ (w.A.pl P).b (IsAbelianHeightsLtPred32 E) ((w.A.pl P).nu_2 (tt P (mvpoly_poly_eq_lem_28 E E') ⊞₂ r G)) ∧
        norm_integral_eq_of_measurable_lem (tt P (mvpoly_poly_eq_lem_28 E E') ⊞₂ r G) ≤ ϱ P ∧ norm_integral_eq_of_measurable_lem (r G) ≤ ϱ P) := by
    intro P
    by_cases hP : P ∈ Ps
    · obtain ⟨Θ, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, r, hr, hr0, hm⟩ := h_le_hyp_1434 w sc g h_card_lt_hyp σ h_step_hyp_59844 S h_finite_hyp_88 hi h_step_hyp_30200 q z hq hqz h_eq_hyp_6356 J Ω h_step_hyp_14296
        h_le_hyp_14074 h_step_hyp_31284 P (h_step_hyp_62072 P hP) (fun α => s α P) (val_fld_2002 P) (fun α => hs α P) (fun α => h_step_hyp_40234 α P) (h_sqrt_card_eq_hyp_2 P)
        (h_le_hyp_4842 P) (fun _ => 1) h_step_hyp_30824
      exact ⟨Θ, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · have hP2 : ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℝ) ≤ sc.T := by
        show ((2 : ℕ) : ℝ) ≤ sc.T
        norm_num
        linarith [sc.artin_galois_le_lem_1846]
      obtain ⟨Θ, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, r, hr, hr0, -⟩ := h_le_hyp_1434 w sc g h_card_lt_hyp σ h_step_hyp_59844 S h_finite_hyp_88 hi h_step_hyp_30200 q z hq hqz h_eq_hyp_6356 J Ω h_step_hyp_14296
        h_le_hyp_14074 h_step_hyp_31284 ⟨2, Nat.prime_two⟩ hP2 (fun α => s α P) (val_fld_2002 P) (fun α => hs α P) (fun α => h_step_hyp_40234 α P)
        (h_sqrt_card_eq_hyp_2 P) (h_le_hyp_4842 P) (fun _ => 1) h_step_hyp_30824
      exact ⟨Θ, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, r, hr, hr0, fun h => absurd h hP⟩
  choose Θ h_step_hyp_48996 iN r hr hr0 hm using h_eq_hyp_322
  let _ : ∀ P, Fintype (Θ P) := h_step_hyp_48996
  have _ : ∀ P, Nonempty (Θ P) := iN
  let CombinatoricsGraphNs270 : Fin N → towerBound → ∀ α, ZMod (q α) := fun i ω α => X (α, i) ω
  let h_step_hyp_18274 : Fin N → towerBound → ∀ _ : σ, Fin 1 := fun _ _ _ => 0
  let coreArithmeticDef_782 : (∀ k : σ × Fin N, ZMod (q k.1)) ≃ (Fin N → (∀ α, ZMod (q α)) × (∀ _ : σ, Fin 1)) :=
    { toFun := fun f i => (fun α => f (α, i), fun _ => 0)
      invFun := fun F k => (F k.2).1 k.1
      left_inv := fun _ => rfl
      right_inv := fun F => funext fun i => Prod.ext rfl (funext fun _ => Subsingleton.elim _ _) }
  have hUs : MatrixLinearNs1134 fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU coreArithmeticDef_782
  have h_step_hyp_25466 := (convex_measure_iff_lem_316 (E := fun k ω => X k ω)).mp hU
  have h_step_hyp_7792 : ∀ k, MatrixLinearNs1134 (X k) := h_step_hyp_25466.1
  have h_eq_hyp_2426 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ fun i => tt P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) := by
    intro P hP
    have hreg := convex_measure_eq_lem_4592 w h_step_hyp_25466.2 (fun k : σ × Fin N => (s k.1 P).toNNReal •
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) fun k =>
        ⟨((core_arithmetic_eq_lem_18084 (A := w.A) ((h_step_hyp_25466.1 k).1.comp
          fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1))).smul _).convex_measure_eq_zero_lem_854,
        (closed_abs_eq_lem_2 _).1.smul _ _ ((convex_measure_eq_lem_6708 ((h_step_hyp_25466.1 k).1.comp
          fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1))).mono fun ω ω' e =>
            congrArg (fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1)) e)⟩
    have core_arithmetic_prop_lem_2620 : ∀ i, (core_arithmetic_prop_lem_1546 Finset.univ fun α => (s α P).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
        (fun ω => (((X (α, i) ω).val : ZMod (P : ℕ)), (X (α, i) ω).val / Ω α))) =
        tt P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) := by
      intro i
      show _ = core_arithmetic_prop_lem_1546 Finset.univ fun α => (s α P).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
        (fun ω => zmodZmodDef_132 (v := fun _ => 1) Ω (P : ℕ) α (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω))
      congr 1
      funext α
      congr 1
      apply convex_measure_eq_lem_5488
      all_goals intro ω ω' e
      all_goals first
        | (have e1 : ((X (α, i) ω).val : ZMod (P : ℕ)) = ((X (α, i) ω').val : ZMod (P : ℕ)) :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ × Fin 1 => t.1) e
           have e2 : (X (α, i) ω).val / Ω α = (X (α, i) ω').val / Ω α :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ × Fin 1 => t.2.1) e
           exact Prod.ext e1 e2)
        | (have e1 : ((X (α, i) ω).val : ZMod (P : ℕ)) = ((X (α, i) ω').val : ZMod (P : ℕ)) :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ => t.1) e
           have e2 : (X (α, i) ω).val / Ω α = (X (α, i) ω').val / Ω α :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ => t.2) e
           exact Prod.ext e1 (Prod.ext e2 (Subsingleton.elim _ _)))
    rw [h_lt_hyp_1986 P hP, hreg]
    congr 1
    exact congrArg (core_arithmetic_prop_lem_1546 Finset.univ) (funext core_arithmetic_prop_lem_2620)
  have h_eq_hyp_3608 : w.IsZmodEqPred2 (fun k : σ × Fin N => J k.1) X = core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i) :=
    convex_measure_eq_lem_4592 w h_step_hyp_25466.2 _ fun k => ⟨(J k.1).mean (X k) (h_step_hyp_7792 k), (J k.1).fix (X k) (h_step_hyp_7792 k)⟩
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
  obtain ⟨y, hy1, hy2, h_eq_hyp_7082⟩ := tendstoCardNcardDef w hI Θ Ps IsAbelianHeightsLtPred32 h_coeff_hyp_82 h_ne_zero_hyp_1232 (R := R) (D := D) (ε' := ε') (ζ := ζ) (δ := δ)
    hR1 hδ hδ1 (fun E hE => h_eq_hyp_8388 (fun α ω => E ω α) hE) (fun E hE => hζ (fun α ω => E ω α) hE) tt
    (fun P => zmod_eq_lem_244 w.A Ω P _) (fun P E hE => convex_measure_eq_of_zmod_lem_148 w.A Ω P _ hE) r hr hr0 γ ϱ
    (fun P hP E E' G hG => (hm P hP E E' G hG).1) (fun P hP E E' G hG => (hm P hP E E' G hG).2) hN1 CombinatoricsGraphNs270 h_step_hyp_18274
    hUs ν hνs h_eq_hyp_2426
  refine ⟨y, hy1, ?_, h_eq_hyp_7082⟩
  rw [h_eq_hyp_3608]
  exact hy2

end ArtinDedekindLSeries.ConvexMeasureNs1356.ConvexMeasureNs716
