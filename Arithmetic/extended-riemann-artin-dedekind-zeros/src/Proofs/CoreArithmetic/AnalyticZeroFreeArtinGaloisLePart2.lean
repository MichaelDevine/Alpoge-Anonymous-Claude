module

public import Proofs.CoreArithmetic.AnalyticZeroFreeArtinGaloisNs2076
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAttributeCombinatoricsGraphNe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.ConvexMeasure.AnalyticZeroFreeFlatConvexMeasureEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic3990
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

theorem artin_galois_le_of_galois_lem_8 (hS : IsPrimeCardExistsPred6) : ∃ cS : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → WittSubspaceNs8 g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (S α).convex_measure_eq_lem_2594) (P : Nat.Primes) (s : σ → ℝ)
    (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS),
    (∀ α, (S α).Below (hi α)) → (∀ α i, (S α).f i ≤ sc.n) → (P : ℝ) ≤ sc.T → (Fintype.card σ : ℝ) ≤ sc.T →
    (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (U : ∀ α, towerBound → ZMod (ST.val_fld_1148 α)) (IsArtinGaloisLtPred22 : ∀ α, towerBound → ZMod (ST.D α * ST.h ^ 2)),
      MatrixLinearNs1134 (fun ω α => (U α ω, IsArtinGaloisLtPred22 α ω)) →
      dist ((w.A.pl P).nu_2 (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) U ⊞₂
          w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) IsArtinGaloisLtPred22))
        ((w.A.pl P).nu_2 (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal)
            (fun α ω => U α ω - ((P * (IsArtinGaloisLtPred22 α ω).val : ℕ) : ZMod (ST.val_fld_1148 α))) ⊞₂
          w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) IsArtinGaloisLtPred22)) ≤
        Fintype.card σ * g.β / sc.T ^ 3 := by
  obtain ⟨c, hc⟩ := card_ne_zero_of_galois_lem hS
  refine ⟨c, ?_⟩
  intro w sc g σ _ _ S hi q _ J P s ST h_step_hyp_30200 hf h_step_hyp_50318 hcard hs U IsArtinGaloisLtPred22 hU
  obtain ⟨h_step_hyp_25444, hn', h_step_hyp_56588, hY', hT'⟩ := ST.val_fld_5470
  have h_card_lt_hyp : ConvexMeasureNs326 c ST.sc' g := ST.prop_fld_1942
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ 3 := by
    have h3 : 0 ≤ sc.T * (sc.T - 1) * (sc.T + 1) :=
      mul_nonneg (mul_nonneg val_fld_2864.le (by linarith)) (by linarith)
    nlinarith [h3]
  have h_step_hyp_49958 : (1 : ℝ) ≤ ST.sc'.T := by rw [hT']; linarith
  have hβ : 0 < g.β := by
    obtain ⟨-, -, h_step_hyp_55652, -⟩ := h_card_lt_hyp.2
    exact lt_of_lt_of_le (pow_pos (by linarith) _) h_step_hyp_55652
  have h_ne_zero_hyp_1368 : 0 < g.β * ST.sc'.T := mul_pos hβ (by linarith)
  have h_eq_hyp_1636 : (P : ℝ) ≤ ST.sc'.T := by rw [hT']; exact h_step_hyp_50318.trans h_step_hyp_26376
  have h_step_hyp_42050 : (2 * Fintype.card σ + 1 : ℝ) ≤ ST.sc'.T := by
    rw [hT']
    have h_step_hyp_35912 : (10000 : ℝ) ≤ sc.T * sc.T := by nlinarith
    have : sc.T * 10000 ≤ sc.T ^ 3 := by
      rw [show sc.T ^ 3 = sc.T * (sc.T * sc.T) by ring]
      exact mul_le_mul_of_nonneg_left h_step_hyp_35912 val_fld_2864.le
    linarith
  have hf' : ∀ α i, (S α).f i ≤ ST.sc'.n := by rw [hn']; exact hf
  have hs' : ∀ α, s α = 0 ∨ g.β / ST.sc'.T ≤ s α ∧ s α ≤ g.β * ST.sc'.T := by
    intro α
    rcases hs α with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      rw [hT']
      exact ⟨le_trans (div_le_div_of_nonneg_left hβ.le val_fld_2864 h_step_hyp_26376) h1,
        h2.trans (mul_le_mul_of_nonneg_left h_step_hyp_26376 hβ.le)⟩
  obtain ⟨submoduleDef_112, h_mem_hyp_3324⟩ : ∃ submoduleDef_112 : Finset σ → ∀ α, towerBound → ZMod (ST.val_fld_1148 α), submoduleDef_112 = fun A α =>
      if α ∈ A then (fun ω => U α ω - ((P * (IsArtinGaloisLtPred22 α ω).val : ℕ) : ZMod (ST.val_fld_1148 α))) else U α := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset σ → σ ⊕ σ → towerBound → ℤ,
      V = fun A k => k.elim (fun α => core_arithmetic_iff_lem_206 (submoduleDef_112 A α)) (fun α => core_arithmetic_iff_lem_206 (IsArtinGaloisLtPred22 α)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Finset σ → w.A.M.F, x = fun A => core_arithmetic_prop_lem_1546 Finset.univ fun k : σ ⊕ σ => k.elim
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.CoreArithmeticNs896 α).Y (submoduleDef_112 A α))
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α)) := ⟨_, rfl⟩
  have h_step_hyp_20638 : ∀ A : Finset σ, MatrixLinearNs1134 (fun ω α => (submoduleDef_112 A α ω, IsArtinGaloisLtPred22 α ω)) := by
    intro A
    let e : (∀ α, ZMod (ST.val_fld_1148 α) × ZMod (ST.D α * ST.h ^ 2)) ≃
        (∀ α, ZMod (ST.val_fld_1148 α) × ZMod (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t α => (if α ∈ A then (t α).1 - ((P * (t α).2.val : ℕ) : ZMod (ST.val_fld_1148 α)) else (t α).1,
          (t α).2)
        invFun := fun t α => (if α ∈ A then (t α).1 + ((P * (t α).2.val : ℕ) : ZMod (ST.val_fld_1148 α)) else (t α).1,
          (t α).2)
        left_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h]
        right_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h] }
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU e
    convert h using 2 with ω
    funext α
    by_cases hα : α ∈ A <;> simp [h_mem_hyp_3324, e, hα]
  have h_step_hyp_18170 : ∀ A α, MatrixLinearNs1134 (submoduleDef_112 A α) ∧ MatrixLinearNs1134 (IsArtinGaloisLtPred22 α) ∧ Indep (submoduleDef_112 A α) (IsArtinGaloisLtPred22 α) := fun A α =>
    convex_measure_iff_lem_102.1 ((convex_measure_iff_lem_316.1 (h_step_hyp_20638 A)).1 α)
  have matrix_linear_mem_lem_1702 : ∀ A, w.ArtinGaloisNs2986 ST.sc' (fun k : σ ⊕ σ => k.elim
      (fun α => sumDef_524 g (S α) (hi α) (s α) P (g.β * ST.sc'.T) 0)
      (fun α => sumDef_524 g (S α) (hi α) (s α) P (g.β * ST.sc'.T) 1)) (V A) (x A) := by
    intro A
    rw [hV, hx]
    exact ST.prop_fld_2346 (submoduleDef_112 A) IsArtinGaloisLtPred22 (fun α => (h_step_hyp_18170 A α).1) (fun α => (h_step_hyp_18170 A α).2.1)
  have h_eq_hyp_4374 : ∀ A : Finset σ, ∀ P' ∈ ST.sc'.ω.S, ∃ E : σ ⊕ σ → towerBound → ZMod ((P' : ℕ) ^ ST.sc'.n),
      MatrixLinearNs1134 (fun ω k => E k ω) ∧ ∀ k, card_abs_prod_le_lem (fun ω => E k ω ≠ matrixLinearDef_666 _ (V A k) ω) ≤ ST.sc'.τ / 4 := by
    intro A P' hP'
    let core_arithmetic_eq_lem_20068 : σ ⊕ σ → ℕ := fun k => k.elim ST.val_fld_1148 (fun α => ST.D α * ST.h ^ 2)
    haveI h_step_hyp_58130 : ∀ k, NeZero (core_arithmetic_eq_lem_20068 k) := fun k => by
      cases k with
      | inl α => exact ST.prop_fld_1192 α
      | inr α => exact ST.prop_fld_1924 α
    let X : (k : σ ⊕ σ) → towerBound → ZMod (core_arithmetic_eq_lem_20068 k) := fun k => match k with
      | .inl α => submoduleDef_112 A α
      | .inr α => IsArtinGaloisLtPred22 α
    let e : (∀ α, ZMod (ST.val_fld_1148 α) × ZMod (ST.D α * ST.h ^ 2)) ≃ (∀ k, ZMod (core_arithmetic_eq_lem_20068 k)) :=
      { toFun := fun t k => match k with
          | .inl α => (t α).1
          | .inr α => (t α).2
        invFun := fun u α => (u (.inl α), u (.inr α))
        left_inv := fun t => rfl
        right_inv := fun u => by
          funext k
          cases k <;> rfl }
    have hX : MatrixLinearNs1134 fun ω k => X k ω := by
      have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (h_step_hyp_20638 A) e
      convert h using 2 with ω
      funext k
      cases k <;> rfl
    have h_step_hyp_49020 : (P' : ℝ) ≤ ST.sc'.Y := (ST.sc'.computable_exists_lem_38 P' hP').2
    have hP0 : (0 : ℝ) ≤ (P' : ℝ) := Nat.cast_nonneg _
    have h_witt_hyp_30 : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ ST.sc'.Y ^ ST.sc'.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 h_step_hyp_49020 _
    have hτ1 : ST.sc'.τ ≤ 1 := by
      refine ST.τ''.2.2.2.trans ?_
      exact inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
    have h_le_hyp_8702 : 0 < ST.sc'.τ := ST.sc'.core_arithmetic_lt_lem_244
    have h_eq_hyp_6070 : ∀ k, 4 * ST.sc'.Y ^ ST.sc'.n ≤ ST.sc'.τ * (core_arithmetic_eq_lem_20068 k : ℝ) ∧ ST.sc'.Y ^ ST.sc'.n ≤ (core_arithmetic_eq_lem_20068 k : ℝ) := by
      intro k
      have h_mem_hyp_2608 : 0 ≤ ST.sc'.Y ^ ST.sc'.n := pow_nonneg (hP0.trans h_step_hyp_49020) _
      cases k with
      | inl α =>
        have h1 := ST.prop_fld_2018 α
        have h2 := ST.prop_fld_680 α
        have h3 : ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (ST.val_fld_1148 α : ℝ) :=
          le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h_step_hyp_49958)) h2
        have h4 : ST.sc'.τ * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ST.sc'.τ * (ST.val_fld_1148 α : ℝ) :=
          mul_le_mul_of_nonneg_left h3 h_le_hyp_8702.le
        have h5 : ST.sc'.τ * (ST.val_fld_1148 α : ℝ) ≤ (ST.val_fld_1148 α : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (ST.val_fld_1148 α)]
        exact ⟨h1.trans h4, by simp only [core_arithmetic_eq_lem_20068, Sum.elim_inl]; linarith⟩
      | inr α =>
        have h1 := ST.prop_fld_2018 α
        have h5 : ST.sc'.τ * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (ST.D α * ST.h ^ 2)]
        exact ⟨h1, by simp only [core_arithmetic_eq_lem_20068, Sum.elim_inr]; linarith⟩
    have hm : ∀ k, (P' : ℕ) ^ ST.sc'.n ≤ core_arithmetic_eq_lem_20068 k := fun k => by
      have := h_witt_hyp_30.trans (h_eq_hyp_6070 k).2
      exact_mod_cast this
    haveI : NeZero ((P' : ℕ) ^ ST.sc'.n) := ⟨pow_ne_zero _ P'.2.ne_zero⟩
    obtain ⟨E, hE, h_sum_hyp_8⟩ := zmod_ne_of_prime_lem_2 hX hm
    refine ⟨E, hE, fun k => ?_⟩
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < (core_arithmetic_eq_lem_20068 k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (h_step_hyp_58130 k).out
    have hb : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) / (core_arithmetic_eq_lem_20068 k : ℝ) ≤ ST.sc'.τ / 4 := by
      rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
      linarith [(h_eq_hyp_6070 k).1]
    refine le_trans (le_of_eq ?_) ((h_sum_hyp_8 k).trans hb)
    rw [hV]
    cases k <;> rfl
  have key := hc w ST.sc' g h_card_lt_hyp P h_eq_hyp_1636 σ h_step_hyp_42050 S hi h_step_hyp_30200 hf' s hs' ST.val_fld_1148 (fun α => ST.D α * ST.h ^ 2)
    ST.prop_fld_1830 ST.prop_fld_680 ST.prop_fld_392 ST.sum_fld_2 U IsArtinGaloisLtPred22 hU V
    (fun A α => by
      rw [hV, h_mem_hyp_3324]
      simp only [Sum.elim_inl]
      split_ifs <;> rfl)
    (fun A α => by rw [hV]; rfl) h_eq_hyp_4374 x matrix_linear_mem_lem_1702
  have hsplit : ∀ A, (g.β * ST.sc'.T).toNNReal • x A =
      w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) (submoduleDef_112 A) ⊞₂ w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) IsArtinGaloisLtPred22 := by
    intro A
    have hI := core_arithmetic_eq_lem_24282 (Z := submoduleDef_112 A) (Z' := IsArtinGaloisLtPred22) (convex_measure_iff_lem_316.1 (h_step_hyp_20638 A)).2 fun α => (h_step_hyp_18170 A α).2.2
    obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210) hI
      (x := fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.CoreArithmeticNs896 α).Y (submoduleDef_112 A α))
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α))) fun k => by
      cases k with
      | inl α =>
        have hu := (h_step_hyp_18170 A α).1
        refine ⟨convex_measure_eq_lem_3976 ?_, (closed_abs_eq_lem_2 (X := w.A.M.F) (submoduleDef_112 A α)).1.smul _ _ ((ST.CoreArithmeticNs896 α).fix _ hu)⟩
        simp only [Sum.elim_inl]
        rw [FilteredRingGrading.integral_le_lem_12, (ST.CoreArithmeticNs896 α).mean _ hu, mul_zero]
      | inr α =>
        have hu := (h_step_hyp_18170 A α).2.1
        refine ⟨convex_measure_eq_lem_3976 ?_, (closed_abs_eq_lem_2 (X := w.A.M.F) (IsArtinGaloisLtPred22 α)).1.smul _ _ ((ST.CoreArithmeticNs684 α).fix _ hu)⟩
        simp only [Sum.elim_inr]
        rw [FilteredRingGrading.integral_le_lem_12, (ST.CoreArithmeticNs684 α).mean _ hu, mul_zero]
    have h_step_hyp_40776 : ∀ α, (g.β * ST.sc'.T).toNNReal * (s α / (g.β * ST.sc'.T)).toNNReal = (s α).toNNReal := by
      intro α
      rw [← Real.toNNReal_mul h_ne_zero_hyp_1368.le, mul_div_cancel₀ _ h_ne_zero_hyp_1368.ne']
    rw [hx]
    simp only []
    rw [convex_measure_eq_lem_4132 hK hmem, convex_measure_eq_lem_5054, convex_measure_eq_lem_336, convex_measure_eq_lem_336]
    simp only [CombinatoricsGraphNs232.IsZmodZmodEqPred12, Sum.elim_inl, Sum.elim_inr, smul_smul, h_step_hyp_40776]
  have e0 : submoduleDef_112 ∅ = U := by
    funext α
    simp [h_mem_hyp_3324]
  have e1 : submoduleDef_112 Finset.univ = fun α ω => U α ω - ((P * (IsArtinGaloisLtPred22 α ω).val : ℕ) : ZMod (ST.val_fld_1148 α)) := by
    funext α
    simp [h_mem_hyp_3324]
  rw [hsplit, hsplit, e0, e1] at key
  refine key.trans (le_of_eq ?_)
  rw [hT']
  ring

end AnalyticZeroFree
