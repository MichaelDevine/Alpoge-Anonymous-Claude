module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MatrixDetNe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ExpLe472
public import Proofs.ConvexMeasure.EqvModelMvpolyPolyEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem combinatorics_graph_ne_zero_of_exp_prime_lem (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (hK : Real.exp (g.K * g.η) ≤ sc.T) (hn : (sc.n : ℝ) ≤ sc.T)
    (P : Nat.Primes) (S : WittSubspaceNs8 g) (hi : ℝ) (hS : S.Below hi) (hf : ∀ i, S.f i ≤ sc.n) (s : ℝ)
    (hs : s = 0 ∨ g.β / sc.T ≤ s ∧ s ≤ g.β * sc.T) :
    ∃ lo hi' : ℝ, g.β ≤ lo ∧ lo ≤ hi' ∧ hi' ≤ g.β * sc.T ^ 2 ∧ hi' / lo ≤ P * (1 - 1 / sc.T) ∧
      ∀ m μ, ((sumDef_524 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          sumDef_524 g S hi s P (g.β * sc.T) 1 m μ) ≠ 0 →
        (lo ≤ μ ∧ μ ≤ hi') ∧
        g.β / sc.T ^ 2 ≤ g.β * sc.T * ((sumDef_524 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          sumDef_524 g S hi s P (g.β * sc.T) 1 m μ) ∧
        g.β * sc.T * ((sumDef_524 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          sumDef_524 g S hi s P (g.β * sc.T) 1 m μ) ≤ μ := by
  have hβ := g.val_fld_5168
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_measurable_hyp_14 : 0 < g.β * sc.T := by positivity
  have hs0 : 0 ≤ s := by
    rcases hs with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have hP2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have key : ∀ m μ, ((sumDef_524 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
      sumDef_524 g S hi s P (g.β * sc.T) 1 m μ) ≠ 0 →
      max g.β (3 * hi / (P : ℕ)) < μ ∧ μ ≤ min hi (g.β * sc.T) ∧
        g.β / sc.T ^ 2 ≤ g.β * sc.T * ((sumDef_524 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          sumDef_524 g S hi s P (g.β * sc.T) 1 m μ) ∧
        g.β * sc.T * ((sumDef_524 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          sumDef_524 g S hi s P (g.β * sc.T) 1 m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.absDef_114 i
    · obtain ⟨i, h_step_hyp_53404, h_step_hyp_31552⟩ := hμ
      rw [ArtinGaloisNs2490.core_arithmetic_eq_lem_10122 g S hi s P _ 0 h_step_hyp_53404 h_step_hyp_31552, ArtinGaloisNs2490.core_arithmetic_eq_lem_10122 g S hi s P _ 1 h_step_hyp_53404 h_step_hyp_31552]
        at hd ⊢
      unfold matrix_det_ne_zero_lem_72 at hd ⊢
      by_cases hc : S.φ i ≠ 0 ∧ S.f i ≠ 0 ∧ 3 * hi / ((P : ℕ) : ℝ) ≤ g.β * Real.exp (i * g.η)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hd ⊢
        set st := min (g.β * Real.exp (i * g.η)) (s / S.f i) with hst
        have he : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le))
        have h_eq_hyp_506 : 0 ≤ st := le_min (by positivity) (div_nonneg hs0 (Nat.cast_nonneg _))
        have hmf : m < S.f i := by
          by_contra hm
          have h0 : S.f i - (m + 0) = 0 := by omega
          have h1 : S.f i - (m + 1) = 0 := by omega
          rw [h0, h1] at hd
          simp at hd
        have hcast : ((S.f i - (m + 0) : ℕ) : ℝ) = ((S.f i - (m + 1) : ℕ) : ℝ) + 1 := by
          have : S.f i - (m + 0) = S.f i - (m + 1) + 1 := by omega
          rw [this]; push_cast; ring
        have hd' : g.β * sc.T * (((((S.f i - (m + 0) : ℕ) : ℝ) * st / (g.β * sc.T)).toNNReal : ℝ) -
            ((((S.f i - (m + 1) : ℕ) : ℝ) * st / (g.β * sc.T)).toNNReal : ℝ)) = st := by
          rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), hcast]
          field_simp
          ring
        rw [hd']
        have hμ1 : g.β * Real.exp (i * g.η) < μ := h_step_hyp_31552.1
        have h_le_hyp_15306 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_step_hyp_31552.2
        have h_ne_zero_hyp_276 : st ≠ 0 := by
          intro h0
          apply hd
          rcases mul_eq_zero.1 (hd'.trans h0) with h3 | h3
          · exact absurd h3 h_measurable_hyp_14.ne'
          · exact h3
        have mvpoly_poly_ideal_exists_lem_42 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * sc.T := by
          have e1 := ArtinGaloisNs2490.exp_le_lem_472 g (show i + 1 ≤ g.K by omega)
          rw [Nat.cast_succ] at e1
          have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
          linarith
        refine ⟨max_lt (by linarith) (by linarith [hc.2.2]), le_min (h_le_hyp_15306.trans (hS i h_step_hyp_53404 hc.1 hc.2.1))
          (h_le_hyp_15306.trans mvpoly_poly_ideal_exists_lem_42), ?_, (min_le_left _ _).trans hμ1.le⟩
        rcases hs with h | h
        · exfalso
          apply h_ne_zero_hyp_276
          rw [hst, h, zero_div]
          exact min_eq_right (by positivity)
        · have hf1 : (1 : ℝ) ≤ S.f i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc.2.1
          have h_prime_spectrum_val_lt_hyp : (S.f i : ℝ) ≤ sc.T := (by exact_mod_cast hf i : (S.f i : ℝ) ≤ sc.n).trans hn
          refine le_min ?_ ?_
          · calc g.β / sc.T ^ 2 ≤ g.β := div_le_self hβ.le (by nlinarith)
              _ ≤ _ := he
          · calc g.β / sc.T ^ 2 = g.β / sc.T / sc.T := by ring
              _ ≤ s / sc.T := div_le_div_of_nonneg_right h.1 val_fld_2864.le
              _ ≤ s / S.f i := div_le_div_of_nonneg_left hs0 (by linarith) h_prime_spectrum_val_lt_hyp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hd
        simp at hd
    · push Not at hμ
      simp [ArtinGaloisNs2490.core_arithmetic_eq_zero_lem_182 g S hi s P _ _ hμ] at hd
  by_cases hc : max g.β (3 * hi / (P : ℕ)) ≤ min hi (g.β * sc.T)
  · refine ⟨max g.β (3 * hi / (P : ℕ)), min hi (g.β * sc.T), le_max_left _ _, hc, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le)
    · have hhi : 0 < hi := by
        have := (le_max_left g.β (3 * hi / (P : ℕ))).trans (hc.trans (min_le_left _ _))
        linarith
      have h3 : 0 < 3 * hi / ((P : ℕ) : ℝ) := by positivity
      have hTi : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
      calc min hi (g.β * sc.T) / max g.β (3 * hi / (P : ℕ)) ≤ hi / (3 * hi / (P : ℕ)) :=
            div_le_div₀ hhi.le (min_le_left _ _) h3 (le_max_right _ _)
        _ = ((P : ℕ) : ℝ) / 3 := by field_simp
        _ ≤ ((P : ℕ) : ℝ) * (1 - 1 / sc.T) := by nlinarith
    · intro m μ hd
      obtain ⟨h1, h2, h3, h4⟩ := key m μ hd
      exact ⟨⟨h1.le, h2⟩, h3, h4⟩
  · refine ⟨g.β, g.β, le_rfl, le_rfl, ?_, ?_, ?_⟩
    · exact le_mul_of_one_le_right hβ.le (by nlinarith)
    · rw [div_self hβ.ne']
      have hTi : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
      nlinarith
    · intro m μ hd
      obtain ⟨h1, h2, -, -⟩ := key m μ hd
      exact absurd (h1.le.trans h2) hc

section

attribute [-instance] PlacedTensorLiouville.Heights.instNeZeroNatHPowValPrime_proofs

theorem card_ne_zero_of_galois_lem (hS : IsPrimeCardExistsPred6) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g →
    ∀ (P : Nat.Primes), (P : ℝ) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (2 * Fintype.card σ + 1 : ℝ) ≤ sc.T →
    ∀ (S : σ → WittSubspaceNs8 g) (hi : σ → ℝ), (∀ α, (S α).Below (hi α)) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (val_fld_1148 mvpolyPolyMvpolyDef_40 : σ → ℕ) [∀ α, NeZero (val_fld_1148 α)] [∀ α, NeZero (mvpolyPolyMvpolyDef_40 α)],
      (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ mvpolyPolyMvpolyDef_40 α) → (∀ α, (mvpolyPolyMvpolyDef_40 α : ℝ) * sc.T ^ c ≤ val_fld_1148 α) →
      (∀ α, 4 * (P : ℝ) * mvpolyPolyMvpolyDef_40 α ≤ sc.τ * val_fld_1148 α) → ∑ α, (Real.log (val_fld_1148 α) + Real.log (mvpolyPolyMvpolyDef_40 α)) ≤ sc.T →
    ∀ (U : ∀ α, towerBound → ZMod (val_fld_1148 α)) (IsArtinGaloisLtPred22 : ∀ α, towerBound → ZMod (mvpolyPolyMvpolyDef_40 α)), MatrixLinearNs1134 (fun ω α => (U α ω, IsArtinGaloisLtPred22 α ω)) →
    ∀ (V : Finset σ → σ ⊕ σ → towerBound → ℤ),
      (∀ A α, V A (.inl α) = if α ∈ A then core_arithmetic_iff_lem_206 (fun ω => U α ω - ((P * (IsArtinGaloisLtPred22 α ω).val : ℕ) : ZMod (val_fld_1148 α)))
        else core_arithmetic_iff_lem_206 (U α)) → (∀ A α, V A (.inr α) = core_arithmetic_iff_lem_206 (IsArtinGaloisLtPred22 α)) →
      (∀ A, ∀ P' ∈ sc.ω.S, ∃ E : σ ⊕ σ → towerBound → ZMod ((P' : ℕ) ^ sc.n), MatrixLinearNs1134 (fun ω k => E k ω) ∧
        ∀ k, card_abs_prod_le_lem (fun ω => E k ω ≠ matrixLinearDef_666 _ (V A k) ω) ≤ sc.τ / 4) →
    ∀ x : Finset σ → w.A.M.F,
      (∀ A, w.ArtinGaloisNs2986 sc (fun k : σ ⊕ σ => k.elim
        (fun α => sumDef_524 g (S α) (hi α) (s α) P (g.β * sc.T) 0)
        (fun α => sumDef_524 g (S α) (hi α) (s α) P (g.β * sc.T) 1)) (V A) (x A)) →
      dist ((w.A.pl P).nu_2 ((g.β * sc.T).toNNReal • x ∅))
        ((w.A.pl P).nu_2 ((g.β * sc.T).toNNReal • x Finset.univ)) ≤ Fintype.card σ * (g.β / sc.T) := by
  obtain ⟨c, hc⟩ := hS
  refine ⟨c, ?_⟩
  intro w sc g hR P hP σ _ _ hσ S hi h_nat_deg_hyp_62 hf s hs val_fld_1148 mvpolyPolyMvpolyDef_40 _ _ h_le_hyp_11268 h_mem_hyp_3974 h_step_hyp_35594 diff_on_diff_exists_lem_8 U IsArtinGaloisLtPred22 hUY V hVl hVr hE x hx
  have hβ := g.val_fld_5168
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_lt_hyp_1996 : 0 < g.β * sc.T := by positivity
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.2.2.1
  have hn : (sc.n : ℝ) ≤ sc.T := sc.combinatorics_graph_le_lem_3096
  have hs0 : ∀ β, 0 ≤ s β := by
    intro β
    rcases hs β with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have h_le_hyp_5640 : ∀ β, s β ≤ g.β * sc.T := by
    intro β
    rcases hs β with h | h
    · rw [h]; positivity
    · exact h.2
  have hb : ∀ k : σ ⊕ σ, ConvexMeasureNs1910 sc.n ((fun k : σ ⊕ σ => k.elim
      (fun α => sumDef_524 g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => sumDef_524 g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k) ∧
      g.CoreArithmeticNs2604 ((fun k : σ ⊕ σ => k.elim
      (fun α => sumDef_524 g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => sumDef_524 g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k) ∧
      ∀ m μ, (fun k : σ ⊕ σ => k.elim
      (fun α => sumDef_524 g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => sumDef_524 g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k m μ ≤ 1 := by
    rintro (β | β)
    · exact convex_measure_le_of_prime_lem_16 sc.n g P (S β) (hi β) (hf β) (hs0 β) (h_le_hyp_5640 β) 0
    · exact convex_measure_le_of_prime_lem_16 sc.n g P (S β) (hi β) (hf β) (hs0 β) (h_le_hyp_5640 β) 1
  have matrix_linear_eq_lem_12664 : ∀ k : σ ⊕ σ, NeZero (ArtinGaloisNs2490.IsAbsZmodMemPred val_fld_1148 mvpolyPolyMvpolyDef_40 k) := by
    rintro (β | β) <;> simp only [ArtinGaloisNs2490.IsAbsZmodMemPred, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have h_log_hyp_282 : ∀ k : σ ⊕ σ, Real.log (ArtinGaloisNs2490.IsAbsZmodMemPred val_fld_1148 mvpolyPolyMvpolyDef_40 k) ≤ sc.T := by
    have hnn : ∀ β, 0 ≤ Real.log (val_fld_1148 β) + Real.log (mvpolyPolyMvpolyDef_40 β) := fun β =>
      add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    rintro (β | β)
    · have h1 := Finset.single_le_sum (fun β _ => hnn β) (Finset.mem_univ β)
      simp only [ArtinGaloisNs2490.IsAbsZmodMemPred, Sum.elim_inl]
      linarith [Real.log_natCast_nonneg (mvpolyPolyMvpolyDef_40 β)]
    · have h1 := Finset.single_le_sum (fun β _ => hnn β) (Finset.mem_univ β)
      simp only [ArtinGaloisNs2490.IsAbsZmodMemPred, Sum.elim_inr]
      linarith [Real.log_natCast_nonneg (val_fld_1148 β)]
  have hQb : ∀ k : σ ⊕ σ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (ArtinGaloisNs2490.IsAbsZmodMemPred val_fld_1148 mvpolyPolyMvpolyDef_40 k : ℝ) ∧
      (ArtinGaloisNs2490.IsAbsZmodMemPred val_fld_1148 mvpolyPolyMvpolyDef_40 k : ℝ) ≤ Real.exp sc.T := by
    intro k
    have hpos : (0 : ℝ) < ArtinGaloisNs2490.IsAbsZmodMemPred val_fld_1148 mvpolyPolyMvpolyDef_40 k := by
      have := (matrix_linear_eq_lem_12664 k).out
      exact_mod_cast Nat.pos_of_ne_zero this
    refine ⟨?_, ?_⟩
    · rcases k with β | β
      · have h1 := h_le_hyp_11268 β
        have h2 := h_mem_hyp_3974 β
        have h3 : (mvpolyPolyMvpolyDef_40 β : ℝ) ≤ mvpolyPolyMvpolyDef_40 β * sc.T ^ c :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ val_fld_5822)
        simp only [ArtinGaloisNs2490.IsAbsZmodMemPred, Sum.elim_inl]
        linarith
      · simpa only [ArtinGaloisNs2490.IsAbsZmodMemPred, Sum.elim_inr] using h_le_hyp_11268 β
    · calc (ArtinGaloisNs2490.IsAbsZmodMemPred val_fld_1148 mvpolyPolyMvpolyDef_40 k : ℝ) = Real.exp (Real.log (ArtinGaloisNs2490.IsAbsZmodMemPred val_fld_1148 mvpolyPolyMvpolyDef_40 k)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (h_log_hyp_282 k)
  have hVc : ∀ (A : Finset σ) (k : σ ⊕ σ), V A k = core_arithmetic_iff_lem_206 (ArtinGaloisNs2490.absDef_434 P A U IsArtinGaloisLtPred22 k) := by
    intro A k
    rcases k with β | β
    · rw [hVl]
      by_cases h_le_hyp_6160 : β ∈ A
      · simp only [ArtinGaloisNs2490.absDef_434, h_le_hyp_6160, ↓reduceIte]; rfl
      · simp only [ArtinGaloisNs2490.absDef_434, h_le_hyp_6160, ↓reduceIte]; rfl
    · rw [hVr]; rfl
  have h_step_hyp_9150 : ∀ (A : Finset σ) (α : σ) (k : σ ⊕ σ), k ≠ .inl α → V (insert α A) k = V A k := by
    intro A α k hk
    rcases k with β | β
    · have coeff_ne_zero_of_val_lem : β ≠ α := fun h => hk (by rw [h])
      rw [hVl, hVl]
      simp [Finset.mem_insert, coeff_ne_zero_of_val_lem]
    · rw [hVr, hVr]
  have step : ∀ (A : Finset σ) (α : σ), α ∉ A →
      dist ((w.A.pl P).nu_2 ((g.β * sc.T).toNNReal • x A))
        ((w.A.pl P).nu_2 ((g.β * sc.T).toNNReal • x (insert α A))) ≤ g.β / sc.T := by
    intro A α h_norm_le_hyp_12
    have h_step_hyp_12452 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (U α) (IsArtinGaloisLtPred22 α)) := (convex_measure_iff_lem_316.1 hUY).1 α
    have h_step_hyp_4644 : MatrixLinearNs1134 (U α) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_12452
    obtain ⟨lo, hi', hlo, h_exp_hyp_76, hhi, h_eq_hyp_4880, hdiff⟩ :=
      combinatorics_graph_ne_zero_of_exp_prime_lem sc g hK hn P (S α) (hi α) (h_nat_deg_hyp_62 α) (hf α) (s α) (hs α)
    have hcard : (Fintype.card (Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit)) : ℝ) ≤ sc.T := by
      rw [Fintype.card_congr (ArtinGaloisNs2490.coreArithmeticDef_1228 α), Fintype.card_sum]
      have : ((Fintype.card σ + Fintype.card σ : ℕ) : ℝ) ≤ 2 * Fintype.card σ + 1 := by push_cast; linarith
      linarith
    have h_prod_mem_hyp_4 : ∀ ω ω', (fun j : {β // β ≠ α} => (U j ω, IsArtinGaloisLtPred22 j ω)) = (fun j : {β // β ≠ α} => (U j ω', IsArtinGaloisLtPred22 j ω')) →
        ∀ j : {β // β ≠ α}, U j ω = U j ω' ∧ IsArtinGaloisLtPred22 j ω = IsArtinGaloisLtPred22 j ω' := by
      intro ω ω' h j
      have := congrFun h j
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have h_exp_card_le_hyp_4 : (Fintype.card (ZMod (mvpolyPolyMvpolyDef_40 α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]; exact (hQb (.inr α)).2
    have h_mem_hyp_3464 : (Fintype.card (∀ j : {β // β ≠ α}, ZMod (val_fld_1148 j) × ZMod (mvpolyPolyMvpolyDef_40 j)) : ℝ) ≤ Real.exp sc.T := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_prod, ZMod.card]
      push_cast
      have hpos : ∀ j : {β // β ≠ α}, (0 : ℝ) < (val_fld_1148 j : ℝ) * mvpolyPolyMvpolyDef_40 j := fun j => by
        have h1 : (0 : ℝ) < val_fld_1148 j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        have h2 : (0 : ℝ) < mvpolyPolyMvpolyDef_40 j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        positivity
      have heq : ∏ j : {β // β ≠ α}, ((val_fld_1148 j : ℝ) * mvpolyPolyMvpolyDef_40 j) =
          Real.exp (∑ j : {β // β ≠ α}, (Real.log (val_fld_1148 j) + Real.log (mvpolyPolyMvpolyDef_40 j))) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        have h1 : (val_fld_1148 j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
        have h2 : (mvpolyPolyMvpolyDef_40 j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
        rw [← Real.log_mul h1 h2, Real.exp_log (hpos j)]
      rw [heq]
      refine Real.exp_le_exp.2 (le_trans ?_ diff_on_diff_exists_lem_8)
      refine ((Finset.sum_subtype (Finset.univ.erase α) (p := fun β => β ≠ α) (fun β => by simp)
        (fun β => Real.log (val_fld_1148 β) + Real.log (mvpolyPolyMvpolyDef_40 β))).symm.le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun β _ _ =>
        add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    have h_lt_hyp_20 : MatrixLinearNs1134 (fun ω => (U α ω, (fun j : {β // β ≠ α} => (U j ω, IsArtinGaloisLtPred22 j ω)), IsArtinGaloisLtPred22 α ω)) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hUY ((Equiv.piSplitAt α fun β => ZMod (val_fld_1148 β) × ZMod (mvpolyPolyMvpolyDef_40 β)).trans
        { toFun := fun p => (p.1.1, p.2, p.1.2), invFun := fun q => ((q.1, q.2.2), q.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hUc : ∀ k : σ ⊕ σ, MatrixLinearNs1134 (ArtinGaloisNs2490.absDef_434 P A U IsArtinGaloisLtPred22 k) := by
      rintro (β | β)
      · have hp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (U β) (IsArtinGaloisLtPred22 β)) := (convex_measure_iff_lem_316.1 hUY).1 β
        by_cases h_le_hyp_6160 : β ∈ A
        · simp only [ArtinGaloisNs2490.absDef_434, h_le_hyp_6160, ↓reduceIte]
          obtain ⟨hX, -, hXY⟩ := convex_measure_iff_lem_102.1 hp
          exact (Indep.wittSubspaceDef_454 hX hXY fun y => Equiv.subRight ((P * y.val : ℕ) : ZMod (val_fld_1148 β))).1
        · simp only [ArtinGaloisNs2490.absDef_434, h_le_hyp_6160, ↓reduceIte]
          exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hp
      · exact CombinatoricsGraphNs104.convex_measure_eq_lem_7358 ((convex_measure_iff_lem_316.1 hUY).1 β)
    have hF₀ : ∀ b : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α},
        IsConvexMeasureEqPred184 (ArtinGaloisNs2490.absDef_434 P A U IsArtinGaloisLtPred22 (ArtinGaloisNs2490.coreArithmeticDef_1228 α (some (.inl b)))) (fun ω j => (U j ω, IsArtinGaloisLtPred22 j ω) : towerBound → ∀ j : {β // β ≠ α}, _) := by
      rintro ⟨k, h1, h2⟩ ω ω' h
      rcases k with β | β
      · have coeff_ne_zero_of_val_lem : β ≠ α := fun e => h1 (by rw [e])
        obtain ⟨e1, e2⟩ := h_prod_mem_hyp_4 ω ω' h ⟨β, coeff_ne_zero_of_val_lem⟩
        show ArtinGaloisNs2490.absDef_434 P A U IsArtinGaloisLtPred22 (.inl β) ω = ArtinGaloisNs2490.absDef_434 P A U IsArtinGaloisLtPred22 (.inl β) ω'
        by_cases h_le_hyp_6160 : β ∈ A
        · simp only [ArtinGaloisNs2490.absDef_434, h_le_hyp_6160, ↓reduceIte]; rw [e1, e2]
        · simp only [ArtinGaloisNs2490.absDef_434, h_le_hyp_6160, ↓reduceIte]; exact e1
      · have coeff_ne_zero_of_val_lem : β ≠ α := fun e => h2 (by rw [e])
        exact (h_prod_mem_hyp_4 ω ω' h ⟨β, coeff_ne_zero_of_val_lem⟩).2
    have h_mem_hyp_680 : ∀ P' ∈ sc.ω.S, ∃ E : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit → towerBound → ZMod ((P' : ℕ) ^ sc.n),
        MatrixLinearNs1134 (fun ω β => E β ω) ∧
        ∀ β, card_abs_prod_le_lem (fun ω => E β ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (ArtinGaloisNs2490.absDef_434 P A U IsArtinGaloisLtPred22 (ArtinGaloisNs2490.coreArithmeticDef_1228 α (some β)))) ω) ≤ sc.τ / 4 := by
      intro P' hP'
      obtain ⟨E, h_step_hyp_57612, h_eq_hyp_6414⟩ := hE A P' hP'
      refine ⟨fun β => E (ArtinGaloisNs2490.coreArithmeticDef_1228 α (some β)), MatrixLinearNs1134.tensor_liouville_eq_of_matrix_lem h_step_hyp_57612 ?_, fun β => ?_⟩
      · intro β β' h
        exact Option.some_injective _ ((ArtinGaloisNs2490.coreArithmeticDef_1228 α).injective h)
      · rw [← hVc]; exact h_eq_hyp_6414 _
    have hx0 := ArtinGaloisNs2490.artin_galois_eq_lem_8314 w sc (ArtinGaloisNs2490.coreArithmeticDef_1228 α) (fun k => (hb k).1) (hx A)
    have hx1 := ArtinGaloisNs2490.artin_galois_eq_lem_8314 w sc (ArtinGaloisNs2490.coreArithmeticDef_1228 α) (fun k => (hb k).1) (hx (insert α A))
    have hV0 : V A (.inl α) = core_arithmetic_iff_lem_206 (U α) := by rw [hVl]; simp only [h_norm_le_hyp_12, ↓reduceIte]
    have hV1 : V (insert α A) (.inl α) =
        core_arithmetic_iff_lem_206 (fun ω => U α ω - ((P * (IsArtinGaloisLtPred22 α ω).val : ℕ) : ZMod (val_fld_1148 α))) := by
      rw [hVl]; simp only [Finset.mem_insert_self, ↓reduceIte]
    have h_step_hyp_7166 : Loc (V A (.inl α)) := by
      rw [hV0]; exact Loc.comp h_step_hyp_4644.1 (fun z : ZMod (val_fld_1148 α) => ((z.val : ℕ) : ℤ))
    have h_step_hyp_16726 : Loc (V (insert α A) (.inl α)) := by
      rw [hV1]
      exact Loc.comp h_step_hyp_12452.1
        (fun z : ZMod (val_fld_1148 α) × ZMod (mvpolyPolyMvpolyDef_40 α) => (((z.1 - ((P * z.2.val : ℕ) : ZMod (val_fld_1148 α))).val : ℕ) : ℤ))
    have hp0 : card_abs_prod_le_lem (fun ω => V A (.inl α) ω ≠ core_arithmetic_iff_lem_206 (U α) ω + (0 : ℤ) * core_arithmetic_iff_lem_206 (IsArtinGaloisLtPred22 α) ω) ≤ sc.τ / 4 := by
      have : card_abs_prod_le_lem (fun ω => V A (.inl α) ω ≠ core_arithmetic_iff_lem_206 (U α) ω + (0 : ℤ) * core_arithmetic_iff_lem_206 (IsArtinGaloisLtPred22 α) ω) = 0 := by
        simp [hV0, card_abs_prod_le_lem]
      rw [this]; linarith [sc.core_arithmetic_lt_lem_244]
    have hp1 : card_abs_prod_le_lem (fun ω => V (insert α A) (.inl α) ω ≠ core_arithmetic_iff_lem_206 (U α) ω + (-((P : ℕ) : ℤ)) * core_arithmetic_iff_lem_206 (IsArtinGaloisLtPred22 α) ω) ≤
        sc.τ / 4 := by
      rw [hV1]; exact ArtinGaloisNs2490.artin_galois_ne_of_card_lem h_step_hyp_12452 P (h_step_hyp_35594 α)
    have absDef_164 : (0 : ℤ) ≡ -((P : ℕ) : ℤ) [ZMOD ((P : ℕ) : ℤ)] :=
      (Int.modEq_iff_dvd.2 (by simp))
    have hu0 : Real.log (1 + ((|(0 : ℤ)| : ℤ) : ℝ)) ≤ sc.T := by simp; linarith
    have hu1 : Real.log (1 + ((|(-((P : ℕ) : ℤ))| : ℤ) : ℝ)) ≤ sc.T := by
      have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (((|(-((P : ℕ) : ℤ))| : ℤ) : ℝ)) = ((P : ℕ) : ℝ) := by
        rw [abs_neg, Nat.abs_cast]; push_cast; rfl
      rw [this]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ((P : ℕ) : ℝ) by linarith)
      linarith
    have h_ne_hyp_192 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) => V A (ArtinGaloisNs2490.coreArithmeticDef_1228 α o)) =
        fun o => o.elim (V A (.inl α)) fun β => core_arithmetic_iff_lem_206 (ArtinGaloisNs2490.absDef_434 P A U IsArtinGaloisLtPred22 (ArtinGaloisNs2490.coreArithmeticDef_1228 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · exact hVc A _
    have h_ne_hyp_288 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) => V (insert α A) (ArtinGaloisNs2490.coreArithmeticDef_1228 α o)) =
        fun o => o.elim (V (insert α A) (.inl α)) fun β => core_arithmetic_iff_lem_206 (ArtinGaloisNs2490.absDef_434 P A U IsArtinGaloisLtPred22 (ArtinGaloisNs2490.coreArithmeticDef_1228 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · rw [Option.elim_some, h_step_hyp_9150 A α _ ?_, hVc]
        rcases β with ⟨k, h1, h2⟩ | u
        · exact h1
        · simp [ArtinGaloisNs2490.coreArithmeticDef_1228]
    rw [h_ne_hyp_192] at hx0
    rw [h_ne_hyp_288] at hx1
    have : ∀ β : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit, NeZero (ArtinGaloisNs2490.IsAbsZmodMemPred val_fld_1148 mvpolyPolyMvpolyDef_40 (ArtinGaloisNs2490.coreArithmeticDef_1228 α (some β))) :=
      fun β => matrix_linear_eq_lem_12664 _
    exact hc w sc g hR P hP {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} Unit () hcard
      (fun o => (fun k : σ ⊕ σ => k.elim
        (fun α => sumDef_524 g (S α) (hi α) (s α) P (g.β * sc.T) 0)
        (fun α => sumDef_524 g (S α) (hi α) (s α) P (g.β * sc.T) 1)) (ArtinGaloisNs2490.coreArithmeticDef_1228 α o))
      (fun o => (hb _).1) (fun o => (hb _).2.1) (fun o => (hb _).2.2) (g.β * sc.T) lo hi'
      (le_mul_of_one_le_right hβ.le val_fld_5822) (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le) hlo h_exp_hyp_76 hhi h_eq_hyp_4880
      (fun m μ => ArtinGaloisNs2490.core_arithmetic_le_lem_1972 g (S α) (hi α) (s α) P (hs0 α) h_lt_hyp_1996 m μ) hdiff
      (val_fld_1148 α) (∀ j : {β // β ≠ α}, ZMod (val_fld_1148 j) × ZMod (mvpolyPolyMvpolyDef_40 j)) (ZMod (mvpolyPolyMvpolyDef_40 α)) (U α)
      (fun ω j => (U j ω, IsArtinGaloisLtPred22 j ω)) (IsArtinGaloisLtPred22 α) h_mem_hyp_3464 h_exp_card_le_hyp_4 h_lt_hyp_20
      (fun β => ArtinGaloisNs2490.IsAbsZmodMemPred val_fld_1148 mvpolyPolyMvpolyDef_40 (ArtinGaloisNs2490.coreArithmeticDef_1228 α (some β))) (fun β => ArtinGaloisNs2490.absDef_434 P A U IsArtinGaloisLtPred22 (ArtinGaloisNs2490.coreArithmeticDef_1228 α (some β)))
      (fun β => hUc _) hF₀ (fun _ => CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
      (fun β => hQb _) h_mem_hyp_680 (h_mem_hyp_3974 α) (hQb (.inl α)).2 0 (-((P : ℕ) : ℤ)) absDef_164 hu0 hu1
      (V A (.inl α)) (V (insert α A) (.inl α)) h_step_hyp_7166 h_step_hyp_16726 hp0 hp1 (x A) (x (insert α A)) hx0 hx1
  have chain : ∀ B : Finset σ, dist ((w.A.pl P).nu_2 ((g.β * sc.T).toNNReal • x ∅))
      ((w.A.pl P).nu_2 ((g.β * sc.T).toNNReal • x B)) ≤ B.card * (g.β / sc.T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert α A hα ih =>
      calc _ ≤ dist ((w.A.pl P).nu_2 ((g.β * sc.T).toNNReal • x ∅)) ((w.A.pl P).nu_2 ((g.β * sc.T).toNNReal • x A)) +
            dist ((w.A.pl P).nu_2 ((g.β * sc.T).toNNReal • x A))
              ((w.A.pl P).nu_2 ((g.β * sc.T).toNNReal • x (insert α A))) := dist_triangle _ _ _
        _ ≤ A.card * (g.β / sc.T) + g.β / sc.T := add_le_add ih (step A α hα)
        _ = (insert α A).card * (g.β / sc.T) := by
          rw [Finset.card_insert_of_notMem hα]; push_cast; ring
  simpa using chain Finset.univ

end

end AnalyticZeroFree
