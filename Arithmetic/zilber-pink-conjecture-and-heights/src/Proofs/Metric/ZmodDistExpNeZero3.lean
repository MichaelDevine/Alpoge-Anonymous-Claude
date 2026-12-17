module

public import Proofs.Integration.IntegralZmodPrime3
public import Proofs.Measure.MeasureExpNnreal6
public import Proofs.Finset.LogFinsetCardNonempty2
public import Proofs.ZMod.ZmodExpNnrealLe2
public import Proofs.Measure.MeasurableMeasureIntegrable151

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem ne_zero_of_exp_lem_3 (sc : AuxStruct286) (g : aux_sym_6503) (hK : Real.exp (g.K * g.η) ≤ sc.T) (hn : (sc.n : ℝ) ≤ sc.T)
    (P : Nat.Primes) (S : AuxNs38 g) (hi : ℝ) (hS : S.AuxNs1162 hi) (hf : ∀ i, S.f i ≤ sc.n) (s : ℝ)
    (hs : s = 0 ∨ g.β / sc.T ≤ s ∧ s ≤ g.β * sc.T) :
    ∃ lo hi' : ℝ, g.β ≤ lo ∧ lo ≤ hi' ∧ hi' ≤ g.β * sc.T ^ 2 ∧ hi' / lo ≤ P * (1 - 1 / sc.T) ∧
      ∀ m μ, ((nnrealFinsetIndicatorDef_10 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          nnrealFinsetIndicatorDef_10 g S hi s P (g.β * sc.T) 1 m μ) ≠ 0 →
        (lo ≤ μ ∧ μ ≤ hi') ∧
        g.β / sc.T ^ 2 ≤ g.β * sc.T * ((nnrealFinsetIndicatorDef_10 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          nnrealFinsetIndicatorDef_10 g S hi s P (g.β * sc.T) 1 m μ) ∧
        g.β * sc.T * ((nnrealFinsetIndicatorDef_10 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          nnrealFinsetIndicatorDef_10 g S hi s P (g.β * sc.T) 1 m μ) ≤ μ := by
  have hβ := g.fld_2271
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_5902 : 0 < g.β * sc.T := by positivity
  have hs0 : 0 ≤ s := by
    rcases hs with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have hP2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have key : ∀ m μ, ((nnrealFinsetIndicatorDef_10 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
      nnrealFinsetIndicatorDef_10 g S hi s P (g.β * sc.T) 1 m μ) ≠ 0 →
      max g.β (3 * hi / (P : ℕ)) < μ ∧ μ ≤ min hi (g.β * sc.T) ∧
        g.β / sc.T ^ 2 ≤ g.β * sc.T * ((nnrealFinsetIndicatorDef_10 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          nnrealFinsetIndicatorDef_10 g S hi s P (g.β * sc.T) 1 m μ) ∧
        g.β * sc.T * ((nnrealFinsetIndicatorDef_10 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          nnrealFinsetIndicatorDef_10 g S hi s P (g.β * sc.T) 1 m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
    · obtain ⟨i, h_step_47289, h_step_27829⟩ := hμ
      rw [aux_sym_8696.aux_lem_13088 g S hi s P _ 0 h_step_47289 h_step_27829, aux_sym_8696.aux_lem_13088 g S hi s P _ 1 h_step_47289 h_step_27829]
        at hd ⊢
      unfold aux_decl_854 at hd ⊢
      by_cases hc : S.φ i ≠ 0 ∧ S.f i ≠ 0 ∧ 3 * hi / ((P : ℕ) : ℝ) ≤ g.β * Real.exp (i * g.η)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hd ⊢
        set st := min (g.β * Real.exp (i * g.η)) (s / S.f i) with hst
        have he : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le))
        have h_step_3109 : 0 ≤ st := le_min (by positivity) (div_nonneg hs0 (Nat.cast_nonneg _))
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
        have hμ1 : g.β * Real.exp (i * g.η) < μ := h_step_27829.1
        have h_step_55639 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_step_27829.2
        have h_step_8467 : st ≠ 0 := by
          intro h0
          apply hd
          rcases mul_eq_zero.1 (hd'.trans h0) with h3 | h3
          · exact absurd h3 h_step_5902.ne'
          · exact h3
        have aux_sym_10764 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * sc.T := by
          have e1 := aux_sym_8696.exp_le_lem_246 g (show i + 1 ≤ g.K by omega)
          rw [Nat.cast_succ] at e1
          have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
          linarith
        refine ⟨max_lt (by linarith) (by linarith [hc.2.2]), le_min (h_step_55639.trans (hS i h_step_47289 hc.1 hc.2.1))
          (h_step_55639.trans aux_sym_10764), ?_, (min_le_left _ _).trans hμ1.le⟩
        rcases hs with h | h
        · exfalso
          apply h_step_8467
          rw [hst, h, zero_div]
          exact min_eq_right (by positivity)
        · have hf1 : (1 : ℝ) ≤ S.f i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc.2.1
          have h_step_48527 : (S.f i : ℝ) ≤ sc.T := (by exact_mod_cast hf i : (S.f i : ℝ) ≤ sc.n).trans hn
          refine le_min ?_ ?_
          · calc g.β / sc.T ^ 2 ≤ g.β := div_le_self hβ.le (by nlinarith)
              _ ≤ _ := he
          · calc g.β / sc.T ^ 2 = g.β / sc.T / sc.T := by ring
              _ ≤ s / sc.T := div_le_div_of_nonneg_right h.1 aux_sym_4786.le
              _ ≤ s / S.f i := div_le_div_of_nonneg_left hs0 (by linarith) h_step_48527
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hd
        simp at hd
    · push Not at hμ
      simp [aux_sym_8696.aux_eq_zero_lem_332 g S hi s P _ _ hμ] at hd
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

attribute [-instance] aux_sym_4249.AuxNs1028.instNeZeroNatHPowValPrime_proofs

theorem zmod_dist_lem_2 (hS : distLogDef_4) : ∃ c : ℕ, ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g →
    ∀ (P : Nat.Primes), (P : ℝ) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (2 * Fintype.card σ + 1 : ℝ) ≤ sc.T →
    ∀ (S : σ → AuxNs38 g) (hi : σ → ℝ), (∀ α, (S α).AuxNs1162 (hi α)) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (aux_sym_2186 aux_sym_1177 : σ → ℕ) [∀ α, NeZero (aux_sym_2186 α)] [∀ α, NeZero (aux_sym_1177 α)],
      (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ aux_sym_1177 α) → (∀ α, (aux_sym_1177 α : ℝ) * sc.T ^ c ≤ aux_sym_2186 α) →
      (∀ α, 4 * (P : ℝ) * aux_sym_1177 α ≤ sc.τ * aux_sym_2186 α) → ∑ α, (Real.log (aux_sym_2186 α) + Real.log (aux_sym_1177 α)) ≤ sc.T →
    ∀ (U : ∀ α, aux_sym_1797 → ZMod (aux_sym_2186 α)) (aux_sym_3093 : ∀ α, aux_sym_1797 → ZMod (aux_sym_1177 α)), AuxNs2909 (fun ω α => (U α ω, aux_sym_3093 α ω)) →
    ∀ (V : Finset σ → σ ⊕ σ → aux_sym_1797 → ℤ),
      (∀ A α, V A (.inl α) = if α ∈ A then aux_sym_1850 (fun ω => U α ω - ((P * (aux_sym_3093 α ω).val : ℕ) : ZMod (aux_sym_2186 α)))
        else aux_sym_1850 (U α)) → (∀ A α, V A (.inr α) = aux_sym_1850 (aux_sym_3093 α)) →
      (∀ A, ∀ P' ∈ sc.ω.S, ∃ E : σ ⊕ σ → aux_sym_1797 → ZMod ((P' : ℕ) ^ sc.n), AuxNs2909 (fun ω k => E k ω) ∧
        ∀ k, aux_sym_297 (fun ω => E k ω ≠ aux_sym_4713 _ (V A k) ω) ≤ sc.τ / 4) →
    ∀ x : Finset σ → w.A.M.F,
      (∀ A, w.AuxNs6522 sc (fun k : σ ⊕ σ => k.elim
        (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (g.β * sc.T) 0)
        (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (g.β * sc.T) 1)) (V A) (x A)) →
      dist ((w.A.pl P).aux_sym_344 ((g.β * sc.T).toNNReal • x ∅))
        ((w.A.pl P).aux_sym_344 ((g.β * sc.T).toNNReal • x Finset.univ)) ≤ Fintype.card σ * (g.β / sc.T) := by
  obtain ⟨c, hc⟩ := hS
  refine ⟨c, ?_⟩
  intro w sc g hR P hP σ _ _ hσ S hi h_step_43592 hf s hs aux_sym_2186 aux_sym_1177 _ _ h_step_40341 h_step_51167 h_step_31389 aux_sym_5417 U aux_sym_3093 hUY V hVl hVr hE x hx
  have hβ := g.fld_2271
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_48037 : 0 < g.β * sc.T := by positivity
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.2.2.1
  have hn : (sc.n : ℝ) ≤ sc.T := sc.aux_le_lem_10431
  have hs0 : ∀ β, 0 ≤ s β := by
    intro β
    rcases hs β with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have h_step_20253 : ∀ β, s β ≤ g.β * sc.T := by
    intro β
    rcases hs β with h | h
    · rw [h]; positivity
    · exact h.2
  have hb : ∀ k : σ ⊕ σ, AuxNs5949 sc.n ((fun k : σ ⊕ σ => k.elim
      (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k) ∧
      g.AuxNs4445 ((fun k : σ ⊕ σ => k.elim
      (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k) ∧
      ∀ m μ, (fun k : σ ⊕ σ => k.elim
      (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k m μ ≤ 1 := by
    rintro (β | β)
    · exact aux_le_lem_4223 sc.n g P (S β) (hi β) (hf β) (hs0 β) (h_step_20253 β) 0
    · exact aux_le_lem_4223 sc.n g P (S β) (hi β) (hf β) (hs0 β) (h_step_20253 β) 1
  have aux_sym_9943 : ∀ k : σ ⊕ σ, NeZero (aux_sym_8696.aux_sym_4064 aux_sym_2186 aux_sym_1177 k) := by
    rintro (β | β) <;> simp only [aux_sym_8696.aux_sym_4064, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have h_step_28299 : ∀ k : σ ⊕ σ, Real.log (aux_sym_8696.aux_sym_4064 aux_sym_2186 aux_sym_1177 k) ≤ sc.T := by
    have hnn : ∀ β, 0 ≤ Real.log (aux_sym_2186 β) + Real.log (aux_sym_1177 β) := fun β =>
      add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    rintro (β | β)
    · have h1 := Finset.single_le_sum (fun β _ => hnn β) (Finset.mem_univ β)
      simp only [aux_sym_8696.aux_sym_4064, Sum.elim_inl]
      linarith [Real.log_natCast_nonneg (aux_sym_1177 β)]
    · have h1 := Finset.single_le_sum (fun β _ => hnn β) (Finset.mem_univ β)
      simp only [aux_sym_8696.aux_sym_4064, Sum.elim_inr]
      linarith [Real.log_natCast_nonneg (aux_sym_2186 β)]
  have hQb : ∀ k : σ ⊕ σ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (aux_sym_8696.aux_sym_4064 aux_sym_2186 aux_sym_1177 k : ℝ) ∧
      (aux_sym_8696.aux_sym_4064 aux_sym_2186 aux_sym_1177 k : ℝ) ≤ Real.exp sc.T := by
    intro k
    have hpos : (0 : ℝ) < aux_sym_8696.aux_sym_4064 aux_sym_2186 aux_sym_1177 k := by
      have := (aux_sym_9943 k).out
      exact_mod_cast Nat.pos_of_ne_zero this
    refine ⟨?_, ?_⟩
    · rcases k with β | β
      · have h1 := h_step_40341 β
        have h2 := h_step_51167 β
        have h3 : (aux_sym_1177 β : ℝ) ≤ aux_sym_1177 β * sc.T ^ c :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ aux_sym_9572)
        simp only [aux_sym_8696.aux_sym_4064, Sum.elim_inl]
        linarith
      · simpa only [aux_sym_8696.aux_sym_4064, Sum.elim_inr] using h_step_40341 β
    · calc (aux_sym_8696.aux_sym_4064 aux_sym_2186 aux_sym_1177 k : ℝ) = Real.exp (Real.log (aux_sym_8696.aux_sym_4064 aux_sym_2186 aux_sym_1177 k)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (h_step_28299 k)
  have hVc : ∀ (A : Finset σ) (k : σ ⊕ σ), V A k = aux_sym_1850 (aux_sym_8696.finsetDef_337 P A U aux_sym_3093 k) := by
    intro A k
    rcases k with β | β
    · rw [hVl]
      by_cases h_step_22145 : β ∈ A
      · simp only [aux_sym_8696.finsetDef_337, h_step_22145, ↓reduceIte]; rfl
      · simp only [aux_sym_8696.finsetDef_337, h_step_22145, ↓reduceIte]; rfl
    · rw [hVr]; rfl
  have h_step_8044 : ∀ (A : Finset σ) (α : σ) (k : σ ⊕ σ), k ≠ .inl α → V (insert α A) k = V A k := by
    intro A α k hk
    rcases k with β | β
    · have aux_sym_8036 : β ≠ α := fun h => hk (by rw [h])
      rw [hVl, hVl]
      simp [Finset.mem_insert, aux_sym_8036]
    · rw [hVr, hVr]
  have step : ∀ (A : Finset σ) (α : σ), α ∉ A →
      dist ((w.A.pl P).aux_sym_344 ((g.β * sc.T).toNNReal • x A))
        ((w.A.pl P).aux_sym_344 ((g.β * sc.T).toNNReal • x (insert α A))) ≤ g.β / sc.T := by
    intro A α h_step_5380
    have h_step_10986 : AuxNs2909 (aux_sym_352 (U α) (aux_sym_3093 α)) := (aux_iff_lem_1763.1 hUY).1 α
    have h_step_4069 : AuxNs2909 (U α) := aux_sym_1069.aux_sym_9113 h_step_10986
    obtain ⟨lo, hi', hlo, h_step_26770, hhi, h_step_28292, hdiff⟩ :=
      ne_zero_of_exp_lem_3 sc g hK hn P (S α) (hi α) (h_step_43592 α) (hf α) (s α) (hs α)
    have hcard : (Fintype.card (Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit)) : ℝ) ≤ sc.T := by
      rw [Fintype.card_congr (aux_sym_8696.optionDef_67 α), Fintype.card_sum]
      have : ((Fintype.card σ + Fintype.card σ : ℕ) : ℝ) ≤ 2 * Fintype.card σ + 1 := by push_cast; linarith
      linarith
    have h_step_12352 : ∀ ω ω', (fun j : {β // β ≠ α} => (U j ω, aux_sym_3093 j ω)) = (fun j : {β // β ≠ α} => (U j ω', aux_sym_3093 j ω')) →
        ∀ j : {β // β ≠ α}, U j ω = U j ω' ∧ aux_sym_3093 j ω = aux_sym_3093 j ω' := by
      intro ω ω' h j
      have := congrFun h j
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have h_step_49748 : (Fintype.card (ZMod (aux_sym_1177 α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]; exact (hQb (.inr α)).2
    have h_step_44881 : (Fintype.card (∀ j : {β // β ≠ α}, ZMod (aux_sym_2186 j) × ZMod (aux_sym_1177 j)) : ℝ) ≤ Real.exp sc.T := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_prod, ZMod.card]
      push_cast
      have hpos : ∀ j : {β // β ≠ α}, (0 : ℝ) < (aux_sym_2186 j : ℝ) * aux_sym_1177 j := fun j => by
        have h1 : (0 : ℝ) < aux_sym_2186 j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        have h2 : (0 : ℝ) < aux_sym_1177 j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        positivity
      have heq : ∏ j : {β // β ≠ α}, ((aux_sym_2186 j : ℝ) * aux_sym_1177 j) =
          Real.exp (∑ j : {β // β ≠ α}, (Real.log (aux_sym_2186 j) + Real.log (aux_sym_1177 j))) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        have h1 : (aux_sym_2186 j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
        have h2 : (aux_sym_1177 j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
        rw [← Real.log_mul h1 h2, Real.exp_log (hpos j)]
      rw [heq]
      refine Real.exp_le_exp.2 (le_trans ?_ aux_sym_5417)
      refine ((Finset.sum_subtype (Finset.univ.erase α) (p := fun β => β ≠ α) (fun β => by simp)
        (fun β => Real.log (aux_sym_2186 β) + Real.log (aux_sym_1177 β))).symm.le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun β _ _ =>
        add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    have h_step_832 : AuxNs2909 (fun ω => (U α ω, (fun j : {β // β ≠ α} => (U j ω, aux_sym_3093 j ω)), aux_sym_3093 α ω)) :=
      aux_sym_1069.aux_lem_17925 hUY ((Equiv.piSplitAt α fun β => ZMod (aux_sym_2186 β) × ZMod (aux_sym_1177 β)).trans
        { toFun := fun p => (p.1.1, p.2, p.1.2), invFun := fun q => ((q.1, q.2.2), q.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hUc : ∀ k : σ ⊕ σ, AuxNs2909 (aux_sym_8696.finsetDef_337 P A U aux_sym_3093 k) := by
      rintro (β | β)
      · have hp : AuxNs2909 (aux_sym_352 (U β) (aux_sym_3093 β)) := (aux_iff_lem_1763.1 hUY).1 β
        by_cases h_step_22145 : β ∈ A
        · simp only [aux_sym_8696.finsetDef_337, h_step_22145, ↓reduceIte]
          obtain ⟨hX, -, hXY⟩ := aux_sym_3104.1 hp
          exact (Indep.aux_sym_4519 hX hXY fun y => Equiv.subRight ((P * y.val : ℕ) : ZMod (aux_sym_2186 β))).1
        · simp only [aux_sym_8696.finsetDef_337, h_step_22145, ↓reduceIte]
          exact aux_sym_1069.aux_sym_9113 hp
      · exact aux_sym_1069.aux_sym_10511 ((aux_iff_lem_1763.1 hUY).1 β)
    have hF₀ : ∀ b : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α},
        auxDef_10189 (aux_sym_8696.finsetDef_337 P A U aux_sym_3093 (aux_sym_8696.optionDef_67 α (some (.inl b)))) (fun ω j => (U j ω, aux_sym_3093 j ω) : aux_sym_1797 → ∀ j : {β // β ≠ α}, _) := by
      rintro ⟨k, h1, h2⟩ ω ω' h
      rcases k with β | β
      · have aux_sym_8036 : β ≠ α := fun e => h1 (by rw [e])
        obtain ⟨e1, e2⟩ := h_step_12352 ω ω' h ⟨β, aux_sym_8036⟩
        show aux_sym_8696.finsetDef_337 P A U aux_sym_3093 (.inl β) ω = aux_sym_8696.finsetDef_337 P A U aux_sym_3093 (.inl β) ω'
        by_cases h_step_22145 : β ∈ A
        · simp only [aux_sym_8696.finsetDef_337, h_step_22145, ↓reduceIte]; rw [e1, e2]
        · simp only [aux_sym_8696.finsetDef_337, h_step_22145, ↓reduceIte]; exact e1
      · have aux_sym_8036 : β ≠ α := fun e => h2 (by rw [e])
        exact (h_step_12352 ω ω' h ⟨β, aux_sym_8036⟩).2
    have h_step_8288 : ∀ P' ∈ sc.ω.S, ∃ E : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit → aux_sym_1797 → ZMod ((P' : ℕ) ^ sc.n),
        AuxNs2909 (fun ω β => E β ω) ∧
        ∀ β, aux_sym_297 (fun ω => E β ω ≠ aux_sym_4713 _ (aux_sym_1850 (aux_sym_8696.finsetDef_337 P A U aux_sym_3093 (aux_sym_8696.optionDef_67 α (some β)))) ω) ≤ sc.τ / 4 := by
      intro P' hP'
      obtain ⟨E, h_step_50981, h_step_36968⟩ := hE A P' hP'
      refine ⟨fun β => E (aux_sym_8696.optionDef_67 α (some β)), AuxNs2909.aux_sym_89 h_step_50981 ?_, fun β => ?_⟩
      · intro β β' h
        exact Option.some_injective _ ((aux_sym_8696.optionDef_67 α).injective h)
      · rw [← hVc]; exact h_step_36968 _
    have hx0 := aux_sym_8696.of_nnreal_lem_387 w sc (aux_sym_8696.optionDef_67 α) (fun k => (hb k).1) (hx A)
    have hx1 := aux_sym_8696.of_nnreal_lem_387 w sc (aux_sym_8696.optionDef_67 α) (fun k => (hb k).1) (hx (insert α A))
    have hV0 : V A (.inl α) = aux_sym_1850 (U α) := by rw [hVl]; simp only [h_step_5380, ↓reduceIte]
    have hV1 : V (insert α A) (.inl α) =
        aux_sym_1850 (fun ω => U α ω - ((P * (aux_sym_3093 α ω).val : ℕ) : ZMod (aux_sym_2186 α))) := by
      rw [hVl]; simp only [Finset.mem_insert_self, ↓reduceIte]
    have h_step_6273 : Loc (V A (.inl α)) := by
      rw [hV0]; exact Loc.comp h_step_4069.1 (fun z : ZMod (aux_sym_2186 α) => ((z.val : ℕ) : ℤ))
    have h_step_14732 : Loc (V (insert α A) (.inl α)) := by
      rw [hV1]
      exact Loc.comp h_step_10986.1
        (fun z : ZMod (aux_sym_2186 α) × ZMod (aux_sym_1177 α) => (((z.1 - ((P * z.2.val : ℕ) : ZMod (aux_sym_2186 α))).val : ℕ) : ℤ))
    have hp0 : aux_sym_297 (fun ω => V A (.inl α) ω ≠ aux_sym_1850 (U α) ω + (0 : ℤ) * aux_sym_1850 (aux_sym_3093 α) ω) ≤ sc.τ / 4 := by
      have : aux_sym_297 (fun ω => V A (.inl α) ω ≠ aux_sym_1850 (U α) ω + (0 : ℤ) * aux_sym_1850 (aux_sym_3093 α) ω) = 0 := by
        simp [hV0, aux_sym_297]
      rw [this]; linarith [sc.aux_sym_3445]
    have hp1 : aux_sym_297 (fun ω => V (insert α A) (.inl α) ω ≠ aux_sym_1850 (U α) ω + (-((P : ℕ) : ℤ)) * aux_sym_1850 (aux_sym_3093 α) ω) ≤
        sc.τ / 4 := by
      rw [hV1]; exact aux_sym_8696.aux_le_lem_6599 h_step_10986 P (h_step_31389 α)
    have aux_sym_3024 : (0 : ℤ) ≡ -((P : ℕ) : ℤ) [ZMOD ((P : ℕ) : ℤ)] :=
      (Int.modEq_iff_dvd.2 (by simp))
    have hu0 : Real.log (1 + ((|(0 : ℤ)| : ℤ) : ℝ)) ≤ sc.T := by simp; linarith
    have hu1 : Real.log (1 + ((|(-((P : ℕ) : ℤ))| : ℤ) : ℝ)) ≤ sc.T := by
      have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (((|(-((P : ℕ) : ℤ))| : ℤ) : ℝ)) = ((P : ℕ) : ℝ) := by
        rw [abs_neg, Nat.abs_cast]; push_cast; rfl
      rw [this]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ((P : ℕ) : ℝ) by linarith)
      linarith
    have h_step_22495 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) => V A (aux_sym_8696.optionDef_67 α o)) =
        fun o => o.elim (V A (.inl α)) fun β => aux_sym_1850 (aux_sym_8696.finsetDef_337 P A U aux_sym_3093 (aux_sym_8696.optionDef_67 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · exact hVc A _
    have h_step_35090 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) => V (insert α A) (aux_sym_8696.optionDef_67 α o)) =
        fun o => o.elim (V (insert α A) (.inl α)) fun β => aux_sym_1850 (aux_sym_8696.finsetDef_337 P A U aux_sym_3093 (aux_sym_8696.optionDef_67 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · rw [Option.elim_some, h_step_8044 A α _ ?_, hVc]
        rcases β with ⟨k, h1, h2⟩ | u
        · exact h1
        · simp [aux_sym_8696.optionDef_67]
    rw [h_step_22495] at hx0
    rw [h_step_35090] at hx1
    have : ∀ β : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit, NeZero (aux_sym_8696.aux_sym_4064 aux_sym_2186 aux_sym_1177 (aux_sym_8696.optionDef_67 α (some β))) :=
      fun β => aux_sym_9943 _
    exact hc w sc g hR P hP {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} Unit () hcard
      (fun o => (fun k : σ ⊕ σ => k.elim
        (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (g.β * sc.T) 0)
        (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (g.β * sc.T) 1)) (aux_sym_8696.optionDef_67 α o))
      (fun o => (hb _).1) (fun o => (hb _).2.1) (fun o => (hb _).2.2) (g.β * sc.T) lo hi'
      (le_mul_of_one_le_right hβ.le aux_sym_9572) (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le) hlo h_step_26770 hhi h_step_28292
      (fun m μ => aux_sym_8696.aux_le_lem_2942 g (S α) (hi α) (s α) P (hs0 α) h_step_48037 m μ) hdiff
      (aux_sym_2186 α) (∀ j : {β // β ≠ α}, ZMod (aux_sym_2186 j) × ZMod (aux_sym_1177 j)) (ZMod (aux_sym_1177 α)) (U α)
      (fun ω j => (U j ω, aux_sym_3093 j ω)) (aux_sym_3093 α) h_step_44881 h_step_49748 h_step_832
      (fun β => aux_sym_8696.aux_sym_4064 aux_sym_2186 aux_sym_1177 (aux_sym_8696.optionDef_67 α (some β))) (fun β => aux_sym_8696.finsetDef_337 P A U aux_sym_3093 (aux_sym_8696.optionDef_67 α (some β)))
      (fun β => hUc _) hF₀ (fun _ => aux_sym_1069.aux_lem_22342 _)
      (fun β => hQb _) h_step_8288 (h_step_51167 α) (hQb (.inl α)).2 0 (-((P : ℕ) : ℤ)) aux_sym_3024 hu0 hu1
      (V A (.inl α)) (V (insert α A) (.inl α)) h_step_6273 h_step_14732 hp0 hp1 (x A) (x (insert α A)) hx0 hx1
  have chain : ∀ B : Finset σ, dist ((w.A.pl P).aux_sym_344 ((g.β * sc.T).toNNReal • x ∅))
      ((w.A.pl P).aux_sym_344 ((g.β * sc.T).toNNReal • x B)) ≤ B.card * (g.β / sc.T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert α A hα ih =>
      calc _ ≤ dist ((w.A.pl P).aux_sym_344 ((g.β * sc.T).toNNReal • x ∅)) ((w.A.pl P).aux_sym_344 ((g.β * sc.T).toNNReal • x A)) +
            dist ((w.A.pl P).aux_sym_344 ((g.β * sc.T).toNNReal • x A))
              ((w.A.pl P).aux_sym_344 ((g.β * sc.T).toNNReal • x (insert α A))) := dist_triangle _ _ _
        _ ≤ A.card * (g.β / sc.T) + g.β / sc.T := add_le_add ih (step A α hα)
        _ = (insert α A).card * (g.β / sc.T) := by
          rw [Finset.card_insert_of_notMem hα]; push_cast; ring
  simpa using chain Finset.univ

end

end aux_sym_9833
