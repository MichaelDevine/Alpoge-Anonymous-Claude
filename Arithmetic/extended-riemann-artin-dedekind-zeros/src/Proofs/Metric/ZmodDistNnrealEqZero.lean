module

public import Proofs.ZMod.ZmodExpLogDefs
public import Proofs.Metric.ZmodDistExpNeZero
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.Measure.MeasureNnrealFinsetEq2
public import Proofs.Finset.FinsetSumProd10
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDist32

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

theorem dist_card_lem (hS : distLogDef_4) : ∃ cS : ℕ, ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → AuxNs38 g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.AuxNs3805 sc (q α) (S α).aux_sym_3831) (P : Nat.Primes) (s : σ → ℝ)
    (ST : AuxNs4477 w sc g S hi q J P s cS),
    (∀ α, (S α).AuxNs1162 (hi α)) → (∀ α i, (S α).f i ≤ sc.n) → (P : ℝ) ≤ sc.T → (Fintype.card σ : ℝ) ≤ sc.T →
    (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (U : ∀ α, aux_sym_1797 → ZMod (ST.aux_sym_2186 α)) (aux_sym_3093 : ∀ α, aux_sym_1797 → ZMod (ST.D α * ST.h ^ 2)),
      AuxNs2909 (fun ω α => (U α ω, aux_sym_3093 α ω)) →
      dist ((w.A.pl P).aux_sym_344 (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) U ⊞₂
          w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) aux_sym_3093))
        ((w.A.pl P).aux_sym_344 (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal)
            (fun α ω => U α ω - ((P * (aux_sym_3093 α ω).val : ℕ) : ZMod (ST.aux_sym_2186 α))) ⊞₂
          w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) aux_sym_3093)) ≤
        Fintype.card σ * g.β / sc.T ^ 3 := by
  obtain ⟨c, hc⟩ := zmod_dist_lem_2 hS
  refine ⟨c, ?_⟩
  intro w sc g σ _ _ S hi q _ J P s ST h_step_26655 hf h_step_44540 hcard hs U aux_sym_3093 hU
  obtain ⟨h_step_22505, hn', h_step_50089, hY', hT'⟩ := ST.aux_sym_8970
  have h_step_4520 : AuxNs1240 c ST.sc' g := ST.aux_sym_9102
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_23329 : sc.T ≤ sc.T ^ 3 := by
    have h3 : 0 ≤ sc.T * (sc.T - 1) * (sc.T + 1) :=
      mul_nonneg (mul_nonneg aux_sym_4786.le (by linarith)) (by linarith)
    nlinarith [h3]
  have h_step_44204 : (1 : ℝ) ≤ ST.sc'.T := by rw [hT']; linarith
  have hβ : 0 < g.β := by
    obtain ⟨-, -, h_step_49283, -⟩ := h_step_4520.2
    exact lt_of_lt_of_le (pow_pos (by linarith) _) h_step_49283
  have h_step_37854 : 0 < g.β * ST.sc'.T := mul_pos hβ (by linarith)
  have h_step_9506 : (P : ℝ) ≤ ST.sc'.T := by rw [hT']; exact h_step_44540.trans h_step_23329
  have h_step_37089 : (2 * Fintype.card σ + 1 : ℝ) ≤ ST.sc'.T := by
    rw [hT']
    have h_step_31682 : (10000 : ℝ) ≤ sc.T * sc.T := by nlinarith
    have : sc.T * 10000 ≤ sc.T ^ 3 := by
      rw [show sc.T ^ 3 = sc.T * (sc.T * sc.T) by ring]
      exact mul_le_mul_of_nonneg_left h_step_31682 aux_sym_4786.le
    linarith
  have hf' : ∀ α i, (S α).f i ≤ ST.sc'.n := by rw [hn']; exact hf
  have hs' : ∀ α, s α = 0 ∨ g.β / ST.sc'.T ≤ s α ∧ s α ≤ g.β * ST.sc'.T := by
    intro α
    rcases hs α with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      rw [hT']
      exact ⟨le_trans (div_le_div_of_nonneg_left hβ.le aux_sym_4786 h_step_23329) h1,
        h2.trans (mul_le_mul_of_nonneg_left h_step_23329 hβ.le)⟩
  obtain ⟨aux_sym_3568, h_step_43301⟩ : ∃ aux_sym_3568 : Finset σ → ∀ α, aux_sym_1797 → ZMod (ST.aux_sym_2186 α), aux_sym_3568 = fun A α =>
      if α ∈ A then (fun ω => U α ω - ((P * (aux_sym_3093 α ω).val : ℕ) : ZMod (ST.aux_sym_2186 α))) else U α := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset σ → σ ⊕ σ → aux_sym_1797 → ℤ,
      V = fun A k => k.elim (fun α => aux_sym_1850 (aux_sym_3568 A α)) (fun α => aux_sym_1850 (aux_sym_3093 α)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Finset σ → w.A.M.F, x = fun A => aux_sym_4518 Finset.univ fun k : σ ⊕ σ => k.elim
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.aux_sym_2264 α).Y (aux_sym_3568 A α))
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.aux_sym_1681 α).Y (aux_sym_3093 α)) := ⟨_, rfl⟩
  have h_step_18257 : ∀ A : Finset σ, AuxNs2909 (fun ω α => (aux_sym_3568 A α ω, aux_sym_3093 α ω)) := by
    intro A
    let e : (∀ α, ZMod (ST.aux_sym_2186 α) × ZMod (ST.D α * ST.h ^ 2)) ≃
        (∀ α, ZMod (ST.aux_sym_2186 α) × ZMod (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t α => (if α ∈ A then (t α).1 - ((P * (t α).2.val : ℕ) : ZMod (ST.aux_sym_2186 α)) else (t α).1,
          (t α).2)
        invFun := fun t α => (if α ∈ A then (t α).1 + ((P * (t α).2.val : ℕ) : ZMod (ST.aux_sym_2186 α)) else (t α).1,
          (t α).2)
        left_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h]
        right_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h] }
    have h := aux_sym_1069.aux_lem_17925 hU e
    convert h using 2 with ω
    funext α
    by_cases hα : α ∈ A <;> simp [h_step_43301, e, hα]
  have h_step_16059 : ∀ A α, AuxNs2909 (aux_sym_3568 A α) ∧ AuxNs2909 (aux_sym_3093 α) ∧ Indep (aux_sym_3568 A α) (aux_sym_3093 α) := fun A α =>
    aux_sym_3104.1 ((aux_iff_lem_1763.1 (h_step_18257 A)).1 α)
  have aux_sym_6778 : ∀ A, w.AuxNs6522 ST.sc' (fun k : σ ⊕ σ => k.elim
      (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (g.β * ST.sc'.T) 0)
      (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (g.β * ST.sc'.T) 1)) (V A) (x A) := by
    intro A
    rw [hV, hx]
    exact ST.fld_2934 (aux_sym_3568 A) aux_sym_3093 (fun α => (h_step_16059 A α).1) (fun α => (h_step_16059 A α).2.1)
  have h_step_24901 : ∀ A : Finset σ, ∀ P' ∈ ST.sc'.ω.S, ∃ E : σ ⊕ σ → aux_sym_1797 → ZMod ((P' : ℕ) ^ ST.sc'.n),
      AuxNs2909 (fun ω k => E k ω) ∧ ∀ k, aux_sym_297 (fun ω => E k ω ≠ aux_sym_4713 _ (V A k) ω) ≤ ST.sc'.τ / 4 := by
    intro A P' hP'
    let aux_sym_8633 : σ ⊕ σ → ℕ := fun k => k.elim ST.aux_sym_2186 (fun α => ST.D α * ST.h ^ 2)
    haveI h_step_51432 : ∀ k, NeZero (aux_sym_8633 k) := fun k => by
      cases k with
      | inl α => exact ST.aux_sym_5743 α
      | inr α => exact ST.aux_sym_9025 α
    let X : (k : σ ⊕ σ) → aux_sym_1797 → ZMod (aux_sym_8633 k) := fun k => match k with
      | .inl α => aux_sym_3568 A α
      | .inr α => aux_sym_3093 α
    let e : (∀ α, ZMod (ST.aux_sym_2186 α) × ZMod (ST.D α * ST.h ^ 2)) ≃ (∀ k, ZMod (aux_sym_8633 k)) :=
      { toFun := fun t k => match k with
          | .inl α => (t α).1
          | .inr α => (t α).2
        invFun := fun u α => (u (.inl α), u (.inr α))
        left_inv := fun t => rfl
        right_inv := fun u => by
          funext k
          cases k <;> rfl }
    have hX : AuxNs2909 fun ω k => X k ω := by
      have h := aux_sym_1069.aux_lem_17925 (h_step_18257 A) e
      convert h using 2 with ω
      funext k
      cases k <;> rfl
    have h_step_43370 : (P' : ℝ) ≤ ST.sc'.Y := (ST.sc'.aux_sym_7862 P' hP').2
    have hP0 : (0 : ℝ) ≤ (P' : ℝ) := Nat.cast_nonneg _
    have h_step_50965 : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ ST.sc'.Y ^ ST.sc'.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 h_step_43370 _
    have hτ1 : ST.sc'.τ ≤ 1 := by
      refine ST.τ''.2.2.2.trans ?_
      exact inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
    have h_step_31128 : 0 < ST.sc'.τ := ST.sc'.aux_sym_3445
    have h_step_34892 : ∀ k, 4 * ST.sc'.Y ^ ST.sc'.n ≤ ST.sc'.τ * (aux_sym_8633 k : ℝ) ∧ ST.sc'.Y ^ ST.sc'.n ≤ (aux_sym_8633 k : ℝ) := by
      intro k
      have h_step_33655 : 0 ≤ ST.sc'.Y ^ ST.sc'.n := pow_nonneg (hP0.trans h_step_43370) _
      cases k with
      | inl α =>
        have h1 := ST.aux_sym_9387 α
        have h2 := ST.fld_911 α
        have h3 : ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (ST.aux_sym_2186 α : ℝ) :=
          le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h_step_44204)) h2
        have h4 : ST.sc'.τ * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ST.sc'.τ * (ST.aux_sym_2186 α : ℝ) :=
          mul_le_mul_of_nonneg_left h3 h_step_31128.le
        have h5 : ST.sc'.τ * (ST.aux_sym_2186 α : ℝ) ≤ (ST.aux_sym_2186 α : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (ST.aux_sym_2186 α)]
        exact ⟨h1.trans h4, by simp only [aux_sym_8633, Sum.elim_inl]; linarith⟩
      | inr α =>
        have h1 := ST.aux_sym_9387 α
        have h5 : ST.sc'.τ * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (ST.D α * ST.h ^ 2)]
        exact ⟨h1, by simp only [aux_sym_8633, Sum.elim_inr]; linarith⟩
    have hm : ∀ k, (P' : ℕ) ^ ST.sc'.n ≤ aux_sym_8633 k := fun k => by
      have := h_step_50965.trans (h_step_34892 k).2
      exact_mod_cast this
    haveI : NeZero ((P' : ℕ) ^ ST.sc'.n) := ⟨pow_ne_zero _ P'.2.ne_zero⟩
    obtain ⟨E, hE, h_step_1806⟩ := zmod_le_lem_6 hX hm
    refine ⟨E, hE, fun k => ?_⟩
    have aux_sym_2439 : (0 : ℝ) < (aux_sym_8633 k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (h_step_51432 k).out
    have hb : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) / (aux_sym_8633 k : ℝ) ≤ ST.sc'.τ / 4 := by
      rw [div_le_iff₀ aux_sym_2439]
      linarith [(h_step_34892 k).1]
    refine le_trans (le_of_eq ?_) ((h_step_1806 k).trans hb)
    rw [hV]
    cases k <;> rfl
  have key := hc w ST.sc' g h_step_4520 P h_step_9506 σ h_step_37089 S hi h_step_26655 hf' s hs' ST.aux_sym_2186 (fun α => ST.D α * ST.h ^ 2)
    ST.fld_2319 ST.fld_911 ST.fld_524 ST.log_sum_fld U aux_sym_3093 hU V
    (fun A α => by
      rw [hV, h_step_43301]
      simp only [Sum.elim_inl]
      split_ifs <;> rfl)
    (fun A α => by rw [hV]; rfl) h_step_24901 x aux_sym_6778
  have hsplit : ∀ A, (g.β * ST.sc'.T).toNNReal • x A =
      w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) (aux_sym_3568 A) ⊞₂ w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) aux_sym_3093 := by
    intro A
    have hI := aux_lem_31417 (Z := aux_sym_3568 A) (Z' := aux_sym_3093) (aux_iff_lem_1763.1 (h_step_18257 A)).2 fun α => (h_step_16059 A α).2.2
    obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53) hI
      (x := fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.aux_sym_2264 α).Y (aux_sym_3568 A α))
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.aux_sym_1681 α).Y (aux_sym_3093 α))) fun k => by
      cases k with
      | inl α =>
        have hu := (h_step_16059 A α).1
        refine ⟨aux_lem_17726 ?_, (aux_lem_5172 (X := w.A.M.F) (aux_sym_3568 A α)).1.smul _ _ ((ST.aux_sym_2264 α).fix _ hu)⟩
        simp only [Sum.elim_inl]
        rw [aux_sym_6440.aux_sym_1080, (ST.aux_sym_2264 α).mean _ hu, mul_zero]
      | inr α =>
        have hu := (h_step_16059 A α).2.1
        refine ⟨aux_lem_17726 ?_, (aux_lem_5172 (X := w.A.M.F) (aux_sym_3093 α)).1.smul _ _ ((ST.aux_sym_1681 α).fix _ hu)⟩
        simp only [Sum.elim_inr]
        rw [aux_sym_6440.aux_sym_1080, (ST.aux_sym_1681 α).mean _ hu, mul_zero]
    have h_step_36023 : ∀ α, (g.β * ST.sc'.T).toNNReal * (s α / (g.β * ST.sc'.T)).toNNReal = (s α).toNNReal := by
      intro α
      rw [← Real.toNNReal_mul h_step_37854.le, mul_div_cancel₀ _ h_step_37854.ne']
    rw [hx]
    simp only []
    rw [finset_eq_lem_92 hK hmem, aux_sym_7451, aux_sym_670, aux_sym_670]
    simp only [AuxNs1686.nnrealFinsetDef_6, Sum.elim_inl, Sum.elim_inr, smul_smul, h_step_36023]
  have e0 : aux_sym_3568 ∅ = U := by
    funext α
    simp [h_step_43301]
  have e1 : aux_sym_3568 Finset.univ = fun α ω => U α ω - ((P * (aux_sym_3093 α ω).val : ℕ) : ZMod (ST.aux_sym_2186 α)) := by
    funext α
    simp [h_step_43301]
  rw [hsplit, hsplit, e0, e1] at key
  refine key.trans (le_of_eq ?_)
  rw [hT']
  ring

end aux_sym_9833
