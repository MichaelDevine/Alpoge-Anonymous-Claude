module

public import Proofs.Integration.IntegralZmodPrime3
public import Proofs.Measure.MeasureZmodNnrealLe15
public import Proofs.Metric.ZmodDistLogEq10
public import Proofs.Metric.ZmodDistNnrealEq5
public import Proofs.General.LogLe54
public import Proofs.Measure.MeasureIntegrableIntegralEq77
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.ZMod.ZmodNnreal15
public import Proofs.Measure.MeasureZmodPrime158
public import Proofs.ZMod.ZmodPrimeNnreal46
public import Proofs.Measure.MeasureZmodPrime136
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasureFinsetCard2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

theorem zmod_dist_le_lem_19 (hH : expNnrealDef_4) : ∃ c' : ℕ, 1 ≤ c' ∧ ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c' sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0), (∀ α, AuxNs5949 sc.n (a α)) → (∀ α, g.AuxNs4445 (a α)) →
      (∀ α m μ, a α m μ ≤ 1) →
    ∀ (aux_sym_998 : ℝ), g.β ≤ aux_sym_998 → aux_sym_998 ≤ g.β * sc.T ^ 2 →
    ∀ (N : ℕ) [NeZero N] (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
      (X : aux_sym_1797 → ZMod N) (T₀ : aux_sym_1797 → h_step_41925) (T₁ : aux_sym_1797 → h_step_39495), AuxNs2909 (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (aux_sym_4014 β)] (U : ∀ β, aux_sym_1797 → ZMod (aux_sym_4014 β)),
      (∀ β, AuxNs2909 (U β)) → (∀ a, auxDef_10189 (U (.inl a)) T₀) → (∀ b, auxDef_10189 (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ aux_sym_4014 β ∧ (aux_sym_4014 β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun ω β => E β ω) ∧
        ∀ β, aux_sym_297 (fun ω => E β ω ≠ aux_sym_4713 _ (aux_sym_1850 (U β)) ω) ≤ sc.τ / 4) →
      (aux_sym_4014 (.inr j) : ℝ) * sc.T ^ c' ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (k : ℕ), (k : ℝ) ≤ sc.T ^ 61 →
    ∀ v : ℤ, 0 ≤ v → v ≤ k + 2 →
    ∃ z : w.A.M.F, w.A.AuxNs1526 z ∧ AuxNs2652 z (⌈2 * aux_sym_998 * sc.T ^ 4⌉₊ + 4) ∧ w.d.D z ≤ (g.β * sc.T) ^ c' ∧
      sc.ω.AuxNs6603 (sc.T ^ 190)⁻¹ fun P =>
        ∀ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
          AuxNs1163 (sc.τ / 4) E (fun α => α.elim (aux_sym_1850 X) fun β => aux_sym_1850 (U β)) →
          dist (w.A.auxDef_6224 P z) (w.aux_decl_413 P sc.n (fun α m μ => aux_sym_998.toNNReal * a α m μ)
            (zmodDef_11 E none (some (.inr j)) (v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹ := by
  obtain ⟨cH, h_step_39626⟩ := hH 200
  refine ⟨3 * cH + 1000, by omega, ?_⟩
  intro w sc g h_step_5876 σ₀ σ₁ _ _ _ _ j hcard a hst h_step_41141 hle aux_sym_998 h_step_15998 h_step_37753 N _ h_step_41925 h_step_39495 _ _ _ _ X T₀ T₁ h_step_1663
    aux_sym_4014 _ U hU h_step_23455 aux_sym_8118 hQb h_step_9502 h_step_17581 h_step_23965 k hk v aux_sym_10642 h_step_10227
  have h_step_15071 : aux_sym_4585 cH sc g sc.T := (AuxNs1240.mono (by omega) h_step_5876).2
  obtain ⟨⟨he, -⟩, -, -, h_step_49283, hlo, hΛ, -, -, -⟩ := h_step_5876
  have hT := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have h_step_20842 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ aux_sym_9572 (by omega)) h_step_49283
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_20842
  have h_step_45884 : 100 ≤ g.β * sc.T := by nlinarith
  have h_step_17974 : 1 ≤ g.β * sc.T := by linarith
  have h_step_47831 : 0 ≤ aux_sym_998 := by linarith
  have h_step_45720 : ((aux_sym_998.toNNReal : ℝ)) = aux_sym_998 := Real.coe_toNNReal _ h_step_47831
  have aux_sym_4939 : 1 ≤ (g.β * sc.T) ^ (3 * cH + 1000) := one_le_pow₀ h_step_17974
  have h_step_29575 : 1000 ≤ 3 * cH + 1000 := by omega
  have hN1 : 1 ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
  have h_step_35174 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast hN1
  have hinv : (sc.T ^ 1000)⁻¹ ≤ (sc.T ^ (4 * 200 + 4))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
  have h_step_6768 : sc.τ ≤ (sc.T ^ 1000)⁻¹ := aux_le_lem_9589 hT h_step_29575 sc.aux_sym_1729 he sc.fld_2523
  have h_step_38468 : sc.τ / 4 ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
    have := sc.aux_sym_3445
    linarith
  have h_step_43370 : ∀ P ∈ sc.ω.S, (P : ℝ) ≤ sc.Y := fun P hP => (sc.aux_sym_7862 P hP).2
  have h_step_7542 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := (sc.aux_sym_7862 P hP).1
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ (3 * cH + 1000) := by
      calc g.β * sc.T = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ h_step_17974 (by omega)
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith
    exact_mod_cast this
  have h_step_38577 : ∀ x : ℝ, sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1000) ≤ x → 0 ≤ x →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ x := by
    intro x hx hx0
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    · have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_17974 (by omega : cH ≤ 3 * cH + 1000)) h.le
      linarith
  let V : aux_sym_1797 → ℤ := fun ω => v * aux_sym_1850 (U (.inr j)) ω
  let X' : aux_sym_1797 → ZMod N := aux_sym_76 X V
  let q : Option (σ₀ ⊕ σ₁) → ℕ := fun α => α.elim N aux_sym_4014
  have hq : ∀ α, NeZero (q α) := fun α => by
    cases α with
    | none => exact (inferInstance : NeZero N)
    | some β => exact (inferInstance : NeZero (aux_sym_4014 β))
  let Z : ∀ α, aux_sym_1797 → ZMod (q α) := fun α =>
    Option.rec (motive := fun α => aux_sym_1797 → ZMod (q α)) X' (fun β => U β) α
  obtain ⟨h_step_45997, h_step_23329, h_step_21785⟩ := (aux_sym_3104 (E := X) (E' := aux_sym_352 T₀ T₁)).mp h_step_1663
  have h_step_11507 : auxDef_10189 V (aux_sym_352 T₀ T₁) := fun ω ω' h => by
    have := aux_sym_8118 j ω ω' (congrArg Prod.snd h)
    simp only [V, aux_sym_1850, this]
  have h_step_5023 : Indep X V := Indep.mono h_step_21785 (fun _ _ h => h) h_step_11507
  have hX' : AuxNs2909 X' ∧ Indep X' (aux_sym_352 T₀ T₁) := by
    have h_step_14199 : auxDef_10189 (aux_sym_352 (aux_sym_352 T₀ T₁) (U (.inr j))) (aux_sym_352 T₀ T₁) :=
      fun ω ω' h => Prod.ext h (aux_sym_8118 j ω ω' (congrArg Prod.snd h))
    have h1 : Indep X (aux_sym_352 (aux_sym_352 T₀ T₁) (U (.inr j))) := Indep.mono h_step_21785 (fun _ _ h => h) h_step_14199
    have h2 := Indep.aux_sym_4519 h_step_45997 h1 (fun z => Equiv.addRight (((v * ((z.2).val : ℤ) : ℤ)) : ZMod N))
    exact ⟨h2.1, Indep.mono h2.2 (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)⟩
  have h_step_18853 : ∀ α, AuxNs2909 (Z α) := fun α => by
    cases α with
    | none => exact hX'.1
    | some β => exact hU β
  have h_step_49332 : (aux_sym_4014 (.inr j) : ℝ) ≤ N := by
    have : (aux_sym_4014 (.inr j) : ℝ) ≤ aux_sym_4014 (.inr j) * sc.T ^ (3 * cH + 1000) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ aux_sym_9572)
    linarith
  have h_step_46304 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ (q α : ℝ) := fun α => by
    cases α with
    | none => exact h_step_38577 _ (((hQb _).1).trans h_step_49332) (by positivity)
    | some β => exact h_step_38577 _ (hQb β).1 (by positivity)
  have h_step_44543 : ∀ α, (q α : ℝ) ≤ Real.exp sc.T := fun α => by
    cases α with
    | none => exact h_step_23965
    | some β => exact (hQb β).2
  have J : ∀ α, w.AuxStruct96 sc.ω (q α) sc.n (a α) (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ 200)⁻¹
      (sc.T ^ (4 * 200 + 4))⁻¹ (sc.T ^ 200)⁻¹ := fun α =>
    Classical.choice (h_step_39626 w sc g h_step_15071 (a α) (q α) (hst α) (h_step_41141 α) (hle α) (h_step_46304 α) (h_step_44543 α))
  have h_step_45916 := g.fld_2271
  obtain ⟨-, ⟨y, hyR, -, h_step_40733⟩, -⟩ := w.dist_log_eq_zero_of_nnreal_lem (δ := (sc.T ^ 200)⁻¹) J hst Z h_step_18853 (fun _ => 1)
    (fun _ => le_rfl) (N := Fintype.card (Option (σ₀ ⊕ σ₁))) le_rfl hN1 (one_le_pow₀ aux_sym_9572) (by positivity)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)) (by positivity) (by positivity)
    (aux_le_lem_6245 hT h_step_10953 h_step_35174 hcard (one_le_pow₀ aux_sym_9572) (aux_le_lem_2043 hT h_step_10953 hΛ))
  simp only [one_mul] at h_step_40733
  have h_step_9945 := AuxNs1686.aux_sym_1065.smul w hst h_step_40733 aux_sym_998.toNNReal
  have hy1 := IsRat.smul w.aux_sym_8186 hyR aux_sym_998.toNNReal
  have hb : ∀ α, AuxNs5949 sc.n (fun m μ => aux_sym_998.toNNReal * a α m μ) := fun α => AuxNs5949.smul (hst α) aux_sym_998.toNNReal
  have h_step_52612 : ∀ β, auxDef_10189 (aux_sym_1850 (U β)) (aux_sym_352 T₀ T₁) := fun β ω ω' h => by
    cases β with
    | inl b =>
      have := h_step_23455 b ω ω' (congrArg Prod.fst h)
      simp only [aux_sym_1850, this]
    | inr b =>
      have := aux_sym_8118 b ω ω' (congrArg Prod.snd h)
      simp only [aux_sym_1850, this]
  have h_step_4305 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun o α => E α o) ∧
      ∀ α, aux_sym_297 (fun o => E α o ≠ aux_sym_4713 _ (aux_sym_1850 (Z α)) o) ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
    intro P hP
    obtain ⟨E, h_step_50981, h_step_42209⟩ := h_step_9502 P hP
    have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    have h_step_43576 : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 (h_step_43370 P hP) _
    have h_step_33655 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_step_43576
    have hm : (P : ℕ) ^ sc.n ≤ N := by
      have h1 : sc.Y ^ sc.n ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1000) := le_mul_of_one_le_right h_step_33655 aux_sym_4939
      have : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ N := by linarith [(hQb (.inr j)).1]
      exact_mod_cast this
    obtain ⟨E', h_step_44198, h_step_22654, h_step_53837⟩ := zmod_option_le_lem (Z := aux_sym_352 T₀ T₁) h_step_23329.1 hm hX'.1 hX'.2
      (V := fun β => aux_sym_1850 (U β)) h_step_52612 h_step_50981
    refine ⟨E', h_step_44198, fun α => ?_⟩
    cases α with
    | none =>
      exact h_step_53837.trans ((aux_le_lem_6450 hT h_step_29575 (by positivity) h_step_43576 aux_sym_4939 (hQb (.inr j)).1 h_step_17581).trans hinv)
    | some β => exact (h_step_22654 β).trans ((h_step_42209 β).trans h_step_38468)
  have h_step_14260 : ∀ P ∈ sc.ω.S, ∀ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun o α => E α o) →
      aux_sym_2804 (w.aux_decl_413 P sc.n (fun α m μ => aux_sym_998.toNNReal * a α m μ) E) ≤ aux_sym_998 * sc.T := by
    intro P hP E hE
    refine (w.log_card_le_of_nnreal_lem_3 P (h_step_7542 P hP) hb (ϱ := aux_sym_998.toNNReal) (fun α μ _ => ?_) hE).trans ?_
    · exact mul_le_of_le_one_right (by positivity) (hle α 0 μ)
    · rw [h_step_45720]
      apply mul_le_mul_of_nonneg_left _ h_step_47831
      have hP1 : (1 : ℝ) ≤ (P : ℕ) := by
        have := h_step_7542 P hP
        exact_mod_cast (by omega : 1 ≤ (P : ℕ))
      have h_step_660 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (h_step_43370 P hP)
      have h_step_17229 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have hnl : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T :=
        le_trans (mul_le_mul_of_nonneg_left h_step_660 (Nat.cast_nonneg _)) sc.log_fld_46
      have key := mul_le_mul hcard hnl (mul_nonneg (Nat.cast_nonneg _) h_step_17229) aux_sym_4786.le
      calc Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁)) * sc.n * Real.log ((P : ℕ) : ℝ))
          ≤ Real.sqrt (sc.T * sc.T) := Real.sqrt_le_sqrt (by rw [mul_assoc]; exact key)
        _ = sc.T := Real.sqrt_mul_self aux_sym_4786.le
  obtain ⟨h_step_45126, h_step_24277⟩ := aux_le_lem_9532 hT hcard
  obtain ⟨he1, hfin⟩ := aux_le_lem_1264 hT (Nat.cast_nonneg _) hcard h_step_20842 h_step_37753
  obtain ⟨z, h_step_45221, h_step_36988, h_step_11302, -, hzy⟩ := w.dist_le_of_zmod_nnreal_lem_17 (ζ := sc.T) hb hy1 h_step_9945 (lt_of_le_of_lt h_step_45126 h_step_24277) h_step_4305
    h_step_14260 (le_trans h_step_10953 h_step_15998) hT aux_sym_4786.le le_rfl (by positivity) (by rw [h_step_45720]; exact mul_le_of_le_one_right h_step_47831 he1)
  refine ⟨z, h_step_45221, h_step_36988, ?_, ?_⟩
  · refine h_step_11302.trans (hy1.ht.trans ?_)
    rw [h_step_45720]
    refine le_trans (mul_le_mul_of_nonneg_left (log_le_lem_703 hT h_step_10953 h_step_35174 hcard (one_le_pow₀ aux_sym_9572)) h_step_47831) ?_
    exact aux_le_lem_1403 hT h_step_10953 h_step_47831 h_step_37753
  ·
    have h_step_13759 : ∀ o, |((V o : ℤ) : ℝ)| ≤ ((k : ℝ) + 2) * aux_sym_4014 (.inr j) := fun o => by
      have h1 : ((U (.inr j) o).val : ℝ) ≤ aux_sym_4014 (.inr j) := by exact_mod_cast (ZMod.val_lt _).le
      have hv' : (v : ℝ) ≤ k + 2 := by exact_mod_cast h_step_10227
      have h_step_52591 : (0 : ℝ) ≤ v := by exact_mod_cast aux_sym_10642
      have h0 : (0 : ℝ) ≤ v * ((U (.inr j) o).val : ℝ) := mul_nonneg h_step_52591 (Nat.cast_nonneg _)
      simp only [V, aux_sym_1850]
      push_cast
      rw [abs_of_nonneg h0]
      exact mul_le_mul hv' h1 (Nat.cast_nonneg _) (by positivity)
    have hw := aux_le_lem_4354 h_step_45997 h_step_5023 h_step_13759
    have hw' := aux_le_lem_1278 hT h_step_29575 hk (by exact_mod_cast (NeZero.pos (aux_sym_4014 (.inr j)))) h_step_17581
    have hsum := aux_le_lem_336 hT sc.aux_sym_3445.le h_step_6768 (le_trans hw hw')
    refine AuxNs26.AuxNs6603.mono _ h_step_9945 h_step_45126 (fun P _ hQ E hE => ?_)
    let E'' := zmodDef_11 E none (some (.inr j)) (v : ZMod ((P : ℕ) ^ sc.n))
    have h_step_15820 : AuxNs2909 (fun o α => E'' α o) := by
      have h := aux_sym_4249.AuxNs1028.AuxNs4032.aux_lem_15142 hE.1 (α := none) (γ := some (.inr j)) (by simp) isUnit_one
        (v : ZMod ((P : ℕ) ^ sc.n))
      have e : E'' = Function.update E none
          (fun o => 1 * E none o + (v : ZMod ((P : ℕ) ^ sc.n)) * E (some (.inr j)) o) := by
        simp only [E'', zmodDef_11, one_mul]
      rw [e]
      exact h
    have h_step_28612 : ∀ α, aux_sym_297 (fun o => E'' α o ≠ aux_sym_4713 _ (aux_sym_1850 (Z α)) o) ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
      intro α
      cases α with
      | none =>
        have s2 := aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_2945
          (A := fun o => E (some (.inr j)) o ≠ aux_sym_4713 _ (aux_sym_1850 (U (.inr j))) o ∨ aux_sym_1850 X' o ≠ aux_sym_1850 X o + V o)
          (B := fun o => E (some (.inr j)) o ≠ aux_sym_4713 _ (aux_sym_1850 (U (.inr j))) o)
          (C := fun o => aux_sym_1850 X' o ≠ aux_sym_1850 X o + V o) (fun o h1 h2 h3 => h3.elim h1 h2)
        have s1 := aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_2945
          (A := fun o => E'' none o ≠ aux_sym_4713 _ (aux_sym_1850 X') o)
          (B := fun o => E none o ≠ aux_sym_4713 _ (aux_sym_1850 X) o)
          (C := fun o => E (some (.inr j)) o ≠ aux_sym_4713 _ (aux_sym_1850 (U (.inr j))) o ∨ aux_sym_1850 X' o ≠ aux_sym_1850 X o + V o)
          (fun o hB hC hA => by
            push Not at hB hC
            apply hA
            simp only [E'', zmodDef_11, Function.update_self, aux_sym_4713] at hB hC ⊢
            rw [hB, hC.1, hC.2]
            simp only [V]
            push_cast
            ring)
        have aux_sym_8407 : aux_sym_297 (fun o => E none o ≠ aux_sym_4713 _ (aux_sym_1850 X) o) ≤ sc.τ / 4 := hE.2 none
        have aux_sym_6691 : aux_sym_297 (fun o => E (some (.inr j)) o ≠ aux_sym_4713 _ (aux_sym_1850 (U (.inr j))) o) ≤ sc.τ / 4 := hE.2 (some (.inr j))
        show aux_sym_297 (fun o => E'' none o ≠ aux_sym_4713 _ (aux_sym_1850 X') o) ≤ _
        exact le_trans s1 (le_trans (add_le_add aux_sym_8407 (le_trans s2 (add_le_add aux_sym_6691 le_rfl))) hsum)
      | some β =>
        have e : E'' (some β) = E (some β) := by
          simp only [E'', zmodDef_11]
          exact Function.update_of_ne (Option.some_ne_none β) _ _
        show aux_sym_297 (fun o => E'' (some β) o ≠ aux_sym_4713 _ (aux_sym_1850 (U β)) o) ≤ _
        rw [e]
        exact (hE.2 (some β)).trans h_step_38468
    have hd := hQ E'' h_step_15820 h_step_28612
    have hz' := hzy
    rw [h_step_45720] at hd hz'
    calc dist (w.A.auxDef_6224 P z) (w.aux_decl_413 P sc.n (fun α m μ => aux_sym_998.toNNReal * a α m μ) E'')
        ≤ dist (w.A.auxDef_6224 P z) (w.A.auxDef_6224 P (aux_sym_998.toNNReal • y)) +
          dist (w.A.auxDef_6224 P (aux_sym_998.toNNReal • y)) (w.aux_decl_413 P sc.n (fun α m μ => aux_sym_998.toNNReal * a α m μ) E'') :=
          dist_triangle _ _ _
      _ ≤ dist z (aux_sym_998.toNNReal • y) + aux_sym_998 * (41 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * (sc.T ^ 200)⁻¹ +
          (sc.T ^ 200)⁻¹) := add_le_add (aux_lem_20003 P z _) hd
      _ ≤ g.β * (sc.T ^ 190)⁻¹ := by linarith

end aux_sym_9833
