module
public import Proofs.Measure.MeasureZmodNnreal28
public import Proofs.Measure.MeasureZmodCoprimeEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 MeasureZmodNs28

theorem zmod_nnreal_le_lem_4 (hH : expNnrealDef_4) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : AuxNs1686), distDef_18 w.A →
    ∀ (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ), aux_sym_7899 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (ch : Finset σ) (q' aux_sym_9563 : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (aux_sym_9563 α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, aux_sym_9563 α = finsetProdDef_17 Q A α) →
      (∀ α ∈ ch, (aux_sym_9563 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (aux_sym_9563 k.1))
      (X' : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q' k.1)), AuxNs2909 (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.auxDef_10495 (Q j) (w.zmodNnrealDef_11 N J (zmodFinsetDef_18 ch X₁ E X'))
        (w.zmodFinsetDef_4 (expDef_80 sc g) Ω (Q j) (A j) X₁ E) - ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) ≤
      w.auxDef_10495 (Q j) (w.zmodNnrealDef_11 N J (zmodFinsetDef_18 ch X₁ E X')) ((expDef_80 sc g).toNNReal • w.zmodFinsetDef_3 ch X₁ E) := by
  refine ⟨6, ?_⟩
  intro c' hc' w hI sc g S z hM σ _ _ N a q Ω _ hF J ch q' aux_sym_9563 _ _ m Q A hQ h_step_49029 hA h_step_45970 h_step_48168 X₁ E X' hU j
  classical
  obtain ⟨hY, h_step_21911, h_step_32599⟩ := aux_lem_24835 hU
  set cc : ℝ≥0 := (expDef_80 sc g).toNNReal with hcc
  let U : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (Q j : ℕ) × ℕ := fun k ω =>
    if k.1 ∈ A j then ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) else (0, 0)
  let R : ∀ k : σ × Fin N, aux_sym_1797 → ℕ × ℕ := fun k ω =>
    if k.1 ∈ A j then ((X₁ k ω).val % Ω k.1, ((X₁ k ω).val + (E k ω).val) % (aux_sym_9563 k.1 / Q j))
    else if k.1 ∈ ch then ((X₁ k ω).val, (E k ω).val) else (0, 0)
  have hUY : ∀ k, auxDef_10189 (U k) (aux_sym_352 (X₁ k) (aux_sym_352 (E k) (X' k))) := fun k ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h
    simp only [U, h.1, h.2.1]
  have h_step_3819 : ∀ k, auxDef_10189 (R k) (aux_sym_352 (X₁ k) (aux_sym_352 (E k) (X' k))) := fun k ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h
    simp only [R, h.1, h.2.1]
  have h_step_43370 : ∀ k, auxDef_10189 (aux_sym_352 (X₁ k) (E k)) (aux_sym_352 (X₁ k) (aux_sym_352 (E k) (X' k))) := fun k ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1⟩
  have h_step_54534 : AuxNs2970 U := aux_lem_33519 hY hUY
  have h_step_21673 : AuxNs2970 R := aux_lem_33519 hY h_step_3819
  have h_step_34015 : AuxNs2970 fun k => aux_sym_352 (U k) (R k) := aux_lem_33519 hY fun k => aux_lem_27302 (hUY k) (h_step_3819 k)
  have hPi : AuxNs2970 fun k => aux_sym_352 (X₁ k) (E k) := aux_lem_33519 hY h_step_43370
  have h_step_5914 : ∀ k, Loc (aux_sym_352 (X₁ k) (aux_sym_352 (E k) (X' k))) := fun k => (h_step_21911 k).1
  have h_step_40779 : ∀ k, Loc (U k) := fun k => (h_step_5914 k).aux_decl_1006 (hUY k)
  have h_step_24145 : ∀ k, Loc (R k) := fun k => (h_step_5914 k).aux_decl_1006 (h_step_3819 k)
  have hPl : ∀ k, Loc (aux_sym_352 (X₁ k) (E k)) := fun k => (h_step_5914 k).aux_decl_1006 (h_step_43370 k)
  have hsplit : ∀ k : σ × Fin N, k.1 ∈ A j → NeZero (aux_sym_9563 k.1 / Q j) ∧
      Indep (U k) (R k) ∧ aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k)) =
        aux_sym_9505 w.A.toAuxStruct53 (U k) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (R k) := by
    intro k hk
    have hch := hA j hk
    have hs := coprime_eq_of_finset_lem hQ A hk
    rw [← h_step_45970 k.1 hch] at hs
    have hD : NeZero (aux_sym_9563 k.1 / Q j) := ⟨fun h0 => by
      rw [h0, mul_zero] at hs; exact NeZero.ne (aux_sym_9563 k.1) hs.1.symm⟩
    have : NeZero (Q j : ℕ) := ⟨(Q j).2.ne_zero⟩
    have h_step_54887 : 0 < Ω k.1 := Nat.pos_of_ne_zero fun h0 => by
      have hd := hF.fld_1795 k.1
      rw [h0, zero_dvd_iff] at hd
      exact NeZero.ne (q k.1) hd
    obtain ⟨hi, hf⟩ := zmod_of_coprime_lem (h_step_32599 k) (Q j) (aux_sym_9563 k.1 / Q j) (Ω k.1) h_step_54887 (hF.fld_1795 k.1) hs.1 hs.2
    have aux_sym_1384 : U k = fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) :=
      funext fun ω => by simp [U, hk]
    have aux_sym_3783 : R k = fun ω => ((X₁ k ω).val % Ω k.1, ((X₁ k ω).val + (E k ω).val) % (aux_sym_9563 k.1 / Q j)) :=
      funext fun ω => by simp [R, hk]
    refine ⟨hD, by rw [aux_sym_1384, aux_sym_3783]; exact hi, ?_⟩
    rw [aux_sym_1384, aux_sym_3783, ← (aux_sym_9780 hi).1]
    refine aux_eq_lem_12077 hf fun ω ω' h => ?_
    simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
    simp [h.1, h.2]
  have h_step_23503 : ∀ k, Indep (U k) (R k) := by
    intro k
    by_cases hk : k.1 ∈ A j
    · exact (hsplit k hk).2.1
    · have aux_sym_1384 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hk]
      rw [aux_sym_1384]
      exact aux_lem_29309 _ (h_step_24145 k)
  have h_step_23585 : Indep (fun ω k => U k ω) (fun ω k => R k ω) := aux_lem_14739 h_step_34015 h_step_54534 h_step_21673 h_step_23503
  have h_step_43767 : ∀ k : σ × Fin N, k.1 ∈ ch → aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k)) =
      aux_sym_9505 w.A.toAuxStruct53 (U k) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (R k) := by
    intro k hk
    by_cases h_step_54914 : k.1 ∈ A j
    · exact (hsplit k h_step_54914).2.2
    · have aux_sym_1384 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, h_step_54914]
      have aux_sym_3783 : R k = fun ω => ((X₁ k ω).val, (E k ω).val) := by
        funext ω; simp [R, h_step_54914, hk]
      rw [aux_sym_1384, aux_eq_zero_lem_579, aux_sym_3680, aux_sym_3783]
      refine aux_eq_lem_12077 (fun ω ω' h => ?_) fun ω ω' h => ?_
      · simp only [Prod.mk.injEq] at h
        simp only [aux_sym_352, Prod.mk.injEq]
        exact ⟨ZMod.val_injective _ h.1, ZMod.val_injective _ h.2⟩
      · simp only [aux_sym_352, Prod.mk.injEq] at h
        simp [h.1, h.2]
  have h_step_53513 : ∀ (k : σ × Fin N) {Γ : Type} (V : aux_sym_1797 → Γ), Loc V → auxDef_10189 V (aux_sym_352 (X₁ k) (aux_sym_352 (E k) (X' k))) →
      ∀ c : ℝ≥0, (c • aux_sym_9505 w.A.toAuxStruct53 V).aux_sym_181 = 0 ∧
        aux_sym_34 (aux_sym_352 (X₁ k) (aux_sym_352 (E k) (X' k))) (c • aux_sym_9505 w.A.toAuxStruct53 V) := fun k Γ V hV h_step_5869 c =>
    ⟨by rw [aux_sym_6440.aux_sym_1080, (aux_lem_13361 hV).aux_sym_181, mul_zero],
      (aux_lem_5172 _).1.smul _ _ ((aux_sym_9660 hV).mono h_step_5869)⟩
  have hcell : cc • w.zmodFinsetDef_3 ch X₁ E = aux_sym_4518 Finset.univ (fun k => cc • aux_sym_9505 w.A.toAuxStruct53 (U k)) ⊞₂
      aux_sym_4518 Finset.univ (fun k => cc • aux_sym_9505 w.A.toAuxStruct53 (R k)) := by
    obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53) hPi
      (x := fun k => aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k))) fun k => ⟨aux_lem_13361 (hPl k), aux_sym_9660 (hPl k)⟩
    unfold AuxNs1686.zmodFinsetDef_3
    rw [aux_sym_9833.aux_sym_670, finset_eq_lem_82 h_step_11735 (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => h_step_11735.smul _ _ (hmem k),
      (aux_sym_2044 hY (fun k => h_step_53513 k _ (h_step_40779 k) (hUY k) cc) fun k => h_step_53513 k _ (h_step_24145 k) (h_step_3819 k) cc).1]
    refine aux_eq_lem_11186 fun k _ => ?_
    split_ifs with hk
    · rw [h_step_43767 k hk, aux_sym_7451]
    · have h_step_54914 : k.1 ∉ A j := fun h => hk (hA j h)
      have aux_sym_1384 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, h_step_54914]
      have aux_sym_3783 : R k = fun _ => ((0 : ℕ), (0 : ℕ)) := funext fun ω => by simp [R, h_step_54914, hk]
      rw [aux_sym_1384, aux_sym_3783, aux_eq_zero_lem_579, aux_eq_zero_lem_579, aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_3680]
  have h_step_7366 : w.zmodFinsetDef_4 (expDef_80 sc g) Ω (Q j) (A j) X₁ E =
      aux_sym_4518 Finset.univ (fun k => cc • aux_sym_9505 w.A.toAuxStruct53 (U k)) := by
    obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53) h_step_54534
      (x := fun k => aux_sym_9505 w.A.toAuxStruct53 (U k)) fun k => ⟨aux_lem_13361 (h_step_40779 k), aux_sym_9660 (h_step_40779 k)⟩
    have aux_sym_1384 : ∀ k : σ × Fin N, k.1 ∈ A j → U k =
        fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) :=
      fun k hk => funext fun ω => by simp [U, hk]
    unfold AuxNs1686.zmodFinsetDef_4
    rw [finset_eq_lem_82 h_step_11735 (fun k : σ × Fin N => k.1 ∈ A j) fun k hk => by
      rw [← aux_sym_1384 k hk]; exact h_step_11735.smul _ _ (hmem k)]
    refine aux_eq_lem_11186 fun k _ => ?_
    split_ifs with hk
    · rw [← aux_sym_1384 k hk]
    · have e0 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hk]
      rw [e0, aux_eq_zero_lem_579, aux_sym_10020.eq_zero_of_nnreal_lem]
  rw [finset_eq_of_nnreal_lem _ h_step_54534 h_step_40779, finset_eq_of_nnreal_lem _ h_step_21673 h_step_24145] at hcell
  rw [finset_eq_of_nnreal_lem _ h_step_54534 h_step_40779] at h_step_7366
  have h_step_45997 : ∀ k, AuxNs2909 (zmodFinsetDef_18 ch X₁ E X' k) := by
    intro k
    by_cases hk : k.1 ∈ ch
    · have h := AuxNs2909.aux_lem_5600 (h_step_21911 k) fun p : ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) =>
        ((p.1.val : ZMod (q k.1)) + ((aux_sym_9563 k.1 * p.2.val : ℕ) : ZMod (q k.1)))
      have e : zmodFinsetDef_18 ch X₁ E X' k = fun ω => X₁ k ω +
          (((E k ω).val : ZMod (q k.1)) + ((aux_sym_9563 k.1 * (X' k ω).val : ℕ) : ZMod (q k.1))) :=
        funext fun ω => by simp [zmodFinsetDef_18, hk, add_assoc]
      rw [e]
      exact (aux_sym_3104.1 h).1
    · have e : zmodFinsetDef_18 ch X₁ E X' k = X₁ k := funext fun ω => by simp [zmodFinsetDef_18, hk]
      rw [e]
      exact (aux_sym_3104.1 (h_step_21911 k)).1
  have hXY : ∀ k, auxDef_10189 (zmodFinsetDef_18 ch X₁ E X' k) (aux_sym_352 (X₁ k) (aux_sym_352 (E k) (X' k))) := fun k ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h
    simp only [zmodFinsetDef_18, h.1, h.2.1, h.2.2]
  set y := w.zmodNnrealDef_11 N J (zmodFinsetDef_18 ch X₁ E X') with hy
  have hy0 : y.aux_sym_181 = 0 := by
    rw [hy, AuxNs1686.zmodNnrealDef_11, AuxNs1686.nnrealFinsetDef]
    exact w.eq_zero_of_finset_lem_37 _ _ fun k _ => (J k.1).mean _ (h_step_45997 k)
  have aux_sym_4786 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_45884 : 1 ≤ g.β * sc.T := by
    have hb : sc.T ^ c' ≤ g.β := hM.aux_sym_7415.2.2.2.1
    have h1 : 1 ≤ sc.T ^ c' := one_le_pow₀ (by linarith)
    nlinarith
  have hS1 : (1 : ℝ) ≤ S := by linarith [hM.fld_935, hM.aux_sym_7790]
  have hST : S ≤ sc.T := (le_self_pow₀ hS1 (by omega)).trans hM.fld_767
  have h_step_17944 : 2 * z ≤ sc.T := by
    have h1 : S ^ 2 ≤ S ^ c' := pow_le_pow_right₀ hS1 (by omega)
    nlinarith [hM.aux_sym_7790, hM.fld_935, hM.fld_767]
  have h_step_51876 : ∀ k : σ × Fin N, k.1 ∈ ch → H (R k) ≤ sc.T := by
    intro k hk
    have h_step_33053 : auxDef_10189 (R k) (aux_sym_352 (X₁ k) (E k)) := fun ω ω' h => by
      simp only [aux_sym_352, Prod.mk.injEq] at h
      simp only [R, h.1, h.2]
    have h_step_23114 : (aux_sym_9563 k.1 : ℝ) ≤ q k.1 := by
      have h1 : (1 : ℝ) ≤ q' k.1 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have h2 : (1 : ℝ) ≤ (g.β * sc.T) ^ (2 * c') := one_le_pow₀ h_step_45884
      have h3 := h_step_48168 k.1 hk
      have h0 : (0 : ℝ) ≤ aux_sym_9563 k.1 := Nat.cast_nonneg _
      calc (aux_sym_9563 k.1 : ℝ) = aux_sym_9563 k.1 * 1 * 1 := by ring
        _ ≤ aux_sym_9563 k.1 * q' k.1 * (g.β * sc.T) ^ (2      * c') :=
          mul_le_mul (mul_le_mul_of_nonneg_left           h1 h0) h2 zero_le_one (by positivity)
        _ ≤ q k.1 := h3
    have aux_sym_2439 : (0 : ℝ) < q k.1 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have aux_sym_1930 : (0 : ℝ) < aux_sym_9563 k.1 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    calc H (R k) ≤ H (aux_sym_352 (X₁ k) (E k)) := aux_le_lem_9674 (hPl k) h_step_33053
      _ ≤ Real.log (Fintype.card (ZMod (q k.1) × ZMod (aux_sym_9563 k.1))) := log_card_le_lem_38 (hPl k)
      _ = Real.log (q k.1) + Real.log (aux_sym_9563 k.1) := by
          rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul aux_sym_2439.ne' aux_sym_1930.ne']
      _ ≤ z + z := add_le_add (hF.log_fld_15 k.1) ((Real.log_le_log aux_sym_1930 h_step_23114).trans (hF.log_fld_15 k.1))
      _ ≤ sc.T := by linarith
  have hip : -((((Fintype.card σ * N : ℕ) : ℝ)) * (100 * sc.e * sc.T)) ≤
      aux_sym_6129 y (aux_sym_9505 w.A.toAuxStruct53 fun ω k => R k ω) := by
    have e1 : aux_sym_9505 w.A.toAuxStruct53 (fun ω k => R k ω) =
        aux_sym_4518 Finset.univ (fun k => (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (R k)) := by
      rw [finset_eq_of_nnreal_lem _ h_step_21673 h_step_24145, one_smul]
    have aux_sym_5952 : ∀ k : σ × Fin N, ((J k.1).Y (zmodFinsetDef_18 ch X₁ E X' k)).aux_sym_181 = 0 ∧
        aux_sym_34 (aux_sym_352 (X₁ k) (aux_sym_352 (E k) (X' k))) ((J k.1).Y (zmodFinsetDef_18 ch X₁ E X' k)) := fun k =>
      ⟨(J k.1).mean _ (h_step_45997 k), ((J k.1).fix _ (h_step_45997 k)).mono (hXY k)⟩
    rw [hy, e1, AuxNs1686.zmodNnrealDef_11, AuxNs1686.nnrealFinsetDef, (aux_sym_2044 hY aux_sym_5952 fun k => h_step_53513 k _ (h_step_24145 k) (h_step_3819 k) 1).2.2]
    have hc : ((Fintype.card σ * N : ℕ) : ℝ) = ∑ _k : σ × Fin N, (1 : ℝ) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hc, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [one_smul, one_mul]
    by_cases hk : k.1 ∈ ch
    · exact AuxNs1686.AuxNs3805.aux_le_lem_8864 w (J k.1) (h_step_45997 k) (h_step_24145 k) (h_step_51876 k hk)
    · have h_step_54914 : k.1 ∉ A j := fun h => hk (hA j h)
      have aux_sym_3783 : R k = fun _ => ((0 : ℕ), (0 : ℕ)) := funext fun ω => by simp [R, h_step_54914, hk]
      rw [aux_sym_3783, aux_eq_zero_lem_579, aux_eq_zero_lem_235]
      have := sc.aux_sym_1729
      nlinarith
  have aux_sym_9449 : 0 ≤ expDef_80 sc g := by
    unfold expDef_80
    have := g.fld_2271
    positivity
  have ht : expDef_80 sc g ≤ 2 * z * g.β := by
    unfold expDef_80
    have h1 : (sc.n : ℝ) * g.β ≤ z * g.β := mul_le_mul_of_nonneg_right hM.aux_sym_9024 g.fld_2271.le
    have h2 := hM.aux_sym_4968
    have h3 : (0 : ℝ) ≤ sc.n * g.β := by have := g.fld_2271; positivity
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by nlinarith [hM.fld_935, g.fld_2271])
      _ = 2 * z * g.β := by ring
  have he : sc.e * sc.T ^ 6 ≤ 1 := by
    have h_step_13241 : 0 < sc.T ^ c' := by positivity
    have h1 : sc.T ^ 6 ≤ sc.T ^ c' := pow_le_pow_right₀ (by linarith) hc'
    have h2 : sc.e * sc.T ^ c' ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hM.aux_sym_7415.1.1 h_step_13241.le
      rwa [inv_mul_cancel₀ h_step_13241.ne'] at this
    have := sc.aux_sym_1729
    nlinarith
  have hnum := aux_le_lem_8224 aux_sym_4786 (hM.fld_935.trans hM.aux_sym_7790) hM.aux_sym_7790 hST sc.aux_sym_1729.le he g.fld_2271.le ht
    (Nat.cast_nonneg (Fintype.card σ * N))
  have h_step_18853 : Loc fun ω k => U k ω := aux_lem_10195 h_step_40779
  have h_step_53012 : aux_sym_34 (fun ω k => U k ω) (cc • aux_sym_9505 w.A.toAuxStruct53 fun ω k => U k ω) :=
    (aux_lem_5172 _).1.smul _ _ (aux_sym_9660 h_step_18853)
  have hx0 : (cc • aux_sym_9505 w.A.toAuxStruct53 fun ω k => U k ω).aux_sym_181 = 0 := by
    rw [aux_sym_6440.aux_sym_1080, (aux_lem_13361 h_step_18853).aux_sym_181, mul_zero]
  have key := le_of_nnreal_lem_176 hI (Q j) h_step_23585.symm h_step_53012 hx0 hy0 cc
  have h_step_45617 : (cc : ℝ) = expDef_80 sc g := Real.coe_toNNReal _ aux_sym_9449
  have aux_sym_8976 : -(((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2)) ≤
      cc * aux_sym_6129 y (aux_sym_9505 w.A.toAuxStruct53 fun ω k => R k ω) := by
    rw [h_step_45617]
    have := mul_le_mul_of_nonneg_left hip aux_sym_9449
    nlinarith
  unfold AuxNs1686.auxDef_10495
  rw [h_step_7366, hcell]
  linarith

end aux_sym_10207
