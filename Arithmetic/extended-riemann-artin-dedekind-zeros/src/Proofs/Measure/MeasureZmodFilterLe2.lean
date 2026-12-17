module
public import Proofs.Measure.MeasureZmodFilter22
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnreal2
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureDistNnrealEq5
public import Proofs.Measure.MeasureFilterNnrealEq6
public import Proofs.Measure.MeasureZmodFilterLe23

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

set_option maxHeartbeats 800000 in
theorem nnreal_finset_le_lem_6 : ∃ C : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {κ m k N aux_sym_10933 N₁ : ℕ} [NeZero N]
    [NeZero aux_sym_10933] [NeZero N₁] {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {h_step_31778 : Finset (AuxStruct196 κ k → ℤ)} {ϖ : ℝ≥0} {R R₀ i₀ kl aux_sym_2565 : ℕ}
    {δ δ' o e S τ : ℝ}, aux_sym_7357.auxDef_12108 sc → k < m → 0 < ϖ → 100 / (ϖ : ℝ) ≤ o → S ≤ sc.T ^ (1 / 1000 : ℝ) →
    Function.Injective (finsetDef_400 𝓔 N) → Function.Injective (finsetDef_400 h_step_31778 aux_sym_10933) → h_step_31778.Nonempty →
    (∀ v, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))) (R / ϖ) o) →
    (∀ v, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (AuxNs207.nnreal_aux (nnrealDef_215 m k v) id (auxDef_66 (w := w) k v (finsetDef_400 h_step_31778 aux_sym_10933)))) (R / ϖ) o) →
    (∀ v, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) k v (finsetDef_400 h_step_31778 aux_sym_10933))) (R / ϖ) o) → 0 ≤ δ' → 0 ≤ δ → 0 ≤ e →
    (∀ v, Le (zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))
      (AuxNs207.nnreal_aux (nnrealDef_215 m k v) id (auxDef_66 (w := w) k v (finsetDef_400 h_step_31778 aux_sym_10933))) δ') →
    AuxNs207.AuxNs462 (aux_sym_2578 (w := w) 𝓔 N ϖ R) S (100 * m) e → 0 ≤ τ → τ ≤ 1 → ((κ * (k + 1) * N₁ : ℕ) : ℝ) ≤ τ * aux_sym_10933 →
    AuxNs207.AuxNs5581 (AuxStruct302.aux_sym_8746 (w := w) (Γ := aux_sym_8954 h_step_31778 aux_sym_10933) 1) (R₀ / ϖ) o →
    AuxNs207.aux_sym_7087 (aux_sym_10576 (w := w) h_step_31778 aux_sym_10933 ϖ R) (AuxNs207.nnreal_aux (5 * k : ℝ≥0) id (aux_sym_2578 h_step_31778 aux_sym_10933 ϖ R)) o →
    ∀ ζ : ∀ α : AuxStruct196 κ k, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
    Le (zmodFinsetDef_5 (𝓔 := h_step_31778) (N₁ := N₁)) (aux_sym_2578 (w := w) h_step_31778 aux_sym_10933 ϖ R)
      (AuxStruct302.smul (5 * k : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) δ →
    Le (auxDef_4222 (k := k) 𝓔 N (N₁ := N₁)) (aux_sym_2578 (w := w) 𝓔 N ϖ R)
      (AuxNs207.add (AuxStruct302.aux_sym_8746 ((m - k : ℕ) : ℝ≥0)) (AuxStruct302.smul ((4 * m + k : ℕ) : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)))
      (C * (δ + δ' + e + (m + 1) * o) + 100 * m * aux_sym_406 τ S) := by
  refine ⟨1000, ?_⟩
  intro w sc g κ m k N aux_sym_10933 N₁ _ _ _ 𝓔 h_step_31778 ϖ R R₀ i₀ kl aux_sym_2565 δ δ' o e S τ hT aux_sym_9143 hϖ h_step_20618 hS hinj h_step_23218 aux_sym_8036 h_step_35175 h_step_5718
    h_step_12718 aux_sym_5513 hδ he hle hM h_step_31128 hτ1 hτ hF h_step_55853 ζ hζ hsup
  have h_step_615 : (0 : ℝ) < ϖ := by exact_mod_cast hϖ
  have ho : 0 < o := lt_of_lt_of_le (by positivity) h_step_20618
  have aux_sym_2202 : AuxNs207.auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hL : ∀ i : Fin 3, Le (zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933)
      (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (auxDef_66 (w := w) m (aux_sym_1160 i) (finsetDef_400 𝓔 N)))
      (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (AuxNs207.nnreal_aux (nnrealDef_215 m k (aux_sym_1160 i)) id
        (auxDef_66 (w := w) k (aux_sym_1160 i) (finsetDef_400 h_step_31778 aux_sym_10933)))) (4 * δ') := by
    intro i
    refine AuxNs207.aux_lem_29511 (AuxNs207.aux_lem_6993 (hle _) _) ?_
    have hc : ((aux_sym_4323 (aux_sym_1160 i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [aux_sym_4323, aux_sym_1160] <;> norm_num
    exact mul_le_mul_of_nonneg_right hc aux_sym_5513
  have h1 : Le (zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933) (aux_sym_10576 (w := w) 𝓔 N ϖ R)
      (nnrealDef_221 ϖ R fun v => AuxNs207.nnreal_aux (nnrealDef_215 m k v) id (auxDef_66 (w := w) k v (finsetDef_400 h_step_31778 aux_sym_10933)))
      ((3 : ℝ≥0) * (4 * δ' + 20 * o + 100 / ϖ)) :=
    AuxNs207.aux_lem_6993 (AuxNs207.of_nnreal_lem_162 aux_sym_11033 aux_sym_2202 (by norm_num) hϖ hL (fun i => h_step_35175 _) (fun i => h_step_5718 _)) 3
  set ρ : Fin 3 → ℕ := ![0, 3 * (m - k), 3 * (m - k)] with hρ
  set z : Fin 3 → AuxStruct302 w (aux_sym_8954 h_step_31778 aux_sym_10933) := fun i =>
    AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (auxDef_66 (w := w) k (aux_sym_1160 i) (finsetDef_400 h_step_31778 aux_sym_10933)) with hz
  have h_step_8591 : ∀ i, AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (AuxNs207.nnreal_aux (nnrealDef_215 m k (aux_sym_1160 i)) id
      (auxDef_66 (w := w) k (aux_sym_1160 i) (finsetDef_400 h_step_31778 aux_sym_10933))) = AuxNs207.nnreal_aux (ρ i : ℝ≥0) id (z i) := by
    intro i
    rw [MeasureFilterNs11.eq_of_nnreal_lem_512]
    congr 1
    fin_cases i <;> simp [hρ, aux_sym_4323, nnrealDef_215, aux_sym_1160]
  have hN1 := aux_sym_10207.aux_sym_86.nnreal_sum_lem_6 aux_sym_11033 aux_sym_2202 (by norm_num) hϖ ρ z (fun i => h_step_12718 _)
    (fun i => by rw [← h_step_8591 i]; exact h_step_5718 _) hF
  have hsum : (∑ v, ρ v) = 6 * (m - k) := by
    simp [hρ, Fin.sum_univ_three]
    ring
  set s : ℝ := ∑ v, (ρ v : ℝ) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have h_step_52984 : s ≤ 6 * m := by
    have : s = ((∑ v, ρ v : ℕ) : ℝ) := by rw [hs]; push_cast; rfl
    rw [this, hsum]
    exact_mod_cast Nat.mul_le_mul_left 6 (Nat.sub_le m k)
  have h_step_30410 : (nnrealDef_221 ϖ R fun v => AuxNs207.nnreal_aux (nnrealDef_215 m k v) id (auxDef_66 (w := w) k v (finsetDef_400 h_step_31778 aux_sym_10933))) =
      AuxStruct302.smul 3 (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R fun i => AuxNs207.nnreal_aux (ρ i : ℝ≥0) id (z i)) := by
    show AuxStruct302.smul 3 (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i))
      (AuxNs207.nnreal_aux (nnrealDef_215 m k (aux_sym_1160 i)) id (auxDef_66 (w := w) k (aux_sym_1160 i) (finsetDef_400 h_step_31778 aux_sym_10933)))) = _
    simp only [h_step_8591]
  have h_step_6652 : aux_sym_10576 (w := w) h_step_31778 aux_sym_10933 ϖ R = AuxStruct302.smul 3 (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R z) := rfl
  have h_step_36023 : (3 : ℝ≥0) * (((∑ v, ρ v : ℕ) : ℝ≥0) / ((3 : ℕ) : ℝ≥0)) = ((6 * (m - k) : ℕ) : ℝ≥0) := by
    rw [hsum]
    apply NNReal.eq
    push_cast
    ring
  have h2 : AuxNs207.aux_sym_7087 (nnrealDef_221 ϖ R fun v => AuxNs207.nnreal_aux (nnrealDef_215 m k v) id (auxDef_66 (w := w) k v (finsetDef_400 h_step_31778 aux_sym_10933)))
      (AuxNs207.nnreal_aux ((6 * (m - k) : ℕ) : ℝ≥0) id (aux_sym_10576 (w := w) h_step_31778 aux_sym_10933 ϖ R))
      ((3 : ℝ≥0) * (10 * (1 + s) * o + 100 * (1 + s) / ϖ)) := by
    have := AuxNs207.aux_sym_7087.smul 3 hN1
    rw [MeasureFilterNs11.eq_of_nnreal_lem_512, h_step_36023, ← h_step_30410, ← h_step_6652] at this
    exact this
  have hd : ∃ d, m = k + d := ⟨m - k, by omega⟩
  obtain ⟨d, h_step_23904⟩ := hd
  have aux_sym_1068 : m - k = d := by omega
  have h3 : AuxNs207.aux_sym_7087 (AuxNs207.nnreal_aux ((6 * (m - k) : ℕ) : ℝ≥0) id (aux_sym_10576 (w := w) h_step_31778 aux_sym_10933 ϖ R))
      (AuxNs207.nnreal_aux ((5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0)) id (aux_sym_2578 (w := w) h_step_31778 aux_sym_10933 ϖ R)) o := by
    have := AuxNs207.aux_sym_7087.nnreal_aux ((6 * (m - k) : ℕ) : ℝ≥0) id h_step_55853
    rw [MeasureFilterNs11.eq_of_nnreal_lem_350] at this
    have hc : (5 * k : ℝ≥0) + ((6 * (m - k) : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0) := by
      rw [aux_sym_1068, h_step_23904]
      push_cast
      ring
    rw [hc] at this
    exact this
  have h_step_22908 : (0 : ℝ≥0) < 5 * m := by
    have : (0 : ℝ≥0) < m := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le k) aux_sym_9143
    positivity
  have h_step_26491 := MeasureFilterNs11.of_nnreal_lem_58 (5 * m : ℝ≥0) ((5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0)) h_step_22908 le_self_add
    (aux_sym_2578 (w := w) h_step_31778 aux_sym_10933 ϖ R)
  rw [add_tsub_cancel_left] at h_step_26491
  have h_step_42453 := MeasureFilterNs11.aux_lem_17280
    (AuxNs207.aux_sym_7087.aux_sym_1960 (5 * m : ℝ≥0) (MeasureFilterNs11.aux_lem_17280 h2 h3)) h_step_26491
  have h4 : Le (zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933) (aux_sym_2578 (w := w) 𝓔 N ϖ R)
      (AuxNs207.nnreal_aux ((m - k : ℕ) : ℝ≥0) id (aux_sym_2578 (w := w) h_step_31778 aux_sym_10933 ϖ R))
      ((3 : ℝ≥0) * (4 * δ' + 20 * o + 100 / ϖ) +
        2 * ((3 : ℝ≥0) * (10 * (1 + s) * o + 100 * (1 + s) / ϖ) + o + 0)) :=
    AuxNs207.aux_lem_32163 (AuxNs207.of_nnreal_lem_453 h1 (5 * m : ℝ≥0)) h_step_42453
  have hp : Le (zmodFinsetDef_5 (𝓔 := h_step_31778) (N₁ := N₁)) (AuxStruct302.aux_sym_8746 ((m - k : ℕ) : ℝ≥0) : AuxStruct302 w (aux_sym_8954 h_step_31778 aux_sym_10933))
      (AuxStruct302.aux_sym_8746 ((m - k : ℕ) : ℝ≥0) : AuxStruct302 w (AuxStruct196 κ k → ZMod N₁)) 0 := by
    have := AuxNs207.of_nnreal_lem_229 hsup.1 ((m - k : ℕ) : ℝ≥0) (id : aux_sym_8954 h_step_31778 aux_sym_10933 → aux_sym_8954 h_step_31778 aux_sym_10933)
      (id : (AuxStruct196 κ k → ZMod N₁) → (AuxStruct196 κ k → ZMod N₁)) (fun d a => zmodFinsetDef_5 a d) (fun d => (hsup.1 d).1)
      (fun a d => rfl) (w := w)
    rw [← MeasureFilterNs11.eq_of_nnreal_lem_216, ← MeasureFilterNs11.eq_of_nnreal_lem_216] at this
    exact this
  have h5 : Le (zmodFinsetDef_5 (𝓔 := h_step_31778) (N₁ := N₁)) (AuxNs207.nnreal_aux ((m - k : ℕ) : ℝ≥0) id (aux_sym_2578 (w := w) h_step_31778 aux_sym_10933 ϖ R))
      (AuxNs207.add (AuxStruct302.aux_sym_8746 ((m - k : ℕ) : ℝ≥0))
        (AuxStruct302.smul ((4 * m + k : ℕ) : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302))) (0 + δ) := by
    have := AuxNs207.aux_lem_278 (AuxNs207.aux_lem_398 hp hsup)
      (AuxStruct302.smul ((4 * (m - k) : ℕ) : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302))
    rw [MeasureFilterNs11.eq_of_nnreal_lem_84,
      ← MeasureFilterNs11.eq_of_nnreal_lem_30 ((m - k : ℕ) : ℝ≥0) (aux_sym_2578 (w := w) h_step_31778 aux_sym_10933 ϖ R)] at this
    have hc : (5 * k : ℝ≥0) + ((4 * (m - k) : ℕ) : ℝ≥0) = ((4 * m + k : ℕ) : ℝ≥0) := by
      rw [aux_sym_1068, h_step_23904]
      push_cast
      ring
    rw [hc] at this
    exact this
  have h_step_16526 : ∀ D : AuxStruct196 κ k → ZMod N₁, Function.Bijective fun a : aux_sym_8954 𝓔 N => auxDef_4222 (k := k) 𝓔 N a D := by
    intro D
    refine ⟨fun a b h => ?_, fun y => ⟨(y.1, fun α => y.2 α -
      (auxDef_4143 k (fun β => ((D β).val : ℤ)) α : ZMod N)), ?_⟩⟩
    · have h_step_48525 := congrArg Prod.fst h
      have h2' := congrArg Prod.snd h
      simp only [auxDef_4222] at h_step_48525 h2'
      exact Prod.ext h_step_48525 (funext fun α => add_right_cancel (congrFun h2' α))
    · simp [auxDef_4222]
  haveI : Nonempty (aux_sym_8954 h_step_31778 aux_sym_10933) := ⟨(⟨aux_sym_8036.choose, aux_sym_8036.choose_spec⟩, 0)⟩
  have hw := MeasureZmodNs8.zmod_finset_le_lem_7 (N := N) (N₁ := N₁) 𝓔 h_step_31778 hτ
  have hchain := AuxNs207.aux_lem_18612 h4 h5 h_step_16526 h_step_31128 hτ1 (by convert hw) hM
  refine AuxNs207.aux_lem_29511 hchain ?_
  have aux_sym_2347 : 100 * (1 + s) / (ϖ : ℝ) = (1 + s) * (100 / ϖ) := by ring
  have aux_sym_8407 : (1 + s) * (100 / (ϖ : ℝ)) ≤ (1 + s) * o := mul_le_mul_of_nonneg_left h_step_20618 (by linarith)
  have aux_sym_6691 : s * o ≤ 6 * m * o := mul_le_mul_of_nonneg_right h_step_52984 ho.le
  rw [aux_sym_2347]
  simp only [NNReal.coe_ofNat, Nat.cast_ofNat]
  nlinarith [aux_sym_8407, aux_sym_6691, h_step_20618, ho, hs0, hδ, aux_sym_5513, he]

end aux_sym_10207.AuxNs77
