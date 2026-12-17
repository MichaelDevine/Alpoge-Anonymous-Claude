module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureLogSqrtLe7
public import Proofs.Measure.MeasureDistLog10
public import Proofs.Measure.MeasureMatrixZmodEq13
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Metric.DistNnrealFinset19

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureZmodNs25

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

theorem aux_eq_lem_3771 {T : ℝ} (hT : 0 ≤ T) (a : ℝ) : (T ^ a) ^ 2 = T ^ (2 * a) := by
  rw [← Real.rpow_natCast (T ^ a) 2, ← Real.rpow_mul hT]
  congr 1
  push_cast
  ring

theorem aux_le_lem_2259 {T L : ℝ} (hT : 1 ≤ T) (h_step_14704 : 0 ≤ L) (hL : 2 * L ≤ T ^ (1 / 1000 : ℝ)) :
    (T ^ (-((1 / 3 : ℝ) ^ 6))) ^ 2 * L ≤ (T ^ (-((1 / 3 : ℝ) ^ 7))) ^ 2 := by
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le one_pos hT
  rw [aux_eq_lem_3771 aux_sym_4786.le, aux_eq_lem_3771 aux_sym_4786.le]
  have hL' : L ≤ T ^ (1 / 1000 : ℝ) := by
    have := Real.rpow_nonneg aux_sym_4786.le (1 / 1000 : ℝ)
    linarith
  calc T ^ (2 * -((1 / 3 : ℝ) ^ 6)) * L ≤ T ^ (2 * -((1 / 3 : ℝ) ^ 6)) * T ^ (1 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_left hL' (Real.rpow_nonneg aux_sym_4786.le _)
    _ = T ^ (2 * -((1 / 3 : ℝ) ^ 6) + 1 / 1000) := (Real.rpow_add aux_sym_4786 _ _).symm
    _ ≤ T ^ (2 * -((1 / 3 : ℝ) ^ 7)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

def logCardDef_4 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q aux_sym_4692 : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero aux_sym_4692] {R₀ : ℕ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 → sc.T ^ C * aux_sym_4692 ≤ Q → zc ≤ Real.log aux_sym_4692 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_step_38513 ≤ Real.log aux_sym_3342 → Real.log aux_sym_3342 ≤ US → 2 * Real.log aux_sym_3342 ≤ sc.T ^ (1 / 1000 : ℝ) → h_step_38513 ≤ Real.log Q →
    aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
      ∀ (B' : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) (Z : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692),
        AuxNs2909 (fun o => (B' o, Z o)) →
          aux_sym_6129 ((auxDef_9483 h Q R₀ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodDef_292 (B' o) (Z o)))
                   (aux_sym_9505 w.A.toAuxStruct53 B') ≤
            C * aux_sym_7357.aux_decl_302 sc 7 * (Fintype.card (aux_sym_4585 Φ β r) : ℝ)

theorem aux_lem_31130 : logCardDef_4 := by
  classical
  obtain ⟨c₁, hK1⟩ := AuxNs1422.log_sqrt_le_lem_62
  obtain ⟨c₂, hK2⟩ := AuxNs1422.sqrt_nnreal_le_lem_3
  obtain ⟨c₃, C₃, h_step_2971⟩ := AuxNs1422.zmod_log_le_lem_7
  refine ⟨max c₁ (max c₂ c₃), max C₃ 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q aux_sym_4692 _ _ _ R₀ hN hR h_step_31429 h_step_4739 aux_sym_1439 hY h_step_1110 h_step_43926 h_step_31031 h_step_46474
    hR₁ hR₂ J B' Z hu
  have hR1 := hR.mono (le_max_left c₁ (max c₂ c₃))
  have h_step_2433 := hR.mono ((le_max_left c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have h_step_49090 := hR.mono ((le_max_right c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have hS : AuxNs1422.AuxNs6424 β r sc h_step_38513 US aux_sym_3342 Q := ⟨h_step_31429, h_step_1110, h_step_43926, h_step_31031, hY⟩
  have h_step_38119 : sc.T ^ C₃ * aux_sym_4692 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (le_max_left _ _))
      (Nat.cast_nonneg _)) h_step_4739
  obtain ⟨aux_sym_2506, h_step_36052⟩ := hK1 hN hR1 h_step_1110 h_step_43926 J
  have hB := hK2 hN h_step_2433 hS hR₁ hR₂ J aux_sym_2506 h_step_36052
  set sQ := AuxNs1422.auxDef_13167 β r Φ Q with h_step_1917
  set sq := AuxNs1422.auxDef_13167 β r Φ aux_sym_4692 with hsq
  have hpi : AuxNs2909 (fun o (α : Φ × Fin (r + 1)) => (sQ (B' o) α, sq (Z o) α)) :=
    AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 ((sQ.prodCongr sq).trans
      (Equiv.arrowProdEquivProdArrow (Φ × Fin (r + 1)) (fun _ => aux_sym_5838.Box fun _ : Unit × Fin (aux_sym_637 β r + 1) => Q)
        (fun _ => aux_sym_5838.Box fun _ : Unit × Fin (aux_sym_637 β r + 1) => aux_sym_4692)).symm)) _ hu
  obtain ⟨h_step_51652, hind⟩ := (aux_iff_lem_1763 (E := fun α o => (sQ (B' o) α, sq (Z o) α))).1 hpi
  obtain ⟨hB', -, -⟩ := aux_sym_3104.1 hu
  have hsB : AuxNs2909 fun o => sQ (B' o) := AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 sQ) _ hB'
  obtain ⟨h_step_26539, h_step_34488⟩ := (aux_iff_lem_1763 (E := fun α o => sQ (B' o) α)).1 hsB
  have hX : AuxNs2909 fun o => zmodDef_292 (B' o) (Z o) := AuxNs207.aux_lem_24513 AuxNs124.aux_lem_29417 _ hu
  set F := aux_sym_9505 w.A.toAuxStruct53 B' with hF
  have h_step_46593 : aux_sym_9505 w.A.toAuxStruct53 (fun o => sQ (B' o)) = F := by
    have hk : Setoid.ker (fun o => sQ (B' o)) = Setoid.ker B' :=
      Setoid.ext fun a b => by
        show sQ (B' a) = sQ (B' b) ↔ B' a = B' b
        exact sQ.injective.eq_iff
    rw [hF]
    unfold aux_sym_9505
    rw [hk]
  have hFf : aux_sym_4518 Finset.univ (fun α => aux_sym_9505 w.A.toAuxStruct53 (fun o => sQ (B' o) α)) = F := by
    rw [aux_sym_9833.finset_eq_lem_162 w.A h_step_34488 fun α => (h_step_26539 α).1]
    exact h_step_46593
  set x : Φ × Fin (r + 1) → w.A.M.F := fun α =>
    (AuxNs1422.aux_sym_7739 h η β r k₀ Q aux_sym_2506 α).Y fun o => zmodDef_292 (sQ (B' o) α) (sq (Z o) α) with hx
  set f : Φ × Fin (r + 1) → w.A.M.F := fun α => aux_sym_9505 w.A.toAuxStruct53 (fun o => sQ (B' o) α) with hf
  have hxc : ∀ α, x α ∈ auxDef_11741 w.A (fun o => (sQ (B' o) α, sq (Z o) α)) := fun α => by
    have h_step_36029 : AuxNs2909 fun o => zmodDef_292 (sQ (B' o) α) (sq (Z o) α) :=
      AuxNs207.aux_lem_24513 AuxNs124.aux_lem_29417 _ (h_step_51652 α)
    exact ⟨((AuxNs1422.aux_sym_7739 h η β r k₀ Q aux_sym_2506 α).fix _ h_step_36029).mono
        (aux_sym_1069.aux_lem_24822 (fun o => (sQ (B' o) α, sq (Z o) α)) fun p => zmodDef_292 p.1 p.2),
      (AuxNs1422.aux_sym_7739 h η β r k₀ Q aux_sym_2506 α).mean _ h_step_36029⟩
  have hfc : ∀ α, f α ∈ auxDef_11741 w.A (fun o => (sQ (B' o) α, sq (Z o) α)) := fun α =>
    ⟨(aux_sym_9660 (h_step_26539 α).1).mono (aux_sym_1069.aux_lem_24822 (fun o => (sQ (B' o) α, sq (Z o) α)) Prod.fst),
      AuxNs207.aux_eq_zero_lem_1193 _ (h_step_26539 α).1⟩
  have hsplit : aux_sym_6129 (aux_sym_4518 Finset.univ x) F = ∑ α, aux_sym_6129 (x α) (f α) := by
    rw [← hFf]
    exact aux_sym_7357.aux_sym_7504.finset_sum_eq_lem_75 hind hxc hfc
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN'
  set M : ℕ := Fintype.card (aux_sym_4585 Φ β r) with hM
  have h_step_40939 : 0 ≤ aux_sym_7357.aux_decl_302 sc 7 := Real.rpow_nonneg (by linarith) _
  have h_step_24773 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := Real.rpow_nonneg (by linarith) _
  have h_step_26231 : aux_sym_6129 (aux_sym_4518 Finset.univ x) F ≤ N * aux_sym_7357.aux_decl_302 sc 7 := by
    rw [hsplit]
    calc ∑ α, aux_sym_6129 (x α) (f α) ≤ ∑ _α : Φ × Fin (r + 1), aux_sym_7357.aux_decl_302 sc 7 :=
          Finset.sum_le_sum fun α _ => h_step_2971 hN h_step_49090 hS h_step_46474 h_step_38119 aux_sym_1439 aux_sym_2506 α (fun o => sQ (B' o) α)
            (fun o => sq (Z o) α) (h_step_51652 α)
      _ = N * aux_sym_7357.aux_decl_302 sc 7 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG : (AuxNs207.aux_sym_254 (AuxNs1422.auxDef_13167 β r Φ Q) (AuxNs207.aux_lem_18682 (AuxNs1422.auxDef_13167 β r Φ Q))
      (AuxStruct302.aux_decl_151 fun α => AuxNs1422.aux_sym_7739 h η β r k₀ Q aux_sym_2506 α)).Y (fun o => zmodDef_292 (B' o) (Z o)) = aux_sym_4518 Finset.univ x := rfl
  have hd := hB _ hX
  rw [hG] at hd
  have habs := abs_le.1 (aux_sym_10020.aux_le_lem_3977 F
    ((auxDef_9483 h Q R₀ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodDef_292 (B' o) (Z o)))
    (aux_sym_4518 Finset.univ x))
  rw [aux_sym_876 F, aux_sym_876 F] at habs
  have h_step_18664 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have h_step_35626 : aux_sym_2804 F ^ 2 = (M : ℝ) * Real.log Q := by
    rw [hF, aux_eq_lem_12804 (W := w.A.toAuxStruct53) hB'.1, AuxNs2909.H hB', Fintype.card_pi]
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [Nat.cast_pow, Real.log_pow]
  have h_step_40299 : (Q : ℝ) ≤ aux_sym_3342 := by
    have a := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := aux_sym_637 β r)
    have b : (1 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (aux_sym_637 β r) : (0 : ℝ) ≤ _)]
    have c := one_le_pow₀ aux_sym_9572 (n := 10)
    exact le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) c)) h_step_31429
  have h_step_14704 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have hL : 2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by linarith [Real.log_le_log h_step_18664 h_step_40299]) h_step_31031
  have hnum := aux_le_lem_2259 aux_sym_9572 h_step_14704 hL
  have hM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ M := by exact_mod_cast h0
      nlinarith
  have h_step_14260 : aux_sym_7357.aux_decl_302 sc 6 * aux_sym_2804 F ≤ aux_sym_7357.aux_decl_302 sc 7 * M := by
    have ha : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 * aux_sym_2804 F := mul_nonneg h_step_24773 (aux_sym_6881 _)
    have hb : 0 ≤ aux_sym_7357.aux_decl_302 sc 7 * M := mul_nonneg h_step_40939 (Nat.cast_nonneg _)
    refine (pow_le_pow_iff_left₀ ha hb two_ne_zero).1 ?_
    rw [mul_pow, h_step_35626, mul_pow]
    have h7 : 0 ≤ aux_sym_7357.aux_decl_302 sc 7 ^ 2 := sq_nonneg _
    calc aux_sym_7357.aux_decl_302 sc 6 ^ 2 * ((M : ℝ) * Real.log Q) = (M : ℝ) * (aux_sym_7357.aux_decl_302 sc 6 ^ 2 * Real.log Q) := by ring
      _ ≤ (M : ℝ) * aux_sym_7357.aux_decl_302 sc 7 ^ 2 := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg _)
      _ ≤ aux_sym_7357.aux_decl_302 sc 7 ^ 2 * (M : ℝ) ^ 2 := by nlinarith
  have hNM : (N : ℝ) ≤ M := by
    have : N ≤ M := by
      simp only [hN', hM, Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact_mod_cast this
  have hdn : aux_sym_2804 F * dist ((auxDef_9483 h Q R₀ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodDef_292 (B' o) (Z o)))
      (aux_sym_4518 Finset.univ x) ≤ aux_sym_7357.aux_decl_302 sc 6 * aux_sym_2804 F := by
    rw [mul_comm (aux_sym_7357.aux_decl_302 sc 6)]
    exact mul_le_mul_of_nonneg_left hd (aux_sym_6881 _)
  have hC : 2 * (aux_sym_7357.aux_decl_302 sc 7 * M) ≤ max C₃ 2 * aux_sym_7357.aux_decl_302 sc 7 * M := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg h_step_40939 (Nat.cast_nonneg _))
  have hNe : (N : ℝ) * aux_sym_7357.aux_decl_302 sc 7 ≤ aux_sym_7357.aux_decl_302 sc 7 * M := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hNM h_step_40939
  linarith [habs.2]

end aux_sym_10207.AuxNs200.MeasureZmodNs25
