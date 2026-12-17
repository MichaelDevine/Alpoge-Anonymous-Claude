module
public import Proofs.Metric.DistLogNnreal11
public import Proofs.ZMod.Zmod5
public import Proofs.Metric.DistSqrtNnrealLe2
public import Proofs.Metric.ZmodDistLog12
public import Proofs.Metric.DistNnrealFinsetEq13
public import Proofs.Metric.DistNnrealFinsetEq15
public import Proofs.Metric.DistNnrealFinsetEq7

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs1182
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833

variable {K : Type} [Field K] (W : AuxStruct53 K) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (v α)]

theorem finset_card_le_of_zmod_lem_9 (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, aux_sym_1797 → ZMod (q α)} (hX : AuxNs2909 fun ω α => X α ω)
    (P : Nat.Primes) (aux_sym_2891 : σ → ℝ≥0) (hsi : ∀ α, aux_sym_2891 α ≤ 1) {T : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) :
    aux_sym_2804 (aux_sym_4518 Finset.univ fun α => aux_sym_2891 α • aux_sym_9505 W (aux_sym_352 (aux_sym_4713 (P : ℕ) (aux_sym_1850 (X α))) (zmodDef_211 (Ω α) (v α) (X α)))) ≤
      √((Fintype.card σ : ℝ) * T) := by
  have hP : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have hI := of_zmod_lem_129 (Ω := Ω) (v := v) (P : ℕ) hX
  have h_step_14397 : (aux_sym_4518 Finset.univ fun α => aux_sym_2891 α • aux_sym_9505 W (aux_sym_352 (aux_sym_4713 (P : ℕ) (aux_sym_1850 (X α))) (zmodDef_211 (Ω α) (v α) (X α)))) =
      aux_sym_4646 W (fun α => aux_sym_352 (aux_sym_4713 (P : ℕ) (aux_sym_1850 (X α))) (zmodDef_211 (Ω α) (v α) (X α))) aux_sym_2891 := rfl
  have hsq : aux_sym_2804 (aux_sym_4646 W (fun α => aux_sym_352 (aux_sym_4713 (P : ℕ) (aux_sym_1850 (X α))) (zmodDef_211 (Ω α) (v α) (X α))) aux_sym_2891) ^ 2 ≤
      (Fintype.card σ : ℝ) * T := by
    rw [← aux_sym_2604, eq_of_nnreal_lem_197 W hK hI hI.1]
    rw [show (Fintype.card σ : ℝ) * T = ∑ _α : σ, T by simp]
    refine Finset.sum_le_sum fun α _ => ?_
    have h_step_508 : v α ≤ q α := by
      rw [hq α]
      have : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero this)
    have hH : H (aux_sym_352 (aux_sym_4713 (P : ℕ) (aux_sym_1850 (X α))) (zmodDef_211 (Ω α) (v α) (X α))) ≤ T := by
      refine (log_card_le_lem_38 (hI.1 α)).trans (le_trans ?_ (hT α))
      rw [Fintype.card_prod, ZMod.card, ZMod.card]
      have h0 : (0 : ℝ) < (P : ℕ) * v α := by
        have := NeZero.pos (v α); have := P.2.pos; positivity
      push_cast
      apply Real.log_le_log h0
      have : (v α : ℝ) ≤ q α := by exact_mod_cast h_step_508
      have : (0 : ℝ) ≤ (P : ℕ) := by positivity
      nlinarith
    have aux_sym_4786 : 0 ≤ T := by
      refine le_trans (Real.log_nonneg ?_) (hT α)
      have := NeZero.pos (q α); have := P.2.pos
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hs0 : (0 : ℝ) ≤ aux_sym_2891 α := (aux_sym_2891 α).2
    have hs1 : (aux_sym_2891 α : ℝ) ≤ 1 := by exact_mod_cast hsi α
    have : (aux_sym_2891 α : ℝ) * aux_sym_2891 α ≤ 1 := by nlinarith
    nlinarith
  rw [h_step_14397]
  exact Real.le_sqrt_of_sq_le hsq

theorem dist_finset_le_of_zmod_lem_4 (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, aux_sym_1797 → ZMod (q α)} (P : Nat.Primes) {n : ℕ}
    {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod (P : ℕ)} (h_step_16836 : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) aux_sym_7418)) (aux_sym_2891 : σ → ℝ≥0)
    (hsi : ∀ α, aux_sym_2891 α ≤ 1) {T τ : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ)
    (h_step_38468 : τ ≤ 1 / 4) (k : Fin n) (g : ↥auxDef_4947)
    (hg : (∀ α, aux_decl_574 g (X α) = aux_sym_76 (X α) fun ω => ((aux_sym_7418 ω k α).val : ℤ)) ∧ aux_decl_574 g aux_sym_7418 = aux_sym_7418) :
    dist (g • aux_sym_4518 Finset.univ fun α => aux_sym_2891 α • aux_sym_9505 W (aux_sym_352 (aux_sym_4713 (P : ℕ) (aux_sym_1850 (X α))) (zmodDef_211 (Ω α) (v α) (X α))))
      (aux_sym_4518 Finset.univ fun α => aux_sym_2891 α • aux_sym_9505 W (aux_sym_352 (zmodDef_287 (P : ℕ) n Ω v X aux_sym_7418 (.inl (k, α)))
        (zmodDef_287 (P : ℕ) n Ω v X aux_sym_7418 (.inr α)))) ≤ √(Fintype.card σ : ℝ) * (2 * aux_sym_2300 (2 * τ) T) := by
  have hP : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  classical
  obtain ⟨h_step_45997, h_step_29740, h_step_43255⟩ := aux_sym_3104.mp h_step_16836
  obtain ⟨h_step_5195, hXI⟩ := aux_iff_lem_1763.mp h_step_45997
  set aux_sym_9454 : σ → aux_sym_1797 → ℤ := fun α ω => ((aux_sym_7418 ω k α).val : ℤ) with h_step_7449
  set Z : ∀ α, aux_sym_1797 → ZMod (P : ℕ) × ZMod (v α) := fun α => aux_sym_352 (aux_sym_4713 (P : ℕ) (aux_sym_1850 (aux_sym_76 (X α) (aux_sym_9454 α))))
    (zmodDef_211 (Ω α) (v α) (aux_sym_76 (X α) (aux_sym_9454 α))) with aux_sym_5944
  set Z' : ∀ α, aux_sym_1797 → ZMod (P : ℕ) × ZMod (v α) := fun α => aux_sym_352 (zmodDef_287 (P : ℕ) n Ω v X aux_sym_7418 (.inl (k, α)))
    (zmodDef_287 (P : ℕ) n Ω v X aux_sym_7418 (.inr α)) with hZ'
  have h_step_7938 := of_zmod_lem_73 h_step_16836
  have h_step_5212 : AuxNs2970 fun α => aux_sym_352 (Z α) (Z' α) := by
    refine AuxNs2970.aux_lem_11121 h_step_7938 fun α => ?_
    intro ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : aux_sym_7418 ω k α = aux_sym_7418 ω' k α := congrFun h2 k
    simp only [aux_sym_5944, hZ', h_step_7449, aux_sym_352, zmodDef_287, aux_sym_76, aux_sym_4713, aux_sym_1850, zmodDef_211, h1, h3]
  have hL : ∀ α, Loc (Z α) := fun α => (h_step_5212.1 α).comp Prod.fst
  have hL' : ∀ α, Loc (Z' α) := fun α => (h_step_5212.1 α).comp Prod.snd
  have h_step_13826 : g • (aux_sym_4518 Finset.univ fun α => aux_sym_2891 α • aux_sym_9505 W (aux_sym_352 (aux_sym_4713 (P : ℕ) (aux_sym_1850 (X α))) (zmodDef_211 (Ω α) (v α) (X α)))) =
      aux_sym_4646 W Z aux_sym_2891 := by
    rw [eq_of_finset_lem_52]
    unfold aux_sym_4646
    refine congrArg _ (funext fun α => ?_)
    rw [smul_comm, aux_sym_7913 g ((of_zmod_lem_129 (Ω := Ω) (v := v) (P : ℕ) h_step_45997).1 α)]
    congr 2
    show aux_sym_352 (aux_sym_4713 (P : ℕ) (aux_sym_1850 (aux_decl_574 g (X α)))) (zmodDef_211 (Ω α) (v α) (aux_decl_574 g (X α))) = _
    rw [hg.1 α]
  rw [h_step_13826]
  have hd := dist_sum_le_of_nnreal_lem W hK h_step_5212 hL hL' aux_sym_2891
  have h_step_508 : ∀ α, (Ω α : ℝ) ≤ q α ∧ (0 : ℝ) < Ω α := fun α => by
    have h_step_54887 : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
    refine ⟨?_, by exact_mod_cast Nat.pos_of_ne_zero h_step_54887⟩
    rw [hq α]; push_cast
    have : (1 : ℝ) ≤ v α := by exact_mod_cast NeZero.one_le
    have : (0 : ℝ) ≤ Ω α := by positivity
    nlinarith
  have hper : ∀ α, dist (aux_sym_9505 W (Z α)) (aux_sym_9505 W (Z' α)) ≤ 2 * aux_sym_2300 (2 * τ) T := by
    intro α
    have h_step_23585 : Indep (X α) (aux_sym_9454 α) :=
      Indep.mono h_step_43255 (fun ω ω' h => congrFun h α) (fun ω ω' h => by simp only [h_step_7449, h])
    have hB := zmod_le_lem_32 (P := (P : ℕ)) (h_step_5195 α) (aux_sym_9454 := aux_sym_9454 α)
      (fun ω => ⟨by positivity, by simp only [h_step_7449]; exact_mod_cast (aux_sym_7418 ω k α).val_lt⟩)
    have hC := zmod_le_lem_14 (hq α) (h_step_5195 α) h_step_23585 (B := (P : ℕ))
      (fun ω => ⟨by positivity, by simp only [h_step_7449]; exact_mod_cast (aux_sym_7418 ω k α).val_lt⟩)
    have hpr : aux_sym_297 (fun ω => Z α ω ≠ Z' α ω) ≤ 2 * τ := by
      refine le_trans (AuxNs325.aux_le_lem_2945 fun ω h1 h2 h => ?_) (add_le_add hB hC) |>.trans ?_
      · apply h
        simp only [aux_sym_5944, hZ', aux_sym_352, zmodDef_287, zmodDef_211, Prod.mk.injEq]
        refine ⟨?_, not_not.mp h2⟩
        rw [not_not.mp h1]
        simp [h_step_7449]
      · have h1 : (P : ℝ) / q α ≤ (P : ℝ) / Ω α :=
          div_le_div_of_nonneg_left (by positivity) (h_step_508 α).2 (h_step_508 α).1
        linarith [hτ α]
    have aux_sym_5417 : Real.log (Fintype.card (ZMod (P : ℕ) × ZMod (v α)) : ℝ) ≤ T := by
      refine le_trans ?_ (hT α)
      rw [Fintype.card_prod, ZMod.card, ZMod.card]
      have h0 : (0 : ℝ) < (P : ℕ) * v α := by
        have := NeZero.pos (v α); have := P.2.pos; positivity
      push_cast
      apply Real.log_le_log h0
      have h_step_41200 : (v α : ℝ) ≤ q α := by
        rw [hq α]; push_cast
        have : (1 : ℝ) ≤ Ω α := by
          have := (h_step_508 α).2
          have h_step_54887 : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_step_54887
        have : (0 : ℝ) ≤ v α := by positivity
        nlinarith
      have : (0 : ℝ) ≤ (P : ℕ) := by positivity
      nlinarith
    exact dist_le_of_log_card_lem_3 W (hL α) (hL' α) hpr (by linarith) aux_sym_5417
  have hφ : 0 ≤ 2 * aux_sym_2300 (2 * τ) T := by unfold aux_sym_2300; positivity
  have hsq : dist (aux_sym_4646 W Z aux_sym_2891) (aux_sym_4646 W Z' aux_sym_2891) ^ 2 ≤ (Fintype.card σ : ℝ) * (2 * aux_sym_2300 (2 * τ) T) ^ 2 := by
    refine hd.trans ?_
    rw [show (Fintype.card σ : ℝ) * (2 * aux_sym_2300 (2 * τ) T) ^ 2 = ∑ _α : σ, (2 * aux_sym_2300 (2 * τ) T) ^ 2 by simp]
    refine Finset.sum_le_sum fun α _ => ?_
    have hs0 : (0 : ℝ) ≤ aux_sym_2891 α := (aux_sym_2891 α).2
    have hs1 : (aux_sym_2891 α : ℝ) ≤ 1 := by exact_mod_cast hsi α
    have aux_sym_6653 := dist_nonneg (x := aux_sym_9505 W (Z α)) (y := aux_sym_9505 W (Z' α))
    have h2 : dist (aux_sym_9505 W (Z α)) (aux_sym_9505 W (Z' α)) ^ 2 ≤ (2 * aux_sym_2300 (2 * τ) T) ^ 2 := pow_le_pow_left₀ aux_sym_6653 (hper α) 2
    have : (aux_sym_2891 α : ℝ) ^ 2 ≤ 1 := by nlinarith
    have : (0 : ℝ) ≤ dist (aux_sym_9505 W (Z α)) (aux_sym_9505 W (Z' α)) ^ 2 := by positivity
    nlinarith
  show dist (aux_sym_4646 W Z aux_sym_2891) (aux_sym_4646 W Z' aux_sym_2891) ≤ _
  rw [← Real.sqrt_sq hφ, ← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le hsq

theorem nnreal_finset_of_zmod_lem (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, aux_sym_1797 → ZMod (q α)}
    {P n : ℕ} [NeZero P] {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P} (h_step_16836 : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) aux_sym_7418))
    (aux_sym_2891 : σ → ℝ≥0) (hsi : ∀ α, aux_sym_2891 α ≤ 1) :
    aux_sym_4518 Finset.univ (fun k : Fin n => aux_sym_4518 Finset.univ fun α => aux_sym_2891 α • aux_sym_9505 W (aux_sym_352 (zmodDef_287 P n Ω v X aux_sym_7418 (.inl (k, α)))
        (zmodDef_287 P n Ω v X aux_sym_7418 (.inr α)))) ⊞₂
      aux_sym_4646 W (zmodDef_287 P n Ω v X aux_sym_7418) (Sum.elim (fun p => 1 - aux_sym_2891 p.2) fun α => (n : ℝ≥0) * (1 - aux_sym_2891 α)) =
      aux_sym_4646 W (zmodDef_287 P n Ω v X aux_sym_7418) (Sum.elim (fun _ => 1) fun _ => (n : ℝ≥0)) := by
  classical
  obtain ⟨hI, -, -⟩ := of_zmod_lem_265 hq h_step_16836
  have hL := hI.1
  have h_step_16059 : ∀ k α, aux_sym_2891 α • aux_sym_9505 W (aux_sym_352 (zmodDef_287 P n Ω v X aux_sym_7418 (.inl (k, α))) (zmodDef_287 P n Ω v X aux_sym_7418 (.inr α))) =
      aux_sym_4646 W (zmodDef_287 P n Ω v X aux_sym_7418) (aux_sym_2891 α • (Pi.single (.inl (k, α)) 1 + Pi.single (.inr α) 1)) := by
    intro k α
    rw [aux_eq_lem_14283 W hI hL (by simp), eq_of_nnreal_lem_318]
  simp_rw [h_step_16059, sum_eq_of_nnreal_finset_lem_13 W hK hI hL, ← aux_eq_lem_13344 W hK hI hL]
  congr 1
  funext i
  rcases i with ⟨k, α⟩ | α
  · simp [Finset.sum_apply, Pi.single_apply, ite_and, Finset.sum_ite_eq]
    exact add_tsub_cancel_of_le (hsi α)
  · simp [Finset.sum_apply, Pi.single_apply]
    rw [← mul_add, add_tsub_cancel_of_le (hsi α), mul_one]

theorem log_nnreal_of_zmod_lem (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, aux_sym_1797 → ZMod (q α)}
    {P n : ℕ} [NeZero P] {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P} (h_step_16836 : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) aux_sym_7418)) :
    aux_sym_2804 (aux_sym_4646 W (zmodDef_287 P n Ω v X aux_sym_7418) (Sum.elim (fun _ => 1) fun _ => (n : ℝ≥0))) ^ 2 =
      ∑ α, ((n : ℝ) * Real.log P + (n : ℝ) ^ 2 * Real.log (v α)) := by
  obtain ⟨hI, hu1, hu2⟩ := of_zmod_lem_265 hq h_step_16836
  rw [← aux_sym_2604, eq_of_nnreal_lem_197 W hK hI hI.1, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_comm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 : ∀ k, H (zmodDef_287 P n Ω v X aux_sym_7418 (.inl (k, α))) = Real.log P := fun k => by
    rw [(hu1 k α).H]; congr 1; exact_mod_cast ZMod.card P
  have h2 : H (zmodDef_287 P n Ω v X aux_sym_7418 (.inr α)) = Real.log (v α) := by
    rw [(hu2 α).H]; congr 1; exact_mod_cast ZMod.card (v α)
  simp only [Sum.elim_inl, Sum.elim_inr, h1, h2, NNReal.coe_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, NNReal.coe_natCast]
  ring

end aux_sym_9833.AuxNs1182
