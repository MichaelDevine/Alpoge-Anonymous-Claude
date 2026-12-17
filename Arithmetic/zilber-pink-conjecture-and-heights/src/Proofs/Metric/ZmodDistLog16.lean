module
public import Proofs.Metric.ZmodDistLogLe20
public import Proofs.Metric.DistNnrealFinset23
public import Proofs.Metric.DistNnrealLe18
public import Proofs.Finset.LogNnrealFinsetEq4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

def zmodDef_160 {q : ℕ} (P Ω v : ℕ) (X : aux_sym_1797 → ZMod q) : aux_sym_1797 → ZMod P × ZMod v :=
  aux_sym_352 (aux_sym_4713 P (aux_sym_1850 X)) (zmodDef_211 Ω v X)

variable (w : AuxNs1686) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

theorem dist_card_le_of_zmod_lem_7 (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, aux_sym_1797 → ZMod (q α)}
    (hX : AuxNs2909 fun ω α => X α ω) (P : Nat.Primes) (s : σ → ℝ≥0) {aux_sym_3442 z : ℝ} (hs : ∀ α, (s α : ℝ) ≤ aux_sym_3442)
    (hz : ∀ α, Real.log (q α) ≤ z) :
    dist ((w.A.pl P).aux_sym_344 (aux_sym_4646 w.A.toAuxStruct53 (fun α => zmodDef_160 P (Ω α) (v α) (X α)) s)) AuxNs423.o ^ 2 ≤
      aux_sym_3442 ^ 2 * Fintype.card σ * z := by
  have hI : AuxNs2970 fun α => zmodDef_160 P (Ω α) (v α) (X α) := of_zmod_lem_129 (P : ℕ) hX
  have h_step_45997 : ∀ α, AuxNs2909 (X α) := (aux_iff_lem_1763.1 hX).1
  rw [(w.A.pl P).dist_eq_lem_21, aux_eq_lem_9758 (eq_zero_of_nnreal_lem_7 (A := w.A) hI.1 s), ← aux_sym_2604,
    eq_of_nnreal_lem_197 w.A.toAuxStruct53 ⟨2, by norm_num, by norm_num⟩ hI hI.1]
  have hH : ∀ α, H (zmodDef_160 P (Ω α) (v α) (X α)) ≤ z := by
    intro α
    have h1 : H (zmodDef_160 P (Ω α) (v α) (X α)) ≤ H (X α) :=
      aux_le_lem_9674 (h_step_45997 α).1 (fun ω ω' h => by simp [zmodDef_160, aux_sym_352, aux_sym_4713, aux_sym_1850, zmodDef_211, h])
    have h2 : H (X α) ≤ Real.log (q α) := by
      have h3 := log_card_le_lem_38 (h_step_45997 α).1
      rwa [ZMod.card] at h3
    exact h1.trans (h2.trans (hz α))
  calc ∑ α, (s α : ℝ) * s α * H (zmodDef_160 P (Ω α) (v α) (X α)) ≤ ∑ _α : σ, aux_sym_3442 ^ 2 * z := by
        refine Finset.sum_le_sum fun α _ => ?_
        have hs0 : (0 : ℝ) ≤ s α := (s α).2
        have h_step_8519 := aux_le_lem_8290 (zmodDef_160 P (Ω α) (v α) (X α))
        have hss : (s α : ℝ) * s α ≤ aux_sym_3442 ^ 2 := by nlinarith [hs α]
        calc (s α : ℝ) * s α * H (zmodDef_160 P (Ω α) (v α) (X α))
            ≤ aux_sym_3442 ^ 2 * H (zmodDef_160 P (Ω α) (v α) (X α)) := mul_le_mul_of_nonneg_right hss h_step_8519
          _ ≤ aux_sym_3442 ^ 2 * z := mul_le_mul_of_nonneg_left (hH α) (sq_nonneg _)
    _ = aux_sym_3442 ^ 2 * Fintype.card σ * z := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem log_sum_le_of_zmod_lem (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, aux_sym_1797 → ZMod (q α)}
    (hX : AuxNs2909 fun ω α => X α ω) (P : Nat.Primes) (s : σ → ℝ≥0) (r : ℝ≥0) :
    r * ∑ α, (s α : ℝ) * Real.log (v α) ≤
      (w.A.pl P).b (r • aux_sym_9505 w.A.toAuxStruct53 (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω))
        ((w.A.pl P).aux_sym_344 (aux_sym_4646 w.A.toAuxStruct53 (fun α => zmodDef_160 P (Ω α) (v α) (X α)) s)) := by
  have hI : AuxNs2970 fun α => zmodDef_160 P (Ω α) (v α) (X α) := of_zmod_lem_129 (P : ℕ) hX
  have h_step_45997 : ∀ α, AuxNs2909 (X α) := (aux_iff_lem_1763.1 hX).1
  have h_step_51990 : AuxNs2970 fun α => zmodDef_211 (Ω α) (v α) (X α) :=
    aux_lem_30452 hI (fun α (p : ZMod (P : ℕ) × ZMod (v α)) => p.2)
  have h_step_41594 : aux_sym_9505 w.A.toAuxStruct53 (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω) =
      aux_sym_4518 Finset.univ fun β => (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω β) (v β) (X β)) :=
    (aux_eq_lem_4154 w.A.toAuxStruct53 h_step_51990 h_step_51990.1).symm
  have h_step_5092 : (aux_sym_9505 w.A.toAuxStruct53 (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω)).aux_sym_181 = 0 := by
    rw [← aux_eq_lem_4154 w.A.toAuxStruct53 h_step_51990 h_step_51990.1]
    exact eq_zero_of_nnreal_lem_7 h_step_51990.1 1
  have h_step_2030 : ∀ α, Real.log (v α) ≤ aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω))
      (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_160 P (Ω α) (v α) (X α))) := by
    intro α
    rw [h_step_41594, aux_sym_876]
    refine le_trans ?_ (sum_lem_175 _ Finset.univ _)
    rw [Finset.sum_eq_single α]
    · rw [one_smul, aux_eq_lem_981 (Z' := zmodDef_211 (Ω α) (v α) (X α)) (hI.1 α) (fun ω ω' h => congrArg Prod.snd h),
        log_card_eq_lem_8 (of_zmod_lem_274 (hq α) (h_step_45997 α)), ZMod.card]
    · intro β _ hβ
      rw [one_smul, aux_sym_876]
      exact aux_eq_zero_lem_1258 w.A.toAuxStruct53 hI hβ Prod.snd
    · intro h
      exact absurd (Finset.mem_univ α) h
  have hb := (w.A.pl P).aux_sym_1544 r 0 (aux_sym_9505 w.A.toAuxStruct53 fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω)
    ((w.A.pl P).aux_sym_344 (aux_sym_4646 w.A.toAuxStruct53 (fun α => zmodDef_160 P (Ω α) (v α) (X α)) s))
  rw [aux_sym_6440.aux_eq_lem_6083] at hb
  rw [hb]
  refine mul_le_mul_of_nonneg_left ?_ r.2
  have aux_sym_9715 := ((w.A.pl P).dist_eq_zero_lem_4 (aux_sym_9505 w.A.toAuxStruct53 fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω)
    (aux_sym_4646 w.A.toAuxStruct53 (fun α => zmodDef_160 P (Ω α) (v α) (X α)) s)).1
  rw [aux_eq_lem_9758 h_step_5092, aux_eq_lem_9758 (eq_zero_of_nnreal_lem_7 (A := w.A) hI.1 s)] at aux_sym_9715
  refine le_trans ?_ aux_sym_9715
  unfold aux_sym_4646
  refine le_trans ?_ (sum_lem_175 _ _ _)
  refine Finset.sum_le_sum fun α _ => ?_
  rw [eq_of_nnreal_lem_359]
  exact mul_le_mul_of_nonneg_left (h_step_2030 α) (s α).2

theorem le_of_zmod_nnreal_lem_28 {X : ∀ α, aux_sym_1797 → ZMod (q α)} (P : Nat.Primes) (s t : σ → ℝ≥0) (aux_sym_3442 : ℝ≥0)
    (hst : s = aux_sym_3442 • t) (y : w.A.M.F) {K : ℝ}
    (hK : aux_sym_6129 (w.A.auxDef_6224 P y).aux_sym_2728 (w.A.auxDef_6224 P (aux_sym_4646 w.A.toAuxStruct53 (fun α => zmodDef_160 P (Ω α) (v α) (X α)) t)).aux_sym_2728
      ≤ K) :
    (w.A.pl P).b y ((w.A.pl P).aux_sym_344 (aux_sym_4646 w.A.toAuxStruct53 (fun α => zmodDef_160 P (Ω α) (v α) (X α)) s)) ≤
      aux_sym_3442 * K + 2 * aux_sym_2804 y.aux_sym_2728 := by
  have hs : aux_sym_4646 w.A.toAuxStruct53 (fun α => zmodDef_160 P (Ω α) (v α) (X α)) s =
      aux_sym_3442 • aux_sym_4646 w.A.toAuxStruct53 (fun α => zmodDef_160 P (Ω α) (v α) (X α)) t := by
    rw [hst, eq_of_nnreal_lem_318]
  rw [hs]
  calc _ ≤ aux_sym_3442 * aux_sym_6129 (w.A.auxDef_6224 P y).aux_sym_2728
          (w.A.auxDef_6224 P (aux_sym_4646 w.A.toAuxStruct53 (fun α => zmodDef_160 P (Ω α) (v α) (X α)) t)).aux_sym_2728 + 2 * aux_sym_2804 y.aux_sym_2728 :=
        le_of_nnreal_lem_67 (aux_lem_28721 w.A) P y _ aux_sym_3442
    _ ≤ aux_sym_3442 * K + 2 * aux_sym_2804 y.aux_sym_2728 := by gcongr

theorem log_nnreal_le_of_zmod_lem (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (aux_sym_1797 → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, AuxNs2909 X → (S α X).aux_sym_181 = 0) {X : ∀ α, aux_sym_1797 → ZMod (q α)} (hX : AuxNs2909 fun ω α => X α ω)
    (P : Nat.Primes) (s t : σ → ℝ≥0) (aux_sym_3442 : ℝ≥0) (hst : s = aux_sym_3442 • t) (ht : ∀ α, t α ≤ 1) (r : ℕ) (hr : 1 ≤ r)
    {T τ σ₀ κ₁ κ₂ : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ)
    (h_step_38468 : τ ≤ 1 / 4) (hnorm : ∀ α, aux_sym_2804 (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : aux_sym_1797 → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ (2 * r : ℕ) * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (aux_sym_76 (X α) (κ ∘ Z)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) (S α (X α) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : aux_sym_1797 → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ aux_sym_6129 (S α (X α)) (aux_sym_9505 w.A.toAuxStruct53 Z))
    (h_step_19489 : ∀ α, aux_sym_6129 (S α (X α)) (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) ≤ κ₂) :
    (w.A.pl P).b (aux_sym_4518 Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω))
        ((w.A.pl P).aux_sym_344 (aux_sym_4646 w.A.toAuxStruct53 (fun α => zmodDef_160 P (Ω α) (v α) (X α)) s)) ≤
      ∑ α, (s α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) +
        aux_sym_3442 * (Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * aux_sym_2300 (2 * τ) T))) +
        2 * aux_sym_2804 (aux_sym_4518 Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω)).aux_sym_2728 := by
  have h_step_45997 : ∀ α, AuxNs2909 (X α) := (aux_iff_lem_1763.1 hX).1
  have hI : AuxNs2970 fun α => zmodDef_160 P (Ω α) (v α) (X α) := of_zmod_lem_129 (P : ℕ) hX
  have h_step_51990 : AuxNs2970 fun α => zmodDef_211 (Ω α) (v α) (X α) :=
    aux_lem_30452 hI (fun α (p : ZMod (P : ℕ) × ZMod (v α)) => p.2)
  have hcap := log_nnreal_le_of_zmod_lem_3 w hq S hS hS0 hX P t ht (2 * r) (by omega) hT hτ h_step_38468 hnorm hshift hpos h_step_19489
  have hy0 : (aux_sym_4518 Finset.univ (fun α => S α (X α)) ⊞₂
      ((2 * r : ℕ) : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω)).aux_sym_181 = 0 := by
    rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_9833.of_finset_lem_230, aux_sym_6440.aux_sym_1080, ← aux_eq_lem_4154 w.A.toAuxStruct53 h_step_51990 h_step_51990.1,
      eq_zero_of_nnreal_lem_7 h_step_51990.1 1, Finset.sum_eq_zero fun α _ => hS0 α (X α) (h_step_45997 α)]
    simp
  have hK := le_of_zmod_nnreal_lem_28 w (X := X) P s t aux_sym_3442 hst
    (aux_sym_4518 Finset.univ (fun α => S α (X α)) ⊞₂
      ((2 * r : ℕ) : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω))
    (K := ∑ α, (t α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) +
        Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * aux_sym_2300 (2 * τ) T))) (by
      rw [← aux_sym_4249.aux_sym_1256.Lift.aux_eq_lem_12875, ← aux_sym_4249.aux_sym_1256.Lift.aux_eq_lem_12875, aux_eq_lem_9758 hy0, aux_eq_lem_9758 (eq_zero_of_nnreal_lem_7 (A := w.A) hI.1 t),
        eq_of_nnreal_lem_370 w P hI hI.1 t]
      exact hcap)
  refine hK.trans (le_of_eq ?_)
  have hs' : ∀ α, (s α : ℝ) = aux_sym_3442 * t α := fun α => by rw [hst]; simp [Pi.smul_apply, smul_eq_mul]
  simp only [hs']
  rw [mul_add, Finset.mul_sum]
  simp only [mul_assoc]

end aux_sym_9833
