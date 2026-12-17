module
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Ideal.IdealRingHom2
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.Measure.MeasureZmodDistLe78
public import Proofs.Measure.MeasureSubgroupEventually2
import Proofs.Measure.MeasurableMeasureIntegrableDefs4
import Proofs.Measure.MeasureFilterDistLe14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem aux_sym_4429 {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (y : w.W.M.F) : w.aux_sym_27 P y = w.auxDef_6224 (w.auxDef_7721 P hP) y := by
  simp [aux_sym_27, auxDef_7721, hP]

theorem dist_le_lem_245 (P : Nat.Primes) (y z : w.W.M.F) : dist (w.aux_sym_27 P y) (w.aux_sym_27 P z) ≤ dist y z := by
  by_cases hP : P ∈ w.aux_sym_5458
  · simp only [aux_sym_27, dif_pos hP]
    exact AuxStruct6.aux_lem_20003 _ _ y z
  · simp only [aux_sym_27, dif_neg hP, dist_self]
    exact dist_nonneg

theorem aux_sym_925 (P : Nat.Primes) (t : ℝ≥0) (y : w.W.M.F) : w.aux_sym_27 P (t • y) = t • w.aux_sym_27 P y := by
  by_cases hP : P ∈ w.aux_sym_5458
  · simp only [aux_sym_27, dif_pos hP, AuxStruct6.auxDef_6224]
    exact aux_sym_5890.eq_of_nnreal_lem_449 _ t y
  · simp only [aux_sym_27, dif_neg hP]
    simp

theorem aux_eq_lem_16332 (P : Nat.Primes) (y : w.W.M.F) : w.aux_sym_27 P y.aux_sym_2728 = (w.aux_sym_27 P y).aux_sym_2728 := by
  by_cases hP : P ∈ w.aux_sym_5458
  · simp only [aux_sym_27, dif_pos hP, AuxStruct6.auxDef_6224]
    exact aux_sym_5890.aux_eq_lem_12875 _ y
  · simp only [aux_sym_27, dif_neg hP]
    exact aux_sym_6440.aux_eq_zero_lem_1335.symm

theorem aux_sym_2057 (P : Nat.Primes) : w.aux_sym_27 P 0 = 0 := by
  by_cases hP : P ∈ w.aux_sym_5458
  · simp only [aux_sym_27, dif_pos hP, AuxStruct6.auxDef_6224]
    have h0 := aux_sym_5890.eq_of_nnreal_lem_449 (w.res ⟨⟨P, w.ι P hP⟩, w.fld_1709 P hP⟩) 0 (0 : w.W.M.F)
    simpa only [aux_sym_10020.nnreal_eq_zero_lem_2] using h0
  · simp only [aux_sym_27, dif_neg hP]

section h_step_21598
variable {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458)
include hP

theorem aux_eq_lem_7466 (g : auxDef_4947) (y : w.W.M.F) : w.aux_sym_27 P (g • y) = g • w.aux_sym_27 P y := by
  rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_22, w.aux_sym_4429 hP, w.aux_sym_4429 hP]
  exact AuxStruct6.aux_lem_31005 _ _ g y

theorem aux_lem_5077 (g : aux_sym_4202 aux_sym_247) (y : w.W.M.F) : w.aux_sym_27 P (w.W.aux_sym_192 g y) = (w.A.res P).aux_sym_192 g (w.aux_sym_27 P y) := by
  rw [w.aux_sym_4429 hP, w.aux_sym_4429 hP]
  exact AuxStruct6.aux_lem_31005 _ _ g y

theorem aux_eq_lem_16468 (y : w.W.M.F) : (w.aux_sym_27 P y).aux_sym_181 = y.aux_sym_181 ∧ aux_sym_2804 (w.aux_sym_27 P y) = aux_sym_2804 y := by
  rw [w.aux_sym_4429 hP]
  exact AuxStruct6.aux_eq_lem_3563 _ _ y

theorem aux_lem_27502 {y : w.W.M.F} {R : ℕ} (h : aux_sym_10033.AuxNs2652 y R) : aux_sym_10033.AuxNs2652 (w.aux_sym_27 P y) R := by
  rw [w.aux_sym_4429 hP]
  exact aux_sym_5890.aux_lem_19919 _ h

theorem aux_sym_4630 (x : aux_sym_1917 aux_sym_247) (hx : x.AuxNs392) : w.aux_sym_27 P (w.W.F x) = (w.A.res P).F x := by
  rw [w.aux_sym_4429 hP]
  exact AuxStruct6.aux_eq_lem_9831 _ _ x hx

theorem aux_eq_lem_15641 {Γ : Type} {Z : aux_sym_1797 → Γ} (h : Loc Z) : w.aux_sym_27 P (aux_sym_9505 w.W Z) = aux_sym_9505 (w.A.res P) Z := by
  exact w.aux_sym_4630 hP _ (aux_sym_1256.aux_lem_15041 h)

theorem eq_of_finset_lem_344 (I : Finset aux_sym_247) : w.aux_sym_27 P (finsetDef_215 w.W I) = finsetDef_215 (w.A.res P) I := by
  exact w.aux_sym_4630 hP _ (aux_sym_1256.of_finset_lem_193 I)

end h_step_21598

theorem IsRat.g {y : w.W.M.F} {R B : ℝ} (h : w.IsRat y R B) (g : auxDef_4947) : w.IsRat (g • y) R B := by
  rw [AuxStruct53.aux_eq_lem_22]
  exact h.aux_sym_192 g

theorem card_lem_2 : 0 < Fintype.card w.D := by
  rw [← Module.finrank_eq_card_basis w.b]
  exact Module.finrank_pos

theorem card_le_lem_138 : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := by
  exact w.fld_2853.aux_sym_2988

theorem finrank_card_eq_lem : Fintype.card w.D = Module.finrank ℚ L := by
  exact (Module.finrank_eq_card_basis w.b).symm

theorem card_le_lem_2 : 1 ≤ Fintype.card w.D := w.card_lem_2

section AuxNs6363
variable {ω : AuxNs26} {S G : ℝ} (h : w.AuxNs6363 ω S G)
include h

theorem AuxNs6363.aux_sym_345 : aux_sym_9833.AuxNs6363 ω S G := h.1

theorem AuxNs6363.aux_sym_1790 : w.AuxStruct101 ω := h.2.1

theorem AuxNs6363.aux_sym_5715 : w.aux_sym_9065 ≤ S := by
  have h1 : (1 : ℝ) ≤ w.aux_sym_9065 := le_trans (by norm_num) w.fld_2853.hundred
  exact le_trans (le_self_pow₀ h1 (by norm_num)) h.2.2

theorem AuxNs6363.aux_lem_451 : (Fintype.card w.D : ℝ) ≤ S := by
  exact le_trans w.card_le_lem_138 h.aux_sym_5715

theorem AuxNs6363.sqrt_card_le_lem_10 : (Fintype.card w.D : ℝ) * Real.sqrt S ≤ S / 2 := by
  have hc := w.fld_2853.hundred
  have hS : w.aux_sym_9065 ^ 10 ≤ S := h.2.2
  have h_step_21241 : (100 : ℝ) ^ 8 ≤ w.aux_sym_9065 ^ 8 := pow_le_pow_left₀ (by norm_num) hc 8
  have h4 : 4 * w.aux_sym_9065 ^ 2 ≤ S := by
    have : w.aux_sym_9065 ^ 10 = w.aux_sym_9065 ^ 8 * w.aux_sym_9065 ^ 2 := by ring
    nlinarith [sq_nonneg w.aux_sym_9065]
  have hS0 : 0 ≤ S := le_trans (by positivity) h4
  set s := Real.sqrt S with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg S
  have hss : s ^ 2 = S := Real.sq_sqrt hS0
  have h2 : 2 * w.aux_sym_9065 ≤ s := by nlinarith
  have hd : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  nlinarith

end AuxNs6363

section AuxNs2627
variable {σ : Type} [Fintype σ] [DecidableEq σ] {ω : AuxNs26} {S : ℝ} {n : ℕ} {q : σ → ℕ}

theorem AuxNs2627.aux_sym_345 (h : w.AuxNs2627 ω S n q) : aux_sym_9833.AuxNs2627 ω S n q := by
  intro α
  refine ⟨?_, (h α).2⟩
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  exact le_trans (le_mul_of_one_le_left (Real.log_natCast_nonneg _) hd) (h α).1

end AuxNs2627

theorem card_lt_of_finset_sum_lem_2 {ω : AuxNs26} (hω : w.AuxStruct101 ω) (f : aux_sym_360 L → ℝ) (hf : ∀ q, 0 ≤ f q) {B K : ℝ}
    (hB : ∀ T : Finset (aux_sym_360 L), ∑ q ∈ T, f q * w.logCardDef_9 q ≤ B) (hK : 0 < K) :
    ω.AuxNs6603 ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.aux_sym_5458, f (w.auxDef_7721 P hP) < K := by
  classical
  have aux_sym_6653 : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.card_lem_2
  let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.aux_sym_5458 then f (w.auxDef_7721 P hP) else 0
  have hg : ∀ P, 0 ≤ g P := fun P => by
    simp only [g]
    split_ifs
    · exact hf _
    · exact le_rfl
  let φ : {P // P ∈ ω.S} → aux_sym_360 L := fun P => w.auxDef_7721 P.1 (hω P.2)
  have hinj : Set.InjOn φ (ω.S.attach : Set {P // P ∈ ω.S}) := by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun p : aux_sym_360 L => p.1.P) hPQ)
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, (Fintype.card w.D : ℝ) * (f (φ P) * w.logCardDef_9 (φ P)) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [g, φ, dif_pos (hω P.2), Ext.logCardDef_9, auxDef_7721]
          field_simp
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ ω.S.attach.image φ, f q * w.logCardDef_9 q := by
          rw [Finset.mul_sum, Finset.sum_image hinj]
      _ ≤ (Fintype.card w.D : ℝ) * B := mul_le_mul_of_nonneg_left (hB _) aux_sym_6653.le
  have hm := ω.lt_of_log_sum_lem g hg hK hsum
  refine AuxNs26.AuxNs6603.mono (ω := ω) (h := hm) (hε := le_rfl) (hQ := fun P _ hlt hP => ?_)
  simpa only [g, dif_pos hP] using hlt

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
