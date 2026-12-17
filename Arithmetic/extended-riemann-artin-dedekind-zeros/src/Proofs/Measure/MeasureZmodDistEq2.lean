module

public import Proofs.Measure.MeasureZmodDistDefs2
import Proofs.Measure.MeasureZmodDistLe16
import Proofs.Measure.MeasureZmodDistLe14
import Proofs.Finset.NnrealFinsetCard19
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasureLogFinsetEq2
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureZmodPrime136
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204.MeasureZmodNs73

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020

theorem aux_eq_lem_6074 {Q a b : ℕ} (hb : b < Q) : (a * Q + b) / Q = a ∧ (a * Q + b) % Q = b := by
  have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem lt_of_zmod_lem_3 {q₀ m k : ℕ} [NeZero q₀] (aux_sym_1068 : m ≤ k) (c : ZMod (q₀ ^ k)) {x : ℕ} (hx : x < q₀ ^ m) :
    c.val / q₀ ^ m * q₀ ^ m + x < q₀ ^ k := by
  have hN : q₀ ^ k = q₀ ^ (k - m) * q₀ ^ m := by rw [← pow_add, Nat.sub_add_cancel aux_sym_1068]
  have hV : c.val / q₀ ^ m < q₀ ^ (k - m) :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt c) (by rw [hN, mul_comm]))
  calc c.val / q₀ ^ m * q₀ ^ m + x < c.val / q₀ ^ m * q₀ ^ m + q₀ ^ m := Nat.add_lt_add_left hx _
    _ = (c.val / q₀ ^ m + 1) * q₀ ^ m := by ring
    _ ≤ q₀ ^ (k - m) * q₀ ^ m := Nat.mul_le_mul_right _ hV
    _ = q₀ ^ k := hN.symm

def low (q₀ m k : ℕ) (c : ZMod (q₀ ^ k)) : ZMod (q₀ ^ m) := (c.val : ZMod (q₀ ^ m))

def top (q₀ m k : ℕ) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) : ZMod (q₀ ^ k) :=
  ((c.val / q₀ ^ m * q₀ ^ m + x.val : ℕ) : ZMod (q₀ ^ k))

section Digits

variable {q₀ m k : ℕ} [NeZero q₀]

theorem eq_of_zmod_lem_39 (c : ZMod (q₀ ^ k)) : (low q₀ m k c).val = c.val % q₀ ^ m := by
  unfold low; rw [ZMod.val_natCast]

theorem aux_eq_lem_13739 (aux_sym_1068 : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val = c.val / q₀ ^ m * q₀ ^ m + x.val := by
  unfold top; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_zmod_lem_3 aux_sym_1068 c (ZMod.val_lt x))]

theorem aux_eq_lem_4348 (aux_sym_1068 : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val / q₀ ^ m = c.val / q₀ ^ m := by
  rw [aux_eq_lem_13739 aux_sym_1068]; exact (aux_eq_lem_6074 (ZMod.val_lt x)).1

theorem eq_of_zmod_lem_314 (aux_sym_1068 : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val % q₀ ^ m = x.val := by
  rw [aux_eq_lem_13739 aux_sym_1068]; exact (aux_eq_lem_6074 (ZMod.val_lt x)).2

theorem zmod_eq_lem_47 (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    top q₀ m k c x + (((low q₀ m k c).val : ℤ) : ZMod (q₀ ^ k)) = c + (x.val : ZMod (q₀ ^ k)) := by
  rw [eq_of_zmod_lem_39, Int.cast_natCast]
  unfold top
  rw [← Nat.cast_add]
  conv_rhs => rw [← ZMod.natCast_zmod_val c]
  rw [← Nat.cast_add]
  congr 1
  rw [Nat.add_right_comm, Nat.div_add_mod']

theorem zmod_injective_lem_3 (aux_sym_1068 : m ≤ k) :
    Function.Injective fun p : ZMod (q₀ ^ k) × ZMod (q₀ ^ m) => (top q₀ m k p.1 p.2, low q₀ m k p.1) := by
  rintro ⟨c, x⟩ ⟨c', x'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 := congrArg ZMod.val h1
  have e2 : c.val % q₀ ^ m = c'.val % q₀ ^ m := by
    rw [← eq_of_zmod_lem_39, ← eq_of_zmod_lem_39, h2]
  have aux_sym_2075 : c.val / q₀ ^ m = c'.val / q₀ ^ m := by
    rw [← aux_eq_lem_4348 aux_sym_1068 c x, ← aux_eq_lem_4348 aux_sym_1068 c' x', e1]
  have hc : c.val = c'.val :=
    calc c.val = c.val / q₀ ^ m * q₀ ^ m + c.val % q₀ ^ m := (Nat.div_add_mod' _ _).symm
      _ = c'.val / q₀ ^ m * q₀ ^ m + c'.val % q₀ ^ m := by rw [aux_sym_2075, e2]
      _ = c'.val := Nat.div_add_mod' _ _
  have hx : x.val = x'.val := by
    rw [← eq_of_zmod_lem_314 aux_sym_1068 c x, ← eq_of_zmod_lem_314 aux_sym_1068 c' x', e1]
  exact Prod.ext (ZMod.val_injective _ hc) (ZMod.val_injective _ hx)

end Digits

theorem zmod_sqrt_le_of_nnreal_lem (w : aux_sym_9833.AuxNs1686) {sc : AuxStruct286} {q₀ m k : ℕ} [NeZero q₀] (aux_sym_1068 : m ≤ k)
    {a η : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc (q₀ ^ k) a) (J' : w.AuxNs3805 sc (q₀ ^ k) η)
    (hle : ∀ j μ, a j μ ≤ η j μ) (aux_sym_903 : 4 * (q₀ : ℝ) ^ m ≤ sc.τ * (q₀ : ℝ) ^ k) {ε₀ : ℝ}
    (h_step_19489 : ∀ X : aux_sym_1797 → ZMod (q₀ ^ k), AuxNs2909 X →
      aux_sym_6129 (J'.Y X) (aux_sym_9505 w.A.toAuxStruct53 fun o => (X o).val / q₀ ^ m) ≤ ε₀)
    {M : aux_sym_1797 → ZMod (q₀ ^ k)} {X₀ : aux_sym_1797 → ZMod (q₀ ^ m)} (aux_sym_8470 : AuxNs2909 (aux_sym_352 M X₀)) :
    aux_sym_6129 (J.Y fun o => M o + ((X₀ o).val : ZMod (q₀ ^ k))) (aux_sym_9505 w.A.toAuxStruct53 M) ≤
      ε₀ + 1000 * sc.e * sc.T + 50 * sc.e * Real.sqrt sc.T := by
  classical
  set L := fun o => M o + ((X₀ o).val : ZMod (q₀ ^ k))
  set r : aux_sym_1797 → ZMod (q₀ ^ m) := fun o => low q₀ m k (M o)
  set L₀ : aux_sym_1797 → ZMod (q₀ ^ k) := fun o => top q₀ m k (M o) (X₀ o)
  set V : aux_sym_1797 → ℕ := fun o => (L₀ o).val / q₀ ^ m
  have h_step_19339 : AuxNs2909 M := aux_sym_9113 aux_sym_8470
  have hML : Loc M := h_step_19339.1
  have h_step_16059 : AuxNs2909 (aux_sym_352 L₀ r) :=
    aux_lem_17925 aux_sym_8470 (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (zmod_injective_lem_3 aux_sym_1068)))
  obtain ⟨h_step_30307, h_step_36076, hind⟩ := aux_sym_3104.mp h_step_16059
  have h_step_54832 : Loc r := h_step_36076.1
  have hrM : auxDef_10189 r M := fun ω ω' h => by
    show low q₀ m k (M ω) = low q₀ m k (M ω'); rw [h]
  have h_step_26536 : auxDef_10189 V L₀ := fun ω ω' h => by
    show (L₀ ω).val / q₀ ^ m = (L₀ ω').val / q₀ ^ m; rw [h]
  have h_step_22745 : Loc V := Loc.aux_decl_1006 h_step_30307.1 h_step_26536
  have h_step_1918 : ∀ o, V o = (M o).val / q₀ ^ m := fun o => aux_eq_lem_4348 aux_sym_1068 (M o) (X₀ o)
  have hN : Real.log ((q₀ ^ k : ℕ) : ℝ) ≤ sc.T := J.log_fld_15
  have h_step_30116 : H M = Real.log ((q₀ ^ k : ℕ) : ℝ) := by rw [h_step_19339.H, ZMod.card]
  have h_step_5067 : H r ≤ sc.G := le_trans (aux_le_lem_9674 hML hrM) (by rw [h_step_30116]; exact hN.trans sc.aux_sym_10381)
  have aux_sym_8532 : H V ≤ sc.T := le_trans (aux_le_lem_9674 h_step_30307.1 h_step_26536) (by rw [h_step_30307.H, ZMod.card]; exact hN)
  have h_step_40366 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 M) ≤ √sc.T := by
    rw [← Real.sqrt_sq (aux_sym_6881 _), aux_eq_lem_12804 hML, h_step_30116]; exact Real.sqrt_le_sqrt hN
  have h1 := aux_sym_10020.aux_lem_27896 (aux_sym_9505 w.A.toAuxStruct53 M) (aux_sym_9505 w.A.toAuxStruct53 r) (J.Y L)
  have h2 : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 M) (aux_sym_9505 w.A.toAuxStruct53 r) = H r := aux_eq_lem_981 hML hrM
  let aux_sym_6518 : ZMod (q₀ ^ m) → ℤ := fun c => (c.val : ℤ)
  have hκ : ∀ c, |((aux_sym_6518 c : ℤ) : ℝ)| ≤ sc.τ * ((q₀ ^ k : ℕ) : ℝ) / 4 := by
    intro c
    have hc : (c.val : ℝ) < (q₀ : ℝ) ^ m := by exact_mod_cast ZMod.val_lt c
    show |((c.val : ℤ) : ℝ)| ≤ _
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    linarith
  have h_step_45126 := AuxNs1686.AuxNs3805.dist_le_lem_210 w J h_step_30307 h_step_54832 hind h_step_5067 aux_sym_6518 hκ
  have h_step_5667 : aux_sym_76 L₀ (aux_sym_6518 ∘ r) = L := by
    funext o; exact zmod_eq_lem_47 (M o) (X₀ o)
  rw [h_step_5667] at h_step_45126
  have h3 := aux_sym_10020.aux_le_lem_3977 (aux_sym_9505 w.A.toAuxStruct53 M) (aux_sym_9505 w.A.toAuxStruct53 r ⊞₂ J.Y L)
    (aux_sym_9505 w.A.toAuxStruct53 r ⊞₂ J.Y L₀)
  have h4 : dist (aux_sym_9505 w.A.toAuxStruct53 r ⊞₂ J.Y L) (aux_sym_9505 w.A.toAuxStruct53 r ⊞₂ J.Y L₀) ≤ 50 * sc.e := by
    rw [aux_sym_7494 (aux_sym_9505 w.A.toAuxStruct53 r), aux_sym_7494 (aux_sym_9505 w.A.toAuxStruct53 r)]; exact h_step_45126
  have aux_sym_8200 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 M) *
      dist (aux_sym_9505 w.A.toAuxStruct53 r ⊞₂ J.Y L) (aux_sym_9505 w.A.toAuxStruct53 r ⊞₂ J.Y L₀) ≤ √sc.T * (50 * sc.e) :=
    mul_le_mul h_step_40366 h4 dist_nonneg (Real.sqrt_nonneg _)
  have h_step_24458 : Indep r V := hind.symm.mono (aux_lem_22342 r) h_step_26536
  have h_step_35481 : aux_sym_9505 w.A.toAuxStruct53 M = aux_sym_9505 w.A.toAuxStruct53 r ⊞₂ aux_sym_9505 w.A.toAuxStruct53 V := by
    rw [← (aux_sym_9780 h_step_24458).1]
    refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h' : r ω = r ω' ∧ V ω = V ω' := Prod.mk.inj h
      have e1 : (M ω).val % q₀ ^ m = (M ω').val % q₀ ^ m :=
        (eq_of_zmod_lem_39 (M ω)).symm.trans ((congrArg ZMod.val h'.1).trans (eq_of_zmod_lem_39 (M ω')))
      have e2 : (M ω).val / q₀ ^ m = (M ω').val / q₀ ^ m := (h_step_1918 ω).symm.trans (h'.2.trans (h_step_1918 ω'))
      refine ZMod.val_injective _ ?_
      calc (M ω).val = (M ω).val / q₀ ^ m * q₀ ^ m + (M ω).val % q₀ ^ m := (Nat.div_add_mod' _ _).symm
        _ = (M ω').val / q₀ ^ m * q₀ ^ m + (M ω').val % q₀ ^ m := by rw [e1, e2]
        _ = (M ω').val := Nat.div_add_mod' _ _
    · show (r ω, V ω) = (r ω', V ω')
      rw [Prod.mk.injEq]
      exact ⟨by show low q₀ m k (M ω) = low q₀ m k (M ω'); rw [h], by rw [h_step_1918, h_step_1918, h]⟩
  have h_step_45986 := (aux_sym_4366.eq_of_nnreal_lem_205 (W := w.A.toAuxStruct53) hind.symm (aux_lem_13361 h_step_54832) (aux_sym_9660 h_step_54832)
    (aux_sym_34.mono (aux_sym_9660 h_step_22745) h_step_26536) (J.fix L₀ h_step_30307) 1 1).1
  simp only [one_smul, NNReal.coe_one, one_mul] at h_step_45986
  rw [aux_eq_lem_12804 h_step_54832] at h_step_45986
  have h5 : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 M) (aux_sym_9505 w.A.toAuxStruct53 r ⊞₂ J.Y L₀) =
      H r + aux_sym_6129 (J.Y L₀) (aux_sym_9505 w.A.toAuxStruct53 V) := by
    rw [h_step_35481, aux_sym_876 (J.Y L₀)]
    linarith [h_step_45986]
  have hmono := aux_sym_10207.AuxNs204.le_of_zmod_nnreal_lem_25 w J J' hle h_step_30307 h_step_22745 aux_sym_8532
  have hf : aux_sym_6129 (J'.Y L₀) (aux_sym_9505 w.A.toAuxStruct53 V) ≤ ε₀ := h_step_19489 L₀ h_step_30307
  rw [aux_sym_876]
  linarith [(abs_sub_le_iff.mp h3).1]

end aux_sym_10207.AuxNs204.MeasureZmodNs73
