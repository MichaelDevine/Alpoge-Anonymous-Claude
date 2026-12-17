module
public import Proofs.Measure.MeasurableMeasureZmod22
public import Proofs.Measure.MeasureZmodNnreal26
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.ZmodNnrealNs

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256

def zmodDef_22 (a b N : ℕ) [NeZero a] [NeZero b] [NeZero N] (hN : N = a * b) : ZMod N ≃ ZMod a × ZMod b where
  toFun x := ((x.val : ZMod a), ((x.val / a : ℕ) : ZMod b))
  invFun y := ((y.1.val + a * y.2.val : ℕ) : ZMod N)
  left_inv x := by
    have hx : x.val < a * b := by rw [← hN]; exact ZMod.val_lt x
    have hq : x.val / a < b := Nat.div_lt_of_lt_mul hx
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hq]
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv y := by
    have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
    have h1 : y.1.val < a := ZMod.val_lt y.1
    have h2 : y.2.val < b := ZMod.val_lt y.2
    have hlt : y.1.val + a * y.2.val < N := by
      rw [hN]
      have : a * (y.2.val + 1) ≤ a * b := Nat.mul_le_mul_left a h2
      nlinarith
    simp only [ZMod.val_cast_of_lt hlt]
    ext
    · simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt h1, zero_add, ZMod.natCast_zmod_val]

theorem zmod_eq_lem_224 (a b N : ℕ) [NeZero a] [NeZero b] [NeZero N] (hN : N = a * b) (x : ZMod N) :
    (zmodDef_22 a b N hN x).1 = (x.val : ZMod a) :=
  rfl

theorem zmod_eq_lem_182 {q : ℕ} [NeZero q] {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) (P : Nat.Primes) {m n : ℕ}
    (hmn : m ≤ n) {τ : ℝ} {E : aux_sym_1797 → ZMod ((P : ℕ) ^ m)} (hE : AuxNs2068 τ E (aux_sym_1850 X)) :
    ∃ E' : aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2068 (2 * τ + 3 * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E' (aux_sym_1850 X) ∧
      ∀ ω, aux_sym_27 (P : ℕ) m (E' ω) = E ω := by
  classical
  have hN : (P : ℕ) ^ n = (P : ℕ) ^ m * (P : ℕ) ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn]
  let e := zmodDef_22 ((P : ℕ) ^ m) ((P : ℕ) ^ (n - m)) ((P : ℕ) ^ n) hN
  obtain ⟨H, hH⟩ := aux_lem_4050 (m := (P : ℕ) ^ n) hX
  let R : aux_sym_1797 → ZMod ((P : ℕ) ^ m) := fun ω => (e (H ω)).1
  let U : aux_sym_1797 → ZMod ((P : ℕ) ^ (n - m)) := fun ω => (e (H ω)).2
  have h_step_47397 : AuxNs2909 (aux_sym_352 R U) := aux_sym_1069.aux_lem_17925 hH.1 e
  obtain ⟨hR, hU, h_step_47207⟩ := aux_sym_3104.1 h_step_47397
  have h_step_54426 : ∀ ω, R ω = aux_sym_27 (P : ℕ) m (H ω) := fun ω => zmod_eq_lem_224 _ _ _ hN (H ω)
  have h_step_40057 : AuxNs2068 ((((P : ℕ) ^ n : ℕ) : ℝ) / q) R (aux_sym_1850 X) := by
    refine ⟨hR, le_trans (AuxNs325.aux_le_lem_3747 (B := fun ω => H ω ≠ aux_sym_4713 ((P : ℕ) ^ n) (aux_sym_1850 X) ω)
      fun ω h hc => h ?_) hH.2⟩
    rw [h_step_54426, hc]
    exact zmod_eq_lem_212 hmn (aux_sym_1850 X ω)
  have h_step_6700 := AuxNs2068.aux_lem_22193 hE h_step_40057
  have h_step_15560 : ∀ A : Set (ZMod ((P : ℕ) ^ m) × ZMod ((P : ℕ) ^ (n - m))),
      aux_sym_297 (fun ω => (E ω, U ω) ∈ A) ≤
        (𝔼 c : ZMod ((P : ℕ) ^ (n - m)), aux_sym_297 fun ω => (E ω, c) ∈ A) + aux_sym_297 (fun ω => E ω ≠ R ω) := by
    intro A
    have h1 : aux_sym_297 (fun ω => (E ω, U ω) ∈ A) ≤ aux_sym_297 (fun ω => (R ω, U ω) ∈ A) + aux_sym_297 (fun ω => E ω ≠ R ω) :=
      AuxNs325.aux_le_lem_2945 fun ω hB hC => by
        rw [not_not] at hC
        rw [hC]
        exact hB
    have h2 : aux_sym_297 (fun ω => (R ω, U ω) ∈ A) = 𝔼 c : ZMod ((P : ℕ) ^ (n - m)), aux_sym_297 fun ω => (R ω, c) ∈ A :=
      AuxNs325.aux_eq_lem_14091 hU h_step_47207.symm (fun r u => (r, u) ∈ A)
    have h3 : ∀ c : ZMod ((P : ℕ) ^ (n - m)), aux_sym_297 (fun ω => (R ω, c) ∈ A) = aux_sym_297 (fun ω => (E ω, c) ∈ A) :=
      fun c => (AuxNs325.aux_eq_lem_7618 hR (fun r => (r, c) ∈ A)).trans
        (AuxNs325.aux_eq_lem_7618 hE.1 (fun r => (r, c) ∈ A)).symm
    rw [h2] at h1
    simp only [h3] at h1
    exact h1
  obtain ⟨D, hD, hDE, h_step_36136⟩ := AuxNs325.aux_lem_21860 (Γ := ZMod ((P : ℕ) ^ (n - m))) hE.1.1 hU.1 h_step_15560
  refine ⟨fun ω => e.symm (E ω, D ω), ⟨?_, ?_⟩, fun ω => ?_⟩
  · exact aux_sym_1069.aux_lem_17925 (aux_sym_3104.2 ⟨hE.1, hD, hDE.symm⟩) e.symm
  · have aux_sym_5336 : aux_sym_297 (fun ω => e.symm (E ω, D ω) ≠ aux_sym_4713 ((P : ℕ) ^ n) (aux_sym_1850 X) ω) ≤
        aux_sym_297 (fun ω => E ω ≠ R ω ∨ D ω ≠ U ω) + aux_sym_297 (fun ω => H ω ≠ aux_sym_4713 ((P : ℕ) ^ n) (aux_sym_1850 X) ω) :=
      AuxNs325.aux_le_lem_2945 fun ω hB hC aux_sym_8036 => by
        push_neg at hB hC
        apply aux_sym_8036
        rw [hB.1, hB.2, ← hC]
        exact e.symm_apply_apply (H ω)
    have aux_sym_5555 : aux_sym_297 (fun ω => E ω ≠ R ω ∨ D ω ≠ U ω) ≤ aux_sym_297 (fun ω => E ω ≠ R ω) + aux_sym_297 (fun ω => D ω ≠ U ω) :=
      AuxNs325.aux_le_lem_2945 fun ω hB hC h => h.elim hB hC
    refine le_trans aux_sym_5336 ?_
    rw [mul_div_assoc]
    linarith [hH.2]
  · have h := congrArg Prod.fst (e.apply_symm_apply (E ω, D ω))
    rw [zmod_eq_lem_224] at h
    exact h

end aux_sym_10207.ZmodNnrealNs
