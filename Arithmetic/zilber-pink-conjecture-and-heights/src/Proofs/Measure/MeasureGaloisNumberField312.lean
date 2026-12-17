module
public import Proofs.Measure.MeasureGaloisNumberFieldNonempty6
public import Proofs.Measure.MeasureZmodDist67
public import Proofs.Measure.MeasureGaloisNumberFieldLe405
public import Proofs.Measure.MeasureMatrixRingHom5
public import Proofs.Measure.MeasurableMeasureFinsetLe2
import Proofs.Measure.MeasurableMeasureEnnreal3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686.AuxNs6106
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {ω : AuxNs26} {Y : ℕ} {ζ : ℝ}
  (T : w.AuxNs6106 ω Y ζ)

def aux_sym_3665 (P : Nat.Primes) : 𝓞 L := T.H + (T.m₀ : 𝓞 L) * T.u P

def aux_sym_10288 (P : Nat.Primes) (n : ℕ) : ZMod ((P : ℕ) ^ (n + 1)) :=
  (((w.aux_sym_3555 P (n + 1) (T.aux_sym_3665 P)).val / (P : ℕ) : ℕ) : ZMod ((P : ℕ) ^ (n + 1)))

def aux_sym_260 (P : Nat.Primes) (n : ℕ) : ZMod ((P : ℕ) ^ (n + 1)) := w.aux_sym_3555 P (n + 1) T.H

def aux_sym_120 (P : Nat.Primes) (n : ℕ) (l : Bool × 𝓞 L) : ℤ :=
  (((T.aux_sym_10288 P n)⁻¹ * w.aux_sym_3555 P (n + 1) (T.aux_sym_118 l)).val : ℤ)

def aux_sym_10172 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) (n : ℕ) :
    aux_sym_1797 → ZMod ((P : ℕ) ^ (n + 1)) := fun o =>
  T.aux_sym_10288 P n * (T.aux_sym_260 P n)⁻¹ * w.aux_sym_3555 P (n + 1) (T.U' β N' o - T.U β N' o)

def aux_sym_3736 (P : Nat.Primes) (n : ℕ) (E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)) : aux_sym_1797 → ZMod ((P : ℕ) ^ n) := fun o =>
  ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.aux_sym_10288 P n * (T.aux_sym_260 P n)⁻¹) * E o

def aux_sym_2303 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) (n : ℕ) : Fin 2 → aux_sym_1797 → ℤ :=
  ![fun o => ((w.aux_sym_3555 P (n + 1) (T.U β N' o)).val : ℤ), fun o => ((T.aux_sym_10172 β N' P n o).val : ℤ)]

variable {P : Nat.Primes} {n : ℕ}

theorem of_alg_hom_lem_8 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') (i : Fin 2) :
    DependsOn (T.aux_sym_2303 β N' P n i) (w.finsetDef_213 Y N' : Set aux_sym_247) := by
  have hM : auxDef_10189 (T.aux_sym_2303 β N' P n i) (aux_sym_9859 (w.finsetDef_213 Y N')) := by
    intro a b hab
    have h0 : a (aux_sym_225 Y 0) = b (aux_sym_225 Y 0) := congrFun hab ⟨aux_sym_225 Y 0, by simp [AuxNs1686.finsetDef_213, aux_sym_9833.finsetDef_12]⟩
    have h1 : a (aux_sym_225 (w.aux_sym_1597 Y N') 1) = b (aux_sym_225 (w.aux_sym_1597 Y N') 1) :=
      congrFun hab ⟨aux_sym_225 (w.aux_sym_1597 Y N') 1, by simp [AuxNs1686.finsetDef_213, aux_sym_9833.finsetDef_12]⟩
    have h2 : a (aux_sym_225 (w.aux_sym_1597 Y N') 2) = b (aux_sym_225 (w.aux_sym_1597 Y N') 2) :=
      congrFun hab ⟨aux_sym_225 (w.aux_sym_1597 Y N') 2, by simp [AuxNs1686.finsetDef_213, aux_sym_9833.finsetDef_12]⟩
    have hU : T.algHomDef_98 β N' a = T.algHomDef_98 β N' b := by simp only [algHomDef_98, aux_sym_271, h0, h1]
    have hU' : T.algHomDef_73 β N' a = T.algHomDef_73 β N' b := by simp only [algHomDef_73, aux_sym_271, h0, h2]
    have aux_sym_1384 : T.U β N' a = T.U β N' b := by simp only [U, algHomDef_175, hU]
    have h_step_8063 : T.U' β N' a = T.U' β N' b := by simp only [U', algHomDef_175, hU']
    fin_cases i
    · simp [aux_sym_2303, aux_sym_1384]
    · simp [aux_sym_2303, aux_sym_10172, aux_sym_1384, h_step_8063]
  exact aux_sym_1069.aux_lem_12682 (aux_sym_1069.of_finset_lem_354 _) hM

theorem zmod_eq_lem_235 (l : Bool × 𝓞 L) :
    ((T.aux_sym_120 P n l : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) = (T.aux_sym_10288 P n)⁻¹ * w.aux_sym_3555 P (n + 1) (T.aux_sym_118 l) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  simp only [aux_sym_120, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem eq_of_alg_hom_lem_242 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (o : aux_sym_1797) :
    T.H * T.aux_sym_3093 β N' o = (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) := by
  have hmem : T.U' β N' o - T.U β N' o ∈ T.𝔞 :=
    ((T.aux_lem_20661 β N').choose_spec (aux_sym_271 Y 0 o) (aux_sym_271 Y 0 o) (aux_sym_271 (w.aux_sym_1597 Y N') 2 o)
      (aux_sym_271 (w.aux_sym_1597 Y N') 1 o)).2 rfl
  have hd := T.dvd _ hmem
  simp only [aux_sym_3093, dif_pos hd]
  exact hd.choose_spec.symm

theorem eq_of_alg_hom_lem_95 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) (o : aux_sym_1797) :
    T.H * (T.aux_sym_2277 β N' l o - T.U β N' o) = T.aux_sym_118 l * (T.U' β N' o - T.U β N' o) := by
  have hY := T.eq_of_alg_hom_lem_242 β N' o
  rcases l with ⟨b, u⟩
  cases b
  · show T.H * (T.U β N' o + u * T.aux_sym_3093 β N' o - T.U β N' o) = (T.m₀ : 𝓞 L) * u * (T.U' β N' o - T.U β N' o)
    linear_combination u * hY
  · show T.H * (T.U' β N' o + u * T.aux_sym_3093 β N' o - T.U β N' o) =
      (T.H + (T.m₀ : 𝓞 L) * u) * (T.U' β N' o - T.U β N' o)
    linear_combination u * hY

theorem zmod_eq_lem_241 (hIn : w.AuxStruct101 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) :
    IsUnit (T.aux_sym_10288 P n) ∧ w.aux_sym_3555 P (n + 1) (T.aux_sym_3665 P) = ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) * T.aux_sym_10288 P n := by
  have hS : P ∈ w.aux_sym_5458 := hIn hP
  have hp := P.2
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := w.zmod_eq_lem_179 hS (show 1 ≤ n + 1 by omega) (T.aux_sym_3665 P)
  have h2 := w.zmod_eq_lem_179 hS (show 2 ≤ n + 1 by omega) (T.aux_sym_3665 P)
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1 h2
  have e1 : w.aux_sym_3555 P 1 (T.aux_sym_3665 P) = 0 := T.aux_sym_2873 P hP
  have e2 : w.aux_sym_3555 P 2 (T.aux_sym_3665 P) ≠ 0 := T.aux_sym_9977 P hP
  rw [← h1, ZMod.natCast_eq_zero_iff, pow_one] at e1
  rw [← h2, Ne, ZMod.natCast_eq_zero_iff] at e2
  obtain ⟨k, hk⟩ := e1
  have h_step_20869 : (w.aux_sym_3555 P (n + 1) (T.aux_sym_3665 P)).val / (P : ℕ) = k := by
    rw [hk]; exact Nat.mul_div_cancel_left k hp.pos
  have h_step_29808 : T.aux_sym_10288 P n = (k : ZMod ((P : ℕ) ^ (n + 1))) := by
    unfold aux_sym_10288; rw [h_step_20869]
  refine ⟨?_, ?_⟩
  · rw [h_step_29808, ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_))
    rintro ⟨j, rfl⟩
    apply e2
    rw [hk]
    exact ⟨j, by ring⟩
  · rw [h_step_29808, ← ZMod.natCast_zmod_val (w.aux_sym_3555 P (n + 1) (T.aux_sym_3665 P)), hk, Nat.cast_mul]

theorem aux_lem_22583 (hIn : w.AuxStruct101 ω) (hP : P ∈ ω.S) : IsUnit (T.aux_sym_260 P n) := by
  have hS : P ∈ w.aux_sym_5458 := hIn hP
  have hp := P.2
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := w.zmod_eq_lem_179 hS (show 1 ≤ n + 1 by omega) T.H
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  have hu := T.unit P hP
  rw [← h1, Ne, ZMod.natCast_eq_zero_iff, pow_one] at hu
  unfold aux_sym_260
  rw [← ZMod.natCast_zmod_val (w.aux_sym_3555 P (n + 1) T.H), ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hu))

theorem zmod_of_alg_hom_lem_2 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hIn : w.AuxStruct101 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (l : Bool × 𝓞 L) (o : aux_sym_1797) :
    w.aux_sym_3555 P (n + 1) (T.aux_sym_2277 β N' l o) =
      w.aux_sym_3555 P (n + 1) (T.U β N' o) + ((T.aux_sym_120 P n l : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) * T.aux_sym_10172 β N' P n o := by
  have hS : P ∈ w.aux_sym_5458 := hIn hP
  have e1 := ZMod.inv_mul_of_unit _ (T.zmod_eq_lem_241 hIn hP hn).1
  have e2 := ZMod.inv_mul_of_unit _ (T.aux_lem_22583 (n := n) hIn hP)
  have hL := congrArg (w.ring_hom_zmod_fld P hS (n + 1)) (T.eq_of_alg_hom_lem_95 β N' l o)
  simp only [map_mul, map_sub] at hL
  rw [T.zmod_eq_lem_235]
  simp only [aux_sym_10172, aux_sym_260, w.aux_lem_6856 hS, map_sub] at e2 ⊢
  linear_combination
    (-(w.ring_hom_zmod_fld P hS (n + 1) (T.aux_sym_2277 β N' l o) - w.ring_hom_zmod_fld P hS (n + 1) (T.U β N' o)) *
        (w.ring_hom_zmod_fld P hS (n + 1) T.H)⁻¹ * w.ring_hom_zmod_fld P hS (n + 1) T.H) * e1 +
      (-(w.ring_hom_zmod_fld P hS (n + 1) (T.aux_sym_2277 β N' l o) - w.ring_hom_zmod_fld P hS (n + 1) (T.U β N' o))) * e2 +
      ((T.aux_sym_10288 P n)⁻¹ * T.aux_sym_10288 P n * (w.ring_hom_zmod_fld P hS (n + 1) T.H)⁻¹) * hL

theorem aux_eq_lem_5190 (u : 𝓞 L) : T.aux_sym_118 (true, u + T.u P) = T.aux_sym_118 (false, u) + T.aux_sym_3665 P := by
  show T.H + (T.m₀ : 𝓞 L) * (u + T.u P) = (T.m₀ : 𝓞 L) * u + (T.H + (T.m₀ : 𝓞 L) * T.u P)
  ring

theorem zmod_lem_107 (hIn : w.AuxStruct101 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (u : 𝓞 L) :
    ((T.aux_sym_120 P n (true, u + T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.aux_sym_120 P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
  have e1 := ZMod.inv_mul_of_unit _ (T.zmod_eq_lem_241 hIn hP hn).1
  rw [T.zmod_eq_lem_235, T.zmod_eq_lem_235, T.aux_eq_lem_5190, map_add, (T.zmod_eq_lem_241 hIn hP hn).2]
  linear_combination ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) * e1

theorem zmod_eq_lem_39 (hS : P ∈ w.aux_sym_5458) (a : 𝓞 L) :
    w.ι P hS a = ZMod.castHom (dvd_pow_self (P : ℕ) (Nat.succ_ne_zero n)) (aux_sym_7243 P) (w.aux_sym_3555 P (n + 1) a) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h1 := w.zmod_eq_lem_179 hS (show 1 ≤ n + 1 by omega) a
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  rw [w.fld_2554 P hS a, ← w.aux_lem_6856 hS, ← h1, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, pow_one,
    ← CharP.cast_eq_mod (aux_sym_7243 P) (P : ℕ)]

theorem aux_eq_lem_2407 (hIn : w.AuxStruct101 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (l : Bool × 𝓞 L) :
    w.ι P (hIn hP) (T.aux_sym_118 l) = (((T.aux_sym_10288 P n).val : ℕ) : aux_sym_7243 P) * ((T.aux_sym_120 P n l : ℤ) : aux_sym_7243 P) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have e1 := ZMod.mul_inv_of_unit _ (T.zmod_eq_lem_241 hIn hP hn).1
  have hsplit : w.aux_sym_3555 P (n + 1) (T.aux_sym_118 l) =
      T.aux_sym_10288 P n * ((T.aux_sym_10288 P n)⁻¹ * w.aux_sym_3555 P (n + 1) (T.aux_sym_118 l)) := by
    linear_combination (-(w.aux_sym_3555 P (n + 1) (T.aux_sym_118 l))) * e1
  rw [zmod_eq_lem_39 (n := n) (hIn hP), hsplit, map_mul, ZMod.castHom_apply, ZMod.castHom_apply,
    ZMod.cast_eq_val, ZMod.cast_eq_val, aux_sym_120, Int.cast_natCast]

theorem of_alg_hom_zmod_lem (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] [NeZero ((P : ℕ) ^ n)] (hIn : w.AuxStruct101 ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {τ : ℝ} {E : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n)}
    (hE : w.AuxNs1163 P n τ E (T.V β N')) :
    aux_sym_9833.AuxNs1163 τ ![E 0, T.aux_sym_3736 P n (E 1)] (T.aux_sym_2303 β N' P n) := by
  have hS : P ∈ w.aux_sym_5458 := hIn hP
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hk := (T.zmod_eq_lem_241 hIn hP hn).1
  have hh := T.aux_lem_22583 (n := n) hIn hP
  have hcu : IsUnit (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))
      (T.aux_sym_10288 P n * (T.aux_sym_260 P n)⁻¹)) :=
    (hk.mul ⟨⟨(T.aux_sym_260 P n)⁻¹, T.aux_sym_260 P n, ZMod.inv_mul_of_unit _ hh, ZMod.mul_inv_of_unit _ hh⟩, rfl⟩).map
      (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)))
  have hcomp : ∀ a : 𝓞 L, (((w.aux_sym_3555 P (n + 1) a).val : ℤ) : ZMod ((P : ℕ) ^ n)) = w.aux_sym_3555 P n a := by
    intro a
    rw [Int.cast_natCast, w.aux_lem_6856 hS, w.aux_lem_6856 hS, w.fld_290 P hS n a]
  have hy : ∀ o, (((T.aux_sym_10172 β N' P n o).val : ℤ) : ZMod ((P : ℕ) ^ n)) =
      ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.aux_sym_10288 P n * (T.aux_sym_260 P n)⁻¹) *
        w.aux_sym_3555 P n (T.U' β N' o - T.U β N' o) := by
    intro o
    rw [Int.cast_natCast, ← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := pow_dvd_pow (P : ℕ) (Nat.le_succ n))]
    simp only [aux_sym_10172, map_mul]
    rw [w.zmod_eq_lem_179 hS (Nat.le_succ n)]
  refine ⟨AuxNs2909.aux_lem_15845 hE.1 fun o o' => ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, aux_sym_3736]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0, by rw [h1]⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, hcu.mul_left_cancel h1⟩
  · refine le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 ?_) (hE.2 0)
    intro o ho h0
    apply ho
    show E 0 o = (((w.aux_sym_3555 P (n + 1) (T.U β N' o)).val : ℤ) : ZMod ((P : ℕ) ^ n))
    rw [hcomp, h0]
    rfl
  · refine le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 ?_) (hE.2 1)
    intro o ho h1
    apply ho
    show ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.aux_sym_10288 P n * (T.aux_sym_260 P n)⁻¹) *
        E 1 o = (((T.aux_sym_10172 β N' P n o).val : ℤ) : ZMod ((P : ℕ) ^ n))
    rw [hy, h1]
    rfl

end AuxNs1686.AuxNs6106

end aux_sym_9833.Field.AuxNs305
