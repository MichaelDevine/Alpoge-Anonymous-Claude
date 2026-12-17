module
public import Proofs.Measure.MeasureGaloisNumberField309
public import Proofs.Measure.MeasureIntegralGalois4
public import Proofs.Galois.GaloisNumberFieldPlaceEq26
public import Proofs.Galois.GaloisNumberFieldPlace10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_9833.Field

section h_step_47581
variable {L : Type} [Field L] [NumberField L]

theorem ring_hom_zmod_eq_of_ideal_lem {P : Nat.Primes} (hG : aux_sym_8606 L P) {𝔓 : Ideal (𝓞 L)} (h_step_56202 : 𝔓.IsPrime)
    (hN : Ideal.absNorm 𝔓 = (P : ℕ)) :
    ∃ aux_sym_3555 : ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n), (∀ n, RingHom.ker (aux_sym_3555 n) = 𝔓 ^ n) ∧
      ∀ (n : ℕ) (a : 𝓞 L), (((aux_sym_3555 (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = aux_sym_3555 n a := by
  have hPp : (P : ℕ).Prime := P.2
  have : Fact (P : ℕ).Prime := ⟨hPp⟩
  have hmem : (((P : ℕ) : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have h0 := Ideal.absNorm_mem 𝔓
    rw [hN] at h0
    exact_mod_cast h0
  have h_step_40336 : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hPp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hPp)).isMaximal (by simpa using hPp.ne_zero)
  have hle : Ideal.span {((P : ℕ) : ℤ)} ≤ 𝔓.under ℤ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under, Ideal.mem_comap]
    simpa using hmem
  have h_step_31812 : Ideal.span {((P : ℕ) : ℤ)} = 𝔓.under ℤ :=
    h_step_40336.eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ 𝔓)) hle
  have aux_sym_3171 : 𝔓 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := ⟨h_step_56202, ⟨h_step_31812⟩⟩
  have := of_ideal_prime_lem hPp aux_sym_3171
  have := aux_sym_3171.2
  have hf : 𝔓.inertiaDeg ℤ = 1 := by
    have h := place_eq_of_ideal_lem aux_sym_3171
    rw [hN] at h
    exact (Nat.pow_eq_self_iff hPp.one_lt).1 h.symm
  have hq := fun n : ℕ => aux_sym_9833.Field.ideal_ring_hom_eq_of_place_lem (L := L) (P : ℕ) hG 𝔓 hf n
  let e : ∀ n : ℕ, (𝓞 L ⧸ 𝔓 ^ n) ≃+* ZMod ((P : ℕ) ^ n) := fun n =>
    ((RingHom.quotientKerEquivOfSurjective (hq n).1).symm.trans
      (Ideal.quotEquivOfEq (by rw [(hq n).2]; norm_cast))).trans
      (Int.quotientSpanNatEquivZMod ((P : ℕ) ^ n))
  refine ⟨fun n => (e n).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ n)), fun n => ?_, ?_⟩
  · ext x
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  · intro n x
    have hc : (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))).comp
        ((e (n + 1)).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ (n + 1)))) =
        (e n).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ n)) := by
      ext y
      obtain ⟨k, hk⟩ := (hq (n + 1)).1 (Ideal.Quotient.mk _ y)
      have hxk : y - (k : 𝓞 L) ∈ 𝔓 ^ (n + 1) := by
        rw [← Ideal.Quotient.eq, ← hk]
        simp
      have h_step_2877 : y - (k : 𝓞 L) ∈ 𝔓 ^ n := Ideal.pow_le_pow_right (Nat.le_succ n) hxk
      have h1 : Ideal.Quotient.mk (𝔓 ^ (n + 1)) y = Ideal.Quotient.mk (𝔓 ^ (n + 1)) (k : 𝓞 L) :=
        Ideal.Quotient.eq.2 hxk
      have h2 : Ideal.Quotient.mk (𝔓 ^ n) y = Ideal.Quotient.mk (𝔓 ^ n) (k : 𝓞 L) :=
        Ideal.Quotient.eq.2 h_step_2877
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, h1, h2, map_intCast]
    have := congrArg (fun f => f x) hc
    simp only [RingHom.comp_apply, ZMod.castHom_apply] at this
    simp only [RingHom.comp_apply]
    rw [← this, ZMod.cast_eq_val]

theorem aux_lem_10869 {P : Nat.Primes} (hP : (P : ℕ) ∈ primeDef_167 L) : aux_sym_8606 L P := by
  obtain ⟨_, h1⟩ := hP
  unfold idealAlgHomPrimeDef at h1
  split_ifs at h1 with hc
  · exact hc.2
  · exact absurd h1 zero_ne_one

theorem ideal_eq_lem_57 {P : Nat.Primes} (hP : (P : ℕ) ∈ primeDef_167 L) {𝔓 : Ideal (𝓞 L)}
    (h_step_56202 : 𝔓 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L)) : Ideal.absNorm 𝔓 = (P : ℕ) :=
  (ideal_eq_lem_17 hP h_step_56202).1

end h_step_47581

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

def idealRingHomZmodDef_2 (aux_sym_5458 : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
    (h : ∀ P ∈ aux_sym_5458, aux_sym_8606 L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ)) (P : Nat.Primes) (hP : P ∈ aux_sym_5458)
    (n : ℕ) : 𝓞 L →+* ZMod ((P : ℕ) ^ n) :=
  (ring_hom_zmod_eq_of_ideal_lem (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose n

def idealRingHomZmodDef (aux_sym_5458 : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
    (h : ∀ P ∈ aux_sym_5458, aux_sym_8606 L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ)) : AuxNs1686 L :=
  { w with
    aux_sym_5458 := aux_sym_5458
    fld_1709 := fun P hP => (h P hP).1
    ι := fun P hP => (ZMod.castHom (dvd_pow_self (P : ℕ) one_ne_zero) (aux_sym_7243 P)).comp (idealRingHomZmodDef_2 aux_sym_5458 𝔓 h P hP 1)
    ring_hom_zmod_fld := idealRingHomZmodDef_2 aux_sym_5458 𝔓 h
    fld_290 := fun P hP n a => (ring_hom_zmod_eq_of_ideal_lem (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose_spec.2 n a
    fld_2554 := fun P hP a => by
      simp only [RingHom.comp_apply, ZMod.castHom_apply]
      exact ZMod.cast_eq_val _ }

variable (aux_sym_5458 : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
  (h : ∀ P ∈ aux_sym_5458, aux_sym_8606 L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ))

@[simp] theorem aux_eq_lem_4532 : (w.idealRingHomZmodDef aux_sym_5458 𝔓 h).toAuxStruct6 = w.toAuxStruct6 := rfl

@[simp] theorem aux_eq_lem_9326 : (w.idealRingHomZmodDef aux_sym_5458 𝔓 h).aux_sym_9065 = w.aux_sym_9065 := rfl

@[simp] theorem aux_eq_lem_4452 : (w.idealRingHomZmodDef aux_sym_5458 𝔓 h).m0 = w.m0 := rfl

@[simp] theorem aux_eq_lem_10477 : (w.idealRingHomZmodDef aux_sym_5458 𝔓 h).aux_sym_345 = w.aux_sym_345 := rfl

@[simp] theorem aux_eq_lem_9026 : (w.idealRingHomZmodDef aux_sym_5458 𝔓 h).aux_sym_5458 = aux_sym_5458 := rfl

theorem ring_hom_eq_lem_23 (P : Nat.Primes) (hP : P ∈ aux_sym_5458) (n : ℕ) :
    RingHom.ker ((w.idealRingHomZmodDef aux_sym_5458 𝔓 h).ring_hom_zmod_fld P hP n) = 𝔓 P ^ n :=
  (ring_hom_zmod_eq_of_ideal_lem (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose_spec.1 n

theorem aux_iff_lem_1076 {P : Nat.Primes} (hP : P ∈ aux_sym_5458) (n : ℕ) (a : 𝓞 L) :
    (w.idealRingHomZmodDef aux_sym_5458 𝔓 h).aux_sym_3555 P n a = 0 ↔ a ∈ 𝔓 P ^ n := by
  have hP' : P ∈ (w.idealRingHomZmodDef aux_sym_5458 𝔓 h).aux_sym_5458 := hP
  rw [← ring_hom_eq_lem_23 w aux_sym_5458 𝔓 h P hP n, RingHom.mem_ker]
  simp only [AuxNs1686.aux_sym_3555, dif_pos hP']
  rfl

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
