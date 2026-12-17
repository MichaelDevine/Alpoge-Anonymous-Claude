module
public import Proofs.Measure.MeasureGaloisNumberField312
public import Proofs.Galois.GaloisNumberFieldLog10
public import Proofs.Measure.MeasureZmodPrimeNonempty10
public import Proofs.Measure.MeasureGaloisNumberField317
public import Proofs.Measure.MeasureGaloisNumberField266
public import Proofs.Measure.MeasureGaloisNumberFieldLt11
public import Proofs.Measure.MeasureGaloisNumberFieldLe343
public import Proofs.Measure.MeasureGaloisNumberFieldMem11
public import Proofs.Measure.MeasureGaloisNumberFieldLe352
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.Measure.MeasureGaloisNumberFieldEq135

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.MeasureGaloisNs118
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

theorem aux_le_lem_857 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B := by
  unfold aux_sym_297
  exact measureReal_mono (fun o ho => h o ho)

theorem aux_le_lem_1819 {A B C : aux_sym_1797 → Prop} (h : ∀ o, A o → B o ∨ C o) : aux_sym_297 A ≤ aux_sym_297 B + aux_sym_297 C := by
  unfold aux_sym_297
  calc aux_sym_7730.real {o | A o} ≤ aux_sym_7730.real ({o | B o} ∪ {o | C o}) := measureReal_mono (fun o ho => h o ho)
    _ ≤ aux_sym_7730.real {o | B o} + aux_sym_7730.real {o | C o} := measureReal_union_le _ _

def zmodPrimeFinsetDef_2 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n : ℕ} {v : ℤ} {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)}
    {I₀ : Finset aux_sym_247} {L L' : aux_sym_1797 → ℤ} {η η' : ℝ} (M : AuxNs5255 W n v h_step_36706 h_step_26997 I₀ L L' η) (h : η ≤ η') :
    AuxNs5255 W n v h_step_36706 h_step_26997 I₀ L L' η' :=
  { M with aux_sym_3679 := M.aux_sym_3679.trans h, aux_sym_827 := M.aux_sym_827.trans h, dist_fld_2 := M.dist_fld_2.trans h }

theorem zmod_lem_127 (p n : ℕ) [NeZero p] (y : ZMod (p ^ (n + 1))) :
    (p : ZMod (p ^ (n + 1))) * ((((y.val : ℕ) : ZMod (p ^ n)).val : ℕ) : ZMod (p ^ (n + 1))) =
      (p : ZMod (p ^ (n + 1))) * y := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val y, ← Nat.mod_add_div y.val (p ^ n)]
  have h0 : (p : ZMod (p ^ (n + 1))) * ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) = 0 := by
    rw [← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
  rw [Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc, h0, zero_mul, add_zero]

theorem zmod_lem_55 (p n : ℕ) [NeZero p] (a y : ZMod (p ^ (n + 1))) (v : ℤ) :
    (((a + (v : ZMod (p ^ (n + 1))) * y).val : ℕ) : ZMod (p ^ n)) - (v : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) =
      ((a.val : ℕ) : ZMod (p ^ n)) := by
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  simp only [ZMod.natCast_val]
  rw [ZMod.cast_add hd, ZMod.cast_mul hd, ZMod.cast_intCast hd]
  ring

end aux_sym_9833.Field.AuxNs305.MeasureGaloisNs118

namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686.AuxNs6106
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {ω : AuxNs26} {Y : ℕ} {ζ : ℝ}
  (T : w.AuxNs6106 ω Y ζ)


theorem nonempty_of_number_field_alg_hom_lem (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ} {P : Nat.Primes} {n : ℕ}
    (hIn : w.AuxStruct101 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_step_28053 : Y < (P : ℕ))
    (h_step_43370 : (P : ℕ) ≤ 2 * Y) (hQ : (P : ℕ) ^ (n + 1) ≤ Y * N') (hS : 100 ≤ S) (hc : w.aux_sym_9065 ^ 10 ≤ S)
    (hζ : ζ ≤ S⁻¹ ^ 300) {E : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n)}
    (hE : w.AuxNs1163 P n (AuxNs4950.aux_decl_515 P n N') E (T.V β N')) (hτ : w.cardDef_94 S P n Y N' ≤ 1) {u : 𝓞 L}
    (hu : NumberField.house (u : L) ≤ 3 * w.aux_sym_9065 ^ 2 * w.auxDef_7095 Y S) :
    Nonempty (AuxNs5255 (w.core P).W' n (T.aux_sym_120 P n (false, u)) (E 0) (T.aux_sym_3736 P n (E 1)) (w.finsetDef_213 Y N')
      (T.AuxNs34 β N' (false, u)) (T.AuxNs34 β N' (true, u + T.u P)) (w.logDef_17 S P n Y N')) := by
  classical
  have h_step_32314 : P ∈ w.aux_sym_5458 := hIn hP
  have hP0 : 0 < (P : ℕ) := P.2.pos
  haveI : NeZero (P : ℕ) := ⟨hP0.ne'⟩
  have h_step_18664 : 0 < (P : ℕ) ^ (n + 1) := pow_pos hP0 _
  have h_step_40752 : 1 ≤ Y := by omega
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = Y * N' / (P : ℕ) ^ (n + 1) := ⟨_, rfl⟩
  have h_step_2242 : 0 < c₁ := hc₁ ▸ Nat.div_pos hQ h_step_18664
  haveI : NeZero c₁ := ⟨h_step_2242.ne'⟩
  have hcle : c₁ * (P : ℕ) ^ (n + 1) ≤ Y * N' := hc₁ ▸ Nat.div_mul_le_self _ _
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.mpr (w.aux_decl_33 β).index_nonempty
  obtain ⟨ρ', h_step_43354, aux_sym_10537, iN, aux_sym_10547, h_step_45849⟩ := MeasureGaloisNs46.aux_lem_18055 w β h_step_32314 n c₁
  obtain ⟨aux_sym_10258, h_step_34942⟩ : ∃ f : aux_sym_1797 → 𝓞 L, f = T.aux_sym_2277 β N' (false, u) := ⟨_, rfl⟩
  obtain ⟨Lt, h_step_44441⟩ : ∃ f : aux_sym_1797 → 𝓞 L, f = T.aux_sym_2277 β N' (true, u + T.u P) := ⟨_, rfl⟩
  have h_step_45727 : ∀ (l : Bool × 𝓞 L) (o : aux_sym_1797),
      T.aux_sym_2277 β N' l (aux_sym_383 (w.finsetDef_213 Y N') (aux_sym_9859 (w.finsetDef_213 Y N') o)) = T.aux_sym_2277 β N' l o := by
    intro l o
    exact (numberFieldDef_21 L).injective (T.of_alg_hom_lem_220 β hY hN l _ o (eq_of_finset_lem_205 _ _))
  obtain ⟨aux_sym_5355, h_step_23904⟩ : ∃ f : 𝓞 L → aux_sym_8728 w.D (c₁ * (P : ℕ) ^ (n + 1)),
      f = zmodDef_268 (w.aux_decl_33 β) (c₁ * (P : ℕ) ^ (n + 1)) := ⟨_, rfl⟩
  have hiv : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.aux_decl_33 β).repr z j ∧
      (w.aux_decl_33 β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → aux_sym_1850 (w.aux_decl_33 β) (aux_sym_5355 z) = z := by
    intro z hz
    refine (w.aux_decl_33 β).ext_elem fun j => ?_
    rw [aux_sym_9833.Field.aux_eq_lem_9834, h_step_23904]
    simp only [zmodDef_268]
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt (hz j).1 (hz j).2
  obtain ⟨aux_sym_3135, h_step_10338⟩ : ∃ f : 𝓞 L → ρ', f = fun z => (aux_sym_10547.symm (aux_sym_5355 z)).2 := ⟨_, rfl⟩
  have h_step_10939 : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.aux_decl_33 β).repr z j ∧
      (w.aux_decl_33 β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → aux_sym_10547 (w.aux_sym_3555 P (n + 1) z, aux_sym_3135 z) = aux_sym_5355 z := by
    intro z hz
    have h := h_step_45849 (aux_sym_10547.symm (aux_sym_5355 z)).1 (aux_sym_10547.symm (aux_sym_5355 z)).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply, hiv z hz] at h
    rw [h, h_step_10338]
    exact Equiv.apply_symm_apply aux_sym_10547 (aux_sym_5355 z)
  obtain ⟨dec, h_step_2608⟩ : ∃ f : ZMod ((P : ℕ) ^ (n + 1)) × ρ' → ℤ,
      f = fun ar => numberFieldDef_21 L (aux_sym_1850 (w.aux_decl_33 β) (aux_sym_10547 ar)) := ⟨_, rfl⟩
  have h_step_26120 : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.aux_decl_33 β).repr z j ∧
      (w.aux_decl_33 β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → dec (w.aux_sym_3555 P (n + 1) z, aux_sym_3135 z) = numberFieldDef_21 L z := by
    intro z hz
    rw [h_step_2608]
    simp only
    rw [h_step_10939 z hz, hiv z hz]
  have h_step_31253 : Function.Injective dec := by
    intro a b h
    rw [h_step_2608] at h
    exact aux_sym_10547.injective (aux_sym_9833.Field.aux_injective_lem_133 (w.aux_decl_33 β) ((numberFieldDef_21 L).injective h))
  have h_step_7958 : ∀ o, w.aux_sym_3555 P (n + 1) (Lt o) = w.aux_sym_3555 P (n + 1) (aux_sym_10258 o) +
      ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
        ((((T.aux_sym_10172 β N' P n o).val : ℕ) : ZMod ((P : ℕ) ^ n)).val : ZMod ((P : ℕ) ^ (n + 1))) := by
    intro o
    rw [MeasureGaloisNs118.zmod_lem_127, h_step_44441, h_step_34942, T.zmod_of_alg_hom_lem_2 β hIn hP hn, T.zmod_of_alg_hom_lem_2 β hIn hP hn, T.zmod_lem_107 hIn hP hn]
    ring
  obtain ⟨good, h_step_52168⟩ : ∃ g : aux_sym_1797 → Prop, g = fun o => ∀ j,
      (0 ≤ (w.aux_decl_33 β).repr (aux_sym_10258 o) j ∧ (w.aux_decl_33 β).repr (aux_sym_10258 o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
      (0 ≤ (w.aux_decl_33 β).repr (Lt o) j ∧ (w.aux_decl_33 β).repr (Lt o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) :=
    ⟨_, rfl⟩
  obtain ⟨φ, h_step_6776⟩ : ∃ f : ((m : w.finsetDef_213 Y N') → Fin (AuxClass.size (m : aux_sym_247))) →
      ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ',
      f = fun x => (w.aux_sym_3555 P (n + 1) (aux_sym_10258 (aux_sym_383 _ x)),
        (((T.aux_sym_10172 β N' P n (aux_sym_383 _ x)).val : ℕ) : ZMod ((P : ℕ) ^ n)),
        aux_sym_3135 (aux_sym_10258 (aux_sym_383 _ x)), aux_sym_3135 (Lt (aux_sym_383 _ x))) := ⟨_, rfl⟩
  obtain ⟨AuxStruct77, h_step_43943⟩ : ∃ G : Set ((m : w.finsetDef_213 Y N') → Fin (AuxClass.size (m : aux_sym_247))),
      G = {x | good (aux_sym_383 _ x)} := ⟨_, rfl⟩
  have h_step_30587 : ∀ x ∈ AuxStruct77, ∀ j,
      (0 ≤ (w.aux_decl_33 β).repr (aux_sym_10258 (aux_sym_383 _ x)) j ∧
        (w.aux_decl_33 β).repr (aux_sym_10258 (aux_sym_383 _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
      (0 ≤ (w.aux_decl_33 β).repr (Lt (aux_sym_383 _ x)) j ∧
        (w.aux_decl_33 β).repr (Lt (aux_sym_383 _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) := by
    intro x hx
    rw [h_step_43943, Set.mem_setOf_eq, h_step_52168] at hx
    exact hx
  have hφ : Set.InjOn φ AuxStruct77 := by
    intro x hx x' hx' h
    have hx1 := h_step_30587 x hx
    have hx2 := h_step_30587 x' hx'
    rw [h_step_6776] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have h_step_6454 : aux_sym_10258 (aux_sym_383 _ x) = aux_sym_10258 (aux_sym_383 _ x') := by
      apply (numberFieldDef_21 L).injective
      rw [← h_step_26120 _ (fun j => (hx1 j).1), ← h_step_26120 _ (fun j => (hx2 j).1), h1, h3]
    have h_step_29420 : Lt (aux_sym_383 _ x) = Lt (aux_sym_383 _ x') := by
      apply (numberFieldDef_21 L).injective
      rw [← h_step_26120 _ (fun j => (hx1 j).2), ← h_step_26120 _ (fun j => (hx2 j).2), h_step_7958, h_step_7958, h1, h2, h4]
    rw [h_step_34942] at h_step_6454
    rw [h_step_44441] at h_step_29420
    have := MeasureGaloisNs26.eq_of_alg_hom_lem_206 T β hY hN hP u h_step_6454 h_step_29420
    rwa [eq_of_finset_lem_205, eq_of_finset_lem_205] at this
  obtain ⟨ℓ, h_step_46911⟩ : ∃ f : ((m : w.finsetDef_213 Y N') → Fin (AuxClass.size (m : aux_sym_247))) → ℤ,
      f = fun x => numberFieldDef_21 L (aux_sym_10258 (aux_sym_383 _ x)) := ⟨_, rfl⟩
  obtain ⟨aux_sym_3989, h_step_54205⟩ : ∃ f : ((m : w.finsetDef_213 Y N') → Fin (AuxClass.size (m : aux_sym_247))) → ℤ,
      f = fun x => numberFieldDef_21 L (Lt (aux_sym_383 _ x)) := ⟨_, rfl⟩
  have hℓ : ∀ x ∈ AuxStruct77, ℓ x = dec ((φ x).1, (φ x).2.2.1) := by
    intro x hx
    rw [h_step_46911, h_step_6776]
    exact (h_step_26120 _ fun j => (h_step_30587 x hx j).1).symm
  have h_step_30142 : ∀ x ∈ AuxStruct77, aux_sym_3989 x = dec ((φ x).1 + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
      (((φ x).2.1.val : ℕ) : ZMod ((P : ℕ) ^ (n + 1))), (φ x).2.2.2) := by
    intro x hx
    rw [h_step_54205, h_step_6776]
    simp only
    rw [← h_step_7958]
    exact (h_step_26120 _ fun j => (h_step_30587 x hx j).2).symm
  have h_step_48247 := MeasureGaloisNs103.card_eq_of_galois_number_field_lem_2 w hY hN
  have hcard : Fintype.card (ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ') ≤
      Fintype.card ((m : w.finsetDef_213 Y N') → Fin (AuxClass.size (m : aux_sym_247))) := by
    have hr : Fintype.card ρ' * (P : ℕ) ^ (n + 1) = (c₁ * (P : ℕ) ^ (n + 1)) ^ Fintype.card w.D := by
      have h := Fintype.card_congr aux_sym_10547
      rw [Fintype.card_prod, ZMod.card, AuxNs1686.card_eq_lem_11] at h
      rw [mul_comm]
      exact h
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, h_step_48247]
    exact MeasureGaloisNs103.aux_le_lem_7420 hd h_step_40752 h_step_28053 hr hcle
  have aux_sym_10866 := T.of_alg_hom_zmod_lem β hIn hP hn hE
  have h_step_53101 : AuxNs2909 (aux_sym_352 (E 0) (T.aux_sym_3736 P n (E 1))) := by
    have := aux_lem_17925 aux_sym_10866.1 (piFinTwoEquiv fun _ => ZMod ((P : ℕ) ^ n))
    exact this
  have h_step_3221 : ∀ (i : Fin 2) (o : aux_sym_1797),
      T.aux_sym_2303 β N' P n i (aux_sym_383 (w.finsetDef_213 Y N') (aux_sym_9859 (w.finsetDef_213 Y N') o)) = T.aux_sym_2303 β N' P n i o :=
    fun i o => eq_of_finset_lem_437 (T.of_alg_hom_lem_8 β hY hN i) o
  have h_step_24901 : aux_sym_297 (fun o => (E 0 o, T.aux_sym_3736 P n (E 1) o) ≠
      ((((φ (aux_sym_9859 (w.finsetDef_213 Y N') o)).1.val : ℕ) : ZMod ((P : ℕ) ^ n)) -
        ((T.aux_sym_120 P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ n)) * (φ (aux_sym_9859 (w.finsetDef_213 Y N') o)).2.1,
        (φ (aux_sym_9859 (w.finsetDef_213 Y N') o)).2.1)) ≤ 2 * AuxNs4950.aux_decl_515 P n N' := by
    have h0 := aux_sym_10866.2 0
    have h1 := aux_sym_10866.2 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    calc _ ≤ aux_sym_297 (fun o => E 0 o ≠ aux_sym_4713 ((P : ℕ) ^ n) (T.aux_sym_2303 β N' P n 0) o) +
          aux_sym_297 (fun o => T.aux_sym_3736 P n (E 1) o ≠ aux_sym_4713 ((P : ℕ) ^ n) (T.aux_sym_2303 β N' P n 1) o) := by
          apply MeasureGaloisNs118.aux_le_lem_1819
          intro o ho
          by_contra aux_sym_8036
          push_neg at aux_sym_8036
          apply ho
          rw [aux_sym_8036.1, aux_sym_8036.2, h_step_6776]
          simp only [aux_sym_4713]
          rw [← h_step_3221 0 o, ← h_step_3221 1 o]
          simp only [AuxNs1686.AuxNs6106.aux_sym_2303, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Int.cast_natCast]
          rw [h_step_34942, T.zmod_of_alg_hom_lem_2 β hIn hP hn, MeasureGaloisNs118.zmod_lem_55]
      _ ≤ AuxNs4950.aux_decl_515 P n N' + AuxNs4950.aux_decl_515 P n N' := add_le_add h0 h1
      _ = 2 * AuxNs4950.aux_decl_515 P n N' := by ring
  have h_step_16837 : aux_sym_297 (fun o => aux_sym_9859 (w.finsetDef_213 Y N') o ∉ AuxStruct77) ≤
      2 * Fintype.card w.D * (2 * (4 * w.aux_sym_9065 ^ 7 * S⁻¹ ^ 200) + ((P : ℕ) ^ (n + 1) : ℕ) / ((Y : ℝ) * N')) := by
    have hb := MeasureGaloisNs224.card_le_of_alg_hom_lem T β hY hN h_step_18664 hQ (t := 4 * w.aux_sym_9065 ^ 7 * S⁻¹ ^ 200) (u := u)
      (u' := u + T.u P) (fun o j => MeasureGaloisNs119.le_of_number_field_alg_hom_lem T β hP hY hN hS hζ hu o j)
    rw [← hc₁] at hb
    refine le_trans (MeasureGaloisNs118.aux_le_lem_857 ?_) hb
    intro o ho hg
    apply ho
    rw [h_step_43943, Set.mem_setOf_eq, h_step_52168, h_step_34942, h_step_44441]
    beta_reduce
    rw [h_step_45727, h_step_45727]
    exact hg
  have h_step_13602 : 0 ≤ AuxNs4950.aux_decl_515 P n N' := by unfold AuxNs4950.aux_decl_515; positivity
  have h_step_13443 : 4 * AuxNs4950.aux_decl_515 P n N' + 2 * aux_sym_297 (fun o => aux_sym_9859 (w.finsetDef_213 Y N') o ∉ AuxStruct77) ≤ w.cardDef_94 S P n Y N' := by
    unfold AuxNs1686.cardDef_94
    push_cast at h_step_16837 ⊢
    nlinarith [h_step_16837]
  have hτ' : 4 * AuxNs4950.aux_decl_515 P n N' + 2 * aux_sym_297 (fun o => aux_sym_9859 (w.finsetDef_213 Y N') o ∉ AuxStruct77) ≤ 1 := h_step_13443.trans hτ
  obtain ⟨M⟩ := AuxStruct27.log_card_nonempty_of_zmod_lem (w.core P).W' h_step_53101 φ hφ hcard ℓ aux_sym_3989 dec h_step_31253 hℓ h_step_30142 (T.aux_sym_120 P n (false, u)) h_step_13602 h_step_24901 hτ'
  have hf1 : (fun o => ℓ (aux_sym_9859 (w.finsetDef_213 Y N') o)) = T.AuxNs34 β N' (false, u) := by
    funext o
    rw [h_step_46911, h_step_34942]
    beta_reduce
    rw [h_step_45727]
    rfl
  have hf2 : (fun o => aux_sym_3989 (aux_sym_9859 (w.finsetDef_213 Y N') o)) = T.AuxNs34 β N' (true, u + T.u P) := by
    funext o
    rw [h_step_54205, h_step_44441]
    beta_reduce
    rw [h_step_45727]
    rfl
  rw [hf1, hf2] at M
  refine ⟨MeasureGaloisNs118.zmodPrimeFinsetDef_2 M ?_⟩
  have hM1 : 1 ≤ w.aux_sym_1597 Y N' := by
    unfold AuxNs1686.aux_sym_1597
    rw [Nat.one_le_div_iff (by omega)]
    calc Y ≤ Y * N' := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (Y * N') ^ Fintype.card w.D := Nat.le_self_pow (by omega) _
  unfold AuxNs1686.logDef_17
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply MeasureGaloisNs103.aux_le_lem_1946 (by have := aux_sym_9130 (fun o => aux_sym_9859 (w.finsetDef_213 Y N') o ∉ AuxStruct77); positivity) h_step_13443
  · have := Real.log_natCast_nonneg (Fintype.card ((m : w.finsetDef_213 Y N') → Fin (AuxClass.size (m : aux_sym_247))))
    linarith
  · rw [h_step_48247]
    linarith [MeasureGaloisNs103.log_le_lem_513 h_step_40752 hM1]

end AuxNs1686.AuxNs6106

end aux_sym_9833.Field.AuxNs305
