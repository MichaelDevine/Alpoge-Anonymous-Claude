module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs80
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def zmodOptionDef {D μ : Type} (q : Option μ → ℕ) (v : ∀ i, aux_sym_8728 D (q i)) : ∀ i, aux_sym_8728 D (q i)
  | none => v none
  | some k => v (some k) + fun j => (((v none j).val : ℕ) : ZMod (q (some k)))

def zmodOptionDef_2 {D μ : Type} (q : Option μ → ℕ) (v : ∀ i, aux_sym_8728 D (q i)) : ∀ i, aux_sym_8728 D (q i)
  | none => v none
  | some k => v (some k) - fun j => (((v none j).val : ℕ) : ZMod (q (some k)))

def auxDef_363 (D : Type) {μ : Type} (q : Option μ → ℕ) : (∀ i, aux_sym_8728 D (q i)) ≃ (∀ i, aux_sym_8728 D (q i)) where
  toFun := zmodOptionDef q
  invFun := zmodOptionDef_2 q
  left_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => simp [zmodOptionDef, zmodOptionDef_2]
  right_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => simp [zmodOptionDef, zmodOptionDef_2]

def optionDef_86 (E : AuxNs3964 L) {μ : Type} {q : Option μ → ℕ} (V : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) :
    ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)
  | none => V none
  | some k => E.aux_sym_10502 (V (some k)) (V none)

theorem of_option_lem_8 (E : AuxNs3964 L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    [∀ i, NeZero (q i)] {V : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)} (hV : E.auxDef_4480 V) : E.auxDef_4480 (optionDef_86 E V) := by
  have h := aux_sym_1069.aux_lem_17925 hV (auxDef_363 E.w.D q)
  have he : (fun o i => optionDef_86 E V i o) = fun o => auxDef_363 E.w.D q (fun i => V i o) := by
    funext o i
    cases i with
    | none => rfl
    | some k => rfl
  unfold AuxNs3964.auxDef_4480
  rw [he]
  exact h

theorem zmod_eq_lem_172 (E : AuxNs3964 L) (r : ℕ) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (o : aux_sym_1797) (j : E.w.D) :
    E.aux_sym_81 r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [AuxNs3964.aux_sym_81, zmodDef_268, AuxNs305.AuxNs1686.algHomDef_175]
  rw [aux_sym_9833.Field.aux_sym_1850, Module.Basis.repr_sum_self, Int.cast_natCast]

theorem eq_of_option_lem_38 (E : AuxNs3964 L) {μ : Type} {q : Option μ → ℕ} [∀ i, NeZero (q i)]
    (V : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (r : ℕ) (k : μ) (hq : E.P ^ r ∣ q (some k)) (o : aux_sym_1797) :
    E.aux_sym_81 r (optionDef_86 E V (some k)) o = E.aux_sym_81 r (V (some k)) o + E.aux_sym_81 r (V none) o := by
  funext j
  simp only [zmod_eq_lem_172, Pi.add_apply]
  have hc : ∀ a : ZMod (q (some k)), ((a.val : ℕ) : ZMod (E.P ^ r)) = ZMod.castHom hq (ZMod (E.P ^ r)) a := by
    intro a
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [hc, hc, show optionDef_86 E V (some k) o j = V (some k) o j + (((V none o j).val : ℕ) : ZMod (q (some k)))
    from rfl, map_add, map_natCast]

theorem eq_of_option_lem_3 (E : AuxNs3964 L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (r : ℕ) (o : aux_sym_1797) :
    E.matrixSumDef_18 (matrixOptionDef_8 μ) r X none o = E.aux_sym_81 r (X none) o := by
  simp only [AuxNs3964.matrixSumDef_18, AuxNs3964.matrixOptionDef_8]
  rw [Finset.sum_eq_single none]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem eq_of_option_lem_6 (E : AuxNs3964 L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (r : ℕ) (k : μ) (o : aux_sym_1797) :
    E.matrixSumDef_18 (matrixOptionDef_8 μ) r X (some k) o = E.aux_sym_81 r (X (some k)) o + E.aux_sym_81 r (X none) o := by
  simp only [AuxNs3964.matrixSumDef_18, AuxNs3964.matrixOptionDef_8]
  rw [Fintype.sum_option]
  simp only [reduceCtorEq, false_or, ne_eq, not_false_eq_true, true_and, ite_true, one_smul, Option.some.injEq]
  rw [Finset.sum_eq_single k]
  · simp [add_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem aux_le_lem_857 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono (fun o ho => h o ho)

theorem aux_le_lem_3054 (A B : aux_sym_1797 → Prop) : aux_sym_297 (fun o => A o ∨ B o) ≤ aux_sym_297 A + aux_sym_297 B :=
  measureReal_union_le _ _

end aux_sym_10207.AuxNs3964.MeasureGaloisNs80

end
