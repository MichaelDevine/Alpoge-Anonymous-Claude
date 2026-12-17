module
public import Proofs.Measure.MeasureGaloisNumberField336
public import Proofs.Measure.MeasureZmodFinset6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6740
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4982

variable {D : Type} [Fintype D] [DecidableEq D]

private theorem aux_lt_lem_719 {s M : ℕ} [NeZero M] (hs : s ∣ M) : 0 < s :=
  Nat.pos_of_ne_zero fun h => NeZero.ne M (Nat.eq_zero_of_zero_dvd (h ▸ hs))

private theorem aux_eq_lem_6077 {s N N₁ : ℕ} [NeZero N₁] [NeZero (N₁ / s)] (hs₁ : s ∣ N₁) (x : aux_sym_8728 D N)
    (r : aux_sym_8728 D (N₁ / s)) (j : D) : (zmodDef_264 s x r j).val = (x j).val % s + s * (r j).val := by
  have hs0 : 0 < s := aux_lt_lem_719 hs₁
  have hr : (r j).val + 1 ≤ N₁ / s := (r j).val_lt
  have h1 : s * (r j).val + s ≤ N₁ := by
    calc s * (r j).val + s = s * ((r j).val + 1) := by ring
      _ ≤ s * (N₁ / s) := Nat.mul_le_mul_left _ hr
      _ = N₁ := Nat.mul_div_cancel' hs₁
  have h2 := Nat.mod_lt (x j).val hs0
  exact ZMod.val_natCast_of_lt (by omega)

private theorem aux_bijective_lem_3 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) :
    Function.Bijective fun p : aux_sym_8728 D N × aux_sym_8728 D (N₁ / s) => (zmodDef_264 s p.1 p.2, zmodDef_254 s p.1 p.2) := by
  have hs0 : 0 < s := aux_lt_lem_719 hs
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨x', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have em : ∀ j, (x j).val % s = (x' j).val % s := by
      intro j
      have e1 := congrArg (fun y => (y j).val % s) h1
      simpa only [aux_eq_lem_6077 hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using e1
    have hr : ∀ j, r j = r' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      simp only [aux_eq_lem_6077 hs₁, em j] at e1
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel e1))
    have h_step_12771 : r = r' := funext hr
    subst h_step_12771
    have hx : ∀ j, x j = x' j := by
      intro j
      have e2 := congrFun h2 j
      simp only [zmodDef_254, sub_left_inj] at e2
      have hb : ∀ y : aux_sym_8728 D N, (y j).val / s < N / s := fun y =>
        (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (y j).val_lt)
      have aux_sym_7311 := congrArg ZMod.val e2
      rw [ZMod.val_natCast_of_lt (hb x), ZMod.val_natCast_of_lt (hb x')] at aux_sym_7311
      apply ZMod.val_injective
      rw [← Nat.mod_add_div (x j).val s, ← Nat.mod_add_div (x' j).val s, em j, aux_sym_7311]
    exact Prod.ext (funext hx) rfl
  · have key : N * (N₁ / s) = N₁ * (N / s) := by
      rw [← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]
    simp only [aux_sym_8728, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [← mul_pow, ← mul_pow, key]

private theorem aux_bijective_lem_41 {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ)
    [∀ i, NeZero (N i)] [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)]
    (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i) :
    Function.Bijective fun p : (∀ i, aux_sym_8728 D (N i)) × (∀ i, aux_sym_8728 D (N₁ i / s)) =>
      ((fun i => (zmodDef_264 s (p.1 i) (p.2 i) : aux_sym_8728 D (N₁ i))),
        (fun i => (zmodDef_254 s (p.1 i) (p.2 i) : aux_sym_8728 D (N i / s)))) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨t, r⟩ ⟨t', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hi : ∀ i, (t i, r i) = (t' i, r' i) := fun i =>
      (aux_bijective_lem_3 (D := D) (hs i).1 (hs i).2).1
        (Prod.ext (congrFun h1 i) (congrFun h2 i))
    exact Prod.ext (funext fun i => (Prod.mk.inj (hi i)).1) (funext fun i => (Prod.mk.inj (hi i)).2)
  · have hc : ∀ i, Fintype.card (aux_sym_8728 D (N i)) * Fintype.card (aux_sym_8728 D (N₁ i / s)) =
        Fintype.card (aux_sym_8728 D (N₁ i)) * Fintype.card (aux_sym_8728 D (N i / s)) := fun i => by
      rw [← Fintype.card_prod, ← Fintype.card_prod]
      exact Fintype.card_of_bijective (aux_bijective_lem_3 (D := D) (hs i).1 (hs i).2)
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
      Fintype.card_pi, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hc i

theorem aux_lem_30689 {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ) [∀ i, NeZero (N i)]
    [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)] (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i)
    {T : ∀ i, aux_sym_1797 → aux_sym_8728 D (N i)} {R : ∀ i, aux_sym_1797 → aux_sym_8728 D (N₁ i / s)}
    (h : AuxNs2909 (aux_sym_352 (fun o i => T i o) (fun o i => R i o))) :
    AuxNs2909 (aux_sym_352 (fun o i => (zmodDef_264 s (T i o) (R i o) : aux_sym_8728 D (N₁ i)))
      (fun o i => (zmodDef_254 s (T i o) (R i o) : aux_sym_8728 D (N i / s)))) := by
  exact aux_sym_1069.aux_lem_17925 h (Equiv.ofBijective _ (aux_bijective_lem_41 (D := D) s N N₁ hs))

theorem aux_lem_18235 {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ) [∀ i, NeZero (N i)]
    [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)] (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i)
    {T : ∀ i, aux_sym_1797 → aux_sym_8728 D (N i)} {R : ∀ i, aux_sym_1797 → aux_sym_8728 D (N₁ i / s)} {Θ : Type} [Fintype Θ] (V : aux_sym_1797 → Θ)
    (h : AuxNs2909 (aux_sym_352 V (aux_sym_352 (fun o i => T i o) (fun o i => R i o)))) :
    AuxNs2909 (aux_sym_352 V (aux_sym_352 (fun o i => (zmodDef_264 s (T i o) (R i o) : aux_sym_8728 D (N₁ i)))
      (fun o i => (zmodDef_254 s (T i o) (R i o) : aux_sym_8728 D (N i / s))))) := by
  exact aux_sym_1069.aux_lem_17925 h
    (Equiv.prodCongr (Equiv.refl Θ) (Equiv.ofBijective _ (aux_bijective_lem_41 (D := D) s N N₁ hs)))

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6740
