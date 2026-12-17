module

public import Proofs.Matrix.MatrixFinsetSum11

@[expose] public section

open scoped BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs5805.MeasureZmodNs18

def aux_decl_351 (q m : ℕ) (p : ZMod q × ZMod m) : ZMod (q * m) := ((p.1.val + q * p.2.val : ℕ) : ZMod (q * m))

theorem lt_of_zmod_lem_14 (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) : p.1.val + q * p.2.val < q * m := by
  have h1 := ZMod.val_lt p.1
  have h2 := ZMod.val_lt p.2
  have h3 : p.2.val + 1 ≤ m := h2
  nlinarith

theorem eq_of_zmod_lem_86 (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) :
    (aux_decl_351 q m p).val = p.1.val + q * p.2.val :=
  ZMod.val_natCast_of_lt (lt_of_zmod_lem_14 q m p)

theorem aux_bijective_lem_47 (q m : ℕ) [NeZero q] [NeZero m] : Function.Bijective (aux_decl_351 q m) := by
  have hinj : Function.Injective (aux_decl_351 q m) := by
    intro p p' h
    have aux_sym_6589 := congrArg ZMod.val h
    rw [eq_of_zmod_lem_86, eq_of_zmod_lem_86] at aux_sym_6589
    have hq : 0 < q := NeZero.pos q
    have h1 : p.1.val = p'.1.val := by
      have := congrArg (· % q) aux_sym_6589
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h2 : p.2.val = p'.2.val := by
      have := congrArg (· / q) aux_sym_6589
      rwa [Nat.add_mul_div_left _ _ hq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.div_eq_of_lt (ZMod.val_lt _), zero_add, zero_add] at this
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  simp [ZMod.card]

theorem zmod_eq_lem_175 (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) :
    ((((aux_decl_351 q m p).val / q : ℕ)) : ZMod m) = p.2 := by
  rw [eq_of_zmod_lem_86, Nat.add_mul_div_left _ _ (NeZero.pos q), Nat.div_eq_of_lt (ZMod.val_lt _), zero_add,
    ZMod.natCast_zmod_val]

theorem zmod_sum_lem_5 {N : ℕ} {k : Type} [Fintype k] (g z e u Q : k → ℤ) (E : k → ZMod N)
    (hE : ∀ l, ((e l : ℤ) : ZMod N) = E l) (hz : ∀ l, z l = e l + N * Q l) (q t : ℤ) :
    ((∑ l, g l * (z l + q * u l) - t : ℤ) : ZMod N) =
      ∑ l, (g l : ZMod N) * E l + ((∑ l, g l * (q * u l) - t : ℤ) : ZMod N) := by
  simp only [hz, ← hE]
  push_cast
  simp only [ZMod.natCast_self, zero_mul, add_zero, mul_add, Finset.sum_add_distrib]
  ring

open MeasureTheory aux_sym_4249.aux_sym_1256 in
theorem aux_le_lem_8408 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono fun o ho => h o ho

open MeasureTheory aux_sym_4249.aux_sym_1256 in
theorem aux_le_lem_9602 (A B : aux_sym_1797 → Prop) : aux_sym_297 (fun o => A o ∨ B o) ≤ aux_sym_297 A + aux_sym_297 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

open MeasureTheory aux_sym_4249.aux_sym_1256 in
theorem sum_le_lem_379 {ι : Type} [Fintype ι] (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun o => ∃ i, A i o) ≤ ∑ i, aux_sym_297 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold aux_sym_297
  rw [e]
  exact measureReal_biUnion_finset_le _ _

end aux_sym_10207.AuxNs214.AuxNs5805.MeasureZmodNs18
