module

public import Proofs.MatrixLinear.MatrixLinearNs1728MatrixDetLt

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2666.ConvexMeasureNs338

def core_arithmetic_eq_lem_224 (q m : ℕ) (p : ZMod q × ZMod m) : ZMod (q * m) := ((p.1.val + q * p.2.val : ℕ) : ZMod (q * m))

theorem artin_galois_lt_of_zmod_lem_4 (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) : p.1.val + q * p.2.val < q * m := by
  have h1 := ZMod.val_lt p.1
  have h2 := ZMod.val_lt p.2
  have h3 : p.2.val + 1 ≤ m := h2
  nlinarith

theorem convex_measure_eq_of_zmod_lem_168 (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) :
    (core_arithmetic_eq_lem_224 q m p).val = p.1.val + q * p.2.val :=
  ZMod.val_natCast_of_lt (artin_galois_lt_of_zmod_lem_4 q m p)

theorem inj_bij_eq_lem_4 (q m : ℕ) [NeZero q] [NeZero m] : Function.Bijective (core_arithmetic_eq_lem_224 q m) := by
  have hinj : Function.Injective (core_arithmetic_eq_lem_224 q m) := by
    intro p p' h
    have core_arithmetic_eq_lem_15176 := congrArg ZMod.val h
    rw [convex_measure_eq_of_zmod_lem_168, convex_measure_eq_of_zmod_lem_168] at core_arithmetic_eq_lem_15176
    have hq : 0 < q := NeZero.pos q
    have h1 : p.1.val = p'.1.val := by
      have := congrArg (· % q) core_arithmetic_eq_lem_15176
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h2 : p.2.val = p'.2.val := by
      have := congrArg (· / q) core_arithmetic_eq_lem_15176
      rwa [Nat.add_mul_div_left _ _ hq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.div_eq_of_lt (ZMod.val_lt _), zero_add, zero_add] at this
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  simp [ZMod.card]

theorem zmod_eq_lem_770 (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) :
    ((((core_arithmetic_eq_lem_224 q m p).val / q : ℕ)) : ZMod m) = p.2 := by
  rw [convex_measure_eq_of_zmod_lem_168, Nat.add_mul_div_left _ _ (NeZero.pos q), Nat.div_eq_of_lt (ZMod.val_lt _), zero_add,
    ZMod.natCast_zmod_val]

theorem sum_zmod_eq_lem_52 {N : ℕ} {k : Type} [Fintype k] (g z e u Q : k → ℤ) (E : k → ZMod N)
    (hE : ∀ l, ((e l : ℤ) : ZMod N) = E l) (hz : ∀ l, z l = e l + N * Q l) (q t : ℤ) :
    ((∑ l, g l * (z l + q * u l) - t : ℤ) : ZMod N) =
      ∑ l, (g l : ZMod N) * E l + ((∑ l, g l * (q * u l) - t : ℤ) : ZMod N) := by
  simp only [hz, ← hE]
  push_cast
  simp only [ZMod.natCast_self, zero_mul, add_zero, mul_add, Finset.sum_add_distrib]
  ring

open MeasureTheory PlacedTensorLiouville.MatrixLinearNs370 in
theorem convex_measure_le_lem_3416 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono fun o ho => h o ho

open MeasureTheory PlacedTensorLiouville.MatrixLinearNs370 in
theorem convex_measure_le_lem_3920 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun o => A o ∨ B o) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

open MeasureTheory PlacedTensorLiouville.MatrixLinearNs370 in
theorem sum_exists_lem_286 {ι : Type} [Fintype ι] (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun o => ∃ i, A i o) ≤ ∑ i, card_abs_prod_le_lem (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold card_abs_prod_le_lem
  rw [e]
  exact measureReal_biUnion_finset_le _ _

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2666.ConvexMeasureNs338
