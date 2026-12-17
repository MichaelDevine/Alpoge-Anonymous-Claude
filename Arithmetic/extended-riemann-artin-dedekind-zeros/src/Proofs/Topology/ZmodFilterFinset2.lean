module

public import Proofs.Measure.MeasureZmodFilterDefs3

@[expose] public section

open scoped BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs4212

open aux_sym_9833 aux_sym_4249

def aux_decl_351 (n j : ℕ) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) : ZMod (2 ^ j) :=
  ((p.1.val + 2 ^ n * p.2.val : ℕ) : ZMod (2 ^ j))

theorem eq_of_zmod_lem_138 {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (aux_decl_351 n j p).val = p.1.val + 2 ^ n * p.2.val := by
  have h1 : p.1.val < 2 ^ n := ZMod.val_lt _
  have h2 : p.2.val + 1 ≤ 2 ^ (j - n) := ZMod.val_lt _
  have h3 : 2 ^ n * 2 ^ (j - n) = 2 ^ j := by rw [← pow_add, Nat.add_sub_cancel' hnj]
  have hlt : p.1.val + 2 ^ n * p.2.val < 2 ^ j := by
    calc p.1.val + 2 ^ n * p.2.val < 2 ^ n + 2 ^ n * p.2.val := Nat.add_lt_add_right h1 _
      _ = 2 ^ n * (p.2.val + 1) := by ring
      _ ≤ 2 ^ n * 2 ^ (j - n) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ j := h3
  unfold aux_decl_351
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem aux_injective_lem_50 {n j : ℕ} (hnj : n ≤ j) : Function.Injective (aux_decl_351 n j) := by
  intro p q h
  have aux_sym_6589 := congrArg ZMod.val h
  rw [eq_of_zmod_lem_138 hnj, eq_of_zmod_lem_138 hnj] at aux_sym_6589
  have hP : 0 < 2 ^ n := by positivity
  have h1 : p.1.val = q.1.val := by
    have := congrArg (· % 2 ^ n) aux_sym_6589
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt p.1),
      Nat.mod_eq_of_lt (ZMod.val_lt q.1)] using this
  have h2 : p.2.val = q.2.val := by
    have := congrArg (· / 2 ^ n) aux_sym_6589
    simpa [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (ZMod.val_lt p.1),
      Nat.div_eq_of_lt (ZMod.val_lt q.1)] using this
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

theorem aux_bijective_lem_47 {n j : ℕ} (hnj : n ≤ j) : Function.Bijective (aux_decl_351 n j) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨aux_injective_lem_50 hnj, ?_⟩
  simp only [Fintype.card_prod, ZMod.card]
  rw [← pow_add, Nat.add_sub_cancel' hnj]

abbrev AuxNs1402 (κ m n : ℕ) : Type := AuxStruct196 κ m → ZMod (2 ^ n)

abbrev Top (κ m : ℕ) (k : Fin (m + 1) → ℕ) (n : ℕ) : Type := ∀ α : AuxStruct196 κ m, ZMod (2 ^ (k α.2 - n))

def auxDef_11098 {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (hk : ∀ i, n ≤ k i) :
    AuxNs1402 κ m n × Top κ m k n ≃ aux_sym_2880 (κ := κ) (fun i => 2 ^ k i) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
    (Equiv.piCongrRight fun α : AuxStruct196 κ m => Equiv.ofBijective _ (aux_bijective_lem_47 (hk α.2)))

theorem aux_eq_lem_8156 {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (hk : ∀ i, n ≤ k i)
    (p : AuxNs1402 κ m n × Top κ m k n) (α : AuxStruct196 κ m) : auxDef_11098 hk p α = aux_decl_351 n (k α.2) (p.1 α, p.2 α) := rfl

def zmodFinsetDef_28 {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N : ℕ)
    (p : AuxNs1402 κ m n × Top κ m k n) (x : aux_sym_8954 𝓔 N) : AuxNs1402 κ m n × Top κ m k n :=
  (fun α => p.1 α + ((finsetDef_400 𝓔 N x α : ℤ) : ZMod (2 ^ n)), p.2)

theorem bijective_of_finset_lem_4 {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N : ℕ)
    (x : aux_sym_8954 𝓔 N) : Function.Bijective fun p : AuxNs1402 κ m n × Top κ m k n => zmodFinsetDef_28 𝓔 N p x :=
  (Equiv.prodCongr (Equiv.addRight fun α => ((finsetDef_400 𝓔 N x α : ℤ) : ZMod (2 ^ n)))
    (Equiv.refl (Top κ m k n))).bijective

end aux_sym_10207.Filter.AuxNs4212
