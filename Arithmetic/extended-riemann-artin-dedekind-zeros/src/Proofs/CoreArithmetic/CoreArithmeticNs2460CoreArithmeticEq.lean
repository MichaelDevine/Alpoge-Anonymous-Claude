module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.CoreArithmeticNs2460

open AnalyticZeroFree PlacedTensorLiouville

def core_arithmetic_eq_lem_224 (n j : ℕ) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) : ZMod (2 ^ j) :=
  ((p.1.val + 2 ^ n * p.2.val : ℕ) : ZMod (2 ^ j))

theorem core_arithmetic_eq_of_zmod_lem_98 {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (core_arithmetic_eq_lem_224 n j p).val = p.1.val + 2 ^ n * p.2.val := by
  have h1 : p.1.val < 2 ^ n := ZMod.val_lt _
  have h2 : p.2.val + 1 ≤ 2 ^ (j - n) := ZMod.val_lt _
  have h3 : 2 ^ n * 2 ^ (j - n) = 2 ^ j := by rw [← pow_add, Nat.add_sub_cancel' hnj]
  have hlt : p.1.val + 2 ^ n * p.2.val < 2 ^ j := by
    calc p.1.val + 2 ^ n * p.2.val < 2 ^ n + 2 ^ n * p.2.val := Nat.add_lt_add_right h1 _
      _ = 2 ^ n * (p.2.val + 1) := by ring
      _ ≤ 2 ^ n * 2 ^ (j - n) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ j := h3
  unfold core_arithmetic_eq_lem_224
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem inj_eq_lem_64 {n j : ℕ} (hnj : n ≤ j) : Function.Injective (core_arithmetic_eq_lem_224 n j) := by
  intro p q h
  have core_arithmetic_eq_lem_15176 := congrArg ZMod.val h
  rw [core_arithmetic_eq_of_zmod_lem_98 hnj, core_arithmetic_eq_of_zmod_lem_98 hnj] at core_arithmetic_eq_lem_15176
  have hP : 0 < 2 ^ n := by positivity
  have h1 : p.1.val = q.1.val := by
    have := congrArg (· % 2 ^ n) core_arithmetic_eq_lem_15176
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt p.1),
      Nat.mod_eq_of_lt (ZMod.val_lt q.1)] using this
  have h2 : p.2.val = q.2.val := by
    have := congrArg (· / 2 ^ n) core_arithmetic_eq_lem_15176
    simpa [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (ZMod.val_lt p.1),
      Nat.div_eq_of_lt (ZMod.val_lt q.1)] using this
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

theorem inj_bij_eq_lem_4 {n j : ℕ} (hnj : n ≤ j) : Function.Bijective (core_arithmetic_eq_lem_224 n j) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨inj_eq_lem_64 hnj, ?_⟩
  simp only [Fintype.card_prod, ZMod.card]
  rw [← pow_add, Nat.add_sub_cancel' hnj]

abbrev AbelianHeightsNs112 (κ m n : ℕ) : Type := MatrixLinearNs1586 κ m → ZMod (2 ^ n)

abbrev Top (κ m : ℕ) (k : Fin (m + 1) → ℕ) (n : ℕ) : Type := ∀ α : MatrixLinearNs1586 κ m, ZMod (2 ^ (k α.2 - n))

def coreArithmeticDef_2298 {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (hk : ∀ i, n ≤ k i) :
    AbelianHeightsNs112 κ m n × Top κ m k n ≃ MatrixLinearNs796 (κ := κ) (fun i => 2 ^ k i) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
    (Equiv.piCongrRight fun α : MatrixLinearNs1586 κ m => Equiv.ofBijective _ (inj_bij_eq_lem_4 (hk α.2)))

theorem core_arithmetic_eq_lem_12622 {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (hk : ∀ i, n ≤ k i)
    (p : AbelianHeightsNs112 κ m n × Top κ m k n) (α : MatrixLinearNs1586 κ m) : coreArithmeticDef_2298 hk p α = core_arithmetic_eq_lem_224 n (k α.2) (p.1 α, p.2 α) := rfl

def coreArithmeticDef_2626 {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (N : ℕ)
    (p : AbelianHeightsNs112 κ m n × Top κ m k n) (x : MatrixLinearNs2330 𝓔 N) : AbelianHeightsNs112 κ m n × Top κ m k n :=
  (fun α => p.1 α + ((convexMeasureDef_790 𝓔 N x α : ℤ) : ZMod (2 ^ n)), p.2)

theorem core_arithmetic_eq_of_bij_lem_6 {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (N : ℕ)
    (x : MatrixLinearNs2330 𝓔 N) : Function.Bijective fun p : AbelianHeightsNs112 κ m n × Top κ m k n => coreArithmeticDef_2626 𝓔 N p x :=
  (Equiv.prodCongr (Equiv.addRight fun α => ((convexMeasureDef_790 𝓔 N x α : ℤ) : ZMod (2 ^ n)))
    (Equiv.refl (Top κ m k n))).bijective

end ArtinDedekindLSeries.Filter.CoreArithmeticNs2460
