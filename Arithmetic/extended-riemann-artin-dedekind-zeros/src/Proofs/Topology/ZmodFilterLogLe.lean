module
public import Proofs.Measure.MeasureZmodFilter37

@[expose] public section

noncomputable section

namespace aux_sym_10207.Base.AuxNs4700.ZmodFilterNs3

open aux_sym_10207.Filter

theorem log_card_le_of_finset_lem_6 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (aux_sym_8036 : 𝓔.Nonempty)
    (hinj : Function.Injective (finsetDef_400 𝓔 N)) {B : ℝ} (hB : 0 ≤ B) (aux_sym_7917 : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ B) :
    Real.log 𝓔.card + (Fintype.card (AuxStruct196 κ m) : ℝ) * Real.log N
      ≤ (Fintype.card (AuxStruct196 κ m) : ℝ) * Real.log (2 * B + 1) := by
  have aux_sym_5060 : ∀ x : aux_sym_8954 𝓔 N, finsetDef_400 𝓔 N x ∈ Fintype.piFinset (fun _ : AuxStruct196 κ m => Finset.Icc (-⌊B⌋) ⌊B⌋) := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    rw [Finset.mem_Icc]
    have h1 := abs_le.mp (aux_sym_7917 x α)
    constructor
    · rw [neg_le]
      exact Int.le_floor.mpr (by push_cast; linarith [h1.1])
    · exact Int.le_floor.mpr h1.2
  have hcard : Fintype.card (aux_sym_8954 𝓔 N)
      ≤ (Fintype.piFinset fun _ : AuxStruct196 κ m => Finset.Icc (-⌊B⌋) ⌊B⌋).card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn (finsetDef_400 𝓔 N) (by intro x _; exact aux_sym_5060 x)
      (by intro a _ b _ hab; exact hinj hab)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc] at hcard
  have h_step_3579 : Fintype.card (aux_sym_8954 𝓔 N) = 𝓔.card * N ^ Fintype.card (AuxStruct196 κ m) := by
    simp [aux_sym_8954, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, ZMod.card]
  rw [h_step_3579] at hcard
  have aux_sym_7333 : 0 ≤ ⌊B⌋ := Int.floor_nonneg.mpr hB
  have hM : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) ≤ 2 * B + 1 := by
    have e : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℤ) = ⌊B⌋ + 1 - -⌊B⌋ := Int.toNat_of_nonneg (by omega)
    have e' : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) = ((⌊B⌋ + 1 - -⌊B⌋ : ℤ) : ℝ) := by exact_mod_cast e
    rw [e']
    push_cast
    linarith [Int.floor_le B]
  have h_step_31557 : (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (AuxStruct196 κ m) ≤ (2 * B + 1) ^ Fintype.card (AuxStruct196 κ m) := by
    calc (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (AuxStruct196 κ m)
        = ((𝓔.card * N ^ Fintype.card (AuxStruct196 κ m) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (((⌊B⌋ + 1 - -⌊B⌋).toNat ^ Fintype.card (AuxStruct196 κ m) : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) ^ Fintype.card (AuxStruct196 κ m) := by push_cast; ring
      _ ≤ (2 * B + 1) ^ Fintype.card (AuxStruct196 κ m) := pow_le_pow_left₀ (by positivity) hM _
  have hE : (0 : ℝ) < 𝓔.card := by exact_mod_cast aux_sym_8036.card_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have := Real.log_le_log (by positivity) h_step_31557
  rw [Real.log_mul hE.ne' (by positivity), Real.log_pow, Real.log_pow] at this
  exact this

end aux_sym_10207.Base.AuxNs4700.ZmodFilterNs3
