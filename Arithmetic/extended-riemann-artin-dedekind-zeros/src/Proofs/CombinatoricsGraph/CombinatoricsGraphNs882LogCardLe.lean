module
public import Proofs.ConvexMeasure.FilterMatrixLinearNs1586

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs2752.CombinatoricsGraphNs882

open ArtinDedekindLSeries.Filter

theorem log_card_le_of_inj_abs_lem {κ m N : ℕ} [NeZero N] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (coeff_ne_zero_of_val_lem : 𝓔.Nonempty)
    (hinj : Function.Injective (convexMeasureDef_790 𝓔 N)) {B : ℝ} (hB : 0 ≤ B) (supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ B) :
    Real.log 𝓔.card + (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * Real.log N
      ≤ (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * Real.log (2 * B + 1) := by
  have mvpoly_poly_coeff_eq_lem_106 : ∀ x : MatrixLinearNs2330 𝓔 N, convexMeasureDef_790 𝓔 N x ∈ Fintype.piFinset (fun _ : MatrixLinearNs1586 κ m => Finset.Icc (-⌊B⌋) ⌊B⌋) := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    rw [Finset.mem_Icc]
    have h1 := abs_le.mp (supp_coeff_le_of_mvpoly_poly_lem_80 x α)
    constructor
    · rw [neg_le]
      exact Int.le_floor.mpr (by push_cast; linarith [h1.1])
    · exact Int.le_floor.mpr h1.2
  have hcard : Fintype.card (MatrixLinearNs2330 𝓔 N)
      ≤ (Fintype.piFinset fun _ : MatrixLinearNs1586 κ m => Finset.Icc (-⌊B⌋) ⌊B⌋).card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn (convexMeasureDef_790 𝓔 N) (by intro x _; exact mvpoly_poly_coeff_eq_lem_106 x)
      (by intro a _ b _ hab; exact hinj hab)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc] at hcard
  have h_step_hyp_4060 : Fintype.card (MatrixLinearNs2330 𝓔 N) = 𝓔.card * N ^ Fintype.card (MatrixLinearNs1586 κ m) := by
    simp [MatrixLinearNs2330, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, ZMod.card]
  rw [h_step_hyp_4060] at hcard
  have prop_fld_1538 : 0 ≤ ⌊B⌋ := Int.floor_nonneg.mpr hB
  have hM : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) ≤ 2 * B + 1 := by
    have e : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℤ) = ⌊B⌋ + 1 - -⌊B⌋ := Int.toNat_of_nonneg (by omega)
    have e' : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) = ((⌊B⌋ + 1 - -⌊B⌋ : ℤ) : ℝ) := by exact_mod_cast e
    rw [e']
    push_cast
    linarith [Int.floor_le B]
  have h_card_le_hyp_260 : (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (MatrixLinearNs1586 κ m) ≤ (2 * B + 1) ^ Fintype.card (MatrixLinearNs1586 κ m) := by
    calc (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (MatrixLinearNs1586 κ m)
        = ((𝓔.card * N ^ Fintype.card (MatrixLinearNs1586 κ m) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (((⌊B⌋ + 1 - -⌊B⌋).toNat ^ Fintype.card (MatrixLinearNs1586 κ m) : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) ^ Fintype.card (MatrixLinearNs1586 κ m) := by push_cast; ring
      _ ≤ (2 * B + 1) ^ Fintype.card (MatrixLinearNs1586 κ m) := pow_le_pow_left₀ (by positivity) hM _
  have hE : (0 : ℝ) < 𝓔.card := by exact_mod_cast coeff_ne_zero_of_val_lem.card_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have := Real.log_le_log (by positivity) h_card_le_hyp_260
  rw [Real.log_mul hE.ne' (by positivity), Real.log_pow, Real.log_pow] at this
  exact this

end ArtinDedekindLSeries.Base.CoreArithmeticNs2752.CombinatoricsGraphNs882
