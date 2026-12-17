import Proofs.Matrix.MatrixDetFinrankEqZero5
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.IntermediateField.IntermediateFieldPolyFinrankLe12
import Proofs.MvPolynomial.MvpolyMatrixDet206
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.T
open Matrix Complex aux_sym_9078
open aux_sym_9078.AuxNs6879 hiding aux_sym_9701 aux_sym_1372 aux_sym_7755
open W (aux_sym_1830 AuxNs173)
open W.aux_sym_3091
variable {g : ℕ} {τ : aux_sym_3628 g} {s : ℂ} {B : ℝ}
theorem aux_lem_18942 (base : aux_sym_4729.aux_sym_10314.auxDef_369) : AuxNs1692 := fun g => by
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM hd
  have pm := aux_sym_4729.aux_sym_10314.aux_sym_6738.aux_sym_3724 (aux_sym_4729.aux_sym_10314.IntermediateFieldPolyNs5.aux_decl_290 g M)
  refine ⟨⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (aux_sym_6119 g M)), by have := Fintype.card_pos (α := Equiv.Perm (aux_sym_6119 g M)); positivity,
    fun δ s τ hτ _ h => ?_⟩, fun δ h => Subgroup.subset_closure fun τ hτ => ?_⟩
  · obtain ⟨π, ζ, aux_sym_7014, -, aux_sym_619⟩ := b.mono δ
    obtain ⟨t, t2, aux_sym_9222⟩ := aux_sym_619 _ hτ
    obtain ⟨i, hi⟩ := aux_ne_zero_lem_848 b hτ
    have k : ∀ k : ℕ, (s ^ (8 * M ^ 2)) ^ k * aux_sym_9136 M τ ((π ^ k : Equiv.Perm _) i) ^ (8 * M ^ 2) =
        (t ^ (8 * M ^ 2)) ^ k * aux_sym_9136 M τ i ^ (8 * M ^ 2) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have := congrArg (· ^ (8 * M ^ 2)) (aux_sym_9222 ((π ^ k : Equiv.Perm _) i))
        simp only [h, Pi.smul_apply, smul_eq_mul, mul_pow, aux_sym_7014, mul_one] at this
        rw [pow_succ' π, Equiv.Perm.mul_apply, pow_succ, mul_assoc, this, mul_left_comm, ih, pow_succ' _ k, mul_assoc]
    have := k (Fintype.card (Equiv.Perm (aux_sym_6119 g M)))
    rw [pow_card_eq_one, Equiv.Perm.one_apply, mul_left_inj' (pow_ne_zero _ hi)] at this
    rw [pow_mul', pow_mul, this, pow_mul _ (8 * M ^ 2), ← t2]
    ring
  · obtain ⟨κ, aux_sym_5270, v⟩ := (ring_hom_complex_lem_4 aux_lem_18853 aux_lem_15994 δ hτ (aux_eq_lem_1797 aux_lem_18853 (Or.inl h))).val
    refine ⟨κ⁻¹, inv_ne_zero aux_sym_5270, funext fun c => ?_⟩
    obtain ⟨n, hn⟩ := aux_sym_10572.aux_eq_lem_3646 h (aux_sym_10572.aux_sym_2016 c)
    have := v M _ (by positivity) dvd_rfl (aux_sym_10572.aux_sym_2016 c)
    rw [hn, show ((2 * M ^ 2 : ℕ) : ℤ) • n = ((2 * M : ℕ) : ℤ) • (M : ℤ) • n by rw [smul_smul]; congr 1; push_cast; ring,
      aux_sym_10572.aux_lem_19765 _ _ _ hM, ← aux_sym_10572.aux_eq_lem_4366, ← aux_sym_10572.aux_eq_lem_4366, aux_sym_6091.aux_sym_251, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hM.ne'), aux_lem_5761, one_mul, RingEquiv.refl_apply] at this
    rw [Pi.smul_apply, this, smul_eq_mul, inv_mul_cancel_left₀ aux_sym_5270]
end aux_sym_6671.aux_sym_10278.T
