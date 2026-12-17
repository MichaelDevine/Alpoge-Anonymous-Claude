import Proofs.Padic.PadicMatrixDetEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4230
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902

theorem aux_sym_4440 : auxDef_2545 := fun ap cl S aux_sym_8744 la D ℓ _ y m s c => by
  classical
  obtain ⟨g1, g2, -⟩ := aux_sym_8744 D ℓ y m
  obtain ⟨s', f⟩ := g2 _ (aux_sym_17 (ℓ := ℓ) c)
  obtain ⟨𝒟, d1, d2⟩ := cl D.n (aux_sym_9261 D.L ℤ).det
  choose! N n0 n1 using la D y m (s ∪ s')
  obtain ⟨B, hB⟩ := (d1.image fun p => ‖((N p.1 p.2 : ℚ_[ℓ]))⁻¹‖).bddAbove
  refine ⟨B, fun g a t x w => ?_⟩
  obtain ⟨L', J, j, e, A, A', α, i, k, a1, a2, a3, aux_sym_6438⟩ := ap ℓ D g a
  obtain ⟨q, aux_sym_1323, j', κ, i'⟩ := d2 L' J j k
  have u := (isUnit_iff_isUnit_det _).1 a.1
  have aux_sym_6253 := aux_sym_9398 i.1
  obtain ⟨b, r⟩ := n1 _ _ j' (ℓ ^ e) (κ.1 * A) (A' * κ⁻¹.1) (aux_sym_5088 κ * α) (aux_sym_17 e) ⟨(rank_mul_eq_left_of_isUnit_det _ _ aux_sym_6253).trans i'.1, rfl,
    fun z => by rw [mul_assoc, i.2.2.1, ← mul_assoc, i'.2.2.1, mulVec_mulVec, mul_assoc], fun z o => (congrArg (· ∈ _)
      ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ z) (aux_eq_lem_15563 _ _).symm))).mp (i'.2.2.2 _ (i.2.2.2 z o))⟩
    ((aux_eq_lem_7136 _ _).trans ((congrArg _ a1).trans (by rw [mul_smul_comm, Nat.cast_pow]; rfl)))
    ((aux_eq_lem_7136 _ _).trans ((congrArg (· * _) a2).trans (by
      rw [smul_mul_assoc, Nat.cast_pow, Matrix.mul_inv_rev, inv_eq_right_inv (A := aux_sym_5088 κ) (aux_eq_lem_10532 κ).1]))) (fun σ o => by
    obtain ⟨v, v1, v2⟩ := f σ fun z w => o z (Finset.mem_union_right _ w)
    obtain ⟨h, h1, -⟩ := (g1 σ v v1).1
    refine ⟨v, v1, ?_⟩
    rw [← pow_mul, mul_assoc κ.1, mul_assoc κ.1, ← mul_assoc _ A', ← mul_zero κ.1, ← zero_mul κ⁻¹.1]
    refine aux_sym_6724 aux_sym_6933 (aux_sym_6724 (aux_lem_8613.2 ?_) aux_sym_6933)
    have := ((((a3.smul e).mul (t h ⟨σ, v, fun z w => o z (Finset.mem_union_left _ w), v1, h1⟩ (aux_lem_26607 h1 v2))).mul (aux_sym_6438.smul e)).mono
      (b := (e * 2 : ℕ)) (by omega)).add ((((aux_lem_28093 A).mul (aux_lem_30061 h1 (e * 2))).mul (aux_lem_28093 A')).mono (by omega)).aux_sym_191
    refine (congrArg (aux_sym_4569 ℓ _) ?_).mp this
    rw [← smul_mul_assoc, ← mul_smul_comm]
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, Matrix.map_mul, Matrix.map_zero _ (map_zero _)]
    rw [show (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α.map Rat.cast = aux_sym_10578 ℓ A from (aux_eq_lem_9905 a1).symm,
      show (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α⁻¹.map Rat.cast = aux_sym_10578 ℓ A' from (aux_eq_lem_9905 a2).symm]
    noncomm_ring) x w
  have aux_sym_3759 : (N q.1 q.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (n0 _ _ j').ne'
  have z : aux_sym_7755 x = (N q.1 q.2 : ℚ)⁻¹ • α⁻¹ *ᵥ aux_sym_7755 (κ⁻¹.1 *ᵥ b) := by
    rw [aux_eq_lem_11509, ← r, mulVec_smul, mulVec_smul, inv_smul_smul₀ aux_sym_3759, mulVec_mulVec, mulVec_mulVec, mul_assoc, ← mul_assoc (aux_sym_3395 _),
      show aux_sym_3395 κ⁻¹.1 * aux_sym_5088 κ = 1 from (aux_eq_lem_10532 κ).2, one_mul, nonsing_inv_mul _ aux_sym_6253, one_mulVec]
  rw [show (fun i => (x i : ℚ_[ℓ])) = (N q.1 q.2 : ℚ_[ℓ])⁻¹ • α⁻¹.map Rat.cast *ᵥ fun i => (((κ⁻¹.1 *ᵥ b) i : ℤ) : ℚ_[ℓ]) from
    funext fun i => by
      generalize κ⁻¹.1 *ᵥ b = b' at z
      simpa [aux_sym_7755, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun z i), mulVec_smul, mulVec_mulVec, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((aux_sym_6438.aux_sym_317 _).trans (by
    simpa using (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => Padic.norm_int_le_one _))).trans (hB ⟨q, aux_sym_1323, rfl⟩)

end aux_sym_6671.aux_sym_4230
