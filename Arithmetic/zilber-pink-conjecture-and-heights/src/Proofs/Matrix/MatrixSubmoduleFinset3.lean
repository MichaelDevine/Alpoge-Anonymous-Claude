import Proofs.Padic.PadicMatrixTraceEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs1318
open Matrix L
open aux_sym_7836 (aux_sym_10647 aux_sym_3395)
open W (aux_sym_816 auxDef_194)
theorem set : logFinsetCardDef_14 := fun D D₁ F ε q b _ Γ M n R X hn lv hR aux_sym_9368 aux_sym_4611 aux_sym_1718 aux_sym_2140 => by
  obtain ⟨s, q0, ⟨⟨d, d0, d1, d2⟩, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩, -, ce⟩ := b.aux_sym_10091
  refine ⟨s, hn, lv, aux_sym_9368, aux_sym_1718, ?_, _, q, ⟨⟨d, d0, d1.trans q0, d2⟩, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩, aux_sym_4611, fun α h => ?_⟩
  · obtain e | e := (b.aux_sym_79 R).card.eq_zero_or_pos
    · rw [e, Nat.cast_zero, Real.log_zero]; exact zero_le_two.trans aux_sym_9368
    · exact (Real.log_le_log (Nat.cast_pos.2 e) (Nat.cast_le.2 Finset.card_image_le)).trans aux_sym_2140
  obtain ⟨a, h', rfl⟩ := Finset.mem_image.1 h
  obtain ⟨a1, m, -, A, B, p, p'⟩ := hR a h'
  obtain ⟨u, v⟩ := aux_iff_lem_718.1 (inv_mem a1).1
  have aux_sym_9054 : ∀ i j, ((a⁻¹.1 * aux_sym_7081 ℚ b.ι) i j).den ∣ M := fun i j => by
    have : (a⁻¹.1 * aux_sym_7081 ℚ b.ι) i j = Rat.divInt ((B * b.ι) i j) M := by
      have := congrFun₂ ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans ((congrArg (· * aux_sym_7081 ℚ b.ι) p').trans (Matrix.smul_mul _ _ _))) i j
      rw [Rat.divInt_eq_div, eq_div_iff (by positivity), coe_units_inv, mul_comm]
      exact this.symm
    exact_mod_cast this ▸ Rat.den_dvd _ _
  refine ⟨⟨⟨M, m, le_rfl, aux_sym_9054⟩, (rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a⁻¹.isUnit)).trans aux_sym_6691, fun x => ?_,
    fun y c => aux_eq_lem_8987 _ _ y ▸ aux_mem_lem_2223 (inv_mem a1) (aux_sym_9087 y c), aux_sym_7089, fun x _ => ?_⟩, aux_sym_9054, fun ω c => ?_, fun x => ?_⟩
  · rw [Matrix.mul_assoc, aux_sym_5404, ← Matrix.mul_assoc, u, Matrix.mul_assoc, mulVec_mulVec]
  · rw [← one_mulVec x, ← a.inv_mul, ← mulVec_mulVec]
    refine Submodule.mem_comap (f := a⁻¹.1.mulVecLin).1 (Submodule.span_le.2 ?_ (aux_sym_4226 trivial))
    rintro _ ⟨ω, y, c, rfl⟩
    exact Submodule.subset_span ⟨ω, y, c, by
      rw [mulVecLin_apply, mulVec_mulVec _ _ ω, ← v ω c, ← mulVec_mulVec, mulVec_mulVec _ a⁻¹.1]⟩
  · obtain ⟨ω', c', e⟩ := ce ω c
    exact ⟨ω', c', by rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← v ω' c', Matrix.mul_assoc], e⟩
  · have z : ∀ {k k'} (A : Matrix (Fin k) (Fin k') ℤ) x, aux_sym_7755 (A *ᵥ x) = aux_sym_7081 ℚ A *ᵥ aux_sym_7755 x := aux_eq_lem_91 (Int.castRingHom ℚ)
    have : (M : ℚ) • aux_sym_7755 x = a⁻¹.1 *ᵥ aux_sym_7755 ((∑ i, b.O i * b.ι * b.X i) *ᵥ A *ᵥ x) := by
      rw [b.one.1, one_mulVec, z, show aux_sym_7081 ℚ A = _ from p, smul_mulVec, mulVec_smul, mulVec_mulVec, a.inv_mul, one_mulVec]
    rw [this, sum_mulVec, show ∀ f : Fin b.m → aux_sym_3583 D₁.n ℤ, aux_sym_7755 (∑ i, f i) = ∑ i, aux_sym_7755 (f i) from
      fun f => funext fun j => by simp [aux_sym_7755], mulVec_sum]
    refine sum_mem fun i _ => Submodule.subset_span ⟨b.O i, b.X i *ᵥ A *ᵥ x, b.one.2 i, ?_⟩
    have c : aux_sym_7081 ℚ (b.O i) ∈ aux_sym_5619 D₁.L ℚ := aux_lem_21788 (Int.castRingHom ℚ) fun x => aux_lem_10768 fun u y => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (b.one.2 i x trivial).2 y trivial]
    rw [← mulVec_mulVec _ _ (b.X i), ← mulVec_mulVec _ (b.O i), z, z, mulVec_mulVec _ a⁻¹.1, ← v _ c, ← mulVec_mulVec _ _ a⁻¹.1,
      mulVec_mulVec _ a⁻¹.1]
    rfl
end aux_sym_6671.aux_sym_6929.AuxNs1318
