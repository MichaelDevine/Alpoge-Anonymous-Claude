import Proofs.Finset.FinsetSum10
import Proofs.NumberField.NumberFieldMatrixFinrankEqZero

namespace AuxNs4304

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module aux_sym_4240 aux_sym_4240.aux_sym_7528 AuxNs5712

open private matrix_linear_map_eq_zero_lem aux_lem_8969 from Proofs.NumberField.NumberFieldMatrixFinrankEqZero

theorem ne_zero_of_number_field_finrank_lem_2 {t : ℕ} {K : SchemeGaloisNs.AuxStruct297} [NumberField K] (A : SchemeGaloisNs.AuxNs4256 K)
    (ht : SchemeGaloisNs.dim A + finrank ℚ K ≤ t) : ∃ (Γ : _) (X : AuxNs3983 (8 * SchemeGaloisNs.dim A) 1 Γ), Γ.index ≠ 0 ∧
      Γ.index ≤ auxDef_11901 t ∧
        {P : SchemeGaloisNs.AuxStruct92 A | IsOfFinAddOrder P ∧ ∀ s : SchemeGaloisNs.AuxNs181 K, s • P = P}.encard ≤ X.aux_decl_66.encard := by
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨_, _, X, π, k⟩ := number_field_exists_lem (g := SchemeGaloisNs.dim A) (aux_sym_3836 A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := matrix_linear_map_eq_zero_lem (n := Fin (8 * SchemeGaloisNs.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, aux_sym_3360, -⟩ := number_field_finrank_le_lem_18 (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have h_step_21241 : (8 : ℕ) ≠ 0 := by norm_num
  have fin := aux_sym_2639.aux_lem_4415 aux_sym_1701.aux_sym_199 (aux_sym_3836 A) h_step_21241
  obtain ⟨L, _, le₂, aux_sym_5474, fix⟩ := number_field_finrank_iff_of_finset_lem
    ((DistribMulAction.toAddMonoidEnd (AuxNs181 K) (AuxNs372.AuxStruct92 (aux_sym_3836 A))).comp (AuxNs1944.aux_sym_81 le₁)) fin
    ((aux_sym_1701.aux_sym_199 _ (aux_sym_3836 A) _ h_step_21241).2.le.trans (Nat.pow_le_pow_right h_step_21241.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht)))) ((aux_sym_2639.finset_eq_lem_165 fin).imp fun S k γ => k (AuxNs1944.aux_sym_81 le₁ γ))
  obtain ⟨Y, -, hY, -⟩ := z.aux_decl_200 (le₁.trans le₂) fun γ => lift _ ⟨(fix (AuxNs1944.aux_sym_81 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, aux_sym_5846, aux_sym_5944⟩ := aux_lem_8969 Y
  choose! a ha using k.aux_sym_1139
  refine ⟨_, Z, finrank_ne_zero_lem_3.1, finrank_ne_zero_lem_3.2.trans (aux_sym_5474.trans (Nat.mul_le_mul_left _ (aux_sym_3360.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P => ψ (a P))
      (fun P hP => aux_sym_5944 _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, aux_sym_5846, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end AuxNs4304
