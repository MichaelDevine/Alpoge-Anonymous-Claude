import Proofs.NumberField.NumberFieldMatrixFinrank
import Proofs.Computability.PrimeComputableFinset
import Proofs.NumberField.NumberFieldMatrixDetEq6
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq2
import Proofs.NumberField.NumberFieldMatrixDet7

namespace AuxNs4304

open AuxNs5712 NumberField Module Real AuxNs1944 aux_sym_4240 aux_sym_4240.aux_sym_7528 aux_sym_9917

def auxDef_6245 (n : ℕ) : ℕ := auxDef_743 n + auxDef_5311 (auxDef_743 n)

theorem computable_lem_25 : Computable auxDef_6245 := by
  have hc : Computable auxDef_743 := by
    unfold auxDef_743
    fun_prop
  exact Primrec.nat_add.to_comp.comp hc (computable_lem_507.comp hc)

theorem AuxNs1855.le {g M n B : ℕ} {C : ℕ → ℕ} (h : AuxNs1855 g M C) (hB : ∀ k ≤ auxDef_6245 n, C k ≤ B) {L : AuxStruct297}
    [NumberField L] (y : AuxNs4635 g M L) (deg : finrank ℚ L ≤ auxDef_743 n) {s : ℝ} {a : ℤ} (hs : 0 ≤ s)
    (aux_sym_8326 : log |(discr L : ℝ)| ≤ auxDef_5311 (auxDef_743 n) * (s + log |(a : ℝ)| + 1)) :
    Height.logHeight y.y ≤ (auxDef_6245 n * B : ℕ) * (s + log |(a : ℝ)| + 1) := by
  have hD (a : ℤ) : 0 ≤ log |(a : ℝ)| := log_abs (a : ℝ) ▸ log_intCast_nonneg a
  have h1 : (1 : ℝ) ≤ auxDef_743 n := Nat.one_le_cast.2 (finrank_pos.trans_le deg)
  rw [Nat.cast_mul, mul_comm _ (B : ℝ), mul_assoc, auxDef_6245, Nat.cast_add]
  exact (h L y).trans (mul_le_mul (Nat.cast_le.2 (hB _ (deg.trans le_self_add)))
    (by nlinarith [mul_nonneg (auxDef_743 n).cast_nonneg (add_nonneg hs (hD a))]) (add_nonneg zero_le_one (hD _))
    B.cast_nonneg)

theorem aux_sym_555 : AuxNs4722 := by
  refine ⟨_, computable_lem_25, ?_⟩
  rintro _ M d B C hM h_step_21241 h hB K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : aux_sym_4014 →+* ℂ, e.comp (algebraMap K aux_sym_4014) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K aux_sym_4014 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : aux_sym_4014 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨_, _, X, ρ, k⟩ := number_field_exists_lem (g := SchemeGaloisNs.dim A) (aux_sym_3836 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_step_5260, h_step_8834, h_step_11454⟩ := aux_lem_6728 (n := Fin (8 * SchemeGaloisNs.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ := matrix_complex_iff_of_linear_map_lem k z.sg z₂ z₃ h_step_8834 h_step_5260 h_step_11454 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, aux_sym_8326⟩ := number_field_finrank_le_of_matrix_lem_2 (n := SchemeGaloisNs.dim A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) h_step_21241 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by positivity) aux_sym_8326⟩

theorem aux_lem_14706 : computableDef_99 := by
  refine ⟨_, computable_lem_25, ?_⟩
  rintro _ M d m B C hM h_step_21241 hm h hB K _ A S σ U t u Ω N hK rfl good x h_step_54887 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := aux_lem_8347 (A := aux_sym_3836 A) (g := SchemeGaloisNs.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_54887 hN hm ker exp
  obtain ⟨L, _, y, e, deg, aux_sym_8326⟩ := number_field_finrank_le_of_matrix_lem_2 (n := SchemeGaloisNs.dim A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) h_step_21241 good (b.aux_decl_215 hm q) (by omega) hm (by omega) fun _ => b.aux_sym_4565 hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) aux_sym_8326⟩

end AuxNs4304
