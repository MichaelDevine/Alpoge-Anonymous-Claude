import Proofs.Computability.ComputableNeZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq8

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
    aux_sym_4781.AuxNs5712
namespace AuxNs4304

open NumberField Module

variable {g M d m B : ℕ} {C : ℕ → ℕ}

theorem AuxNs1855.aux_lem_4848 (h : AuxNs1855 (8 * g) M C) (hM : M ≠ 0) (h_step_21241 : 8 ∣ M)
    (hB : ∀ n ≤ auxDef_6245 (g + M + d), C n ≤ B) :
    AuxNs3099 g M d (auxDef_6245 (g + M + d)) (auxDef_6245 (g + M + d) * B) := by
  rintro K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : auxDef_6726 →+* ℂ, e.comp (algebraMap K auxDef_6726) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ auxDef_6726 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K auxDef_6726 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : auxDef_6726 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := AuxNs3220.eq_of_ring_hom_complex_lem_62 e
  obtain ⟨_, _, X, ρ, k⟩ :=
    AuxNs4048.number_field_exists_lem_5 (g := auxDef_10826 A) (AuxNs4048.auxDef_3296 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_step_5260, h_step_8834, h_step_11454⟩ :=
    AuxNs4048.matrix_linear_map_iff_lem (n := Fin (8 * auxDef_10826 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ :=
    AuxNs4048.matrix_complex_iff_of_linear_map_lem_2 k z.sg z₂ z₃ h_step_8834 h_step_5260 h_step_11454 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, aux_sym_8326⟩ :=
    number_field_finrank_le_of_matrix_lem_4 (n := auxDef_10826 A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) h_step_21241 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by
    positivity) aux_sym_8326⟩

theorem AuxNs1855.aux_lem_22247 (h : AuxNs1855 g M C) (hM : M ≠ 0) (h_step_21241 : 8 ∣ M) (hm : m ≠ 0)
    (hB : ∀ n ≤ auxDef_6245 (g + M + d + m), C n ≤ B) :
    numberFieldMatrixDetDef_17 g M d m (auxDef_6245 (g + M + d + m)) (auxDef_6245 (g + M + d + m) * B) := by
  rintro K _ A S σ U t u Ω N hK rfl good x h_step_54887 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ :=
    AuxNs4048.number_field_alg_hom_eq_zero_of_matrix_lem (A := AuxNs4048.auxDef_3296 A) (g := auxDef_10826 A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_54887 hN hm ker exp
  obtain ⟨L, _, y, e, deg, aux_sym_8326⟩ :=
    number_field_finrank_le_of_matrix_lem_4 (n := auxDef_10826 A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) h_step_21241 good (b.aux_lem_18994 hm q) (by omega) hm (by
      omega) fun _ => b.aux_lem_16211 hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) aux_sym_8326⟩

attribute [local irreducible] Computable auxDef_6245 auxDef_13883 auxDef_8698 in
theorem computable_lem_675 {e : ℕ → ℕ} {C : ℕ → ℕ →
    ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable (auxDef_8483 e C) := by
  have hM := computable_lem_342 he
  have hP : Computable fun x : ℕ × ℕ => auxDef_6245 x.2 := computable_lem_25.comp .snd
  have hB : Computable₂ (listSumDef_12 e C) :=
    ComputableListNs.computable_lem_674 hP (ComputableListNs.computable_lem_804 hP
    (ComputableListNs.computable_sum_of_list_lem (ComputableListNs.computable_lem_200
    (ComputableListNs.computable_list_lem_19 (Computable.succ.comp hP)) (h := fun x n =>
      auxDef_13883 e C x.1 n)
      ((computable_lem_403 he hC).comp (Computable.fst.comp .fst) .snd))))
  exact ComputableListNs.computable_lem_674 (hB.comp (by fun_prop) (by fun_prop)) (hB.comp .fst (by
    fun_prop))

end AuxNs4304
