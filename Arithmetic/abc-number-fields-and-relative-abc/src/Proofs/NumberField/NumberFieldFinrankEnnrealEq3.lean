import Proofs.NumberField.NumberFieldPlaceMatrix56
import Proofs.NumberField.NumberFieldMatrixFinrankEq29

open scoped BigOperators ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

private theorem eq_of_number_field_finrank_lem_2 {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : AuxNs3692 A.toAuxStruct53 𝔽 ω) (U : A.M.Sub Unit) :
    aux_sym_3844.aux_sym_6360 (E.ext Unit U) = aux_sym_3844.aux_sym_6360 U := by
  have key := E.st.aux_sym_6360 (E.ext Unit U)
  rw [E.aux_sym_2495, aux_sym_3844.sum_eq_lem_443, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem aux_lem_15381 : auxDef_8024 := by
  intro power act A 𝔽 _ _ ω E aux_sym_4681 scalar h_step_48748 aux_sym_8589 h_step_42288
  have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  choose T' hT' using fun ℓ : Nat.Primes => power (A.pl ℓ).T (Fin (finrank ℚ 𝔽))
  let h : ∀ ℓ, AuxNs1018 (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) := fun ℓ => (hT' ℓ).some
  choose a ha using fun ℓ => act (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) (h ℓ) (A.aux_sym_2198 ℓ)
  have aux_sym_3179 : ∀ U, aux_sym_3844.aux_sym_6360 (E.ext Unit U) = aux_sym_3844.aux_sym_6360 U := eq_of_number_field_finrank_lem_2 E
  refine ⟨{ toAuxStruct53 := E.B
            pl := fun ℓ => aux_sym_9762.auxDef_4783 (T' ℓ) E.B.mass (E.auxDef_5041 ℓ (h ℓ) Unit)
              (fun S => (E.aux_lem_22409 ℓ (h ℓ) S).1)
                  (fun S => (E.aux_lem_22409 ℓ (h ℓ) S).2.trans (aux_sym_3844.aux_eq_lem_4150 S).symm)
            fld_550 := fun _ => rfl
            aux_sym_3447 := fun ℓ => (h ℓ).aux_lem_13515 (A.aux_lem_13515 ℓ)
            aux_sym_2528 := fun ℓ ι _ => E.auxDef_5041 ℓ (h ℓ) ι
            fld_2772 := fun _ _ => rfl
            fld_288 := fun ℓ _ _ S => E.aux_lem_22409 ℓ (h ℓ) S
            fld_2377 := fun ℓ _ _ _ _ S S' => E.aux_eq_lem_11067 ℓ (h ℓ) S S'
            aux_sym_4424 := fun ℓ _ _ _ _ t S S' => E.of_matrix_lem_126 ℓ (h ℓ) t S S'
            aux_sym_2198 := a
            fld_1185 := fun ℓ g ι _ S => E.aux_lem_30749 ℓ (h ℓ) (a ℓ) (ha ℓ) g ι S
            op := fun ℓ _ _ _ _ t X => (h ℓ).matrixDef_42 ω t X
            matrix_fld_17 := fun ℓ _ _ _ _ t X => (h ℓ).of_matrix_lem_36 ω t X
            op_mul := fun ℓ _ _ _ _ _ _ t s X => (h ℓ).eq_of_matrix_lem_785 ω t s X
            op_sup := fun ℓ _ _ _ _ t X X' => (h ℓ).eq_of_matrix_lem_868 ω t X X'
            op_add := fun ℓ _ _ _ _ t t' X => (h ℓ).le_of_matrix_lem_14 ω t t' X
            matrix_fld_13 := fun ℓ _ _ _ _ t S => E.le_of_matrix_lem_20 ℓ (h ℓ) t S
            fld_1415 := fun ℓ b S hb => E.matrix_finrank_lem_2 ℓ (h ℓ) scalar b S hb
            red := fun π ι _ => ⟨fun S => E.aux_sym_27 π S, fun _ _ hS =>
              AuxStruct26.Sub.aux_lem_91 _ ((A.red π.1).monotone (OrderHomClass.mono (E.st.e ι) hS))⟩
            aux_sym_9838 := fun π ι _ S => h_step_48748 π ι S
            aux_sym_510 := fun π g ι _ S => (aux_sym_8589 π).1 g ι S
            aux_sym_1430 := fun π ι κ _ _ S S' => (aux_sym_8589 π).2.1 ι κ S S'
            matrix_fld_2 := fun π ι κ _ _ t S => (aux_sym_8589 π).2.2.1 ι κ t S
            aux_sym_8319 := fun P s ι κ _ _ t S =>
              (h_step_42288 P s ι κ t S).trans_eq (E.finrank_ennreal_of_matrix_lem_2 P (h P) t S).symm
            ext := E.ext Unit
            aux_sym_3179 := aux_sym_3179
            ext_top := aux_sym_7861.aux_eq_lem_10454 (((aux_sym_3179 ⊤).trans A.mass).trans E.B.mass.symm).ge
            fld_1179 := fun U hU => aux_sym_4681.2.1 Unit U hU
            fld_80 := fun π U => (aux_sym_8589 π).2.2.2 U },
    ⟨{ toNumberFieldMatrixFinrankStruct := ⟨E.b, E.b_eq, E.st, E.act, aux_sym_4681.1, E.aux_sym_2495 Unit,
          fun ℓ _ _ _ _ t S => E.finrank_ennreal_of_matrix_lem_2 ℓ (h ℓ) t S⟩
       pow := h
       fld_607 := fun ℓ _ _ S => E.aux_eq_lem_7506 ℓ (h ℓ) S
       e_op := fun ℓ _ _ _ _ t X => OrderIso.apply_symm_apply _ _ }⟩⟩

end aux_sym_5167.aux_sym_10058
