import Proofs.NumberField.NumberFieldZmodDist2

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

variable {A₀ : aux_sym_279} {F : Type} [Field F] [NumberField F] (B : AuxNs4244 A₀ F)

private theorem matrix_ne_lem_3 (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0)
    (U U' : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.aux_sym_2528 ℓ U) (B.aux_sym_2528 ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (AuxNs2399.aux_le_lem_9646 _ _ le_sup_right)
  rw [B.fld_1415 ℓ a U ha]
  exact ENNReal.ofReal_ne_top

private theorem aux_le_lem_9809 (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U U' h_step_3945 : B.M.Sub Unit) :
    B.auxDef_13309 ℓ a U h_step_3945 ≤ B.auxDef_13309 ℓ a U U' + B.auxDef_13309 ℓ a U' h_step_3945 := by
  unfold AuxNs4244.auxDef_13309
  set o := B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o
  have hsup : (B.pl ℓ).T.rel (B.aux_sym_2528 ℓ U' ⊔ o) (B.aux_sym_2528 ℓ h_step_3945 ⊔ o) ≤
      (B.pl ℓ).T.rel (B.aux_sym_2528 ℓ U') (B.aux_sym_2528 ℓ h_step_3945 ⊔ o) := by
    have h := AuxNs2399.aux_le_lem_7067 (B.pl ℓ).T.toAuxStruct318 (B.aux_sym_2528 ℓ U') (B.aux_sym_2528 ℓ h_step_3945 ⊔ o) o
    rwa [sup_assoc, sup_idem] at h
  have hle : (B.pl ℓ).T.rel (B.aux_sym_2528 ℓ U) (B.aux_sym_2528 ℓ h_step_3945 ⊔ o) ≤
      (B.pl ℓ).T.rel (B.aux_sym_2528 ℓ U) (B.aux_sym_2528 ℓ U' ⊔ o) + (B.pl ℓ).T.rel (B.aux_sym_2528 ℓ U') (B.aux_sym_2528 ℓ h_step_3945 ⊔ o) :=
    (AuxNs2399.aux_le_lem_7259 _ _ (B.aux_sym_2528 ℓ U' ⊔ o) _).trans (add_le_add le_rfl hsup)
  rw [← ENNReal.toReal_add (matrix_ne_lem_3 B ℓ ha U U')
      (matrix_ne_lem_3 B ℓ ha U' h_step_3945)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨matrix_ne_lem_3 B ℓ ha U U', matrix_ne_lem_3 B ℓ ha U' h_step_3945⟩) hle

theorem aux_lem_8342 : auxDef_13875 := by
  intro A q a U U' h_step_3945 ha
  unfold AuxNs4244.normLogSumDef
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (aux_le_lem_9809 A.B ℓ ha U U' h_step_3945) (Real.log_natCast_nonneg _)

end aux_sym_5167.aux_sym_10058.AuxNs263
