import Proofs.NumberField.NumberFieldLogEnnreal6

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2030
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

variable {A : AuxStruct6}

private theorem aux_eq_lem_13367 : aux_decl_669 (⊥ : A.M.Sub Unit) = ⊥ :=
  Prod.ext rfl (funext fun ℓ => (A.B.fld_2772 ℓ ⊥).trans (A.aux_sym_68 ℓ).aux_eq_lem_7196)

private theorem aux_mono_lem_7 : Monotone (aux_decl_669 : A.M.Sub Unit → AuxNs6153 A) :=
  fun _ _ h => ⟨h, fun ℓ => (A.B.aux_sym_2528 ℓ).mono h⟩

private theorem aux_eq_zero_lem_1401 (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (aux_decl_669 S).index ℓ = 0 :=
  (A.aux_sym_68 ℓ).T.aux_sym_7315 le_rfl

private theorem aux_lem_4001 {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : AuxNs278.aux_decl_987 r Y) :
    AuxNs278.aux_decl_987 r fun j => aux_decl_669 (Y j) :=
  ⟨aux_mono_lem_7.comp_antitone hY.anti, fun j => aux_mono_lem_7 (hY.top j), fun j hj => by rw [hY.bot j hj, aux_eq_lem_13367]⟩

private theorem aux_eq_lem_1751 {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (auxDef_12078 r Y Z i).1 = AuxNs278.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : AuxNs6153 A => a.1) (fun _ _ => rfl) rfl

theorem aux_lem_28407 (good : AuxNs1382) : logFinsetSumDef_8 := by
  intro A r Y Z hY aux_sym_5944 q hq h0 h χ h₀ w c hw e hχ
  obtain ⟨aux_sym_7472, hcmp⟩ := good A
  have key := AuxNs278.sum_le_lem_271 (aux_lem_4001 hY) (aux_lem_4001 aux_sym_5944) hq (congrArg aux_decl_669 h0) AuxNs6153.aux_sym_8606
    (fun j => ⟨aux_sym_7472 _ (h j).1, aux_sym_7472 _ (h j).2⟩) (fun a b ha hb => (hcmp a b ha hb).1)
    (fun a b ha hb => (hcmp a b ha hb).2.1) (fun a => χ a.1 - ∑' ℓ, w ℓ * (AuxNs6153.index a ℓ).toReal)
    (by rw [← aux_eq_lem_13367]; simp only [aux_eq_zero_lem_1401]; simpa [aux_decl_669] using h₀) e fun a b ha hb => by
      have h1 := hχ _ _ ha.word hb.word
      have h2 := (hcmp a b ha hb).2.2 w c hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [aux_eq_zero_lem_1401, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← aux_eq_lem_1751]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [auxDef_12078, aux_decl_669] at this ⊢; linarith)

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2030
