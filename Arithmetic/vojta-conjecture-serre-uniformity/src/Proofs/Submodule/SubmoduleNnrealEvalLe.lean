import Proofs.WittVector.WittMvpolyMatrix32

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.E.aux_sym_5792
open aux_sym_3844

namespace AuxNs1141
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem aux_le_lem_8418 (h_step_40410 : cardDef_111) (h_step_44727 : auxDef_4553) (h_step_33157 : nnrealDef_153) (S : AuxNs2746 dep) (hS : S.P.ε ≤ 1)
    {C₀ : ℝ} {t : aux_sym_384 dep → ℕ} (ht : S.AuxStruct27 t C₀) {Z : S.Ω.Sub Unit}
    {b : Submodule (aux_sym_7328 S.p) (aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N)} (pair : aux_decl_732 S Z b) :
    (S.X.AuxStruct4 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      AuxStruct315.aux_decl_247 (S.aux_sym_7112 t Z) (S.aux_decl_364 t b) ≤ max (auxDef_324 (aux_sym_5 dep) C₀) (auxDef_2496 (aux_sym_5 dep) C₀) * S.P.ε * S.X.aux_sym_7933 S.P := by
  rcases pair with ⟨y, T, Y, θ, hT, hY, rfl, rfl⟩ | pair
  · exact ⟨⟨le_sup_right, sup_le inf_le_left S.aux_le_lem_3287⟩,
      (h_step_40410 dep C₀ S hS t ht y T Y θ hT hY).trans (aux_le_lem_4238 S (le_max_left _ _))⟩
  · exact le_of_submodule_lem_70 h_step_44727 h_step_33157 dep C₀ S hS t ht Z b pair

end AuxNs1141

theorem aux_lem_20988 : auxDef_7865 := by
  intro h_step_26392 h_step_40410 h_step_44727 h_step_33157 h_step_8558 h_step_18182 ι _ _ dep S hS α Z b x y hx hy
  have hD : aux_sym_10846 (aux_sym_5 dep) = 6 * max (max (max (auxDef_324 (aux_sym_5 dep) (aux_sym_65 (aux_sym_5 dep))) (auxDef_2496 (aux_sym_5 dep) (aux_sym_65 (aux_sym_5 dep))))
      (auxDef_5326 (aux_sym_5 dep) (aux_sym_65 (aux_sym_5 dep)))) (auxDef_7220 (aux_sym_5 dep) (aux_sym_65 (aux_sym_5 dep))) := rfl
  show _ ≤ aux_sym_10846 (aux_sym_5 dep) * (aux_decl_877 x + aux_decl_877 y) * S.P.ε * S.X.aux_sym_7933 S.P
  rw [hD]
  set C := max (max (max (auxDef_324 (aux_sym_5 dep) (aux_sym_65 (aux_sym_5 dep))) (auxDef_2496 (aux_sym_5 dep) (aux_sym_65 (aux_sym_5 dep))))
      (auxDef_5326 (aux_sym_5 dep) (aux_sym_65 (aux_sym_5 dep)))) (auxDef_7220 (aux_sym_5 dep) (aux_sym_65 (aux_sym_5 dep)))
  obtain ⟨t, ht⟩ := h_step_26392 dep S hS
  have aux_sym_2772 : ∀ a, aux_decl_732 S (Z a) (b a) → (S.X.AuxStruct4 S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      AuxStruct315.aux_decl_247 (S.aux_sym_7112 t (Z a)) (S.aux_decl_364 t (b a)) ≤ C * S.P.ε * S.X.aux_sym_7933 S.P := fun a pa =>
    have aux_sym_3679 := AuxNs1141.aux_le_lem_8418 h_step_40410 h_step_44727 h_step_33157 S hS ht pa
    ⟨aux_sym_3679.1, aux_sym_3679.2.trans (aux_le_lem_4238 S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have aux_sym_8350 : ∀ Z', S.X.AuxStruct4 S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |aux_sym_6360 (S.aux_sym_7112 t Z') - (aux_sym_6360 Z' - aux_sym_6360 (S.X.AuxStruct4 S.P))| ≤ C * S.P.ε * S.X.aux_sym_7933 S.P := fun Z' low high =>
    (h_step_8558 dep _ S hS t ht Z' low high).trans (aux_le_lem_4238 S (le_max_of_le_left (le_max_right _ _)))
  have mass := (h_step_18182 dep _ S hS t ht).trans (aux_le_lem_4238 S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.aux_sym_7933 S.P)
  have aux_sym_4681 := eval_le_lem_6 (f := S.aux_sym_7112 t) (b := fun a => S.aux_decl_364 t (b a)) (fun Z _ => S.aux_eq_lem_15721 t Z) aux_sym_8350
    (hx.mono fun a => aux_sym_2772 a) (hy.mono fun a => aux_sym_2772 a)
  have aux_sym_9768 := finrank_le_of_submodule_card_lem S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.aux_sym_7933 S.P := (abs_nonneg _).trans aux_sym_9768
  have size : (1 : ℝ) ≤ aux_decl_877 x + aux_decl_877 y := by exact_mod_cast (aux_le_lem_5951 x).trans (Nat.le_add_right ..)
  rw [S.eval_of_submodule_lem] at aux_sym_4681
  calc _ ≤ _ := abs_sub_le _ (finrankSubmoduleDef_10 (x.eval b) (y.eval b) * aux_sym_6360 (S.aux_decl_164 t)) _
    _ ≤ 5 * (aux_decl_877 x + aux_decl_877 y) * (C * S.P.ε * S.X.aux_sym_7933 S.P) + (aux_decl_877 x + aux_decl_877 y) * (C * S.P.ε * S.X.aux_sym_7933 S.P) :=
      add_le_add aux_sym_4681 (aux_sym_9768.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end aux_sym_5167.aux_sym_10058
