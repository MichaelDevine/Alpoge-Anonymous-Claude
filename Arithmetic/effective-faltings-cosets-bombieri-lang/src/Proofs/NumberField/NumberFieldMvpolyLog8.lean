module

public import Proofs.NumberField.NumberFieldMvpolyPoly91

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open MvPolynomial AuxNs5658 aux_sym_4157 aux_sym_5167.V.aux_sym_7037

variable {F : Type} [Field F] [NumberField F]

private theorem mvpoly_lem_49 (g : ℕ) (e : Fin 2) :
    AuxNs4359 (g + 1) (X e : MvPolynomial (Fin 2) F) := by
  refine ⟨by rw [totalDegree_X]; omega, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simp only [aux_sym_7452, aux_sym_2091] <;> positivity

private theorem aux_lem_14253 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hC : numberFieldMvpolyDef_3 G) {g d : ℕ}
    {f : AuxNs5658 F d} (hf : numberFieldDef_44 g f) (j : ℕ) (e : Fin 2) :
    AuxNs4359 (G^[j] (g + 1)) (f.mvpolyDef_14 j e) := by
  induction j generalizing e with
  | zero => exact mvpoly_lem_49 g e
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact hC _ F _ _ ((hf.2 e).mono ((Nat.le_succ g).trans (hG.aux_sym_582 j _))) ih

private theorem of_mvpoly_lem_28 {s g : ℕ} {A B : MvPolynomial (Fin 2) F} {β : F}
    (hA : AuxNs4359 s A) (hB : AuxNs4359 s B) (hβ : ht β ≤ g) :
    AuxNs4359 (2 * s + g + 1) (A - C β * B) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (hA.1.trans (by omega)) ?_), fun m => ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hB.1.trans (by omega)
  · rw [coeff_sub, coeff_C_mul]
    have h₁ := log_le_lem_657 (A.coeff m) (β * B.coeff m)
    have h₂ := aux_sym_8418 β (B.coeff m)
    have h₃ := hA.2 m
    have h₄ := hB.2 m
    have h₅ : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    push_cast
    linarith

theorem aux_lem_12578 : auxDef_3572 := by
  intro G G' aux_sym_5952 hD hC g F _ _ d f β i hf hβ hi
  have hG := aux_sym_5952.1
  have h_step_40805 : G^[99] (G^[i] (g + 1)) ≤ G' g := by
    refine (hG.aux_sym_2861 (x := fun j => G^[j] (g + 1)) ?_ ?_ fun j _ => ?_).trans (aux_sym_5952.2 g)
    · exact hi.trans (hG.aux_sym_582 97 g)
    · have := hG.aux_le_lem_9459 99 g
      simp only [Function.iterate_zero_apply]
      omega
    · simp only [Function.iterate_succ_apply']
      exact hG.aux_sym_3857 (i := 1) (j := 99) (by norm_num) le_rfl
  have hsize : 2 * G^[i] (g + 1) + g + 1 ≤ G' g := by
    have h₁ : G^[i] (g + 1) + G^[i] (g + 1) ≤ G^[1] (G^[i] (g + 1)) :=
      hG.aux_sym_266 (i := 0) le_rfl le_rfl
    have h₂ : G^[i] (g + 1) + G^[i] (g + 1) + G^[i] (g + 1) ≤ G^[2] (G^[i] (g + 1)) :=
      hG.aux_sym_266 h₁ (hG.aux_sym_582 1 _)
    have h₃ := hG.aux_sym_582 i (g + 1)
    have h₄ := hG.aux_sym_3857 (i := 2) (j := 99) (b := G^[i] (g + 1)) (by norm_num) le_rfl
    omega
  have hA := aux_lem_14253 hG hC hf i
  refine ⟨(hD _ _ F _ (f.aux_lem_25367 β i)
    (of_mvpoly_lem_28 (hA 0) (hA 1) hβ)).mono hsize,
    (hD _ _ F _ (aux_lem_5505 f i 1) (hA 1)).mono ?_⟩
  have := hG.aux_sym_582 99 (G^[i] (g + 1))
  omega

end AuxNs3019.AuxNs1893
