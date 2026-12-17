import Proofs.MvPolynomial.MvpolyPrimeLog8
import Proofs.MvPolynomial.MvpolyLogFinsetLe10

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191 MvPolynomial

theorem of_mvpoly_log_lem_3 {d k Q : ℕ} {J : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hF :
    F.IsHomogeneous d)
    (hdk : d ≤ k) (hk : 1 ≤ k) (hL : 1 ≤ aux_sym_9593 F) (hQ : (Q : ℝ) * Real.log (aux_sym_9593 F) ≤ J) (j : Unit) :
    AuxNs296 k Q J (mvpolyDef_72 F j) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
      exact hk
    · exact (totalDegree_rename_le _ _).trans (hF.totalDegree_le.trans hdk)
  · have h1 := AuxNs6682.Liouville.log_le_lem_353 hL
      (AuxNs6682.Liouville.coeff_le_of_mvpoly_lem_7 F hL a j)
    have h2 : (Q : ℝ) * aux_sym_17 ((mvpolyDef_72 F j).coeff a) ≤ Q * Real.log (aux_sym_9593 F) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith

theorem eval_eq_zero_of_mvpoly_lem_13 (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (j : Unit) : eval (aux_sym_833 F x y) (mvpolyDef_72 F j)
    = 0 := by
  simp only [mvpolyDef_72, map_sub, eval_X, eval_rename]
  have aux_sym_1439 : (aux_sym_833 F x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [aux_sym_1439]
  exact sub_self _

theorem aux_lem_12757 {k Q : ℕ} {J : ℝ} (hk : 1 ≤ k) (aux_sym_5952 : 0 ≤ J) (j : ℕ) (f : Fin 2) :
    AuxNs296 k Q J (mvpolyDef_280 j f) := by
  have key : ∀ P : MvPolynomial (Fin 3) ℤ, P.totalDegree ≤ 1 → (∀ a, |P.coeff a| ≤ 1) → AuxNs296 k Q J P
      :=
    fun P hP hc => ⟨hP.trans hk, fun a => by
      rw [AuxNs6682.Liouville.aux_eq_zero_lem_1788 (hc a), mul_zero]
      exact aux_sym_5952⟩
  have hX : ∀ i : Fin 3, AuxNs296 k Q J (X i) := fun i =>
    key _ (totalDegree_X i).le fun a => by
      rw [coeff_X']
      split_ifs <;> simp
  have h1 : AuxNs296 k Q J (1 : MvPolynomial (Fin 3) ℤ) :=
    key _ (by rw [totalDegree_one]; omega) fun a => by
      rw [coeff_one]
      split_ifs <;> simp
  rcases j with _ | j <;> fin_cases f
  · exact hX 1
  · exact h1
  · exact hX 0
  · exact hX 1

theorem eval_eq_of_mvpoly_lem_28 (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (f : Fin 2) :
    eval (aux_sym_833 F x y) (mvpolyDef_280 0 f) = ![y, 1] f := by
  fin_cases f <;> simp [mvpolyDef_280, aux_sym_833]

theorem eval_eq_of_mvpoly_lem_27 (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (j : ℕ) (f : Fin 2) :
    eval (aux_sym_833 F x y) (mvpolyDef_280 (j + 1) f) = ![x, y] f := by
  fin_cases f <;> simp [mvpolyDef_280, aux_sym_833]

end aux_sym_4781.AuxNs6450
