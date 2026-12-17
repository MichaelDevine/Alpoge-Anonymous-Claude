module
public import Proofs.WittVector.WittNumberFieldMvpoly23

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs477
open aux_sym_4249 MvPolynomial
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

namespace AuxNs5583

variable {R : Type} [CommRing R]

theorem eq_of_mvpoly_lem_139 (r : ℕ) (G : MvPolynomial (Fin 2) R) :
    aux_sym_530 R r G = rename ![AuxNs4792.aux_sym_1845, AuxNs4792.aux_decl_84] G := by
  rw [aux_sym_530, rename_eq_aeval]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem mvpoly_le_lem_6 {q : ℕ} (r : ℕ) {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (aux_sym_530 R r G).totalDegree ≤ q := by
  rw [eq_of_mvpoly_lem_139]
  exact (totalDegree_rename_le _ G).trans hG.totalDegree_le

theorem sum_le_lem_246 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have hs : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, hs]
  have hshift := Finset.sum_range_succ' (fun i => i) (r ^ 2)
  rw [add_zero] at hshift
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2), ← hshift]
  have hg := Finset.sum_range_id_mul_two (r ^ 2 + 1)
  simp only [Nat.add_sub_cancel] at hg
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by
    have : 4 ≤ r ^ 2 := by nlinarith
    nlinarith
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem sum_lem_73 (r : ℕ) : (mvpolyProdDef_17 R r).IsHomogeneous (∑ j, ex r j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem sum_lem_155 (r : ℕ) : (mvpolyProdDef_8 R r).IsHomogeneous (∑ j, (ex r j - 1)) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem mvpoly_le_lem_98 {σ : Type} (x y : σ) : (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le

end AuxNs5583

open AuxNs5583 in
theorem aux_decl_865 : AuxNs5583 := by
  intro R _ q r K' G s₀ n₀ M hr hG i
  have hF := mvpoly_le_lem_6 r hG
  have hS := sum_le_lem_246 hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have h_step_45546 : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  fin_cases i
  ·
    have hC : (C s₀ ^ r * aux_sym_530 R r G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by
        rw [← C_pow, totalDegree_C]
        omega)
    have hB : (X AuxNs4792.beta ^ r * X AuxNs4792.aux_sym_216 : MvPolynomial (AuxNs4792 r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow AuxNs4792.beta r).mul (isHomogeneous_X R AuxNs4792.aux_sym_216)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    have hC : (C n₀ * aux_sym_530 R r G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by
        rw [totalDegree_C]
        omega)
    have hP : (mvpolyProdDef_17 R r * X AuxNs4792.aux_sym_5108).totalDegree ≤ ∑ j, ex r j + 1 :=
      ((sum_lem_73 r).mul (isHomogeneous_X R AuxNs4792.aux_sym_5108)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    exact (totalDegree_sub_C_le _ _).trans ((mvpoly_le_lem_98 _ _).trans (by omega))
  ·
    have hL : (X AuxNs4792.lead : MvPolynomial (AuxNs4792 r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R AuxNs4792.lead).totalDegree_le
    have hP : (X AuxNs4792.aux_sym_1845 ^ K' * mvpolyProdDef_8 R r).totalDegree ≤ K' + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow AuxNs4792.aux_sym_1845 K').mul (sum_lem_155 r)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (mvpoly_le_lem_98 _ _).trans (by omega)
    · exact (mvpoly_le_lem_98 _ _).trans (by omega)

end aux_sym_5167.AuxNs477
