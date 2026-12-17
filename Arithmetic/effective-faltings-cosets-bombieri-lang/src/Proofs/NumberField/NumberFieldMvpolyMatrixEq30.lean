import Proofs.NumberField.NumberFieldPlaceMvpoly19

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

namespace AuxNs5622

theorem eval_eq_of_mvpoly_lem_31 {S : Type} [CommRing S] {r : ℕ} (z : AuxNs4792 r → S) (G : MvPolynomial (Fin 2) S) :
    eval z (aux_sym_530 S r G) = auxDef_426 G (z AuxNs4792.aux_sym_1845) (z AuxNs4792.aux_decl_84) := by
  have h : aux_sym_530 S r G = rename ![AuxNs4792.aux_sym_1845, AuxNs4792.aux_decl_84] G := by
    rw [aux_sym_530, rename_eq_aeval]
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [h, eval_rename, auxDef_426]
  congr 2
  funext i
  fin_cases i <;> rfl

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem eval_prod_eq_of_mvpoly_lem_3 (R : AuxNs5792 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.aux_sym_2772 G K') (mvpolyProdDef_17 (𝓞 F) r) = ∏ j, R.part j ^ ex r j := by
  simp [mvpolyProdDef_17, map_prod, AuxNs5792.aux_sym_2772]

theorem eval_eq_of_mvpoly_lem_16 (R : AuxNs5792 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.aux_sym_2772 G K') (mvpolyProdDef_8 (𝓞 F) r) = R.aux_sym_5421 := by
  simp [mvpolyProdDef_8, map_prod, AuxNs5792.aux_sym_2772, AuxNs5792.aux_sym_5421]

theorem eval_eq_of_mvpoly_lem_30 (R : AuxNs5792 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.aux_sym_2772 G K') (aux_sym_530 (𝓞 F) r (R.aux_sym_198 G)) = R.aux_sym_42 G := by
  rw [eval_eq_of_mvpoly_lem_31]
  rfl

end AuxNs5622

open AuxNs5622 in
theorem aux_lem_6099 : AuxNs5622 := by
  intro F _ _ q r K' G B a b R hR i
  have aux_sym_6589 := eval_eq_of_mvpoly_lem_30 R G K'
  have hp := eval_prod_eq_of_mvpoly_lem_3 R G K'
  have hg := eval_eq_of_mvpoly_lem_16 R G K'
  match i with
  | 0 =>
    simp only [aux_sym_282, Matrix.cons_val_zero, map_sub, map_mul, map_pow, eval_C, eval_X, aux_sym_6589]
    simp only [AuxNs5792.aux_sym_2772, Sum.elim_inl, Matrix.cons_val]
    rw [← hR.aux_sym_3679]
    ring
  | 1 =>
    simp only [aux_sym_282, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul, eval_C, eval_X, aux_sym_6589, hp]
    simp only [AuxNs5792.aux_sym_2772, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.split
  | 2 =>
    simp only [aux_sym_282, Matrix.cons_val, map_sub, map_mul, eval_C, eval_X]
    simp only [AuxNs5792.aux_sym_2772, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.aux_sym_3679
  | 3 =>
    simp only [aux_sym_282, Matrix.cons_val, map_sub, map_mul, map_pow, eval_X, hg]
    simp only [AuxNs5792.aux_sym_2772, Sum.elim_inl, Matrix.cons_val, sub_self]
  | 4 =>
    simp only [aux_sym_282, Matrix.cons_val, map_sub, map_add, map_mul, eval_C, eval_X]
    simp only [AuxNs5792.aux_sym_2772, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.aux_sym_1393

end aux_sym_5167.AuxNs477
