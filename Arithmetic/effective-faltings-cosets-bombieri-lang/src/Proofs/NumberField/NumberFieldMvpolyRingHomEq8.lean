module
public import Proofs.WittVector.WittNumberFieldMvpoly23

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs477
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_349

namespace AuxNs3665

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ)

theorem eq_of_mvpoly_lem_33 (G : MvPolynomial (Fin 2) R) :
    map f (aux_sym_530 R r G) = aux_sym_530 S r (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [aux_sym_530]
  | add P Q hP hQ => simp only [aux_sym_530, map_add] at hP hQ ⊢; rw [hP, hQ]
  | mul_X P n hP =>
    simp only [aux_sym_530, map_mul, map_X] at hP ⊢
    rw [hP]
    fin_cases n <;> simp

theorem aux_eq_lem_1558 : map f (mvpolyProdDef_17 R r) = mvpolyProdDef_17 S r := by
  simp [mvpolyProdDef_17, map_prod]

theorem aux_eq_lem_12934 : map f (mvpolyProdDef_8 R r) = mvpolyProdDef_8 S r := by
  simp [mvpolyProdDef_8, map_prod]

theorem aux_eq_lem_15883 (K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) (j : Fin 5) :
    map f (aux_sym_282 R r K' G s₀ n₀ M j) = aux_sym_282 S r K' (map f G) (f s₀) (f n₀) (f M) j := by
  fin_cases j <;>
    simp [aux_sym_282, eq_of_mvpoly_lem_33, aux_eq_lem_1558, aux_eq_lem_12934]

end AuxNs3665

theorem aux_lem_27835 : AuxNs3665 := by
  intro F _ _ p _ K _ d q r m K' σ G s₀ n₀ M L aux_sym_4336 hconst
  funext x
  rw [wittMvpolyRingHomDef_3, AuxNs3964.aux_decl_31, ← MvPolynomial.eval₂_map, AuxNs3665.aux_eq_lem_15883, aux_sym_4336, hconst]
  simp

end aux_sym_5167.AuxNs477
