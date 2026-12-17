module
public import Proofs.MvPolynomial.MvpolyPolyMatrix65

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 Fintype
open scoped Nat

variable {g M : ℕ}
def algHomComplexOptionDef (g M : ℕ) : Option (aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M)) → aux_sym_10545 g :=
  fun o => algebraMap (aux_sym_765 g) (aux_sym_10545 g)
    (o.elim (algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M)) (Sum.elim (aux_sym_3115 M) (Sum.elim (auxDef_10476 M) (matrixDetDef_33 M))))

def aux_sym_8912 (g M : ℕ) : Option (aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M)) → ℕ :=
  fun o => o.elim 0 (Sum.elim (fun _ => 1) (Sum.elim (fun _ => auxDef_4242 g) fun _ => g + 2))

abbrev subalgebraDef_3 (g M : ℕ) : Subalgebra ℚ (aux_sym_10545 g) := Algebra.adjoin ℚ (Set.range (algHomComplexOptionDef g M))

abbrev subfieldDef_14 (g M : ℕ) : Subfield (aux_sym_10545 g) := Subfield.closure (Set.range (algHomComplexOptionDef g M))

end aux_sym_5167.aux_sym_6953.AuxNs5683
