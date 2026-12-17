module
public import Proofs.MvPolynomial.MvpolyAlgHomSubalgebra
import Proofs.Derivation.DerivationMvpolyMatrixEq35

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 Fintype
open scoped Nat

variable {g M : ℕ}
theorem aux_lem_13582 {f : Frame g M} (hf : auxDef_10476 M f ≠ 0) :
    AlgebraicIndependent ℚ fun i => algHomDef_40 (g := g) M (f i) := by
  classical
  have h_step_4656 : aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_343 (fun s => aux_sym_3115 (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply hf
    rw [auxDef_10476, cardDef_99, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (aux_sym_1936 g : Set (optionDef_95 g → ℂ)) :=
    fun x hx y hy a b ha hb hab => convex_complex_lem hx hy ha hb hab
  have hq : AlgebraicIndependent ℚ fun s => aux_sym_3115 (g := g) M (f s) :=
    (aux_sym_5167.AuxStruct51.AuxNs6910.complex_lem_362 hconv.isPreconnected h_step_4656).restrictScalars
      (K := ℂ) (algebraMap ℚ ℂ).injective
  exact hq.map' (f := IsScalarTower.toAlgHom ℚ (aux_sym_765 g) (aux_sym_10545 g))
    (IsFractionRing.injective (aux_sym_765 g) (aux_sym_10545 g))

end aux_sym_5167.aux_sym_6953.AuxNs5683
