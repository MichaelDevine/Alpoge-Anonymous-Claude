module
public import Proofs.WittVector.WittMvpolyRingHom8
public import Proofs.WittVector.WittMvpolyPoly12

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs2121

theorem aux_eq_lem_6443 {A : Type} [CommRing A] (θ : A) : matrixDef_263 θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixDef_263]

end AuxNs2121

theorem aux_lem_15730 (hF : AuxNs3732) : AuxNs2121 := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (AuxNs2445.aux_sym_5591 K m) :=
    Infinite.of_injective _ (algebraMap K (AuxNs2445.aux_sym_5591 K m)).injective
  refine AuxNs2445.le_of_poly_lem_26 ?_ ha
  have aux_sym_8036 : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : aux_sym_384 (auxDef_2553 3 (m + 1))) ≠ aux_decl_227 m :=
    fun l hl h => hl (congrArg (fun w : aux_sym_384 (auxDef_2553 3 (m + 1)) => w.1.1) h)
  rw [aux_eq_lem_16167, hF p K m _ (AuxNs2445.polyAlgHomDef_6 K m) (θ v) e]
  refine AuxNs2445.poly_of_witt_matrix_lem hP v (AuxNs2121.aux_eq_lem_6443 (θ v)) he ?_ ?_ ?_ I
  · rw [AuxNs2445.coeff_eq_of_ring_hom_lem_2]; exact AuxNs2445.poly_eq_lem_18
  · rw [AuxNs2445.coeff_eq_of_ring_hom_lem_2]; exact AuxNs2445.eval_ne_zero_lem_18 (aux_sym_8036 2 (by decide))
  · rw [AuxNs2445.coeff_eq_of_ring_hom_lem_2]; exact AuxNs2445.eval_ne_zero_lem_18 (aux_sym_8036 0 (by decide))

end aux_sym_5167.AuxNs477.AuxNs306
