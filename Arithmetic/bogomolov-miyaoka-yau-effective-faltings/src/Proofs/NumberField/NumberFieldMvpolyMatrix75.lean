module
public import Proofs.Derivation.DerivationMvpolyMatrixEq45

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {h_step_17734 : Type} {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k}
  (ω : AuxNs2798 ρ) (o : Fin (r + 1)) {ι F : Type} [Fintype ι] [Field F]
  [Algebra k F] {T : Finset ι} {aux_sym_6104 : ι → MvPolynomial ι ℤ} {x : ι → F}
  (hx : aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 T aux_sym_6104 x)
  {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
  (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
  (hw : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0) (aux_sym_10735 : Fin (r + 1) → ι)
include hx hw0 h_step_41654 hw

omit [Fintype ι] hx hw0 h_step_41654 hw in
private theorem aeval_of_mvpoly_lem_63 (p : MvPolynomial (Fin (r + 1)) k) :
    AuxNs1037 x w (aeval (fun l => w (aux_sym_10735 l)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply k F (MvPowerSeries T F)]
    exact alg_hom_lem_211 _
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p l hp =>
    simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (aux_lem_30403 (aux_sym_10735 l))

theorem aux_lem_16605 (a : Fin ω.g) (t : T) :
    AuxNs1037 x w (aux_sym_7259 ω o w aux_sym_10735 a t) := by
  rw [← aux_iff_lem_1189]
  refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ ?_
  · exact aeval_of_mvpoly_lem_63 (x := x) (w := w) aux_sym_10735 _
  · exact AuxNs1037.aux_decl_121 hx hw0 h_step_41654 hw (aux_lem_30403 (aux_sym_10735 l)) t

theorem aux_lem_12896 {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) :
    AuxNs1037 x w (matrixDetDef_3 ω o w aux_sym_10735 ν I) := by
  let M : Matrix (Fin n) (Fin n) (subalgebraDef_28 x w) := Matrix.of fun i j =>
    ⟨aux_sym_7259 ω o w aux_sym_10735 (I i) (ν j), aux_lem_16605 ω o hx hw0 h_step_41654 hw aux_sym_10735 (I i) (ν j)⟩
  have h : matrixDetDef_3 ω o w aux_sym_10735 ν I = (subalgebraDef_28 x w).val M.det := by
    rw [AlgHom.map_det]
    rfl
  rw [h, ← aux_iff_lem_1189]
  exact SetLike.coe_mem _

theorem aux_lem_8420 {n : ℕ} (ν : Fin n ≃ T) (I₀ I : Fin n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (matrixDetDef_3 ω o w aux_sym_10735 ν I₀) ≠ 0) :
    AuxNs1037 x w (auxDef_1660 ω o w aux_sym_10735 ν I₀ I) :=
  (aux_lem_12896 ω o hx hw0 h_step_41654 hw aux_sym_10735 ν I).mul
    ((aux_lem_12896 ω o hx hw0 h_step_41654 hw aux_sym_10735 ν I₀).aux_decl_130 hw0 h₀)

end AuxNs3019.AuxNs4389
