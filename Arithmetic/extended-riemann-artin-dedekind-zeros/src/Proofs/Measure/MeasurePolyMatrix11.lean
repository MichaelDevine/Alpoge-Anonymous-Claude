module
public import Proofs.Measure.MeasurePolyMatrix5
import Proofs.Polynomial.PolyMatrixFinset14
import Proofs.Polynomial.PolyMatrixDetEq23

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem AuxStruct302.AuxNs387.aux_lem_3643 {a : AuxStruct302 M} (h : a.AuxNs387) : a.iSupProdDef.aux_sym_305 := AuxNs1519.aux_lem_3643 h
theorem AuxStruct302.aux_sym_305.mul {a : AuxStruct302 M} (h : a.aux_sym_305) : a.AuxNs387 := fun α β e => by
  by_cases aux_sym_8036 : (α, β) = 0
  · simp [(Prod.mk_eq_zero.1 aux_sym_8036).1, (Prod.mk_eq_zero.1 aux_sym_8036).2,
      show auxDef_4167 (0 : K) 0 e = 0 by ext; simp [auxDef_4167]]
  · exact AuxStruct26.Sub.iff_of_matrix_lem_7.2 (h α β e aux_sym_8036).ge
theorem AuxStruct302.AuxNs387.aux_decl_213 {a a' : AuxStruct302 M} (h : a.AuxNs387) (h' : a'.AuxNs387) : AuxStruct302.AuxNs387 fun e => a e ⊔ a' e :=
  fun α β e => (AuxStruct26.Sub.of_matrix_lem_4 _ _ _).trans_le (sup_le_sup (h α β e) (h' α β e))
theorem AuxStruct302.aux_sym_305.aux_decl_208 {a a' : AuxStruct302 M} (h : a.aux_sym_305) (h' : a'.aux_sym_305) : AuxStruct302.aux_sym_305 fun e => a e ⊓ a' e :=
  fun α β e aux_sym_8036 => by
    rw [AuxStruct26.Sub.eq_of_matrix_lem_9, h α β e aux_sym_8036, h' α β e aux_sym_8036]
theorem AuxStruct302.aux_lem_29467 (S : M.Sub Unit) : AuxStruct302.aux_sym_305 fun e => aux_sym_3244 fun _ : Fin e => S :=
  AuxNs1519.aux_lem_29467 S
theorem AuxStruct302.AuxNs387.aux_sym_10573 {N : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M N) {a : AuxStruct302 M} (h : a.AuxNs387) :
    AuxStruct302.AuxNs387 fun e => d.aux_sym_8744 (Fin e) (a e) :=
  fun α β e => (d.map_le _ _).trans ((d.aux_sym_8744 _).mono (h α β e))
theorem AuxStruct302.aux_sym_305.hom {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26) {a : AuxStruct302 M} (h : a.aux_sym_305) :
    AuxStruct302.aux_sym_305 (M := N) fun e => φ.app (Fin e) (a e) := fun α β e aux_sym_8036 =>
  (φ.matrix_fld_24 _ _).symm.trans (congrArg _ (h α β e aux_sym_8036))
theorem AuxStruct302.aux_sym_305.aux_sym_1354 (γ : GL (Fin 2) K) {a : AuxStruct302 M} (h : a.aux_sym_305) :
    AuxStruct302.aux_sym_305 fun e => (a e).map (matrixDef_277 (γ : Matrix (Fin 2) (Fin 2) K) e) :=
  AuxNs1519.matrix_lem_102 γ h
theorem AuxStruct302.aux_sym_305.pull (Λ : AuxNs1460 K) {a : AuxStruct302 M} (h : a.aux_sym_305) : (a.pull Λ.q).aux_sym_305 :=
  AuxNs777.aux_lem_18807 Λ h

@[ext] structure AuxNs4727 (M : aux_sym_3844.{0} K) where
  b : AuxStruct302 M
  sat : b.aux_sym_305

namespace AuxNs4727
instance : PartialOrder (AuxNs4727 M) := PartialOrder.lift AuxNs4727.b fun _ _ => AuxNs4727.ext
theorem aux_iff_lem_16 {𝔟 h_step_20252 : AuxNs4727 M} : 𝔟 ≤ h_step_20252 ↔ ∀ e, 𝔟.b e ≤ h_step_20252.b e := Iff.rfl
def const (S : M.Sub Unit) : AuxNs4727 M := ⟨_, AuxStruct302.aux_lem_29467 S⟩
def aux_decl_208 (𝔟 h_step_20252 : AuxNs4727 M) : AuxNs4727 M := ⟨_, 𝔟.sat.aux_decl_208 h_step_20252.sat⟩
def gen (a : AuxStruct302 M) (h : a.AuxNs387) : AuxNs4727 M := ⟨_, h.aux_lem_3643⟩
def aux_decl_351 (𝔟 h_step_20252 : AuxNs4727 M) : AuxNs4727 M := gen _ (𝔟.sat.mul.aux_decl_213 h_step_20252.sat.mul)
def pull (Λ : AuxNs1460 K) (𝔟 : AuxNs4727 M) : AuxNs4727 M := ⟨_, 𝔟.sat.pull Λ⟩
def hom {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26) (𝔟 : AuxNs4727 M) : AuxNs4727 N := ⟨_, 𝔟.sat.hom φ⟩
def aux_sym_1354 (γ : GL (Fin 2) K) (𝔟 : AuxNs4727 M) : AuxNs4727 M := ⟨_, 𝔟.sat.aux_sym_1354 γ⟩
def aux_sym_10573 {N : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M N) (𝔟 : AuxNs4727 M) : AuxNs4727 N := gen _ (𝔟.sat.mul.aux_sym_10573 d)

variable (𝔟 h_step_20252 : AuxNs4727 M)
def aux_sym_347 (p : K × K) : M.Sub Unit := ⨆ e, (𝔟.b e).map (aux_sym_8762 p e)
def aux_sym_332 : ℝ := ⨆ e, (aux_sym_3844.aux_sym_6360 (𝔟.b (e + 1)) - aux_sym_3844.aux_sym_6360 (𝔟.b e))
def AuxNs586 : Prop := BddAbove (Set.range fun e : ℕ => e * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (𝔟.b e))
def aux_sym_92 : ℝ := ⨆ e : ℕ, (e * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (𝔟.b e))
def aux_sym_3864 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : M.Sub (Fin q) :=
  ⨆ e, ((𝔟.b e).aux_sym_254 (matrixDef_277 g e)).map (trunc K q e)

end AuxNs4727
end aux_sym_10033
end aux_sym_4249
