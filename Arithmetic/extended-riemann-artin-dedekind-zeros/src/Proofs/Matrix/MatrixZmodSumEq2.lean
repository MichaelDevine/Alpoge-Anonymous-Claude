module

public import Proofs.WittVector.WittMatrixDet28
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureAlgHomSubgroup2
public import Proofs.Measure.MeasureMatrixTendsto17
public import Proofs.Measure.MeasureMatrixSubmoduleIff2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10207.AuxNs2450

private theorem matrix_eq_lem_310 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

private def matrixDef_243 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B} (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]

theorem aux_lem_12581 : matrixDef_214 := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x aux_sym_5944 hL
  have hE : AuxNs2909 (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) =
        fun ω => matrixDef_243 hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← matrix_eq_lem_310]
      rfl
    rw [key]
    exact aux_sym_1069.aux_lem_17925 aux_sym_5944 _
  have aux_sym_8526 : ∀ y, AuxNs4096.aux_sym_2222 (aux_sym_3844.AuxNs2400.aux_decl_6 W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨AuxStruct26.Hom.aux_decl_6 _, AuxStruct26.Hom.aux_decl_6 _, aux_sym_3844.AuxNs2400.aux_decl_6 _, aux_sym_3844.AuxNs2400.aux_decl_6 _,
    fun y => by rw [aux_sym_8526, aux_sym_8526], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) aux_sym_5944 hE (hL i)
  rw [matrix_eq_lem_310] at hp
  rw [aux_sym_8526]
  convert AuxNs4096.aux_sym_7087.aux_sym_169 (ξ Z (L i * Matrix.transvection a b (c : AuxNs265 p)) (x i)) hε.le using 2

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
