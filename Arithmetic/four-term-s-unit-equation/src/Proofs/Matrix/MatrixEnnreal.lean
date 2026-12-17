module

public import Proofs.Measure.MeasureMatrixTendsto2
public import Proofs.Matrix.MatrixEnnrealNnreal6

@[expose] public section

open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2007
open AuxStruct26 AuxStruct26.Sub AuxNs1697
variable {M : AuxStruct328.{0} ℚ} {A B : M.toAuxStruct26.Sub Unit} {h : B ≤ A} {hfin : M.rel A B ≠ ∞}
  {ι κ : Type} [Fintype ι] [Fintype κ]

def aux_sym_325 (T : (M.aux_sym_273 A B h hfin).Sub ι) : M.toAuxStruct26.Sub ι := (up ι).symm (AuxStruct328.lift T)

def aux_decl_158 (h : B ≤ A) (hfin : M.rel A B ≠ ∞) (ι : Type) [Fintype ι] : M.toAuxStruct26.Sub ι →o (M.aux_sym_273 A B h hfin).Sub ι where
  toFun S := AuxStruct328.aux_sym_81 h hfin (up ι S)
  monotone' _ _ l := AuxStruct328.aux_le_lem_9901 ((up ι).monotone l)

theorem aux_eq_lem_2098 (T : (M.aux_sym_273 A B h hfin).Sub ι) : up ι (aux_sym_325 T) = AuxStruct328.lift T := (up ι).apply_symm_apply _
theorem aux_injective_lem_12 : Function.Injective (aux_sym_325 : (M.aux_sym_273 A B h hfin).Sub ι → M.toAuxStruct26.Sub ι) :=
  (up ι).symm.injective.comp AuxStruct328.aux_injective_lem_7
theorem aux_eq_lem_12681 (S T : (M.aux_sym_273 A B h hfin).Sub ι) : aux_sym_325 (S ⊓ T) = aux_sym_325 S ⊓ aux_sym_325 T :=
  (congrArg (up ι).symm (AuxStruct328.aux_lem_275 S T)).trans ((up ι).symm.map_inf _ _)
theorem aux_eq_lem_13751 (S T : (M.aux_sym_273 A B h hfin).Sub ι) : aux_sym_325 (S ⊔ T) = aux_sym_325 S ⊔ aux_sym_325 T :=
  (congrArg (up ι).symm (AuxStruct328.aux_eq_lem_137 S T)).trans ((up ι).symm.map_sup _ _)
theorem aux_eq_lem_7394 : aux_sym_325 (⊤ : (M.aux_sym_273 A B h hfin).Sub ι) = A.pow ι :=
  (up ι).symm_apply_eq.2 (AuxStruct328.aux_lem_232.trans (aux_lem_23716 A).symm)
theorem aux_eq_lem_9106 : aux_sym_325 (⊥ : (M.aux_sym_273 A B h hfin).Sub ι) = B.pow ι :=
  (up ι).symm_apply_eq.2 (AuxStruct328.aux_eq_lem_192.trans (aux_lem_23716 B).symm)
theorem aux_lem_9703 (t : Matrix κ ι ℚ) (S : (M.aux_sym_273 A B h hfin).Sub ι) :
    aux_sym_325 (S.map t : (M.aux_sym_273 A B h hfin).Sub κ) = (aux_sym_325 S).map t ⊔ B.pow κ :=
  (up κ).symm_apply_eq.2 <| (AuxStruct328.aux_lem_116 t S).trans <| by rw [OrderIso.map_sup, aux_eq_lem_6579, aux_lem_23716, aux_eq_lem_2098]
theorem aux_eq_lem_4905 (t : Matrix κ ι ℚ) (S : (M.aux_sym_273 A B h hfin).Sub κ) :
    aux_sym_325 (S.aux_sym_254 t : (M.aux_sym_273 A B h hfin).Sub ι) = (aux_sym_325 S).aux_sym_254 t ⊓ A.pow ι :=
  (up ι).symm_apply_eq.2 <| (AuxStruct328.of_matrix_lem_263 t S).trans <| by rw [OrderIso.map_inf, eq_of_matrix_lem_613, aux_lem_23716, aux_eq_lem_2098]
theorem aux_le_lem_5877 (T : (M.aux_sym_273 A B h hfin).Sub ι) : B.pow ι ≤ aux_sym_325 T :=
  aux_eq_lem_9106.ge.trans ((up ι).symm.monotone (AuxStruct328.aux_lem_239.2 bot_le))
theorem aux_le_lem_5062 (T : (M.aux_sym_273 A B h hfin).Sub ι) : aux_sym_325 T ≤ A.pow ι :=
  ((up ι).symm.monotone (AuxStruct328.aux_lem_239.2 le_top)).trans aux_eq_lem_7394.le
theorem aux_eq_lem_6019 (S T : (M.aux_sym_273 A B h hfin).Sub ι) : (M.aux_sym_273 A B h hfin).rel S T = M.rel (aux_sym_325 S) (aux_sym_325 T) := by
  rw [AuxStruct328.aux_eq_lem_7250, ← aux_eq_lem_2098, ← aux_eq_lem_2098, aux_eq_lem_4026]

theorem aux_eq_lem_4234 {S : M.toAuxStruct26.Sub ι} (h₁ : B.pow ι ≤ S) (h₂ : S ≤ A.pow ι) : aux_sym_325 (aux_decl_158 h hfin ι S) = S :=
  (up ι).symm_apply_eq.2 <| (AuxStruct328.aux_eq_lem_4415 _).trans <| by
    rw [← aux_lem_23716, ← aux_lem_23716, ← OrderIso.map_inf, ← OrderIso.map_sup, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem aux_eq_lem_15260 (T : (M.aux_sym_273 A B h hfin).Sub ι) : aux_decl_158 h hfin ι (aux_sym_325 T) = T :=
  aux_injective_lem_12 (aux_eq_lem_4234 (aux_le_lem_5877 T) (aux_le_lem_5062 T))
theorem aux_eq_lem_1908 {S : M.toAuxStruct26.Sub ι} {T : (M.aux_sym_273 A B h hfin).Sub ι} (e : aux_sym_325 T = S) : aux_decl_158 h hfin ι S = T :=
  e ▸ aux_eq_lem_15260 T

end aux_sym_4249.AuxNs65.AuxNs2007
