import Proofs.Matrix.MatrixSubmoduleLinearMapEq10
import Proofs.Measure.MeasureIntermediateFieldMatrixExists
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleLe

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249

theorem eq_of_alg_hom_lem_65 {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def auxDef_121 {M : aux_sym_3844.{0} K} {N : aux_sym_3844.{0} K'} (B : aux_sym_3844.BaseChange M N) (ι : Type) [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩

theorem aux_eq_lem_898 {M : aux_sym_3844.{0} K} {N : aux_sym_3844.{0} K'} (B : aux_sym_3844.BaseChange M N) {ι : Type} [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [aux_sym_3844.ennreal_eq_lem_27, AuxStruct315.rel, aux_sym_3844.aux_eq_lem_4150, ← InfHomClass.map_inf, B.fld_2093]

variable [Algebra.IsAlgebraic K K']

theorem aux_lem_28839 (A : AuxStruct53 K) {N : aux_sym_3844.{0} K'} (B : aux_sym_3844.BaseChange A.M N)
    {b : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.AuxNs293 N (auxDef_121 B Unit) b where
  aux_sym_6360 := B.fld_2093 Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.fld_2093 Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (aux_sym_1917.listDef_84 (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem card_of_matrix_lem_2 [Fintype K] {M : aux_sym_3844.{0} K} {N : aux_sym_3844.{0} K'} (B : aux_sym_3844.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) = aux_sym_3844.aux_sym_6360 (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := AuxNs6263.aux_lem_23551 t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (AuxNs6263.card_lem_2 b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [eq_of_alg_hom_lem_65]

theorem matrix_card_exists_lem [Fintype K] {A : AuxStruct53 ℚ} {T : aux_sym_223} {b : AuxNs3899 A.M T} (r : AuxNs353 A b K) :
    ∃ r' : AuxNs353 A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : A.M.Sub ι),
      aux_sym_3844.aux_sym_6360 (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        aux_sym_3844.aux_sym_6360 (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.aux_exists_lem_199 (K' := K')
  obtain ⟨a, ha⟩ := B.aux_lem_23046 ⟨r.res.act, r.res.fld_1840⟩
  refine ⟨{ res := (aux_lem_28839 r.res B fun g => ha g Unit).aux_decl_200
            red := (auxDef_121 B _).comp r.red
            aux_sym_9838 := fun S => (B.fld_2093 _ _).trans (r.aux_sym_9838 S)
            aux_sym_4630 := fun x c hx => congrArg (B.app Unit) (r.aux_sym_4630 x c hx)
            aux_sym_510 := fun g ι _ S => (congrArg (B.app ι) (r.aux_sym_510 g ι S)).trans (ha g ι _).symm
            aux_sym_1430 := fun S S' => (congrArg (B.app _) (r.aux_sym_1430 S S')).trans (B.aux_eq_lem_1614 _ _)
            aux_sym_8319 := fun t S => ?_ }, fun t S => card_of_matrix_lem_2 B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.aux_sym_8319 t S
  have e := B.aux_sym_2216 (aux_sym_9362 K t) (r.red S)
  rw [alg_hom_eq_of_matrix_lem_26] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((aux_eq_lem_898 B _ _).trans_le rel)⟩

end aux_sym_5167.aux_sym_10058
