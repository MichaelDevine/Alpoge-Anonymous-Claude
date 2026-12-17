module

public import Proofs.Measure.MeasurePrimeFilterDefs2
import Proofs.Measure.MeasureFilterCardEq
import Proofs.Measure.MeasureMatrixNnreal
import Proofs.Matrix.MatrixTendstoNhds
import Proofs.Matrix.MatrixTendstoNhdsEq2
import Proofs.Topology.TendstoEventuallyNhdsLe4

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

namespace aux_sym_142

private theorem aux_eq_lem_5072 (Z : aux_sym_142) {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) (β β' : ℝ) :
    Z.J (aux_sym_10109.aux_sym_105 x β x' β') = ((Z.F x).aux_sym_366 β ⊔ (Z.F x').aux_sym_366 β').aux_sym_181 := by
  have units : matrixDef_298 (aux_sym_10109.aux_sym_105 x β x' β').v := (aux_sym_10109.aux_lem_12895 hx hx' β β').2
  rw [← Z.rep.deg _ (aux_sym_10109.aux_lem_12895 hx hx' β β'), aux_eq_lem_11755, aux_eq_lem_1602 Z.rep.mass units]
  refine congrArg _ (aux_sym_6440.ext (funext fun b => ?_))
  rw [aux_eq_lem_1152, eq_of_matrix_lem_784, AuxStruct26.Sub.eq_of_matrix_lem_781]
  exact congrArg₂ _ (AuxStruct26.Sub.aux_sym_9713 _) (AuxStruct26.Sub.aux_sym_9713 _)

namespace aux_sym_141
variable {Z : aux_sym_142} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.aux_sym_141 ℓ)
include hℓ

private theorem aux_lem_8678 {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) : D.aux_sym_6286.AuxNs6560 (Z.F x) (D.R.U x) := by
  simpa only [AuxNs3899.AuxNs6560, D.fld_2462 x _ hx] using
    D.R.aux_lem_27219 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186 (Z.of_prime_lem_61 hℓ D.R) hx

private theorem aux_lem_25892 {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) (β β' : ℝ) :
    D.R.T.toAuxStruct262.aux_sym_10069 (D.R.T.aux_sym_9569 (-β) (D.R.U x) ⊔ D.R.T.aux_sym_9569 (-β') (D.R.U x')) =
      ((Z.F x).aux_sym_366 β ⊔ (Z.F x').aux_sym_366 β').aux_sym_181 := by
  rw [← Z.aux_eq_lem_5072 hx hx', Z.model.aux_sym_8186.aux_eq_lem_14935 hx hx', ← Z.aux_lem_28390 hℓ D.R hx hx',
    ← (Z.model.of_prime_lem_7 hℓ).aux_sym_8186.aux_eq_lem_14935 hx hx', ← D.R.value _ (aux_sym_10109.aux_lem_12895 hx hx' β β'), AuxStruct26.Sub.eq_of_matrix_lem_781]
  exact congrArg _ (congrArg₂ _ (AuxStruct26.Sub.aux_sym_9713 _).symm (AuxStruct26.Sub.aux_sym_9713 _).symm)

private theorem aux_le_lem_3947 {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) (b b' t : ℝ) :
    D.aux_sym_6286.aux_sym_2528 ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.expDef_6 x b t ⊔ D.R.expDef_6 x' b' t := by
  have pos := Real.exp_pos t
  have plus : ∀ {y : aux_sym_1917 aux_sym_247}, y.AuxNs392 → (y.aux_sym_226 (Real.exp t)).AuxNs392 := fun hy => aux_sym_10855.scale hy pos
  have step : ∀ {y : aux_sym_1917 aux_sym_247}, y.AuxNs392 → ∀ a,
      ((Z.F (y.aux_sym_226 (Real.exp t))).aux_sym_366 (-(Real.exp t * a))).step 0 = (Z.F y).step a := fun {y} hy a => by
    have ne : (⟨Real.exp t, pos.le⟩ : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 pos.ne'
    have scale : Z.F (y.aux_sym_226 (Real.exp t)) = _ := Z.rep.aux_sym_4900 aux_sym_10855 Z.model hy ne
    rw [aux_sym_6440.aux_sym_3903, scale, aux_sym_6440.aux_sym_10291 ne, zero_sub, neg_neg]
    exact congrArg _ (mul_div_cancel_left₀ a pos.ne')
  have le := ((D.aux_lem_8678 hℓ (plus hx)).aux_sym_366 (-(Real.exp t * b))).aux_le_lem_3515 Z.rep.mass
    ((D.aux_lem_8678 hℓ (plus hx')).aux_sym_366 (-(Real.exp t * b'))) (D.aux_lem_25892 hℓ (plus hx) (plus hx') _ _).ge
  rwa [step hx, step hx', neg_neg, neg_neg, inf_comm _ D.R.T.o, inf_comm _ D.R.T.o] at le

private theorem filter_lem_12 {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (b φ : ℝ) :
    D.R.T.toAuxStruct318.aux_sym_7087 atTop (D.R.expDef_6 x b) fun _ => D.R.T.aux_sym_3054 φ (D.R.aux_sym_7026 x b) := by
  refine (aux_sym_223.tendsto_nhds_lem_95 (fun t => (D.R.T.C Unit).inf_mem ?_ (D.R.T.aux_sym_7336 _ _ (D.R.mem _ ?_)))
    (D.R.aux_lem_3740 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186 (Z.of_prime_lem_61 hℓ D.R) hx b)).2 φ
  · exact D.R.U_zero ▸ D.R.mem _ aux_sym_10855.zero
  · exact aux_sym_10855.scale hx (Real.exp_pos t)

theorem aux_lem_32992 {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) (b b' : ℝ) :
    D.aux_sym_6286.aux_sym_2528 ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.aux_sym_6286.aux_sym_2528 ((Z.F x).step b) ⊔ D.aux_sym_6286.aux_sym_2528 ((Z.F x').step b') := by
  have mem : ∀ S : Z.M.Sub Unit, D.aux_sym_6286.aux_sym_2528 S ∈ D.R.T.C Unit := fun S => (D.aux_sym_6286.pure S).1.1
  refine le_antisymm (aux_sym_223.aux_le_lem_7928 (mem _) ((D.R.T.C _).sup_mem (mem _) (mem _)) fun φ => ?_)
    (D.aux_sym_6286.aux_sym_2528.mono.le_map_sup _ _)
  rw [D.fld_2462 x b hx, D.fld_2462 x' b' hx', aux_sym_223.aux_sym_3054, sup_sup_distrib_right]
  exact D.R.T.toAuxStruct328.aux_le_lem_1249 (((D.filter_lem_12 hℓ hx b φ).aux_decl_213 (D.filter_lem_12 hℓ hx' b' φ)).mono
    (.of_forall (D.aux_le_lem_3947 hℓ hx hx' b b')) (.of_forall fun _ => le_rfl))

theorem list_of_matrix_lem {m : ℕ} (c : AuxNs6246 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → aux_sym_1917 aux_sym_247) (a : κ → ℝ) (h : ∀ i j, (x i j).AuxNs6217 (c.I j)) :
    D.R.T.aux_sym_332 (AuxStruct26.Sub.aux_decl_369 v fun i => D.R.aux_sym_7026 (c.pow (x i)) (a i)) =
      D.R.T.aux_sym_332 (AuxStruct26.Sub.aux_decl_369 v fun i => D.R.aux_sym_7026 (aux_sym_1917.listDef_84 (List.ofFn (x i))) (a i)) := by
  have key := D.R.of_matrix_lem_10 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186 (Z.of_prime_lem_61 hℓ D.R)
    (aux_sym_6518 := {y : Fin m → aux_sym_1917 aux_sym_247 // ∀ j, (y j).AuxNs6217 (c.I j)}) (fun y => aux_sym_1917.listDef_84 (List.ofFn y.1))
    (fun y => c.pow y.1) (fun y => (c.list_lem_20 y.2).2) (fun y => (c.list_lem_20 y.2).1)
    ⟨⟨fun _ => aux_sym_1917.aux_sym_256, fun _ => aux_sym_1917.aux_lem_14245⟩, c.list_eq_lem.2, c.list_eq_lem.1⟩ 1 one_pos
    (fun v y ξ β hξ aux_sym_6589 => by
      simpa only [one_mul, (c.aux_eq_lem_4740 (hξ _) _).1, (c.aux_eq_lem_4740 (hξ _) _).2] using
        Z.prime_fld_2 ℓ hℓ c v (fun i j => ((y i).1 j).aux_sym_226 (ξ i)) β aux_sym_6589 fun i j => ((y i).2 j).aux_sym_226 (hξ i))
    v (fun i => ⟨x i, h i⟩) a zero_le_one
  simp only [one_mul] at key
  exact key
end aux_sym_141
end aux_sym_142

end aux_sym_4249
