module
public import Proofs.Measure.MeasurePrimeFilterDefs6
import Proofs.Measure.MeasureFilterCardEq2
import Proofs.Measure.MeasureMatrixNnreal2
import Proofs.Integration.IntegralMatrixTendsto
import Proofs.Matrix.MatrixTendstoNhdsEq7
import Proofs.Topology.TendstoEventuallyNhdsLe11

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
  have aux_sym_6589 : matrixDef_298 (aux_sym_10109.aux_sym_105 x β x' β').v := fun _ => ⟨false, fun _ => by simp [aux_sym_10109.aux_sym_105]⟩
  rw [← Z.rep.deg _ (aux_sym_10109.aux_lem_12895 hx hx' β β'), aux_eq_lem_11755, aux_eq_lem_12683 Z.rep.mass aux_sym_6589,
    aux_eq_lem_1602 Z.rep.mass aux_sym_6589]
  congr 1 with b
  simp [aux_eq_lem_1152, matrixISupDef_2, iSup_bool_eq, aux_sym_10109.aux_sym_105, AuxStruct26.Sub.aux_sym_9713, sup_comm]

namespace aux_sym_141
variable {Z : aux_sym_142} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.aux_sym_141 ℓ)
include hℓ

private theorem aux_lem_8678 {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) : D.aux_sym_6286.AuxNs6560 (Z.F x) (D.R.U x) := by
  simpa only [AuxNs3899.AuxNs6560, D.fld_2462 x _ hx] using
    D.R.aux_lem_27219 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186 (Z.of_prime_lem_61 hℓ D.R) hx

private theorem aux_lem_25892 {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) (β β' : ℝ) :
    D.R.T.toAuxStruct262.aux_sym_10069 (D.R.T.aux_sym_9569 (-β) (D.R.U x) ⊔ D.R.T.aux_sym_9569 (-β') (D.R.U x')) =
      ((Z.F x).aux_sym_366 β ⊔ (Z.F x').aux_sym_366 β').aux_sym_181 := by
  rw [← aux_eq_lem_5072 Z hx hx', Z.model.aux_sym_234.aux_sym_8186.aux_eq_lem_14935 hx hx', ← Z.aux_lem_28390 hℓ D.R hx hx',
    ← (Z.model.of_prime_lem_7 hℓ).aux_sym_8186.aux_eq_lem_14935 hx hx', ← D.R.value _ (aux_sym_10109.aux_lem_12895 hx hx' β β'),
    AuxStruct26.Sub.eq_of_matrix_lem_781]
  simp [aux_sym_10109.aux_sym_105, AuxStruct26.Sub.aux_sym_9713]

private theorem aux_le_lem_3947 {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) (b b' t : ℝ) :
    D.aux_sym_6286.aux_sym_2528 ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.expDef_6 x b t ⊔ D.R.expDef_6 x' b' t := by
  obtain ⟨ξ, h_step_12211⟩ : ∃ ξ : ℝ≥0, (ξ : ℝ) = Real.exp t := ⟨⟨_, (Real.exp_pos t).le⟩, rfl⟩
  have hξ : ξ ≠ 0 := by
    rw [← NNReal.coe_ne_zero, h_step_12211]
    positivity
  have step_eq : ∀ {z : aux_sym_1917 aux_sym_247}, z.AuxNs392 → ∀ c,
      (Z.F (z.aux_sym_226 (Real.exp t))).step (Real.exp t * c) = (Z.F z).step c := fun hz c => by
    rw [← h_step_12211, Z.rep.aux_sym_4900 aux_sym_10855 Z.model hz hξ, aux_sym_6440.aux_sym_10291 hξ,
      mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hξ)]
  have hX := aux_sym_10855.scale hx (Real.exp_pos t)
  have hX' := aux_sym_10855.scale hx' (Real.exp_pos t)
  have h := ((aux_lem_8678 hℓ D hX).aux_sym_366 (-(Real.exp t * b))).aux_le_lem_3515 Z.rep.mass
    ((aux_lem_8678 hℓ D hX').aux_sym_366 (-(Real.exp t * b'))) (aux_lem_25892 hℓ D hX hX' _ _).ge
  simp only [aux_sym_6440.aux_sym_3903, zero_sub, neg_neg, step_eq hx, step_eq hx'] at h
  exact h.trans (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)

private theorem filter_lem_12 {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (b φ : ℝ) :
    D.R.T.toAuxStruct318.aux_sym_7087 atTop (D.R.expDef_6 x b) fun _ => D.R.T.aux_sym_3054 φ (D.R.aux_sym_7026 x b) := by
  exact (aux_sym_223.tendsto_nhds_lem_95 (fun t => (D.R.T.C Unit).inf_mem
      (aux_sym_223.aux_eq_lem_16223 D.R.T.o ▸ aux_sym_223.aux_mem_lem_2553)
      (D.R.T.aux_sym_7336 _ _ (D.R.mem _ (aux_sym_10855.scale hx (Real.exp_pos t)))))
    (D.R.aux_lem_3740 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186
    (Z.of_prime_lem_61 hℓ D.R) hx b)).2 φ

theorem aux_lem_32992 {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) (b b' : ℝ) :
    D.aux_sym_6286.aux_sym_2528 ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.aux_sym_6286.aux_sym_2528 ((Z.F x).step b) ⊔ D.aux_sym_6286.aux_sym_2528 ((Z.F x').step b') := by
  refine le_antisymm ?_ (D.aux_sym_6286.aux_sym_2528.monotone.le_map_sup _ _)
  rw [D.fld_2462 x b hx, D.fld_2462 x' b' hx']
  have h_step_45986 : ∀ {z : aux_sym_1917 aux_sym_247}, z.AuxNs392 → ∀ c, D.R.aux_sym_7026 z c ∈ D.R.T.C Unit := fun hz c =>
    (D.R.aux_lem_23654 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186 (Z.of_prime_lem_61 hℓ D.R) hz c).1.1
  refine aux_sym_223.aux_le_lem_7928 (D.aux_sym_6286.pure _).1.1 ((D.R.T.C Unit).sup_mem (h_step_45986 hx b) (h_step_45986 hx' b'))
    fun φ => AuxStruct328.aux_le_lem_1249 D.R.T.toAuxStruct328 (l := atTop)
      (((filter_lem_12 hℓ D hx b φ).aux_decl_213 (filter_lem_12 hℓ D hx' b' φ)).mono
    (.of_forall (aux_le_lem_3947 hℓ D hx hx' b b'))
    (.of_forall fun _ => (sup_sup_distrib_right _ _ _).ge))

theorem list_of_matrix_lem {m : ℕ} (c : AuxNs6246 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → aux_sym_1917 aux_sym_247) (a : κ → ℝ) (h : ∀ i j, (x i j).AuxNs6217 (c.I j)) :
    D.R.T.aux_sym_332 (AuxStruct26.Sub.aux_decl_369 v fun i => D.R.aux_sym_7026 (c.pow (x i)) (a i)) =
      D.R.T.aux_sym_332 (AuxStruct26.Sub.aux_decl_369 v fun i => D.R.aux_sym_7026 (aux_sym_1917.listDef_84 (List.ofFn (x i))) (a i)) := by
  let x₀ : Option κ → aux_sym_1917 aux_sym_247 :=
      fun o => o.elim aux_sym_1917.aux_sym_256 fun i => aux_sym_1917.listDef_84 (List.ofFn (x i))
  let x₁ : Option κ → aux_sym_1917 aux_sym_247 := fun o => o.elim aux_sym_1917.aux_sym_256 fun i => c.pow (x i)
  have key := D.R.of_matrix_lem_10 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186
    (Z.of_prime_lem_61 hℓ D.R) x₀ x₁ (fun o => o.rec aux_sym_10855.zero fun i => (c.list_lem_20 (h i)).2)
    (fun o => o.rec aux_sym_10855.zero fun i => (c.list_lem_20 (h i)).1) ⟨none, rfl, rfl⟩ 1 one_pos
    ?_ v some a zero_le_one
  · simp only [one_mul] at key
    exact key
  intro ρ' κ' _ _ _ v' a' ξ β hξ hv'
  let y : κ' → Fin m → aux_sym_1917 aux_sym_247 := fun i j => ((a' i).elim aux_sym_1917.aux_sym_256 fun k => x k j).aux_sym_226 (ξ i)
  have hy : ∀ i j, (y i j).AuxNs6217 (c.I j) := fun i j => by
    refine .aux_sym_226 ?_ (hξ i)
    cases a' i
    exacts [aux_sym_1917.aux_lem_14245, h _ j]
  have e : ∀ i, (x₁ (a' i)).aux_sym_226 (ξ i) = c.pow (y i) ∧
      (x₀ (a' i)).aux_sym_226 (ξ i) = aux_sym_1917.listDef_84 (List.ofFn (y i)) := fun i => by
    simp only [x₀, x₁, y]
    cases a' i <;>
      simp only [Option.elim, aux_sym_1917.aux_eq_lem_12311 (hξ i), c.list_eq_lem, c.aux_eq_lem_4740 (hξ i),
        and_self]
  simpa only [one_mul, e] using Z.prime_fld_2 ℓ hℓ c v' y β hv' hy
end aux_sym_141
end aux_sym_142

end aux_sym_4249
