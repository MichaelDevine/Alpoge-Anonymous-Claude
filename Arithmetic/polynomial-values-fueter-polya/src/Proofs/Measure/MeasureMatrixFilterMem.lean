module

public import Proofs.Matrix.MatrixSubmoduleFilterEq
public import Proofs.Measure.MeasureIntegralMatrix10
import Proofs.Convex.ConvexMatrixTendstoMem
import Proofs.Matrix.MatrixSubmoduleTendstoLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs3845
open aux_sym_223 AuxStruct26.Sub

variable {T : aux_sym_223} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem aux_sym_2712 : T.o ∈ T.C Unit := AuxStruct26.Sub.aux_eq_lem_16223 T.o ▸ aux_mem_lem_2553

omit [Fintype ρ] in
theorem of_matrix_lem_78 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : matrixDef_298 v) : AuxNs3403 v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]

theorem aux_eq_lem_12808 (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.aux_sym_9569 t (U.aux_sym_139 v) = (T.aux_sym_9569 t U).aux_sym_139 v := aux_sym_10593 t _ hU

theorem aux_lem_3310 (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') : T.aux_decl_279 S ≤ T.aux_decl_279 S' :=
  aux_lem_10835 hS (tendsto_nhds_le_lem_5 hS' ho).1 (le.trans (tendsto_nhds_le_lem_5 hS' ho).2.1)

theorem aux_eq_lem_819 (h : T.AuxNs94 S) : T.aux_decl_279 S = S := le_antisymm (aux_lem_10835 h.1 h le_rfl) (tendsto_nhds_le_lem_5 h.1 h.2.1).2.1

theorem aux_le_lem_9050 (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ : ℝ} (hφ : 0 < φ) :
    T.aux_sym_3447 S φ / φ ≤ T.aux_sym_332 (T.aux_decl_279 S) := by
  obtain ⟨pure, le, -⟩ := tendsto_nhds_le_lem_5 hS ho
  rw [div_le_iff₀' hφ, ← (aux_iff_lem_1072 pure.1 pure.2.1).1 pure φ hφ.le]
  exact AuxNs227.aux_le_lem_3613 pure.2.1 le hφ.le

theorem aux_sym_5565 (ho : S ≤ T.o.pow ρ) : T.aux_sym_332 S ≤ Fintype.card ρ :=
  (AuxNs227.aux_le_lem_3613 le_rfl ho zero_le_one).trans_eq aux_lem_29874.2

variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.AuxNs94 (U i))
include hU

theorem aux_le_lem_1533 : aux_decl_369 v U ≤ T.o.pow ρ := AuxNs1079.le_of_matrix_lem_72 v fun i => (hU i).2.1.trans (AuxStruct26.Sub.aux_eq_lem_16223 _).le

theorem sum_le_lem_268 : T.aux_sym_332 (T.aux_decl_279 (aux_decl_369 v U)) ≤ ∑ i, T.aux_sym_332 (U i) := by
  have h := AuxNs1079.sum_le_of_matrix_lem_7 v hU (fun _ => aux_lem_25738.1) fun _ => bot_le
  have e : aux_decl_369 v (fun _ => (⊥ : T.Sub Unit)) = ⊥ :=
    le_bot_iff.1 ((AuxNs1079.le_of_matrix_lem_72 v fun _ => le_rfl).trans AuxStruct26.Sub.aux_eq_lem_4696.le)
  simpa only [e, aux_eq_lem_819 aux_lem_25738.1, aux_lem_25738.2, sub_zero] using h

theorem sum_le_lem_407 [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.aux_sym_332 (U (c j)) ≤ T.aux_sym_3447 (aux_decl_369 v U) φ / φ := by
  have nonneg : ∀ i, 0 ≤ φ * (1 - T.aux_sym_332 (U i)) := fun i =>
    mul_nonneg hφ.le (sub_nonneg.2 (by simpa using aux_sym_5565 (hU i).2.1))
  have aux_sym_3054 : T.rel (T.o.pow ρ) (T.aux_sym_3054 φ (aux_decl_369 v U)) ≤ ENNReal.ofReal (∑ j, φ * (1 - T.aux_sym_332 (U (c j)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => nonneg _, ← aux_eq_lem_11818]
    refine (AuxNs1079.sum_le_of_matrix_lem_10 T.toAuxStruct318 1 _ (V := fun j => T.aux_sym_3054 φ (U (c j))) fun j => ?_).trans
      (Finset.sum_le_sum fun j _ => ?_)
    · simp only [aux_sym_223.aux_sym_3054, aux_lem_31648 φ aux_sym_2712, AuxStruct26.Sub.aux_eq_lem_16223]
      refine (AuxStruct26.Sub.of_matrix_lem_4 _ _ _).trans_le (sup_le_sup ?_ (AuxNs1079.aux_le_lem_1026 _ _))
      simpa only [hc, Matrix.one_apply, aux_sym_139] using AuxNs1079.le_of_matrix_lem_119 v U (c j)
    · have h := aux_lem_29874.1.ennreal_le_lem_30 (hU (c j)) hφ.le
      rwa [inf_eq_right.2 (hU _).2.1, aux_lem_29874.2, AuxStruct26.Sub.aux_eq_lem_16223, Fintype.card_unit, Nat.cast_one] at h
  have split := AuxNs227.aux_eq_lem_4163 (aux_le_lem_1533 (v := v) hU) φ
  rw [AuxNs227.ennreal_card_eq_lem_3 hφ.le, ← AuxNs227.ennreal_eq_lem_6 (aux_le_lem_1533 hU) hφ.le] at split
  have real := split.le.trans (add_le_add aux_sym_3054 le_rfl)
  rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => nonneg _) (AuxNs227.aux_le_lem_9860 _ _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun j _ => nonneg _) (AuxNs227.aux_le_lem_9860 _ _)),
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one] at real
  rw [le_div_iff₀' hφ]
  linarith

omit hU in
theorem aux_le_lem_2843 {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U : T.Sub Unit}
    (h : T.AuxNs1647 (Set.range fun b => T.aux_sym_9569 (-b) (A b)) U) (w : ρ → ℤ) (hS : S ∈ T.C ρ)
    (le : ∀ b, T.aux_sym_9569 (-b) ((A b).aux_sym_139 w) ≤ S) : U.aux_sym_139 w ≤ S := by
  refine iff_of_matrix_lem_7.2 ((h.2.2 _ (T.aux_sym_1331 _ U h.1 S hS) (Set.forall_mem_range.2 fun b => ?_)).trans inf_le_right)
  exact le_inf (h.2.1 _ ⟨b, rfl⟩) (iff_of_matrix_lem_7.1 ((aux_eq_lem_12808 (-b) w (hA b)).ge.trans (le b)))

end aux_sym_4249.AuxNs3845
