module
public import Proofs.Matrix.MatrixSubmoduleFilterEq3
public import Proofs.Measure.MeasureIntegralMatrix16
import Proofs.Convex.ConvexMatrixTendstoMem2
import Proofs.Matrix.MatrixSubmoduleFilterLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs3845
open aux_sym_223 AuxStruct26.Sub

variable {T : aux_sym_223} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem aux_sym_2712 : T.o ∈ T.C Unit := aux_sym_223.aux_eq_lem_16223 T.o ▸ aux_sym_223.aux_mem_lem_2553

omit [Fintype ρ] in
theorem of_matrix_lem_78 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : matrixDef_298 v) : AuxNs3403 v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hc j' j]
  split_ifs <;> simp_all

theorem aux_eq_lem_12808 (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.aux_sym_9569 t (U.aux_sym_139 v) = (T.aux_sym_9569 t U).aux_sym_139 v :=
  aux_sym_223.aux_sym_10593 t (Matrix.of fun i _ => v i) hU

theorem aux_lem_3310 (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') : T.aux_decl_279 S ≤ T.aux_decl_279 S' :=
  aux_sym_223.aux_lem_10835 hS (aux_sym_223.tendsto_nhds_le_lem_5 hS' ho).1 (le.trans (aux_sym_223.tendsto_nhds_le_lem_5 hS' ho).2.1)

theorem aux_eq_lem_819 (h : T.AuxNs94 S) : T.aux_decl_279 S = S :=
  le_antisymm (aux_sym_223.aux_lem_10835 h.1 h le_rfl) (aux_sym_223.tendsto_nhds_le_lem_5 h.1 h.2.1).2.1

theorem aux_le_lem_9050 (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ : ℝ} (hφ : 0 < φ) :
    T.aux_sym_3447 S φ / φ ≤ T.aux_sym_332 (T.aux_decl_279 S) :=
  ge_of_tendsto (aux_sym_223.tendsto_nhds_le_lem_5 hS ho).2.2 (Filter.eventually_atTop.2 ⟨φ, fun _ hψ =>
    AuxNs1079.aux_lem_25172 hS ho hφ (hφ.trans_le hψ) hψ⟩)

theorem aux_sym_5565 (ho : S ≤ T.o.pow ρ) : T.aux_sym_332 S ≤ Fintype.card ρ := by
  have h := AuxNs227.ennreal_card_le_lem_5 ho (φ := 1) zero_le_one
  rw [one_mul] at h
  exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg _) h

variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.AuxNs94 (U i))
include hU

theorem aux_le_lem_1533 : aux_decl_369 v U ≤ T.o.pow ρ :=
  AuxNs1079.le_of_matrix_lem_72 v fun i => aux_sym_223.aux_eq_lem_16223 T.o ▸ (hU i).2.1

theorem sum_le_lem_268 : T.aux_sym_332 (T.aux_decl_279 (aux_decl_369 v U)) ≤ ∑ i, T.aux_sym_332 (U i) := by
  have h := AuxNs1079.sum_le_of_matrix_lem_7 v hU (fun _ => (aux_sym_223.aux_lem_25738 (T := T)).1) fun _ => bot_le
  have hb : aux_decl_369 v (fun _ : κ => (⊥ : T.Sub Unit)) = ⊥ := by simp [AuxStruct26.Sub.aux_decl_369, AuxStruct26.Sub.aux_sym_139]
  rw [hb, aux_eq_lem_819 aux_sym_223.aux_lem_25738.1] at h
  simpa [(aux_sym_223.aux_lem_25738 (T := T) (ι := ρ)).2, (aux_sym_223.aux_lem_25738 (T := T) (ι := Unit)).2] using h

theorem sum_le_lem_407 [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.aux_sym_332 (U (c j)) ≤ T.aux_sym_3447 (aux_decl_369 v U) φ / φ := by
  let e := Equiv.uniqueProd ρ Unit
  have hD : (AuxStruct26.Sub.aux_decl_151 fun j => U (c j)).aux_sym_254 (aux_sym_10991 ℤ e) ≤ aux_decl_369 v U := by
    intro x hx
    rw [AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_sym_46] at hx
    have hx' : x = ∑ j, fun i => v i (c j) • x j := by
      funext i; simp [Finset.sum_apply, hc]
    rw [hx']
    exact Submodule.sum_mem _ fun j _ => AuxNs1079.le_of_matrix_lem_119 v U (c j) (AuxStruct26.Sub.aux_iff_lem_2056.2 ⟨x j, hx j, by
      funext i; exact (int_smul_eq_zsmul _ _ _).symm⟩)
  have h_step_38512 : T.aux_sym_9569 φ (T.o.pow ρ) = (AuxStruct26.Sub.aux_decl_151 fun _ : ρ => T.aux_sym_9569 φ (T.o.pow Unit)).aux_sym_254 (aux_sym_10991 ℤ e) := by
    rw [aux_sym_223.aux_lem_31648 φ aux_sym_2712, aux_sym_223.aux_eq_lem_16223]
    exact AuxStruct26.Sub.ext fun x => by rw [AuxStruct26.Sub.aux_lem_614, AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_sym_46]; rfl
  have h₁ : aux_sym_10991 ℤ e * aux_sym_10991 ℤ e.symm = 1 := by rw [aux_eq_lem_16193, Equiv.symm_comp_self, aux_eq_lem_6557]
  have h₂ : aux_sym_10991 ℤ e.symm * aux_sym_10991 ℤ e = 1 := by rw [aux_eq_lem_16193, Equiv.self_comp_symm, aux_eq_lem_6557]
  have key : T.aux_sym_3447 ((AuxStruct26.Sub.aux_decl_151 fun j => U (c j)).aux_sym_254 (aux_sym_10991 ℤ e)) φ = ∑ j, T.aux_sym_3447 (U (c j)) φ := by
    unfold aux_sym_223.aux_sym_3447
    rw [h_step_38512, ← AuxStruct26.Sub.eq_of_matrix_lem_882 h₂ h₁, ← AuxStruct26.Sub.eq_of_matrix_lem_882 h₂ h₁, AuxStruct318.of_matrix_lem_44 _ h₁, AuxStruct318.sum_eq_lem_805,
      ENNReal.toReal_sum fun j _ => AuxNs227.aux_ne_lem_109 (hU (c j)).2.1 hφ.le]
  have hell : ∀ j, T.aux_sym_3447 (U (c j)) φ = φ * T.aux_sym_332 (U (c j)) := fun j =>
    (aux_sym_223.aux_iff_lem_1072 (hU (c j)).1 (hU (c j)).2.1).1 (hU (c j)) φ hφ.le
  calc ∑ j, T.aux_sym_332 (U (c j)) = T.aux_sym_3447 ((AuxStruct26.Sub.aux_decl_151 fun j => U (c j)).aux_sym_254 (aux_sym_10991 ℤ e)) φ / φ := by
        rw [key, Finset.sum_congr rfl fun j _ => hell j, ← Finset.mul_sum, mul_div_cancel_left₀ _ hφ.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (AuxNs1079.aux_le_lem_3613 (aux_le_lem_1533 hU) hD φ) hφ.le

omit hU in
theorem aux_le_lem_2843 {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U : T.Sub Unit}
    (h : T.AuxNs1647 (Set.range fun b => T.aux_sym_9569 (-b) (A b)) U) (w : ρ → ℤ) (hS : S ∈ T.C ρ)
    (le : ∀ b, T.aux_sym_9569 (-b) ((A b).aux_sym_139 w) ≤ S) : U.aux_sym_139 w ≤ S := by
  obtain ⟨h_step_50695, aux_sym_10764, h_step_26215⟩ := h
  have hB := T.aux_sym_1331 (Matrix.of fun i (_ : Unit) => w i) U h_step_50695 S hS
  refine AuxStruct26.Sub.iff_of_matrix_lem_7.2 ((h_step_26215 _ hB ?_).trans inf_le_right)
  rintro _ ⟨b, rfl⟩
  refine le_inf (aux_sym_10764 _ ⟨b, rfl⟩) (AuxStruct26.Sub.iff_of_matrix_lem_7.1 ?_)
  rw [← aux_sym_223.aux_sym_10593 (-b) _ (hA b)]
  exact le b

end aux_sym_4249.AuxNs3845
