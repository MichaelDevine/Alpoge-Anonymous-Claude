module
public import Proofs.General.AuxModule49
public import Proofs.Measure.MeasureIntegralMatrix16
public import Proofs.Matrix.MatrixEnnrealCardLe2

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs1079
open AuxStruct26 AuxStruct26.Sub
universe u

section PP
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem le_of_matrix_lem_119 (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) : (U i).aux_sym_139 (fun j => v j i) ≤ aux_decl_369 v U :=
  Finset.le_sup (f := fun i => (U i).aux_sym_139 fun j => v j i) (Finset.mem_univ i)

theorem aux_le_lem_24 (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : aux_decl_369 v U ≤ aux_decl_369 v V :=
  Finset.sup_mono_fun fun i _ => AuxStruct26.Sub.aux_lem_25864 _ (h i)

theorem aux_le_lem_1026 (v : ρ → R) (U : M.Sub Unit) : U.aux_sym_139 v ≤ U.pow ρ := by
  refine AuxStruct26.Sub.aux_iff_lem_16.2 fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_2056.1 hx
  exact AuxStruct26.Sub.aux_lem_614.2 fun i => U.1.smul_mem (v i) hw

theorem le_of_matrix_lem_72 (v : Matrix ρ κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    aux_decl_369 v U ≤ V.pow ρ :=
  Finset.sup_le fun i _ => (aux_le_lem_1026 _ _).trans (AuxStruct26.Sub.aux_lem_22845 (h i))

theorem matrix_eq_lem_248 [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : aux_decl_369 (Matrix.fromCols v 1) U = aux_decl_369 v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  have hp : V.pow ρ ≤ aux_decl_369 (1 : Matrix ρ ρ R) fun _ => V := by
    refine AuxStruct26.Sub.aux_iff_lem_16.2 fun x hx => ?_
    rw [show x = ∑ j, fun k => (1 : Matrix ρ ρ R) k j • x j by funext k; simp [Matrix.one_apply]]
    exact Submodule.sum_mem _ fun j _ => AuxStruct26.Sub.aux_iff_lem_16.1 (le_of_matrix_lem_119 (1 : Matrix ρ ρ R) (fun _ => V) j)
      (AuxStruct26.Sub.aux_iff_lem_2056.2 ⟨x j, AuxStruct26.Sub.aux_lem_614.1 hx j, rfl⟩)
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    rcases i with i | j
    · exact le_trans (by simpa using le_of_matrix_lem_119 v (fun i => U (.inl i)) i) le_sup_left
    · exact le_trans (by rw [h j]; exact aux_le_lem_1026 _ _) le_sup_right
  · refine sup_le (Finset.sup_le fun i _ => ?_) (hp.trans (Finset.sup_le fun j _ => ?_))
    · simpa using le_of_matrix_lem_119 (Matrix.fromCols v 1) U (.inl i)
    · simpa [h j] using le_of_matrix_lem_119 (Matrix.fromCols v 1) U (.inr j)
end PP

theorem sum_le_of_matrix_lem_10 {R : Type} [CommRing R] (M : AuxStruct318.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.toAuxStruct26.Sub Unit) {V : κ → M.toAuxStruct26.Sub Unit} {B : M.toAuxStruct26.Sub ρ}
    (h : ∀ i, (V i).aux_sym_139 (fun j => v j i) ≤ B) : M.rel (aux_decl_369 v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  suffices ∀ s : Finset κ, M.rel (s.sup fun i => (U i).aux_sym_139 fun j => v j i) B ≤ ∑ i ∈ s, M.rel (U i) (V i) from
    this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sup_empty, M.aux_sym_7315 bot_le, Finset.sum_empty]
  · intro a s ha ih
    rw [Finset.sup_insert, Finset.sum_insert ha]
    refine le_self_add.trans ((M.aux_le_lem_420 _ _ _).trans (add_le_add ?_ ih))
    exact (M.aux_le_lem_9646 _ (h a)).trans (M.aux_le_lem_1306 _ _ _)

theorem sum_le_of_matrix_lem_11 {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_369 v U) - aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_369 v V) ≤ ∑ i, (aux_sym_3844.aux_sym_6360 (U i) - aux_sym_3844.aux_sym_6360 (V i)) := by
  have key := sum_le_of_matrix_lem_10 M.toAuxStruct318 v U (V := V) (B := aux_decl_369 v V) fun i => le_of_matrix_lem_119 v V i
  rw [← aux_sym_3844.aux_eq_lem_7888 (aux_le_lem_24 v h), ← Finset.sum_congr rfl fun i _ => aux_sym_3844.aux_eq_lem_7888 (h i),
    ← ENNReal.toReal_sum fun i _ => aux_sym_3844.aux_ne_lem_71 _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => aux_sym_3844.aux_ne_lem_71 _ _) key

section Closed
variable {T : aux_sym_223} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem aux_ne_lem_14 (ho : S ≤ T.o.pow ρ) (φ : ℝ) : T.rel S (T.aux_sym_9569 φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (aux_sym_223.aux_mem_lem_1060 φ (T.aux_sym_2712 ρ))).2 (T.toAuxStruct318.aux_le_lem_5168 ho _)

theorem aux_le_lem_3613 (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') (φ : ℝ) : T.aux_sym_3447 S φ ≤ T.aux_sym_3447 S' φ :=
  ENNReal.toReal_mono (aux_ne_lem_14 ho φ) (T.toAuxStruct318.aux_le_lem_5168 le _)

theorem aux_le_lem_9402 (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.aux_sym_332 (T.aux_decl_279 S) ≤ T.aux_sym_332 (T.aux_decl_279 S') := by
  obtain ⟨hp, hle, -⟩ := aux_sym_223.tendsto_nhds_le_lem_5 hS' ho
  exact aux_le_lem_3613 hp.2.1 (aux_sym_223.aux_lem_10835 hS hp (le.trans hle)) 1

theorem card_eq_lem_189 : T.aux_sym_332 (T.aux_decl_279 (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (aux_sym_223.aux_lem_10835 aux_sym_223.aux_mem_lem_2553 aux_sym_223.aux_lem_29874.1 le_rfl) (aux_sym_223.tendsto_nhds_le_lem_5 aux_sym_223.aux_mem_lem_2553 le_rfl).2.1]
  exact aux_sym_223.aux_lem_29874.2

theorem aux_lem_25172 (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.aux_sym_3447 S φ / φ) (Set.Ioi 0) := by
  have h0 : T.aux_sym_3447 S 0 = 0 := by
    rw [aux_sym_223.aux_sym_3447, aux_sym_223.aux_eq_lem_845 aux_sym_223.aux_mem_lem_2553, T.aux_sym_7315 ho, ENNReal.toReal_zero]
  intro x hx y hy hxy
  have := (aux_sym_223.convex_lem_18 hS ho).secant_mono (a := 0) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_of_lt hx))
    (Set.mem_Ici.2 (le_of_lt hy)) (ne_of_gt hx) (ne_of_gt hy) hxy
  simpa [h0] using this

theorem sum_le_of_matrix_lem_7 (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.AuxNs94 (U i)) (hV : ∀ i, T.AuxNs94 (V i))
    (h : ∀ i, V i ≤ U i) :
    T.aux_sym_332 (T.aux_decl_279 (aux_decl_369 v U)) - T.aux_sym_332 (T.aux_decl_279 (aux_decl_369 v V)) ≤ ∑ i, (T.aux_sym_332 (U i) - T.aux_sym_332 (V i)) := by
  have h_step_54317 : T.o.pow Unit = T.o := aux_sym_223.aux_eq_lem_16223 _
  have h_step_10594 : T.o ∈ T.C Unit := by simpa [h_step_54317] using aux_sym_223.aux_mem_lem_2553 (T := T) (ι := Unit)
  have mem : ∀ W : κ → T.Sub Unit, (∀ i, T.AuxNs94 (W i)) → aux_decl_369 v W ∈ T.C ρ ∧ aux_decl_369 v W ≤ T.o.pow ρ :=
    fun W hW => ⟨aux_sym_223.mem_of_matrix_lem_32 v fun i => (hW i).1, le_of_matrix_lem_72 v fun i => (hW i).2.1.trans h_step_54317.le⟩
  have d (i) : 0 ≤ T.aux_sym_332 (U i) - T.aux_sym_332 (V i) := sub_nonneg.2 (aux_le_lem_3613 (hU i).2.1 (h i) 1)
  have step (φ : ℝ) (hφ : 0 ≤ φ) :
      T.aux_sym_3447 (aux_decl_369 v U) φ ≤ φ * ∑ i, (T.aux_sym_332 (U i) - T.aux_sym_332 (V i)) + T.aux_sym_3447 (aux_decl_369 v V) φ := by
    have hcol (i) : (T.aux_sym_3054 φ (V i)).aux_sym_139 (fun j => v j i) ≤ T.aux_sym_9569 φ (T.o.pow ρ) ⊔ aux_decl_369 v V := by
      rw [aux_sym_223.aux_sym_3054, AuxStruct26.Sub.aux_sym_139, AuxStruct26.Sub.of_matrix_lem_4, sup_comm]
      exact sup_le_sup ((aux_le_lem_1026 _ _).trans_eq (by rw [h_step_54317, aux_sym_223.aux_lem_31648 φ h_step_10594])) (le_of_matrix_lem_119 v V i)
    have hi (i) : T.rel (U i) (T.aux_sym_3054 φ (V i)) ≤ ENNReal.ofReal (φ * (T.aux_sym_332 (U i) - T.aux_sym_332 (V i))) := by
      have := (hU i).ennreal_le_lem_30 (hV i) hφ; rwa [inf_eq_right.2 (h i)] at this
    have aux_sym_9805 := (T.toAuxStruct318.aux_le_lem_7259 _ _ _).trans (add_le_add ((sum_le_of_matrix_lem_10 T.toAuxStruct318 v U hcol).trans
      ((Finset.sum_le_sum fun i _ => hi i).trans_eq (ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hφ (d i)).symm))
      (T.toAuxStruct318.aux_eq_lem_8750 le_rfl (aux_decl_369 v V)).le)
    have fin := aux_ne_lem_14 (mem V hV).2 φ
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, fin⟩) aux_sym_9805).trans_eq ?_
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top fin, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ =>
      mul_nonneg hφ (d i)), Finset.mul_sum]; rfl
  have := le_of_tendsto_of_tendsto (aux_sym_223.tendsto_nhds_le_lem_5 (mem U hU).1 (mem U hU).2).2.2
    ((aux_sym_223.tendsto_nhds_le_lem_5 (mem V hV).1 (mem V hV).2).2.2.const_add (∑ i, (T.aux_sym_332 (U i) - T.aux_sym_332 (V i)))) <| by
      filter_upwards [eventually_gt_atTop 0] with φ hφ
      rw [div_le_iff₀ hφ, add_mul, div_mul_cancel₀ _ hφ.ne']
      linarith [step φ hφ.le]
  linarith
end Closed

end aux_sym_4249.AuxNs1079
