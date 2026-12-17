module

public import Proofs.General.AuxModule49
public import Proofs.Measure.MeasureIntegralMatrix10
public import Proofs.Matrix.MatrixEnnrealCardLe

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
  Finset.sup_mono_fun fun i _ => aux_lem_25864 _ (h i)

theorem aux_le_lem_1026 (v : ρ → R) (U : M.Sub Unit) : U.aux_sym_139 v ≤ U.pow ρ :=
  (Sub.aux_lem_91 _ (aux_eq_lem_16223 U).ge).trans (le_of_matrix_lem_94 _ U)

theorem le_of_matrix_lem_72 (v : Matrix ρ κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    aux_decl_369 v U ≤ V.pow ρ := Finset.sup_le fun i _ => (aux_lem_25864 _ (h i)).trans (aux_le_lem_1026 _ V)

theorem matrix_eq_lem_248 [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : aux_decl_369 (Matrix.fromCols v 1) U = aux_decl_369 v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (Finset.sup_le fun i _ => ?_) fun x hx => ?_)
  · rintro (i | j) -
    · exact (le_of_matrix_lem_119 v (fun i => U (.inl i)) i).trans le_sup_left
    · exact h j ▸ (aux_le_lem_1026 _ _).trans le_sup_right
  · exact le_of_matrix_lem_119 (Matrix.fromCols v 1) U (.inl i)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun j _ => le_of_matrix_lem_119 (Matrix.fromCols v 1) U (.inr j)
      (aux_iff_lem_2056.2 ⟨x j, h j ▸ aux_lem_614.1 hx j, funext fun j' => ?_⟩)
    simp [Matrix.one_apply, Pi.single_apply]
end PP

theorem sum_le_of_matrix_lem_10 {R : Type} [CommRing R] (M : AuxStruct318.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.toAuxStruct26.Sub Unit) {V : κ → M.toAuxStruct26.Sub Unit} {B : M.toAuxStruct26.Sub ρ}
    (h : ∀ i, (V i).aux_sym_139 (fun j => v j i) ≤ B) : M.rel (aux_decl_369 v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  unfold aux_decl_369
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.aux_sym_7315 bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (le_self_add.trans (M.aux_le_lem_420 _ _ B)).trans
      (add_le_add ((M.aux_le_lem_9646 _ (h i)).trans (M.aux_le_lem_1306 _ _ _)) ih)

theorem sum_le_of_matrix_lem_11 {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_369 v U) - aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_369 v V) ≤ ∑ i, (aux_sym_3844.aux_sym_6360 (U i) - aux_sym_3844.aux_sym_6360 (V i)) := by
  simp only [← aux_sym_3844.aux_eq_lem_7888 (h _), ← aux_sym_3844.aux_eq_lem_7888 (aux_le_lem_24 v h)]
  rw [← ENNReal.toReal_sum fun i _ => aux_sym_3844.aux_ne_lem_71 _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => aux_sym_3844.aux_ne_lem_71 _ _)
    (sum_le_of_matrix_lem_10 M.toAuxStruct318 v U (le_of_matrix_lem_119 v V))

section Closed
variable {T : aux_sym_223} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem aux_ne_lem_14 (ho : S ≤ T.o.pow ρ) (φ : ℝ) : T.rel S (T.aux_sym_9569 φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (aux_sym_223.aux_mem_lem_1060 φ (T.aux_sym_2712 ρ))).2 (T.aux_le_lem_5168 ho _)

theorem aux_le_lem_3613 (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') (φ : ℝ) : T.aux_sym_3447 S φ ≤ T.aux_sym_3447 S' φ :=
  ENNReal.toReal_mono (aux_ne_lem_14 ho φ) (T.aux_le_lem_5168 le _)

theorem aux_le_lem_9402 (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.aux_sym_332 (T.aux_decl_279 S) ≤ T.aux_sym_332 (T.aux_decl_279 S') := by
  refine le_of_tendsto_of_tendsto (aux_sym_223.tendsto_nhds_le_lem_5 hS (le.trans ho)).2.2 (aux_sym_223.tendsto_nhds_le_lem_5 hS' ho).2.2 ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ using div_le_div_of_nonneg_right (aux_le_lem_3613 ho le φ) hφ

theorem card_eq_lem_189 : T.aux_sym_332 (T.aux_decl_279 (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (aux_sym_223.aux_lem_10835 aux_sym_223.aux_mem_lem_2553 aux_sym_223.aux_lem_29874.1 le_rfl) (aux_sym_223.tendsto_nhds_le_lem_5 aux_sym_223.aux_mem_lem_2553 le_rfl).2.1,
    aux_sym_223.aux_lem_29874.2]

theorem aux_lem_25172 (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.aux_sym_3447 S φ / φ) (Set.Ioi 0) := fun φ hφ φ' hφ' h => by
  have zero : T.aux_sym_3447 S 0 = 0 := by
    rw [aux_sym_223.aux_sym_3447, aux_sym_223.aux_eq_lem_845 aux_sym_223.aux_mem_lem_2553, T.aux_sym_7315 ho, ENNReal.toReal_zero]
  simpa only [zero, sub_zero] using (aux_sym_223.convex_lem_18 hS ho).secant_mono Set.self_mem_Ici (le_of_lt hφ)
    (le_of_lt hφ') (ne_of_gt hφ) (ne_of_gt hφ') h

theorem sum_le_of_matrix_lem_7 (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.AuxNs94 (U i)) (hV : ∀ i, T.AuxNs94 (V i))
    (h : ∀ i, V i ≤ U i) :
    T.aux_sym_332 (T.aux_decl_279 (aux_decl_369 v U)) - T.aux_sym_332 (T.aux_decl_279 (aux_decl_369 v V)) ≤ ∑ i, (T.aux_sym_332 (U i) - T.aux_sym_332 (V i)) := by
  have o : ∀ {U : κ → T.Sub Unit}, (∀ i, T.AuxNs94 (U i)) → aux_decl_369 v U ≤ T.o.pow ρ :=
    fun hU => le_of_matrix_lem_72 v fun i => (hU i).2.1.trans (aux_eq_lem_16223 _).le
  have lim : ∀ {U : κ → T.Sub Unit}, (∀ i, T.AuxNs94 (U i)) →
      Tendsto (fun φ => T.aux_sym_3447 (aux_decl_369 v U) φ / φ) atTop (𝓝 (T.aux_sym_332 (T.aux_decl_279 (aux_decl_369 v U)))) :=
    fun hU => (aux_sym_223.tendsto_nhds_le_lem_5 (aux_sym_223.mem_of_matrix_lem_32 v fun i => (hU i).1) (o hU)).2.2
  refine le_of_tendsto ((lim hU).sub (lim hV)) ?_
  filter_upwards [eventually_gt_atTop 0] with φ hφ
  have nonneg : ∀ i, 0 ≤ φ * (T.aux_sym_332 (U i) - T.aux_sym_332 (V i)) := fun i => mul_nonneg hφ.le (sub_nonneg.2
    (ENNReal.toReal_mono (aux_ne_lem_14 (hU i).2.1 1) (T.aux_le_lem_5168 (h i) _)))
  have aux_sym_3054 : T.rel (aux_decl_369 v U) (T.aux_sym_3054 φ (aux_decl_369 v V)) ≤ ENNReal.ofReal (∑ i, φ * (T.aux_sym_332 (U i) - T.aux_sym_332 (V i))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => nonneg i]
    refine (sum_le_of_matrix_lem_10 T.toAuxStruct318 v U (V := fun i => T.aux_sym_3054 φ (V i)) fun i => ?_).trans
      (Finset.sum_le_sum fun i _ => ?_)
    · have hC : T.o ∈ T.C Unit := aux_eq_lem_16223 T.o ▸ aux_sym_223.aux_mem_lem_2553
      simp only [aux_sym_223.aux_sym_3054, aux_sym_223.aux_lem_31648 φ hC, aux_eq_lem_16223]
      exact (AuxStruct26.Sub.of_matrix_lem_4 _ _ _).trans_le (sup_le_sup (le_of_matrix_lem_119 v V i) (aux_le_lem_1026 _ _))
    · simpa only [inf_eq_right.2 (h i)] using (hU i).ennreal_le_lem_30 (hV i) hφ.le
  have aux_sym_9805 := T.aux_le_lem_7259 (aux_decl_369 v U) (T.aux_sym_3054 φ (aux_decl_369 v V)) (T.aux_sym_9569 φ (T.o.pow ρ))
  rw [aux_sym_223.aux_sym_3054, T.aux_eq_lem_15046] at aux_sym_9805
  have real := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, aux_ne_lem_14 (o hV) φ⟩)
    (aux_sym_9805.trans (add_le_add aux_sym_3054 le_rfl))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (aux_ne_lem_14 (o hV) φ),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => nonneg i), ← Finset.mul_sum] at real
  rw [← sub_div, div_le_iff₀' hφ, sub_le_iff_le_add]
  exact real
end Closed

end aux_sym_4249.AuxNs1079
