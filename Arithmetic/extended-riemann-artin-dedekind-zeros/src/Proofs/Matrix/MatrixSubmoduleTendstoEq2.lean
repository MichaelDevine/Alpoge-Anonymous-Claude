module

public import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero5
public import Proofs.Measure.MeasureTendstoEventuallyLe10

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs2399
universe u
open AuxStruct26 AuxStruct26.Sub

section AuxStruct328
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem card_eq_lem_56 :
    M.rel (⊤ : M.toAuxStruct26.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.toAuxStruct26.Sub Unit) ⊥ := by
  simpa using card_eq_lem_105 M.toAuxStruct318 ι (⊤ : M.toAuxStruct26.Sub Unit) ⊥

theorem aux_ne_lem_112 : M.rel (⊤ : M.toAuxStruct26.Sub ι) ⊥ ≠ ∞ :=
  card_eq_lem_56 (M := M) (ι := ι) ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem aux_ne_lem_71 (A B : M.toAuxStruct26.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top aux_ne_lem_112 (aux_lem_178 M.toAuxStruct318 le_top bot_le)

theorem i_sup_ne_lem_2 (A B : ℕ → M.toAuxStruct26.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top aux_ne_lem_112 (iSup_le fun _ => aux_lem_178 M.toAuxStruct318 le_top bot_le)

abbrev aux_sym_272 (A : M.toAuxStruct26.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem aux_eq_lem_7128 (A B : M.toAuxStruct26.Sub ι) : aux_sym_272 A = (M.rel A B).toReal + aux_sym_272 (A ⊓ B) := by
  unfold aux_sym_272
  rw [M.rel_add (B := A ⊓ B) bot_le inf_le_left, M.fld_2898,
    ENNReal.toReal_add (aux_ne_lem_71 _ _) (aux_ne_lem_71 _ _)]

theorem aux_eq_lem_2631 {A B : M.toAuxStruct26.Sub ι} (h : B ≤ A) : aux_sym_272 A = (M.rel A B).toReal + aux_sym_272 B := by
  rw [aux_eq_lem_7128 A B, inf_eq_right.2 h]

theorem aux_eq_lem_15985 (A B : M.toAuxStruct26.Sub ι) : aux_sym_272 (A ⊔ B) + aux_sym_272 (A ⊓ B) = aux_sym_272 A + aux_sym_272 B := by
  rw [aux_eq_lem_2631 (le_sup_right : B ≤ A ⊔ B), aux_eq_lem_15046 M.toAuxStruct318 A B, aux_eq_lem_7128 A B]
  ring

theorem aux_lem_1311 : StrictMono (aux_sym_272 : M.toAuxStruct26.Sub ι → ℝ) := fun A B hAB => by
  rw [aux_eq_lem_2631 hAB.le]
  linarith [ENNReal.toReal_pos (fun h => hAB.not_ge (M.strict h)) (aux_ne_lem_71 B A)]

theorem tendsto_nhds_le_lem_4 (A : ℕ → M.toAuxStruct26.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => aux_sym_272 (A n)) atTop (𝓝 (aux_sym_272 B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.up A h (i_sup_ne_lem_2 A fun _ => A 0)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  simp_rw [fun n => eq_sub_of_add_eq' (aux_eq_lem_2631 (M.strict (hB n))).symm]
  simpa using tendsto_const_nhds.sub ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT)

theorem tendsto_nhds_le_lem_7 (A : ℕ → M.toAuxStruct26.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => aux_sym_272 (A n)) atTop (𝓝 (aux_sym_272 B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.down A h (i_sup_ne_lem_2 (fun _ => A 0) A)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  simp_rw [fun n => aux_eq_lem_2631 (M.strict (hB n))]
  simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT).add tendsto_const_nhds

@[reducible] def auxDef_10384 : AuxStruct315 (M.toAuxStruct26.Sub ι) where
  val := aux_sym_272
  aux_sym_4634 := aux_eq_lem_15985
  strict := aux_lem_1311
  up A h _ := tendsto_nhds_le_lem_4 A h
  down A h _ := tendsto_nhds_le_lem_7 A h

theorem aux_lem_298 (s : Set (M.toAuxStruct26.Sub ι)) : ∃ B, IsLUB s B :=
  @AuxStruct315.aux_exists_lem_511 _ _ (auxDef_10384 (M := M) (ι := ι)) _ s

theorem aux_exists_lem_416 (s : Set (M.toAuxStruct26.Sub ι)) : ∃ B, IsGLB s B :=
  @AuxStruct315.aux_exists_lem_90 _ _ (auxDef_10384 (M := M) (ι := ι)) _ s

theorem aux_eq_lem_6746 {A K : M.toAuxStruct26.Sub ι} {A' : M.toAuxStruct26.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    aux_sym_272 A = aux_sym_272 A' + aux_sym_272 (A ⊓ K) := by
  simpa only [aux_sym_272, h] using aux_eq_lem_7128 A K
end AuxStruct328

theorem matrix_i_sup_lem {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (U : ι → M.Sub Unit) : ⨆ i, (Sub.aux_sym_139 (fun k => t k i) (U i)).1 =
      ((Sub.aux_decl_151 U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i x hx => ?_) fun y hy => ?_
  · obtain ⟨w, hw, rfl⟩ := Sub.aux_iff_lem_2056.1 hx
    refine Sub.aux_sym_206.2 ⟨fun p => if p.2 = i then w else 0, Sub.aux_sym_46.2 fun j => ?_, ?_⟩
    · by_cases hj : j = i <;> simp_all [← Pi.zero_def]
    · ext k
      simp [aux_sym_9294, Fintype.sum_prod_type]
  · obtain ⟨x, hx, rfl⟩ := Sub.aux_sym_206.1 hy
    convert Submodule.sum_mem _ (t := .univ) fun i _ =>
      Submodule.mem_iSup_of_mem i (Sub.aux_iff_lem_2056.2 ⟨x ((), i), Sub.aux_sym_46.1 hx i, rfl⟩) using 1
    ext k
    simp [aux_sym_9294, Fintype.sum_prod_type]

section h_step_9246
variable {L L' : Type*} [aux_sym_7861 L] [aux_sym_7861 L'] (f : BoundedLatticeHom L L')
  (aux_sym_6589 : ∀ a, val (f a) = val a)
include aux_sym_6589

theorem i_sup_eq_lem_25 {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  suffices ∀ {J : Type _} (a : J → L), f (⨆ j, a j) = ⨆ j, f (a j) by
    rw [← iSup_plift_down a, ← iSup_plift_down fun j => f (a j)]; 
    
    exact this _
  intro J a
  refine (AuxStruct315.aux_eq_lem_1841 (OrderHomClass.mono f).le_map_iSup ?_).symm
  rw [aux_sym_6589]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := aux_sym_7861.finset_i_sup_lt_lem a hε
  have := AuxStruct315.aux_sym_5520 ((map_finset_sup f s a).trans_le
    (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j))
  linarith [aux_sym_6589 (s.sup a)]

theorem i_inf_eq_lem_10 {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  suffices ∀ {J : Type _} (a : J → L), f (⨅ j, a j) = ⨅ j, f (a j) by
    rw [← iInf_plift_down a, ← iInf_plift_down fun j => f (a j)]; exact this _
  intro J a
  refine AuxStruct315.aux_eq_lem_1841 (OrderHomClass.mono f).map_iInf_le ?_
  rw [aux_sym_6589]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := aux_sym_7861.finset_i_inf_lt_lem a hε
  have := AuxStruct315.aux_sym_5520 ((Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j).trans_eq
    (map_finset_inf f s a).symm)
  linarith [aux_sym_6589 (s.inf a)]
end h_step_9246

end aux_sym_4249.AuxNs2399
