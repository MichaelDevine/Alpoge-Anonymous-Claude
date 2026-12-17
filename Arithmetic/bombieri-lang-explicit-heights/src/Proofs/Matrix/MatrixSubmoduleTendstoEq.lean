module

public import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero2
public import Proofs.Measure.MeasureTendstoEventually7

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs2399
universe u
open AuxStruct26 AuxStruct26.Sub

section AuxStruct328
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem card_eq_lem_56 : M.rel (⊤ : M.toAuxStruct26.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.toAuxStruct26.Sub Unit) ⊥ := by
  rw [← card_eq_lem_105, aux_eq_lem_10144, aux_eq_lem_4696]

theorem aux_ne_lem_112 : M.rel (⊤ : M.toAuxStruct26.Sub ι) ⊥ ≠ ∞ := by
  rw [card_eq_lem_56]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem aux_ne_lem_71 (A B : M.toAuxStruct26.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top aux_ne_lem_112 (aux_lem_178 _ le_top bot_le)

theorem i_sup_ne_lem_2 (A B : ℕ → M.toAuxStruct26.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top aux_ne_lem_112 (iSup_le fun _ => aux_lem_178 _ le_top bot_le)

abbrev aux_sym_272 (A : M.toAuxStruct26.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem aux_eq_lem_7128 (A B : M.toAuxStruct26.Sub ι) : aux_sym_272 A = (M.rel A B).toReal + aux_sym_272 (A ⊓ B) := by
  rw [aux_sym_272, M.rel_add bot_le (inf_le_left : A ⊓ B ≤ A), M.fld_2898,
    ENNReal.toReal_add (aux_ne_lem_71 _ _) (aux_ne_lem_71 _ _)]

theorem aux_eq_lem_2631 {A B : M.toAuxStruct26.Sub ι} (h : B ≤ A) : aux_sym_272 A = (M.rel A B).toReal + aux_sym_272 B := by
  rw [aux_eq_lem_7128 A B, inf_eq_right.2 h]

theorem aux_eq_lem_15985 (A B : M.toAuxStruct26.Sub ι) : aux_sym_272 (A ⊔ B) + aux_sym_272 (A ⊓ B) = aux_sym_272 A + aux_sym_272 B := by
  rw [aux_eq_lem_2631 (le_sup_right : B ≤ A ⊔ B), aux_eq_lem_15046, aux_eq_lem_7128 A B, add_right_comm]

theorem aux_lem_1311 : StrictMono (aux_sym_272 : M.toAuxStruct26.Sub ι → ℝ) := fun A B h => by
  rw [aux_eq_lem_2631 h.le, lt_add_iff_pos_left]
  exact ENNReal.toReal_pos (fun h₀ => h.not_ge (M.strict h₀)) (aux_ne_lem_71 _ _)

theorem tendsto_nhds_le_lem_4 (A : ℕ → M.toAuxStruct26.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => aux_sym_272 (A n)) atTop (𝓝 (aux_sym_272 B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.up A h (i_sup_ne_lem_2 _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (aux_sym_272 B)
  rw [ENNReal.toReal_zero, sub_zero] at this
  exact this.congr fun n => sub_eq_of_eq_add' (aux_eq_lem_2631 (M.strict (hB n)))

theorem tendsto_nhds_le_lem_7 (A : ℕ → M.toAuxStruct26.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => aux_sym_272 (A n)) atTop (𝓝 (aux_sym_272 B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.down A h (i_sup_ne_lem_2 _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).add_const (aux_sym_272 B)
  rw [ENNReal.toReal_zero, zero_add] at this
  exact this.congr fun n => (aux_eq_lem_2631 (M.strict (hB n))).symm

@[reducible] def auxDef_10384 : AuxStruct315 (M.toAuxStruct26.Sub ι) where
  val := aux_sym_272
  aux_sym_4634 := aux_eq_lem_15985
  strict := aux_lem_1311
  up A h _ := tendsto_nhds_le_lem_4 A h
  down A h _ := tendsto_nhds_le_lem_7 A h

theorem aux_lem_298 (s : Set (M.toAuxStruct26.Sub ι)) : ∃ B, IsLUB s B :=
  letI := auxDef_10384 (M := M) (ι := ι)
  AuxStruct315.aux_exists_lem_511 s

theorem aux_exists_lem_416 (s : Set (M.toAuxStruct26.Sub ι)) : ∃ B, IsGLB s B :=
  letI := auxDef_10384 (M := M) (ι := ι)
  AuxStruct315.aux_exists_lem_90 s

theorem aux_eq_lem_6746 {A K : M.toAuxStruct26.Sub ι} {A' : M.toAuxStruct26.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    aux_sym_272 A = aux_sym_272 A' + aux_sym_272 (A ⊓ K) := by rw [aux_eq_lem_7128 A K, ← h]
end AuxStruct328

theorem matrix_i_sup_lem {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R)
    (U : ι → M.Sub Unit) : ⨆ i, (Sub.aux_sym_139 (fun k => t k i) (U i)).1 =
      ((Sub.aux_decl_151 U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i y hy => ?_) ?_
  · obtain ⟨w, hw, rfl⟩ := aux_iff_lem_2056.1 hy
    refine ⟨fun p => if p.2 = i then w else 0, aux_sym_46.2 fun j => ?_, funext fun k => ?_⟩
    · by_cases h : j = i
      · simpa [h] using hw
      · simp only [h, ite_false]
        exact (U j).1.zero_mem
    · simp [aux_sym_9294, Fintype.sum_prod_type]
  · rintro _ ⟨x, hx, rfl⟩
    have sum : aux_sym_47 M.W (Matrix.of fun k (p : Unit × ι) => t k p.2) x = ∑ i, fun k => t k i • x ((), i) :=
      funext fun k => by simp [aux_sym_9294, Fintype.sum_prod_type]
    rw [sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (aux_iff_lem_2056.2 ⟨_, aux_sym_46.1 hx i, rfl⟩)

section h_step_9246
variable {L L' : Type*} [aux_sym_7861 L] [aux_sym_7861 L'] (f : BoundedLatticeHom L L') (aux_sym_6589 : ∀ a, val (f a) = val a)
include aux_sym_6589

theorem i_sup_eq_lem_25 {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  refine (AuxStruct315.aux_eq_lem_1841 (iSup_le fun j => OrderHomClass.mono f (le_iSup a j)) ?_).symm
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := aux_sym_7861.finset_i_sup_lt_lem (fun j : PLift J => a j.down) hε
  rw [iSup_plift_down, ← aux_sym_6589 (s.sup _), map_finset_sup] at hs
  rw [aux_sym_6589]
  exact hs.le.trans (add_le_add (AuxStruct315.aux_sym_5520 (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j.down)) le_rfl)

theorem i_inf_eq_lem_10 {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  refine AuxStruct315.aux_eq_lem_1841 (le_iInf fun j => OrderHomClass.mono f (iInf_le a j)) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := aux_sym_7861.finset_i_inf_lt_lem (fun j : PLift J => a j.down) hε
  rw [iInf_plift_down, ← aux_sym_6589 (s.inf _), map_finset_inf] at hs
  rw [aux_sym_6589]
  exact (AuxStruct315.aux_sym_5520 (Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j.down)).trans hs.le
end h_step_9246

end aux_sym_4249.AuxNs2399
