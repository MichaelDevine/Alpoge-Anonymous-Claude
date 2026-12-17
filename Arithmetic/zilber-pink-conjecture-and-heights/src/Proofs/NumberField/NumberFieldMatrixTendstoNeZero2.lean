module
public import Proofs.NumberField.NumberFieldMatrixSubmodule9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

namespace AuxNs3450

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

variable (A : aux_sym_279)

def rel {κ : Type} [Fintype κ] (S T : (auxDef_2523 b A).Sub κ) : ℝ≥0∞ :=
  A.M.rel (auxDef_18 b A S) (auxDef_18 b A T) / (Fintype.card D : ℝ≥0∞)

include b in
theorem ennreal_nnreal_ne_zero_lem : (Fintype.card D : ℝ≥0∞) ≠ 0 := by
  haveI := b.index_nonempty
  exact_mod_cast Fintype.card_ne_zero

theorem aux_lem_18045 : MatrixEnnrealNnrealStruct (auxDef_2523 b A) (rel b A) where
  aux_sym_7315 h := by
    rw [rel, A.M.aux_sym_7315 (aux_iff_lem_115.2 h), ENNReal.zero_div]
  fld_2898 S T := by
    rw [rel, rel, aux_eq_lem_2692, A.M.fld_2898]
  rel_add hCB hBA := by
    rw [rel, rel, rel, A.M.rel_add (aux_iff_lem_115.2 hCB) (aux_iff_lem_115.2 hBA), ENNReal.add_div]
  rel_map t S T := by
    rw [rel, rel, aux_eq_lem_4478, eq_of_matrix_lem_148, eq_of_matrix_lem_808, A.M.rel_map]

def auxDef_12319 : AuxStruct318.{0} L := AuxStruct318.aux_decl_157 (auxDef_2523 b A) (rel b A) (aux_lem_18045 b A)

variable {b A}

theorem aux_lem_5369 {κ : Type} [Fintype κ] {S T : (auxDef_2523 b A).Sub κ} :
    rel b A S T = 0 ↔ A.M.rel (auxDef_18 b A S) (auxDef_18 b A T) = 0 := by
  rw [rel, ENNReal.div_eq_zero_iff]
  simp [ENNReal.natCast_ne_top]

theorem i_sup_ne_lem {κ : Type} [Fintype κ] (f g : ℕ → (auxDef_2523 b A).Sub κ)
    (h : (⨆ n, rel b A (f n) (g n)) ≠ ∞) : (⨆ n, A.M.rel (auxDef_18 b A (f n)) (auxDef_18 b A (g n))) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card D)) h) ?_
  refine iSup_le fun n => ?_
  calc A.M.rel (auxDef_18 b A (f n)) (auxDef_18 b A (g n))
      = (Fintype.card D : ℝ≥0∞) * rel b A (f n) (g n) := by
        rw [rel, ENNReal.mul_div_cancel (ennreal_nnreal_ne_zero_lem b) (ENNReal.natCast_ne_top _)]
    _ ≤ (Fintype.card D : ℝ≥0∞) * ⨆ n, rel b A (f n) (g n) := by
        gcongr
        exact le_iSup (fun n => rel b A (f n) (g n)) n

theorem of_tendsto_nhds_lem_12 {κ : Type} [Fintype κ] [DecidableEq κ] (B : A.M.Sub (κ × D))
    (X : ℕ → (auxDef_2523 b A).Sub κ) (u : ℕ → ℝ≥0∞) (hu : Tendsto u atTop (𝓝 0))
    (hle : ∀ n, A.M.rel B (auxDef_18 b A (X n)) + A.M.rel (auxDef_18 b A (X n)) B ≤ u n) : AuxNs99 b A B := by
  intro a
  have hX : ∀ n, (auxDef_18 b A (X n)).map (aux_decl_305 b (a • (1 : Matrix κ κ L))) ≤ auxDef_18 b A (X n) := fun n => by
    rw [← eq_of_matrix_lem_148]; exact aux_iff_lem_115.2 (matrix_le_lem_53 a (X n))
  have hb : ∀ n, A.M.rel (B.map (aux_decl_305 b (a • (1 : Matrix κ κ L)))) B ≤ u n := fun n => by
    set t := aux_decl_305 b (a • (1 : Matrix κ κ L))
    calc A.M.rel (B.map t) B
        ≤ A.M.rel (B.map t) ((auxDef_18 b A (X n)).map t) + A.M.rel ((auxDef_18 b A (X n)).map t) B :=
          AuxStruct318.aux_le_lem_7259 _ _ _ _
      _ ≤ A.M.rel B (auxDef_18 b A (X n)) + (A.M.rel ((auxDef_18 b A (X n)).map t) (auxDef_18 b A (X n)) +
            A.M.rel (auxDef_18 b A (X n)) B) := by
          gcongr
          · exact AuxStruct318.aux_le_lem_1306 _ _ _ _
          · exact AuxStruct318.aux_le_lem_7259 _ _ _ _
      _ = A.M.rel B (auxDef_18 b A (X n)) + A.M.rel (auxDef_18 b A (X n)) B := by
          rw [A.M.aux_sym_7315 (hX n), zero_add]
      _ ≤ u n := hle n
  exact A.M.strict (le_antisymm (ge_of_tendsto' hu hb) (by simp))

include b in
theorem tendsto_nhds_of_filter_lem_7 {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => u n / (Fintype.card D : ℝ≥0∞)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.div_const hu (Or.inr (ennreal_nnreal_ne_zero_lem b))
  rwa [ENNReal.zero_div] at h

theorem aux_lem_10172 : (auxDef_12319 b A).AuxNs416 where
  up := by
    intro κ _ X hX aux_sym_7917
    classical
    obtain ⟨B, hB0, hBt⟩ := A.M.complete.up (fun n => auxDef_18 b A (X n))
      (fun m n h => aux_iff_lem_115.2 (hX h)) (i_sup_ne_lem X (fun _ => X 0) aux_sym_7917)
    have hs : AuxNs99 b A B := of_tendsto_nhds_lem_12 B X _ hBt fun n => le_of_eq (by rw [hB0 n, add_zero])
    refine ⟨submoduleDef_117 B hs, fun n => ?_, ?_⟩
    · show rel b A (X n) (submoduleDef_117 B hs) = 0
      refine aux_lem_5369.2 ?_
      rw [aux_eq_lem_16073]; exact hB0 n
    · show Tendsto (fun n => rel b A (submoduleDef_117 B hs) (X n)) atTop (𝓝 0)
      simp only [rel, aux_eq_lem_16073]
      exact tendsto_nhds_of_filter_lem_7 (b := b) hBt
  down := by
    intro κ _ X hX aux_sym_7917
    classical
    obtain ⟨B, hB0, hBt⟩ := A.M.complete.down (fun n => auxDef_18 b A (X n))
      (fun m n h => aux_iff_lem_115.2 (hX h)) (i_sup_ne_lem (fun _ => X 0) X aux_sym_7917)
    have hs : AuxNs99 b A B := of_tendsto_nhds_lem_12 B X _ hBt fun n => le_of_eq (by rw [hB0 n, zero_add])
    refine ⟨submoduleDef_117 B hs, fun n => ?_, ?_⟩
    · show rel b A (submoduleDef_117 B hs) (X n) = 0
      refine aux_lem_5369.2 ?_
      rw [aux_eq_lem_16073]; exact hB0 n
    · show Tendsto (fun n => rel b A (X n) (submoduleDef_117 B hs)) atTop (𝓝 0)
      simp only [rel, aux_eq_lem_16073]
      exact tendsto_nhds_of_filter_lem_7 (b := b) hBt

theorem aux_lem_23268 : AuxStruct279 (auxDef_12319 b A) where
  strict h := aux_iff_lem_115.1 (A.M.strict (aux_lem_5369.1 h))
  complete := aux_lem_10172
  fin := (ENNReal.div_lt_top (aux_sym_3844.aux_ne_lem_71 _ _) (ennreal_nnreal_ne_zero_lem b)).ne

variable (b A) in
def auxDef_3507 : aux_sym_3844.{0} L := aux_sym_3844.aux_decl_157 (auxDef_12319 b A) aux_lem_23268

def auxDef_4603 (κ : Type) [Fintype κ] : BoundedLatticeHom ((auxDef_3507 b A).Sub κ) (A.M.Sub (κ × D)) where
  toFun := auxDef_18 b A
  map_sup' := aux_eq_lem_4478
  map_inf' := aux_eq_lem_2692
  map_top' := aux_eq_lem_4443
  map_bot' := aux_eq_lem_15410

include b in
theorem card_ne_zero_lem_6 : (Fintype.card D : ℝ) ≠ 0 := by
  haveI := b.index_nonempty
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem card_eq_lem_21 {κ : Type} [Fintype κ] (S : (auxDef_3507 b A).Sub κ) :
    aux_sym_3844.aux_sym_6360 (auxDef_18 b A S) = Fintype.card D * aux_sym_3844.aux_sym_6360 S := by
  show (A.M.rel (auxDef_18 b A S) ⊥).toReal = Fintype.card D *
    (A.M.rel (auxDef_18 b A S) (auxDef_18 b A ⊥) / (Fintype.card D : ℝ≥0∞)).toReal
  rw [aux_eq_lem_15410, ENNReal.toReal_div, ENNReal.toReal_natCast,
    mul_div_assoc', mul_div_cancel_left₀ _ (card_ne_zero_lem_6 (b := b))]

theorem aux_eq_lem_2475 : (auxDef_3507 b A).aux_sym_127 = 1 := by
  have h := card_eq_lem_21 (⊤ : (auxDef_3507 b A).Sub Unit)
  have ht : auxDef_18 b A (⊤ : (auxDef_3507 b A).Sub Unit) = ⊤ := aux_eq_lem_4443
  rw [ht, aux_sym_3844.aux_eq_lem_930, A.mass, Fintype.card_prod, Fintype.card_unit, one_mul] at h
  exact (mul_left_cancel₀ (card_ne_zero_lem_6 (b := b)) h).symm

end AuxNs3450

end aux_sym_9833.Field
