module

public import Proofs.Matrix.MatrixEnnrealNnreal6

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs1697
universe u
open AuxStruct26 AuxStruct26.Sub
variable {R : Type} [CommRing R]

theorem of_nnreal_lem_51 (M : AuxStruct318.{u} R) (c : ℝ≥0) : MatrixEnnrealNnrealStruct M.toAuxStruct26 fun A B => c * M.rel A B where
  aux_sym_7315 h := by rw [M.aux_sym_7315 h, mul_zero]
  fld_2898 A B := by rw [M.fld_2898]
  rel_add h h' := by rw [M.rel_add h h', mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem i_sup_ne_of_ennreal_nnreal_lem_3 {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞} (h : (⨆ n, c * f n) ≠ ∞) :
    (⨆ n, f n) ≠ ∞ := fun e => h (by rw [← ENNReal.mul_iSup, e, ENNReal.mul_top (by simpa using hc)])

private theorem tendsto_nhds_of_ennreal_lem_4 (c : ℝ≥0) {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => c * f n) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := c)))

theorem of_nnreal_lem_147 (M : aux_sym_3844.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    AuxStruct279 (AuxStruct318.aux_decl_157 M.toAuxStruct26 (fun A B => c * M.rel A B) h) where
  strict e := M.strict ((mul_eq_zero.1 e).resolve_left (by simpa using hc))
  complete :=
    { up A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.up A hA (i_sup_ne_of_ennreal_nnreal_lem_3 hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_nhds_of_ennreal_lem_4 c lim⟩
      down A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.down A hA (i_sup_ne_of_ennreal_nnreal_lem_3 hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_nhds_of_ennreal_lem_4 c lim⟩ }
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin

section AuxNs4330
variable {κ : Type} [Fintype κ]

theorem aux_lem_13928 (M : AuxStruct318.{u} R) (A B : M.toAuxStruct26.Sub κ) (hBA : B ≤ A) :
    MatrixEnnrealNnrealStruct (AuxStruct26.aux_sym_273 A B hBA) fun S T => M.rel (auxDef_1217 S) (auxDef_1217 T) where
  aux_sym_7315 h := M.aux_sym_7315 (aux_iff_lem_116.2 h)
  fld_2898 S T := by rw [aux_eq_lem_3938, M.fld_2898]
  rel_add h h' := M.rel_add (aux_iff_lem_116.2 h) (aux_iff_lem_116.2 h')
  rel_map t S T := by
    rw [aux_eq_lem_7530, matrix_lem_14, matrix_lem_146, sup_assoc, sup_eq_right.2 (aux_le_lem_266 T), M.rel_map]
    refine M.aux_eq_lem_146 ?_
    rw [inf_comm (Sub.aux_sym_254 _ _), ← inf_assoc, inf_eq_left.2 (aux_le_lem_1679 S)]

theorem aux_lem_29797 (M : AuxStruct328.{u} R) (A B : M.toAuxStruct26.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    AuxStruct279 (AuxStruct318.aux_decl_157 (AuxStruct26.aux_sym_273 A B hBA) (fun S T => M.rel (auxDef_1217 S) (auxDef_1217 T)) h') where
  strict e := aux_iff_lem_116.1 (M.strict e)
  complete :=
    { up S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.up (fun n => auxDef_1217 (S n)) (fun _ _ l => aux_iff_lem_116.2 (hS l)) hb
        have low : B.aux_sym_6674 _ ≤ X := (aux_le_lem_266 (S 0)).trans (M.strict (h₀ 0))
        have high : X ≤ A.aux_sym_6674 _ := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.aux_le_lem_9646 X (aux_le_lem_1679 (S n))
        refine ⟨auxDef_9107 hBA X, ?_⟩
        change (∀ n, M.rel _ (auxDef_1217 _) = 0) ∧ Tendsto (fun n => M.rel (auxDef_1217 _) _) _ _
        rw [aux_eq_lem_6594 low high]
        exact ⟨h₀, lim⟩
      down S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.down (fun n => auxDef_1217 (S n)) (fun _ _ l => aux_iff_lem_116.2 (hS l)) hb
        have high : X ≤ A.aux_sym_6674 _ := (M.strict (h₀ 0)).trans (aux_le_lem_1679 (S 0))
        have low : B.aux_sym_6674 _ ≤ X := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.aux_le_lem_5168 (aux_le_lem_266 (S n)) X
        refine ⟨auxDef_9107 hBA X, ?_⟩
        change (∀ n, M.rel (auxDef_1217 _) _ = 0) ∧ Tendsto (fun n => M.rel _ (auxDef_1217 _)) _ _
        rw [aux_eq_lem_6594 low high]
        exact ⟨h₀, lim⟩ }
  fin := by
    change M.rel (auxDef_1217 _) (auxDef_1217 _) ≠ ∞
    rw [aux_eq_lem_6665, aux_eq_lem_10900, M.card_eq_lem_75]
    simpa using h
end AuxNs4330

section Pi
variable {J : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
section Comp
variable {N : J → AuxStruct26.{u} R}
def auxDef_4699 (N : J → AuxStruct26.{u} R) (ι : Type) [Fintype ι] : (∀ j, (N j).Sub ι) ≃o (AuxStruct26.aux_decl_151 N).Sub ι where
  toFun := submoduleLinearMapComapDef_3
  invFun := auxDef_8670
  left_inv := aux_eq_lem_2973
  right_inv := aux_eq_lem_7597
  map_rel_iff' := aux_iff_lem_490
theorem aux_le_lem_9957 {A B : (AuxStruct26.aux_decl_151 N).Sub ι} (h : A ≤ B) (j : J) : auxDef_8670 A j ≤ auxDef_8670 B j :=
  (auxDef_4699 N ι).symm.monotone h j
theorem aux_eq_lem_2220 (A B : (AuxStruct26.aux_decl_151 N).Sub ι) (j : J) : auxDef_8670 (A ⊓ B) j = auxDef_8670 A j ⊓ auxDef_8670 B j :=
  congrFun ((auxDef_4699 N ι).symm.map_inf A B) j
theorem aux_eq_lem_15316 (A B : (AuxStruct26.aux_decl_151 N).Sub ι) (j : J) : auxDef_8670 (A ⊔ B) j = auxDef_8670 A j ⊔ auxDef_8670 B j :=
  congrFun ((auxDef_4699 N ι).symm.map_sup A B) j
theorem eq_of_matrix_lem_123 (t : Matrix κ ι R) (A : (AuxStruct26.aux_decl_151 N).Sub ι) (j : J) : auxDef_8670 (A.map t) j = (auxDef_8670 A j).map t := by
  conv_lhs => rw [← aux_eq_lem_7597 A, ← eq_of_matrix_lem_442, aux_eq_lem_2973]
theorem eq_of_matrix_lem_435 (t : Matrix κ ι R) (A : (AuxStruct26.aux_decl_151 N).Sub κ) (j : J) :
    auxDef_8670 (A.aux_sym_254 t) j = (auxDef_8670 A j).aux_sym_254 t := by
  conv_lhs => rw [← aux_eq_lem_7597 A, ← eq_of_matrix_lem_751, aux_eq_lem_2973]
end Comp

variable [Fintype J]
theorem aux_lem_13277 (M : J → aux_sym_3844.{u} R) : MatrixEnnrealNnrealStruct (AuxStruct26.aux_decl_151 fun j => (M j).toAuxStruct26)
    fun A B => ∑ j, (M j).rel (auxDef_8670 A j) (auxDef_8670 B j) where
  aux_sym_7315 h := Finset.sum_eq_zero fun j _ => (M j).aux_sym_7315 (aux_le_lem_9957 h j)
  fld_2898 A B := by simp only [aux_eq_lem_2220, AuxStruct318.fld_2898]
  rel_add h h' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (M j).rel_add (aux_le_lem_9957 h j) (aux_le_lem_9957 h' j)
  rel_map t A B := by simp only [aux_eq_lem_15316, eq_of_matrix_lem_123, eq_of_matrix_lem_435, AuxStruct318.rel_map]

private theorem i_sup_ne_of_ennreal_nnreal_lem_2 {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) : (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h (iSup_mono fun _ => Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))

private theorem tendsto_nhds_of_ennreal_lem_3 {f : ℕ → J → ℝ≥0∞} (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j, f n j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ fun j _ => h j

theorem sum_lem_75 (M : J → aux_sym_3844.{u} R) (h) : AuxStruct279 (AuxStruct318.aux_decl_157 (AuxStruct26.aux_decl_151 fun j => (M j).toAuxStruct26)
    (fun A B => ∑ j, (M j).rel (auxDef_8670 A j) (auxDef_8670 B j)) h) where
  strict {_ _ A B} e := (auxDef_4699 _ _).symm.le_iff_le.1 fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.1 e j (Finset.mem_univ j))
  complete :=
    { up A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.up (fun n => auxDef_8670 (A n) j)
          (fun _ _ l => aux_le_lem_9957 (hA l) j) (i_sup_ne_of_ennreal_nnreal_lem_2 hb j)
        refine ⟨submoduleLinearMapComapDef_3 B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [aux_eq_lem_2973, h₀]
        · exact tendsto_nhds_of_ennreal_lem_3 fun j => by simpa only [aux_eq_lem_2973] using lim j
      down A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.down (fun n => auxDef_8670 (A n) j)
          (fun _ _ l => aux_le_lem_9957 (hA l) j) (i_sup_ne_of_ennreal_nnreal_lem_2 hb j)
        refine ⟨submoduleLinearMapComapDef_3 B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [aux_eq_lem_2973, h₀]
        · exact tendsto_nhds_of_ennreal_lem_3 fun j => by simpa only [aux_eq_lem_2973] using lim j }
  fin := ENNReal.sum_ne_top.2 fun j _ => aux_sym_3844.aux_ne_lem_71 _ _

end Pi

end aux_sym_4249.AuxNs1697
