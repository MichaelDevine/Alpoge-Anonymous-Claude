module

public import Proofs.Matrix.MatrixEnnrealNnreal17

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs1697
universe u
open AuxStruct26 AuxStruct26.Sub
variable {R : Type} [CommRing R]

theorem of_nnreal_lem_51 (M : AuxStruct318.{u} R) (c : ℝ≥0) :
    MatrixEnnrealNnrealStruct M.toAuxStruct26 fun A B => c * M.rel A B where
  aux_sym_7315 h := by rw [M.aux_sym_7315 h, mul_zero]
  fld_2898 A B := by rw [M.fld_2898]
  rel_add h₁ h₂ := by rw [M.rel_add h₁ h₂, mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem i_sup_ne_of_ennreal_nnreal_lem_3 {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞}
    (h : (⨆ n, c * f n) ≠ ∞) : (⨆ n, f n) ≠ ∞ :=
  fun h' => h (by rw [← ENNReal.mul_iSup, h', ENNReal.mul_top (by simpa)])

theorem of_nnreal_lem_147 (M : aux_sym_3844.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    AuxStruct279 (AuxStruct318.aux_decl_157 M.toAuxStruct26 (fun A B => c * M.rel A B) h) where
  strict hAB := M.strict ((mul_eq_zero.mp hAB).resolve_left (by simpa))
  complete := by
    refine ⟨fun A hA hs => ?_, fun A hA hs => ?_⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.up A hA (i_sup_ne_of_ennreal_nnreal_lem_3 hc hs)
      exact ⟨B, fun n => by simp [h₁ n], by simpa using ENNReal.Tendsto.const_mul h₂ (by simp)⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.down A hA (i_sup_ne_of_ennreal_nnreal_lem_3 hc hs)
      exact ⟨B, fun n => by simp [h₁ n], by simpa using ENNReal.Tendsto.const_mul h₂ (by simp)⟩
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin

section AuxNs4330
variable {κ : Type} [Fintype κ]

theorem aux_lem_13928 (M : AuxStruct318.{u} R) (A B : M.toAuxStruct26.Sub κ) (hBA : B ≤ A) :
    MatrixEnnrealNnrealStruct (AuxStruct26.aux_sym_273 A B hBA) fun S T => M.rel (auxDef_1217 S) (auxDef_1217 T) where
  aux_sym_7315 h := M.aux_sym_7315 (aux_iff_lem_116.mpr h)
  fld_2898 S T := by rw [aux_eq_lem_3938, M.fld_2898]
  rel_add h₁ h₂ := M.rel_add (aux_iff_lem_116.mpr h₁) (aux_iff_lem_116.mpr h₂)
  rel_map t S T := by
    rw [aux_eq_lem_7530, matrix_lem_14, sup_assoc, sup_eq_right.mpr (aux_le_lem_266 T), M.rel_map,
      matrix_lem_146, ← M.fld_2898 _ (_ ⊓ A.aux_sym_6674 _), ← inf_assoc, inf_right_comm,
      inf_eq_left.mpr (aux_le_lem_1679 S), M.fld_2898]

theorem aux_lem_29797 (M : AuxStruct328.{u} R) (A B : M.toAuxStruct26.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    AuxStruct279 (AuxStruct318.aux_decl_157 (AuxStruct26.aux_sym_273 A B hBA) (fun S T => M.rel (auxDef_1217 S) (auxDef_1217 T)) h') where
  strict hST := aux_iff_lem_116.mp (M.strict hST)
  complete := by
    refine ⟨fun {ι} _ S hS hs => ?_, fun {ι} _ S hS hs => ?_⟩
    · obtain ⟨X, h₁, h₂⟩ :=
        M.complete.up (fun n => auxDef_1217 (S n)) (fun m n hmn => aux_iff_lem_116.mpr (hS hmn)) hs
      have hle n : auxDef_1217 (S n) ≤ X ⊓ A.aux_sym_6674 ι ⊔ B.aux_sym_6674 ι :=
        le_sup_of_le_left (le_inf (M.strict (h₁ n)) (aux_le_lem_1679 _))
      have hX : X ⊓ A.aux_sym_6674 ι ⊔ B.aux_sym_6674 ι ≤ X :=
        sup_le inf_le_left ((aux_le_lem_266 (S 0)).trans (M.strict (h₁ 0)))
      refine ⟨auxDef_9107 hBA X, fun n => ?_, ?_⟩ <;> simp only [aux_eq_lem_13440]
      · exact M.aux_sym_7315 (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le)
          fun n => le_add_self.trans_eq (M.rel_add (hle n) hX).symm
    · obtain ⟨X, h₁, h₂⟩ :=
        M.complete.down (fun n => auxDef_1217 (S n)) (fun m n hmn => aux_iff_lem_116.mpr (hS hmn)) hs
      have hle n : X ⊓ A.aux_sym_6674 ι ⊔ B.aux_sym_6674 ι ≤ auxDef_1217 (S n) :=
        sup_le (inf_le_left.trans (M.strict (h₁ n))) (aux_le_lem_266 _)
      have hX : X ≤ X ⊓ A.aux_sym_6674 ι ⊔ B.aux_sym_6674 ι :=
        le_sup_of_le_left (le_inf le_rfl ((M.strict (h₁ 0)).trans (aux_le_lem_1679 _)))
      refine ⟨auxDef_9107 hBA X, fun n => ?_, ?_⟩ <;> simp only [aux_eq_lem_13440]
      · exact M.aux_sym_7315 (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le)
          fun n => le_self_add.trans_eq (M.rel_add hX (hle n)).symm
  fin := by
    have e (C : M.toAuxStruct26.Sub κ) : aux_sym_9758 (Equiv.punitProd κ).symm C = C.aux_sym_6674 Unit := by
      ext x
      rw [aux_iff_lem_1078, Sub.aux_iff_lem_1206]
      exact ⟨fun hx _ => hx, fun hx => hx ()⟩
    simpa only [aux_eq_lem_6665, aux_eq_lem_10900, ← e, aux_eq_lem_3599]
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

theorem aux_eq_lem_2220 (A B : (AuxStruct26.aux_decl_151 N).Sub ι) (j : J) :
    auxDef_8670 (A ⊓ B) j = auxDef_8670 A j ⊓ auxDef_8670 B j :=
  congrFun ((auxDef_4699 N ι).symm.map_inf A B) j

theorem aux_eq_lem_15316 (A B : (AuxStruct26.aux_decl_151 N).Sub ι) (j : J) :
    auxDef_8670 (A ⊔ B) j = auxDef_8670 A j ⊔ auxDef_8670 B j :=
  congrFun ((auxDef_4699 N ι).symm.map_sup A B) j

theorem eq_of_matrix_lem_123 (t : Matrix κ ι R) (A : (AuxStruct26.aux_decl_151 N).Sub ι) (j : J) :
    auxDef_8670 (A.map t) j = (auxDef_8670 A j).map t := by
  rw [← aux_eq_lem_7597 A, ← eq_of_matrix_lem_442, aux_eq_lem_2973, aux_eq_lem_2973]

theorem eq_of_matrix_lem_435 (t : Matrix κ ι R) (A : (AuxStruct26.aux_decl_151 N).Sub κ) (j : J) :
    auxDef_8670 (A.aux_sym_254 t) j = (auxDef_8670 A j).aux_sym_254 t := by
  rw [← aux_eq_lem_7597 A, ← eq_of_matrix_lem_751, aux_eq_lem_2973, aux_eq_lem_2973]
end Comp

variable [Fintype J]
theorem aux_lem_13277 (M : J → aux_sym_3844.{u} R) : MatrixEnnrealNnrealStruct (AuxStruct26.aux_decl_151 fun j => (M j).toAuxStruct26)
    fun A B => ∑ j, (M j).rel (auxDef_8670 A j) (auxDef_8670 B j) where
  aux_sym_7315 h := Finset.sum_eq_zero fun j _ => (M j).aux_sym_7315 (aux_le_lem_9957 h j)
  fld_2898 A B := Finset.sum_congr rfl fun j _ => by rw [aux_eq_lem_2220, (M j).fld_2898]
  rel_add h₁ h₂ := (Finset.sum_congr rfl fun j _ =>
    (M j).rel_add (aux_le_lem_9957 h₁ j) (aux_le_lem_9957 h₂ j)).trans Finset.sum_add_distrib
  rel_map t A B := Finset.sum_congr rfl fun j _ => by
    rw [aux_eq_lem_15316, eq_of_matrix_lem_123, eq_of_matrix_lem_435, (M j).rel_map]

private theorem i_sup_ne_of_ennreal_nnreal_lem_2 {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) :
    (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h <| iSup_mono fun _ =>
    Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)

theorem sum_lem_75 (M : J → aux_sym_3844.{u} R) (h) : AuxStruct279 (AuxStruct318.aux_decl_157 (AuxStruct26.aux_decl_151 fun j => (M j).toAuxStruct26)
    (fun A B => ∑ j, (M j).rel (auxDef_8670 A j) (auxDef_8670 B j)) h) where
  strict hAB := (auxDef_4699 _ _).symm.le_iff_le.mp fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.mp hAB j (Finset.mem_univ j))
  complete := by
    refine ⟨fun A hA hs => ?_, fun A hA hs => ?_⟩
    · choose X h₁ h₂ using fun j => (M j).complete.up (fun n => auxDef_8670 (A n) j)
        (fun m n hmn => aux_le_lem_9957 (hA hmn) j) (i_sup_ne_of_ennreal_nnreal_lem_2 hs j)
      refine ⟨submoduleLinearMapComapDef_3 X, fun n => ?_, ?_⟩ <;> simp only [aux_eq_lem_2973]
      exacts [Finset.sum_eq_zero fun j _ => h₁ j n,
        by simpa using tendsto_finsetSum _ fun j _ => h₂ j]
    · choose X h₁ h₂ using fun j => (M j).complete.down (fun n => auxDef_8670 (A n) j)
        (fun m n hmn => aux_le_lem_9957 (hA hmn) j) (i_sup_ne_of_ennreal_nnreal_lem_2 hs j)
      refine ⟨submoduleLinearMapComapDef_3 X, fun n => ?_, ?_⟩ <;> simp only [aux_eq_lem_2973]
      exacts [Finset.sum_eq_zero fun j _ => h₁ j n,
        by simpa using tendsto_finsetSum _ fun j _ => h₂ j]
  fin := by
    simp only [← aux_eq_lem_5286, ← aux_eq_lem_5646, aux_eq_lem_2973]
    exact ENNReal.sum_ne_top.mpr fun j _ => (M j).fin

end Pi

end aux_sym_4249.AuxNs1697
