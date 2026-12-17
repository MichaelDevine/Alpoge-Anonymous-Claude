module
public import Proofs.Measure.MeasureIntegrablePoly4

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2227
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (G : AuxStruct56 M) {f g : M.toAuxStruct26.subalgebraDef_25}

theorem aux_eq_lem_14838 (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.aux_eq_lem_1455 fun a => G.aux_eq_lem_1357 fun b => h a b

theorem aux_eq_zero_lem_811 (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := by
  refine eq_zero_of_tendsto_eventually_lem_2 G.tendsto_nhds_mem_lem_8 (.of_forall fun s => ?_)
  rw [show f * g = f * (1 - ∑ i ∈ s, G.π i) * g by simp [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, h]]
  exact (aux_sym_3844.aux_le_lem_6613 _ _).1.trans (aux_sym_3844.aux_le_lem_6613 _ _).2

theorem aux_sym_684 (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) : f * g = ∑ c ∈ s, f * G.π c * g := by
  rw [← sub_eq_zero, show f * g - ∑ c ∈ s, f * G.π c * g = f * (1 - ∑ c ∈ s, G.π c) * g by
    simp [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]]
  refine aux_eq_zero_lem_811 G fun d => ?_
  by_cases hd : d ∈ s
  · simp [mul_assoc f, sub_mul, G.sum_eq_of_finset_lem_41 hd]
  · simpa [sub_mul, Finset.sum_mul, Finset.sum_eq_zero fun c hc => G.aux_sym_8686 c d fun e => hd (e ▸ hc), mul_assoc]
      using h d hd

theorem aux_eq_lem_2770 (c : ℤ) (h : ∀ d ≠ c, f * G.π d * g = 0) : f * g = f * G.π c * g :=
  (aux_sym_684 G {c} fun d hd => h d (Finset.notMem_singleton.1 hd)).trans (Finset.sum_singleton _ _)

theorem aux_eq_zero_lem_1574 {s : Set ℤ} (h : aux_decl_375 f ≤ aux_decl_375 (G.aux_sym_297 s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (aux_iff_lem_514 (G.aux_sym_617 s)).1 h, ← mul_assoc, AuxStruct56.aux_sym_297, AuxStruct56.aux_eq_lem_7838]
  simp [ha]

theorem aux_eq_zero_lem_1473 {c a : ℤ} (h : aux_decl_375 f ≤ G.aux_sym_117 c) (ha : c ≤ a) : G.π a * f = 0 :=
  aux_eq_zero_lem_1574 G (h.trans (G.aux_eq_lem_67 c).le) (by simpa using ha)

theorem aux_eq_zero_lem_122 {c a : ℤ} (h : aux_decl_375 f ≤ G.aux_decl_218 c) (ha : a < c) : G.π a * f = 0 :=
  aux_eq_zero_lem_1574 G (h.trans (G.aux_eq_lem_6705 c).le) (by simpa using ha)

theorem aux_eq_lem_2047 (φ ψ : ℤ → K) (f : M.toAuxStruct26.subalgebraDef_25) (a b : ℤ) :
    G.π a * (G.aux_sym_262 φ * f * G.aux_sym_262 ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  simp only [← mul_assoc, G.aux_eq_lem_7838, smul_mul_assoc]
  rw [mul_assoc _ (G.aux_sym_262 ψ), G.aux_eq_lem_16435, mul_smul_comm, smul_smul]

theorem aux_lem_20672 (φ : ℤ → K) (j : ℤ) : Stab (G.aux_sym_262 φ) (G.aux_decl_218 j) := by
  refine G.aux_lem_17870 (fun i => ?_) φ
  show (G.aux_decl_218 j).linearMapDef_4 (G.π i) ≤ G.aux_decl_218 j
  rw [G.i_sup_eq_lem_32]
  refine iSup₂_le fun l hl => ?_
  rw [G.aux_eq_lem_7251]
  split_ifs
  exacts [G.aux_le_lem_8385 (by omega), (aux_iff_lem_715.2 rfl).trans_le bot_le]

theorem aux_eq_lem_5480 (i : ℤ) : G.aux_decl_442.aux_sym_117 i = G.aux_decl_218 (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.aux_le_lem_8385 (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [AuxStruct56.aux_decl_442]))
theorem aux_eq_lem_11107 (i : ℤ) : G.aux_decl_442.π (-i - 1) = G.π i :=
  show G.π (-(-i - 1) - 1) = G.π i from congrArg G.π (by omega)
theorem aux_eq_lem_8481 (φ : ℤ → K) : G.aux_decl_442.aux_sym_262 φ = G.aux_sym_262 fun i => φ (-i - 1) := G.aux_decl_442.aux_eq_lem_1357 fun i => by
  simp [AuxStruct56.aux_eq_lem_16435, AuxStruct56.aux_decl_442]

theorem aux_eq_lem_12317 (i : ℤ) : aux_sym_3844.aux_sym_6360 (G.aux_decl_218 i) - aux_sym_3844.aux_sym_6360 (G.aux_decl_218 (i + 1)) = aux_sym_3844.aux_sym_6360 (aux_decl_375 (G.π i)) := by
  rw [G.aux_eq_lem_6705, G.aux_eq_lem_6705, aux_lem_28019, aux_lem_28019, aux_lem_28019, eq_add_of_sub_eq (G.aux_eq_lem_9134 i),
    aux_sym_3844.aux_eq_lem_11396 (G.idem i) (G.aux_sym_617 (Set.Ici (i + 1))) (by simp [AuxStruct56.aux_sym_297, AuxStruct56.aux_eq_lem_7838])
      (by simp [AuxStruct56.aux_eq_lem_15655])]
  ring

theorem aux_lem_25785 {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.aux_sym_117 i)) :
    ∃ G' : AuxStruct56 M, (∀ i, G'.aux_decl_218 i = P i) ∧ ∀ i, G'.aux_sym_117 i = G.aux_sym_117 i := by
  have h_step_12435 : ∀ i, aux_sym_3844.aux_sym_6360 (P i) = aux_sym_3844.aux_sym_6360 (G.aux_decl_218 i) := fun i => by
    linarith [aux_sym_3844.aux_eq_lem_8074 (c i), aux_sym_3844.aux_eq_lem_8074 (G.aux_lem_330 i)]
  have small : ∀ H : AuxStruct56 M, Tendsto (fun i => aux_sym_3844.aux_sym_6360 (H.aux_decl_218 i)) atTop (𝓝 0) := fun H => by
    simpa only [H.i_inf_eq_lem_24, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_zero_lem_1398] using aux_sym_7861.tendsto_nhds_lem_204 H.aux_lem_16256
  refine AuxStruct56.eq_of_i_inf_i_sup_lem anti G.aux_mono_lem_3 c ?_ ?_ (by simpa only [h_step_12435, aux_eq_lem_12317 G] using G.sq)
  · refine top_le_iff.1 (aux_sym_3844.le_of_tendsto_eventually_lem_6 (small G.aux_decl_442) (.of_forall fun i => ?_))
    rw [AuxStruct56.aux_eq_lem_6329, ← (c (-i)).sup_eq_top]
    exact sup_le_sup_right (le_iSup P (-i)) _
  · exact aux_sym_7861.aux_eq_lem_16269 (ge_of_tendsto (small G)
      (.of_forall fun i => (aux_sym_3844.aux_le_lem_1915 (iInf_le P i)).trans (h_step_12435 i).le))

section Pair
variable {G} {G' : AuxStruct56 M} (h : ∀ i, G'.aux_sym_117 i = G.aux_sym_117 i)
include h

theorem aux_eq_zero_lem_1508 {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  aux_eq_zero_lem_1473 G ((G'.aux_le_lem_8084 hab).trans (h a).le) le_rfl

private theorem aux_eq_zero_lem_685 {i c : ℤ} (hic : i < c) : G'.π c * G.π i = 0 :=
  aux_eq_zero_lem_1473 G' ((G.aux_le_lem_8084 (lt_add_one i)).trans (h (i + 1)).ge) (by omega)

theorem aux_eq_lem_6634 (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  refine (aux_eq_lem_2770 G' (f := G.π i) (g := G.π i) i fun d hd => ?_).symm.trans (G.idem i)
  rcases lt_or_gt_of_ne hd with hd | hd
  · simp [aux_eq_zero_lem_1508 h hd]
  · simp [mul_assoc, aux_eq_zero_lem_685 h hd]

variable {u w : M.toAuxStruct26.subalgebraDef_25} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem aux_eq_lem_2043 (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 :=
  G.aux_eq_lem_1357 fun i => by rw [one_mul, mul_assoc, hu, ← mul_assoc, hw, aux_eq_lem_6634 h]

theorem aux_eq_lem_14978 (i : ℤ) : (G.aux_decl_218 i).linearMapDef_4 u = G'.aux_decl_218 i := by
  obtain ⟨w, hw⟩ := G'.aux_lem_233 G.π
  have h_step_6235 := aux_sym_3844.aux_eq_lem_8074 (G'.aux_lem_330 i)
  rw [h i] at h_step_6235
  refine aux_sym_3844.aux_eq_lem_8229 ?_ ?_
  · rw [G.i_sup_eq_lem_32]
    exact iSup₂_le fun l hl => by rw [hu]; exact (aux_le_lem_7329 _ _).trans (G'.aux_le_lem_8385 hl)
  · calc aux_sym_3844.aux_sym_6360 (G'.aux_decl_218 i) = aux_sym_3844.aux_sym_6360 (((G.aux_decl_218 i).linearMapDef_4 u).linearMapDef_4 w) := by
          rw [← AuxStruct26.Sub.aux_eq_lem_2636, aux_eq_lem_2043 h hu hw, AuxStruct26.Sub.aux_eq_lem_13938]
          linarith [aux_sym_3844.aux_eq_lem_8074 (G.aux_lem_330 i)]
      _ ≤ _ := aux_sym_3844.aux_le_lem_635 _ _

theorem aux_eq_zero_lem_1847 {a b : ℤ} (hab : b < a) : G.π a * u * G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, aux_eq_zero_lem_1508 h hab, zero_mul]
theorem aux_eq_lem_2276 (a : ℤ) : G.π a * u * G.π a = G.π a := by
  rw [mul_assoc, hu, ← mul_assoc, aux_eq_lem_6634 h]

omit hu in
theorem aux_eq_zero_lem_1025 (hw : ∀ i, w * G'.π i = G.π i * G'.π i) {a b : ℤ} (hab : b < a) :
    G.π a * w * G.π b = 0 := by
  refine aux_eq_zero_lem_811 G' fun d => ?_
  rcases le_or_gt d b with hd | hd
  · simp [mul_assoc (G.π a), hw, ← mul_assoc, G.aux_sym_8686 a d (by omega)]
  · simp [mul_assoc, aux_eq_zero_lem_685 h hd]
end Pair

end aux_sym_4249.aux_sym_1256.AuxNs2227
