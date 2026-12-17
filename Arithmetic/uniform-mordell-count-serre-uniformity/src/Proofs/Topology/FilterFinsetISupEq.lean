module

public import Proofs.Measure.MeasureIntegrablePoly

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2227
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (G : AuxStruct56 M) {f g : M.toAuxStruct26.subalgebraDef_25}

theorem aux_eq_lem_14838 (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.aux_eq_lem_1455 fun a => G.aux_eq_lem_1357 (h a)

theorem aux_sym_684 (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) : f * g = ∑ c ∈ s, f * G.π c * g := by
  refine sub_eq_zero.1 (eq_zero_of_tendsto_eventually_lem_2 G.tendsto_nhds_mem_lem_8 ((eventually_ge_atTop s).mono fun t ht => ?_))
  rw [Finset.sum_subset ht fun c _ => h c, ← Finset.sum_mul, ← Finset.mul_sum, ← sub_mul, ← mul_one_sub]
  exact (aux_sym_3844.aux_le_lem_6613 _ _).1.trans (aux_sym_3844.aux_le_lem_6613 _ _).2

theorem aux_eq_lem_2770 (c : ℤ) (h : ∀ d ≠ c, f * G.π d * g = 0) : f * g = f * G.π c * g := by
  rw [aux_sym_684 G {c} fun d hd => h d (Finset.notMem_singleton.1 hd), Finset.sum_singleton]

theorem aux_eq_zero_lem_811 (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := aux_sym_684 G ∅ fun d _ => h d

theorem aux_eq_zero_lem_1574 {s : Set ℤ} (h : aux_decl_375 f ≤ aux_decl_375 (G.aux_sym_297 s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (aux_iff_lem_514 (G.aux_sym_617 s)).1 h, ← mul_assoc, AuxStruct56.aux_sym_297, G.aux_eq_lem_7838, Set.indicator_of_notMem ha, zero_smul,
    zero_mul]

theorem aux_eq_zero_lem_1473 {c a : ℤ} (h : aux_decl_375 f ≤ G.aux_sym_117 c) (ha : c ≤ a) : G.π a * f = 0 :=
  aux_eq_zero_lem_1574 G (h.trans (G.aux_eq_lem_67 c).le) (by simpa using ha)

theorem aux_eq_zero_lem_122 {c a : ℤ} (h : aux_decl_375 f ≤ G.aux_decl_218 c) (ha : a < c) : G.π a * f = 0 :=
  aux_eq_zero_lem_1574 G (h.trans (G.aux_eq_lem_6705 c).le) (by simpa using ha)

theorem aux_eq_lem_2047 (φ ψ : ℤ → K) (f : M.toAuxStruct26.subalgebraDef_25) (a b : ℤ) :
    G.π a * (G.aux_sym_262 φ * f * G.aux_sym_262 ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  calc G.π a * (G.aux_sym_262 φ * f * G.aux_sym_262 ψ) * G.π b = G.π a * G.aux_sym_262 φ * f * (G.aux_sym_262 ψ * G.π b) := by noncomm_ring
    _ = _ := by rw [G.aux_eq_lem_7838, G.aux_eq_lem_16435, smul_mul_assoc, smul_mul_smul_comm]

theorem aux_lem_20672 (φ : ℤ → K) (j : ℤ) : Stab (G.aux_sym_262 φ) (G.aux_decl_218 j) :=
  (G.i_sup_eq_lem_32 _ j).trans_le (iSup₂_le fun l hl => by
    rw [G.aux_eq_lem_16435]
    exact (AuxStruct26.Sub.aux_le_lem_2718 _ _ _).trans (G.aux_le_lem_8385 hl))

theorem aux_eq_lem_5480 (i : ℤ) : G.aux_decl_442.aux_sym_117 i = G.aux_decl_218 (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.aux_le_lem_8385 (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [AuxStruct56.aux_decl_442]))

theorem aux_eq_lem_11107 (i : ℤ) : G.aux_decl_442.π (-i - 1) = G.π i := by simp [AuxStruct56.aux_decl_442]

theorem aux_eq_lem_8481 (φ : ℤ → K) : G.aux_decl_442.aux_sym_262 φ = G.aux_sym_262 fun i => φ (-i - 1) := G.aux_eq_lem_1357 fun i => by
  rw [G.aux_eq_lem_16435, ← aux_eq_lem_11107, G.aux_decl_442.aux_eq_lem_16435]

theorem aux_eq_lem_12317 (i : ℤ) : aux_sym_3844.aux_sym_6360 (G.aux_decl_218 i) - aux_sym_3844.aux_sym_6360 (G.aux_decl_218 (i + 1)) = aux_sym_3844.aux_sym_6360 (aux_decl_375 (G.π i)) := by
  have := aux_sym_3844.aux_eq_lem_11396 (G.idem i) (G.aux_sym_617 (Set.Ici (i + 1)))
    (aux_eq_zero_lem_1574 G le_rfl (by simp)) (by rw [G.aux_eq_lem_15655, ite_eq_right (by simp)])
  rw [← eq_add_of_sub_eq (G.aux_eq_lem_9134 i)] at this
  rw [G.aux_eq_lem_6705, G.aux_eq_lem_6705, aux_lem_28019, aux_lem_28019, aux_lem_28019, this, add_sub_cancel_right]

theorem aux_lem_25785 {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.aux_sym_117 i)) :
    ∃ G' : AuxStruct56 M, (∀ i, G'.aux_decl_218 i = P i) ∧ ∀ i, G'.aux_sym_117 i = G.aux_sym_117 i := by
  have h_step_12435 : ∀ i, aux_sym_3844.aux_sym_6360 (P i) = aux_sym_3844.aux_sym_6360 (G.aux_decl_218 i) := fun i => by
    linarith [aux_sym_3844.aux_eq_lem_8074 (c i), aux_sym_3844.aux_eq_lem_8074 (G.aux_lem_330 i)]
  refine AuxStruct56.eq_of_i_inf_i_sup_lem anti G.aux_mono_lem_3 c ?_ ?_ (by simpa only [h_step_12435, aux_eq_lem_12317] using G.sq)
  · have lim := aux_sym_7861.tendsto_nhds_lem_146 (a := fun i => G.aux_decl_218 (-i)) fun i j h => G.aux_lem_16256 (neg_le_neg h)
    rw [neg_surjective.iSup_comp G.aux_decl_218, G.i_sup_eq_lem_58] at lim
    exact aux_sym_3844.aux_eq_lem_8229 le_top
      (le_of_tendsto' lim fun i => (h_step_12435 (-i)).ge.trans (aux_sym_3844.aux_le_lem_1915 (le_iSup P (-i))))
  · have lim := aux_sym_7861.tendsto_nhds_lem_204 G.aux_lem_16256
    rw [G.i_inf_eq_lem_24, aux_sym_7861.val_bot] at lim
    exact aux_sym_7861.aux_eq_lem_16269 (ge_of_tendsto' lim fun i => (aux_sym_3844.aux_le_lem_1915 (iInf_le P i)).trans (h_step_12435 i).le)

section Pair
variable {G} {G' : AuxStruct56 M} (h : ∀ i, G'.aux_sym_117 i = G.aux_sym_117 i)
include h

theorem aux_eq_zero_lem_1508 {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  aux_eq_zero_lem_1473 G ((G'.aux_le_lem_8084 hab).trans (h a).le) le_rfl

theorem aux_eq_lem_6634 (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  rw [← aux_eq_lem_2770 G' i fun d hd => ?_, G.idem]
  rcases lt_or_gt_of_ne hd with hd | hd
  · rw [aux_eq_zero_lem_1508 h hd, zero_mul]
  · rw [mul_assoc, aux_eq_zero_lem_1508 (fun i => (h i).symm) hd, mul_zero]

variable {u w : M.toAuxStruct26.subalgebraDef_25} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem aux_eq_lem_2043 (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 := G.aux_eq_lem_1357 fun i => by
  rw [mul_assoc, hu, ← mul_assoc, hw, aux_eq_lem_6634 h, one_mul]

theorem aux_eq_lem_14978 (i : ℤ) : (G.aux_decl_218 i).linearMapDef_4 u = G'.aux_decl_218 i := by
  rw [G.i_sup_eq_lem_32]
  refine iSup_congr fun l => iSup_congr fun _ => le_antisymm (hu l ▸ aux_le_lem_7329 _ _) ?_
  rw [hu]
  exact (congrArg aux_decl_375 (aux_eq_lem_6634 (fun i => (h i).symm) l)).ge.trans (aux_le_lem_7329 _ _)

theorem aux_eq_zero_lem_1847 {a b : ℤ} (hab : b < a) : G.π a * u * G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, aux_eq_zero_lem_1508 h hab, zero_mul]

theorem aux_eq_lem_2276 (a : ℤ) : G.π a * u * G.π a = G.π a := by rw [mul_assoc, hu, ← mul_assoc, aux_eq_lem_6634 h]

omit hu in
theorem aux_eq_zero_lem_1025 (hw : ∀ i, w * G'.π i = G.π i * G'.π i) {a b : ℤ} (hab : b < a) :
    G.π a * w * G.π b = 0 := aux_eq_zero_lem_811 G' fun d => by
  rw [mul_assoc _ w, hw, ← mul_assoc]
  rcases eq_or_ne a d with rfl | hd
  · rw [mul_assoc, aux_eq_zero_lem_1508 (fun i => (h i).symm) hab, mul_zero]
  · rw [G.aux_sym_8686 a d hd, zero_mul, zero_mul]
end Pair

end aux_sym_4249.aux_sym_1256.AuxNs2227
