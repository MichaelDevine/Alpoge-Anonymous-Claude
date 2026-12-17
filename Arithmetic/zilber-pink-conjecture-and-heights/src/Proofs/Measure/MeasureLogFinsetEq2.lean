module

public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256

variable {Γ Δ Θ : Type}

namespace aux_sym_1069

theorem aux_sym_4601 {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247))
    (P : Γ → Prop) : aux_sym_297 (fun ω => P (Z ω)) = aux_sym_10343.aux_sym_297 fun x : finsetDef_426 I => P (Z (aux_sym_383 I x)) :=
  eq_of_finset_lem_196 fun _ _ hxy ↦ by simp only [h hxy]

theorem eq_of_finset_lem_220 {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247)) :
    H Z = aux_sym_10343.H fun x : finsetDef_426 I => Z (aux_sym_383 I x) := by
  classical
  unfold H aux_sym_10343.H
  rw [finsum_congr fun c ↦ congrArg Real.negMulLog (aux_sym_4601 h (· = c))]
  exact finsum_eq_sum_of_support_subset _ fun _ hc ↦ by_contra fun _ ↦ hc (by simp_all [aux_sym_10343.aux_sym_297])

theorem aux_lem_10205 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {S : Set aux_sym_247} (h : DependsOn Z S)
    (h' : DependsOn Z' S) : DependsOn (aux_sym_352 Z Z') S :=
  fun _ _ hxy ↦ Prod.ext (h hxy) (h' hxy)

end aux_sym_1069

open aux_sym_1069

theorem eq_of_finset_lem_281 {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247)) :
    H Z = aux_sym_6188 I (Setoid.ker Z) := by
  rw [eq_of_finset_lem_220 h, of_finset_lem_19]
  exact aux_sym_10343.aux_eq_lem_11571 fun _ _ ↦ Quotient.eq

theorem aux_le_lem_8290 (Z : aux_sym_1797 → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ ↦ Real.negMulLog_nonneg (aux_sym_9130 _) (aux_sym_607 _)

theorem AuxNs2909.H [Fintype Γ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨⟨I, hI⟩, hu⟩ := h
  rw [eq_of_finset_lem_220 hI]
  exact aux_sym_10343.log_card_eq_lem_8 fun a ↦ (aux_sym_4601 hI (· = a)).symm.trans (hu a)

theorem aux_le_lem_9674 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : auxDef_10189 Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [eq_of_finset_lem_220 hI, eq_of_finset_lem_220 fun x y hxy ↦ h' x y (hI hxy)]
  exact aux_sym_10343.aux_le_lem_4505 fun _ _ hxy ↦ h' _ _ hxy

private theorem finset_exists_lem_6 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hZ' : Loc Z') :
    ∃ K : Finset aux_sym_247, DependsOn Z (K : Set aux_sym_247) ∧ DependsOn Z' (K : Set aux_sym_247) :=
  let ⟨I, hI⟩ := aux_sym_5944; let ⟨J, aux_sym_5952⟩ := hZ'
  ⟨I ∪ J, hI.mono (by simp), aux_sym_5952.mono (by simp)⟩

theorem aux_le_lem_268 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : Loc Z') :
    H (aux_sym_352 Z Z') ≤ H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := finset_exists_lem_6 h h'
  rw [eq_of_finset_lem_220 (aux_lem_10205 hK hK'), eq_of_finset_lem_220 hK, eq_of_finset_lem_220 hK']
  exact aux_sym_10343.aux_le_lem_268 _ _

theorem Indep.H {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') : H (aux_sym_352 Z Z') = H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := finset_exists_lem_6 h.1 h.2.1
  have hP := aux_lem_10205 hK hK'
  rw [eq_of_finset_lem_220 hP, eq_of_finset_lem_220 hK, eq_of_finset_lem_220 hK']
  refine aux_sym_10343.aux_eq_lem_12080 fun a b => ?_
  rw [← aux_sym_4601 hK (· = a), ← aux_sym_4601 hK' (· = b), ← h.2.2 a b]
  exact (aux_sym_4601 hP fun p => p.1 = a ∧ p.2 = b).symm

theorem log_le_lem_851 {Z Z' : aux_sym_1797 → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) : H (aux_sym_352 Z Z') - H Z' ≤
      Real.binEntropy (aux_sym_297 fun ω => Z ω ≠ Z' ω) + (aux_sym_297 fun ω => Z ω ≠ Z' ω) * Real.log N := by
  classical
  obtain ⟨K, hK, hK'⟩ := finset_exists_lem_6 h h'
  set s : Finset Γ := Finset.univ.image fun x => Z (aux_sym_383 K x)
  have hR : Set.range (fun x => Z (aux_sym_383 K x)) = Set.range Z :=
    (Set.range_subset_iff.2 fun x => Set.mem_range_self _).antisymm
      (Set.range_subset_iff.2 fun ω => ⟨aux_sym_9859 K ω, eq_of_finset_lem_437 hK ω⟩)
  have hcard : s.card ≤ N := by
    rwa [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ, hR]
  have aux_sym_5417 : Real.log s.card ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos s.card with h | h
    · simp [h, Real.log_natCast_nonneg]
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hcard)
  have hF := aux_sym_10343.log_card_le_of_finset_lem_7 (fun x => Z (aux_sym_383 K x)) (fun x => Z' (aux_sym_383 K x)) id s
    fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hP := aux_lem_10205 hK hK'
  simp only [aux_sym_10343.auxDef_8574, id] at hF
  rw [eq_of_finset_lem_220 hP, eq_of_finset_lem_220 hK', aux_sym_4601 hP fun p => p.1 ≠ p.2]
  linarith [mul_le_mul_of_nonneg_left aux_sym_5417
    (aux_sym_10343.aux_sym_9130 fun x => Z (aux_sym_383 K x) ≠ Z' (aux_sym_383 K x))]

theorem log_card_le_lem_33 [Fintype Γ] {Z : aux_sym_1797 → Γ} (h : Loc Z) (c₀ : Γ) :
    H Z ≤ Real.binEntropy (aux_sym_297 fun ω => Z ω ≠ c₀) +
      (aux_sym_297 fun ω => Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨K, hK⟩ := h
  have hF := aux_sym_10343.aux_sym_2300 (fun x => Z (aux_sym_383 K x)) (fun _ => ()) fun _ => c₀
  have h0 := aux_sym_10343.log_card_le_lem_38 fun _ : finsetDef_426 K => ()
  simp [aux_sym_10343.auxDef_8574] at hF h0
  rw [eq_of_finset_lem_220 hK, aux_sym_4601 hK fun c => c ≠ c₀]
  linarith [aux_sym_10343.aux_le_lem_4505 (Y := fun x => Z (aux_sym_383 K x)) (Z := fun x => (Z (aux_sym_383 K x), ()))
    fun _ _ => congrArg Prod.fst]

end aux_sym_4249.aux_sym_1256
