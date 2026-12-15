module
public import Proofs.PolynomialRings.RothNcardAbsSum

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth

private def IsAbsMemPred46 {N : ℕ} (m : Fin N → ℕ) : Set (Fin N → ℝ) :=
  Set.univ.pi fun j => Set.Ico (m j : ℝ) (m j + 1)

private theorem convex_measure_iff_lem_256 {N : ℕ} {m : Fin N → ℕ} {u : Fin N → ℝ} :
    u ∈ IsAbsMemPred46 m ↔ ∀ j, (m j : ℝ) ≤ u j ∧ u j < m j + 1 := by
  simp [IsAbsMemPred46]

private theorem measurable_eq_lem_18 {N : ℕ} (m : Fin N → ℕ) : MeasurableSet (IsAbsMemPred46 m) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private theorem integral_eq_zero_lem_6 {N : ℕ} (m : Fin N → ℕ) :
    MeasureTheory.volume (IsAbsMemPred46 m) = 1 := by
  rw [IsAbsMemPred46, Real.volume_pi_Ico]
  simp

private theorem card_mem_lem_32 {N : ℕ} (S : Finset (Fin N → ℕ)) :
    MeasureTheory.volume (⋃ m ∈ S, IsAbsMemPred46 m) = S.card := by
  have hdisj : (S : Set (Fin N → ℕ)).PairwiseDisjoint IsAbsMemPred46 := by
    intro a _ b _ coeff_ne_zero_of_val_lem
    refine Set.disjoint_left.mpr fun u hu hu' => coeff_ne_zero_of_val_lem (funext fun j => ?_)
    obtain ⟨h₁, h₂⟩ := convex_measure_iff_lem_256.mp hu j
    obtain ⟨h₃, h₄⟩ := convex_measure_iff_lem_256.mp hu' j
    have h₅ : a j < b j + 1 := by exact_mod_cast h₁.trans_lt h₄
    have h₆ : b j < a j + 1 := by exact_mod_cast h₃.trans_lt h₂
    omega
  rw [MeasureTheory.measure_biUnion_finset hdisj fun m _ => measurable_eq_lem_18 m]
  simp [integral_eq_zero_lem_6]

private theorem sum_le_lem_682 {N : ℕ} {w u : Fin N → ℝ} (hw : ∀ j, 0 < w j) (hu : ∀ j, 0 ≤ u j)
    (j : Fin N) : w j * u j ≤ ∑ k, w k * u k :=
  Finset.single_le_sum (f := fun k => w k * u k) (fun k _ => mul_nonneg (hw k).le (hu k))
    (Finset.mem_univ j)

private theorem abs_sum_le_lem_248 {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 < w j) (E : ℝ) :
    {m : Fin N → ℕ | ∑ j, w j * m j ≤ E}.Finite := by
  refine (Set.Finite.pi' fun j => Set.finite_Iic ⌈E / w j⌉₊).subset fun m hm j => ?_
  have h : w j * m j ≤ E :=
    (sum_le_lem_682 (u := fun k => (m k : ℝ)) hw (fun k => Nat.cast_nonneg _) j).trans hm
  have h' : (m j : ℝ) ≤ E / w j := by
    rw [le_div_iff₀ (hw j)]
    linarith
  exact Nat.cast_le.mp (h'.trans (Nat.le_ceil _))

private theorem abs_sum_ne_lem_6 {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 < w j) (E : ℝ)
    (P : (Fin N → ℝ) → Prop) :
    MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E ∧ P u} ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (isCompact_univ_pi fun j => isCompact_Icc (a := (0 : ℝ)) (b := E / w j)).measure_lt_top.ne
    (MeasureTheory.measure_mono fun u hu => ?_)
  refine Set.mem_univ_pi.mpr fun j => ⟨hu.1 j, ?_⟩
  rw [le_div_iff₀ (hw j), mul_comm]
  exact (sum_le_lem_682 hw hu.1 j).trans hu.2.1

theorem ncard_abs_sum_le_lem_2 (N : ℕ) (w : Fin N → ℝ) (E : ℝ) (hw : ∀ j, 0 < w j) :
    (MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E}).toReal ≤
      ({m : Fin N → ℕ | ∑ j, w j * m j ≤ E}.ncard : ℝ) := by
  have hfin := abs_sum_le_lem_248 hw E
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hle : MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E} ≤
      (hfin.toFinset.card : ENNReal) := by
    rw [← card_mem_lem_32]
    refine MeasureTheory.measure_mono fun u hu => ?_
    have hm : ∀ j, ((⌊u j⌋₊ : ℕ) : ℝ) ≤ u j ∧ u j < (⌊u j⌋₊ : ℕ) + 1 := fun j =>
      ⟨Nat.floor_le (hu.1 j), Nat.lt_floor_add_one _⟩
    have hmem : (fun j => ⌊u j⌋₊) ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j).1 (hw j).le).trans hu.2
    exact Set.mem_biUnion hmem (convex_measure_iff_lem_256.mpr hm)
  simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hle

theorem ncard_abs_sum_le_lem_8 (N : ℕ) (w : Fin N → ℝ) (X : Finset (Fin N)) (E V : ℝ)
    (hw : ∀ j, 0 < w j) :
    ({m : Fin N → ℕ | ∑ j, w j * m j ≤ E ∧ ∑ j ∈ X, w j * m j < V}.ncard : ℝ) ≤
      (MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E + ∑ j, w j ∧
        ∑ j ∈ X, w j * u j < V + ∑ j ∈ X, w j}).toReal := by
  have hfin : {m : Fin N → ℕ | ∑ j, w j * m j ≤ E ∧ ∑ j ∈ X, w j * m j < V}.Finite :=
    (abs_sum_le_lem_248 hw E).subset fun m hm => hm.1
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hle : (hfin.toFinset.card : ENNReal) ≤ MeasureTheory.volume {u : Fin N → ℝ |
      (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E + ∑ j, w j ∧
        ∑ j ∈ X, w j * u j < V + ∑ j ∈ X, w j} := by
    rw [← card_mem_lem_32]
    refine MeasureTheory.measure_mono (Set.iUnion₂_subset fun m hm u hu => ?_)
    rw [Set.Finite.mem_toFinset] at hm
    have hc := convex_measure_iff_lem_256.mp hu
    have mvpoly_poly_ideal_exists_lem_42 : ∀ j, w j * u j ≤ w j * m j + w j := fun j => by
      have := mul_le_mul_of_nonneg_left (hc j).2.le (hw j).le
      linarith
    refine ⟨fun j => (Nat.cast_nonneg _).trans (hc j).1, ?_, ?_⟩
    · calc ∑ j, w j * u j ≤ ∑ j, (w j * m j + w j) := Finset.sum_le_sum fun j _ => mvpoly_poly_ideal_exists_lem_42 j
        _ = ∑ j, w j * m j + ∑ j, w j := Finset.sum_add_distrib
        _ ≤ E + ∑ j, w j := by linarith [hm.1]
    · calc ∑ j ∈ X, w j * u j ≤ ∑ j ∈ X, (w j * m j + w j) :=
            Finset.sum_le_sum fun j _ => mvpoly_poly_ideal_exists_lem_42 j
        _ = ∑ j ∈ X, w j * m j + ∑ j ∈ X, w j := Finset.sum_add_distrib
        _ < V + ∑ j ∈ X, w j := by linarith [hm.2]
  have h_sum_lt_hyp_4 := abs_sum_ne_lem_6 hw (E + ∑ j, w j) fun u => ∑ j ∈ X, w j * u j < V + ∑ j ∈ X, w j
  simpa using ENNReal.toReal_mono h_sum_lt_hyp_4 hle

theorem convex_measure_eq_lem_4062 : IsNcardAbsSumLePred2 := fun N w X E V hw =>
  ⟨ncard_abs_sum_le_lem_2 N w E hw, ncard_abs_sum_le_lem_8 N w X E V hw⟩

end Arithmetic2.Roth
